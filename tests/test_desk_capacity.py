#!/usr/bin/env python3
"""Regression tests for scripts/desk_capacity.py.

The script turns a measured certificate density (bytes per unit of ``x``) into
the file size a target interval would need, and compares that with the desk's
2 MiB per-file cap.  These tests pin the arithmetic to a real certificate
(343,709 B over a span of 2.5e11 needs 11.8 MiB for 9e12, 5.9x over the cap) so
that a silent change in the budget formula cannot slip through.

Run from the repository root:
  python -m unittest discover -s tests -p test_desk_capacity.py -v
"""
from __future__ import annotations

import json
import subprocess
import sys
import tempfile
import unittest
from decimal import Decimal, localcontext
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[1]
SCRIPT = REPO_ROOT / "scripts" / "desk_capacity.py"

sys.path.insert(0, str(REPO_ROOT / "scripts"))

import desk_capacity  # noqa: E402


# Hand-computed differences that exceed the default 28 significant digits.
EXACT_SPANS = (
    ("0", "10000000000000000000000000001", "10000000000000000000000000001"),
    ("0", "1.234567890123456789012345678901", "1.234567890123456789012345678901"),
    ("1e-30", "1e30", "999999999999999999999999999999.999999999999999999999999999999"),
    ("-9999999999999999999999999999.9", "0.2", "10000000000000000000000000000.1"),
    ("10000000000000000000000000000.00000000000000000000000000001",
     "10000000000000000000000000001", "0.99999999999999999999999999999"),
    ("0e-10001", "1.234567890123456789012345678901", "1.234567890123456789012345678901"),
)


def run_cli(*args: str) -> subprocess.CompletedProcess:
    """Run the CLI from the repository root and capture UTF-8 output."""
    return subprocess.run(
        [sys.executable, str(SCRIPT), *args],
        cwd=REPO_ROOT,
        capture_output=True,
        text=True,
        encoding="utf-8",
        errors="replace",
        timeout=120,
    )


def strict_json(text: str):
    """``json.loads`` that refuses the non-standard ``Infinity``/``NaN``."""
    def reject(token: str):
        raise ValueError(f"non-JSON constant: {token}")
    return json.loads(text, parse_constant=reject)


class ParseNumberTest(unittest.TestCase):
    """``parse_number`` accepts the spellings used in the docs and rejects junk."""

    def test_accepts_plain_exponent_and_separators(self) -> None:
        self.assertEqual(desk_capacity.parse_number("1000"), Decimal("1000"))
        self.assertEqual(desk_capacity.parse_number("1_000"), Decimal("1000"))
        self.assertEqual(desk_capacity.parse_number("1,000"), Decimal("1000"))
        self.assertEqual(desk_capacity.parse_number("1e12"), Decimal("1e12"))
        self.assertEqual(desk_capacity.parse_number("1.5E13"), Decimal("1.5e13"))

    def test_rejects_non_finite_and_garbage(self) -> None:
        for bad in ("nan", "inf", "1.2.3", ""):
            with self.assertRaises(Exception):
                desk_capacity.parse_number(bad)


class CountRecordsTest(unittest.TestCase):
    """Record detection must survive every naming scheme in the framework."""

    def test_counts_makeU_grid_defs(self) -> None:
        text = (
            "noncomputable def u1 := makeU 44 a b 0xcc 64 1 2 (by decide) sU1\n"
            "noncomputable def u2 := makeU 44 a b 0xcc 64 3 4 (by decide) sU2\n"
        )
        self.assertEqual(desk_capacity.count_records(text), 2)

    def test_counts_make3_grid_defs(self) -> None:
        text = (
            "private noncomputable def r1 := make3 a b true 0xcc 64 1 2 (by decide)\n"
            "private noncomputable def r2 := make3 a b true 0xcc 64 3 4 (by decide)\n"
            "private noncomputable def r3 := make3 a b true 0xcc 64 5 6 (by decide)\n"
        )
        self.assertEqual(desk_capacity.count_records(text), 3)

    def test_grid_defs_win_over_theorem_lines(self) -> None:
        # One grid def can be paired with several theorem lines; the def is the cell.
        text = (
            "noncomputable def u1 := makeU 44 a b 0xcc 64 1 2 (by decide) sU1\n"
            "theorem sU1 : Holds 1 2 3 := (u1.down sU1).1\n"
            "theorem sU1b : Holds 4 5 6 := (u1.down sU1).2\n"
        )
        self.assertEqual(desk_capacity.count_records(text), 1)

    def test_counts_su_records(self) -> None:
        text = "theorem sU1 : Holds 1 2 3\ntheorem sU2 : Holds 4 5 6\n"
        self.assertEqual(desk_capacity.count_records(text), 2)

    def test_counts_stb_records(self) -> None:
        text = "theorem stB0 : X\ntheorem stB1 : X\ntheorem stB2 : X\n"
        self.assertEqual(desk_capacity.count_records(text), 3)

    def test_counts_holds_records(self) -> None:
        text = "theorem alpha : Holds 7 8 9\n"
        self.assertEqual(desk_capacity.count_records(text), 1)

    def test_returns_none_when_no_scheme_matches(self) -> None:
        self.assertIsNone(desk_capacity.count_records("theorem foo : True := trivial\n"))


class MeasureTest(unittest.TestCase):
    """``measure`` reads the file once and reports size, span and per-record cost."""

    def setUp(self) -> None:
        self._tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self._tmp.cleanup)
        self.dir = Path(self._tmp.name)

    def write(self, name: str, text: str) -> Path:
        path = self.dir / name
        path.write_text(text, encoding="utf-8")
        return path

    def test_reports_records_and_density(self) -> None:
        cert = self.write("Cert.lean", "theorem sU1 : Holds 1 2 3\ntheorem sU2 : Holds 4 5 6\n")
        size = len(cert.read_text(encoding="utf-8").encode("utf-8"))
        result = desk_capacity.measure(cert, Decimal("0"), Decimal("100"), None)
        self.assertEqual(result["records"], 2)
        self.assertEqual(result["bytes"], size)
        self.assertEqual(result["span"], "100")
        self.assertAlmostEqual(result["span_per_record"], 50.0)
        self.assertAlmostEqual(result["bytes_per_record"], size / 2)
        self.assertAlmostEqual(result["bytes_per_span"], size / 100)

    def test_crlf_checkout_sizes_as_committed(self) -> None:
        # A Windows checkout adds one byte per line; the desk cap is on the
        # committed (LF) file, so both spellings must measure the same.
        lf = self.dir / "lf.lean"
        lf.write_bytes(b"theorem sU1 : Holds 1 2 3\ntheorem sU2 : Holds 4 5 6\n")
        crlf = self.dir / "crlf.lean"
        crlf.write_bytes(lf.read_bytes().replace(b"\n", b"\r\n"))
        self.assertGreater(crlf.stat().st_size, lf.stat().st_size)
        self.assertEqual(
            desk_capacity.measure(crlf, Decimal("0"), Decimal("100"), None)["bytes"],
            desk_capacity.measure(lf, Decimal("0"), Decimal("100"), None)["bytes"],
        )

    def test_preserves_exact_spans_beyond_context_precision(self) -> None:
        cert = self.write("Cert.lean", "theorem foo : True := trivial\n")
        for lo, hi, expected in EXACT_SPANS:
            with self.subTest(lo=lo, hi=hi):
                result = desk_capacity.measure(cert, Decimal(lo), Decimal(hi), None)
                self.assertEqual(Decimal(result["span"]), Decimal(expected))

    def test_explicit_record_count_overrides_detection(self) -> None:
        cert = self.write("Cert.lean", "theorem sU1 : Holds 1 2 3\n")
        result = desk_capacity.measure(cert, Decimal("0"), Decimal("64"), 8)
        self.assertEqual(result["records"], 8)
        self.assertAlmostEqual(result["span_per_record"], 8.0)

    def test_rejects_empty_span(self) -> None:
        cert = self.write("Cert.lean", "theorem sU1 : Holds 1 2 3\n")
        with self.assertRaises(SystemExit):
            desk_capacity.measure(cert, Decimal("5"), Decimal("5"), None)

    def test_rejects_missing_file(self) -> None:
        with self.assertRaises(SystemExit):
            desk_capacity.measure(self.dir / "nope.lean", Decimal("0"), Decimal("1"), None)

    def test_rejects_non_positive_record_count(self) -> None:
        cert = self.write("Cert.lean", "theorem sU1 : Holds 1 2 3\n")
        for bad in (0, -3):
            with self.assertRaises(SystemExit):
                desk_capacity.measure(cert, Decimal("0"), Decimal("64"), bad)

    def test_rejects_an_empty_certificate(self) -> None:
        cert = self.dir / "Empty.lean"
        cert.write_bytes(b"")
        with self.assertRaises(SystemExit):
            desk_capacity.measure(cert, Decimal("0"), Decimal("64"), None)

    def test_rejects_a_density_that_overflows_float(self) -> None:
        # A 1e-310 span turns bytes/span into inf; JSON cannot carry it.
        cert = self.write("Cert.lean", "theorem sU1 : Holds 1 2 3\n")
        with self.assertRaises(SystemExit):
            desk_capacity.measure(cert, Decimal("0"), Decimal("1e-310"), None)

    def test_rejects_a_density_that_underflows_float(self) -> None:
        # No record shape here, so only bytes_per_span is emitted; a 1e330 span
        # rounds it to 0.0, which would contradict the nonzero file size.
        cert = self.write("Cert.lean", "theorem foo : True := trivial\n")
        with self.assertRaises(SystemExit):
            desk_capacity.measure(cert, Decimal("0"), Decimal("1e330"), None)

    def test_rejects_a_span_beyond_the_decimal_range(self) -> None:
        # hi - lo itself overflows the Decimal context, before any float work.
        cert = self.write("Cert.lean", "theorem sU1 : Holds 1 2 3\n")
        with self.assertRaises(SystemExit):
            desk_capacity.measure(cert, Decimal("0"), Decimal("1e999999999999999999"), None)

    def test_rejects_a_density_division_beyond_the_decimal_range(self) -> None:
        # hi - lo is a valid positive Decimal (1e-999999), but bytes / span
        # exceeds the default Decimal exponent range before any float work.
        cert = self.write("Cert.lean", "theorem sU1 : Holds 1 2 3\n")
        with self.assertRaises(SystemExit):
            desk_capacity.measure(cert, Decimal("0"), Decimal("1e-999999"), None)


class BudgetTest(unittest.TestCase):
    """The budget formula is pinned to the leanest measured certificate."""

    def test_preserves_exact_target_spans_beyond_context_precision(self) -> None:
        for lo, hi, expected in EXACT_SPANS:
            with self.subTest(lo=lo, hi=hi):
                result = desk_capacity.budget(Decimal("1"), Decimal(lo), Decimal(hi))
                self.assertEqual(Decimal(result["target_span"]), Decimal(expected))

    def test_exact_target_span_does_not_change_caller_precision(self) -> None:
        with localcontext() as context:
            context.prec = 9
            result = desk_capacity.budget(
                Decimal("1"), Decimal("0"), Decimal("1.234567890123456789012345678901"),
            )
            self.assertEqual(result["target_span"], "1.234567890123456789012345678901")
            self.assertEqual(context.prec, 9)

    def test_matches_known_certificate_density(self) -> None:
        # Taskeceaf3483: 343,709 B covering [5e11, 7.5e11].
        density = Decimal(343_709) / Decimal("2.5e11")
        result = desk_capacity.budget(density, Decimal("1e12"), Decimal("1e13"))
        self.assertEqual(result["cap_bytes"], 2 * 1024 * 1024)
        self.assertAlmostEqual(result["required_mib"], 11.8, places=1)
        self.assertAlmostEqual(result["over_cap"], 5.9, places=1)

    def test_max_span_is_the_inverse_of_the_density(self) -> None:
        # 2 MiB / 1.3748e-6 B per unit of x = 1.5254e12, the span one file can
        # carry at the leanest measured density (no --target needed).
        result = desk_capacity.budget(Decimal("1.3748e-6"))
        self.assertNotIn("target_span", result)
        self.assertAlmostEqual(float(result["max_span"]) / 1e12, 1.5254, places=3)
        self.assertEqual(
            Decimal(result["max_span"]),
            Decimal(2 * 1024 * 1024) / Decimal("1.3748e-6"),
        )

    def test_rejects_degenerate_input(self) -> None:
        with self.assertRaises(SystemExit):
            desk_capacity.budget(Decimal("0"), Decimal("1"), Decimal("2"))
        with self.assertRaises(SystemExit):
            desk_capacity.budget(Decimal("1e-6"), Decimal("2"), Decimal("1"))

    def test_rejects_a_product_that_overflows_float(self) -> None:
        # 1e308 * 100 is finite in Decimal but not representable as a float;
        # letting it reach json.dumps would print `Infinity`, which strict JSON
        # parsers reject.
        with self.assertRaises(SystemExit):
            desk_capacity.budget(Decimal("1e308"), Decimal("0"), Decimal("100"))

    def test_rejects_a_density_that_underflows_float(self) -> None:
        # 1e-324 is a positive Decimal but float(1e-324) == 0.0; serializing it
        # would report a zero density next to a nonzero byte count.
        with self.assertRaises(SystemExit):
            desk_capacity.budget(Decimal("1e-324"), Decimal("0"), Decimal("1e330"))

    def test_rejects_a_target_beyond_the_decimal_range(self) -> None:
        # hi - lo overflows the Decimal context before any float conversion.
        with self.assertRaises(SystemExit):
            desk_capacity.budget(Decimal("1e-6"), Decimal("0"), Decimal("1e999999999999999999"))

    def test_rejects_a_required_size_that_underflows_decimal(self) -> None:
        # 5e-324 * 1e-999999 rounds to zero; reporting zero bytes next to a
        # positive density and span would be self-contradictory.
        with self.assertRaises(SystemExit):
            desk_capacity.budget(Decimal("5e-324"), Decimal("0"), Decimal("1e-999999"))


class CliTest(unittest.TestCase):
    """Black-box checks of both subcommands, including the JSON output."""

    def test_budget_json_preserves_large_integer_target_span(self) -> None:
        proc = run_cli("budget", "--density", "1", "--target", "0",
                       "10000000000000000000000000001", "--json")
        self.assertEqual(proc.returncode, 0, proc.stderr)
        payload = strict_json(proc.stdout)
        self.assertEqual(payload["target_span"], "10000000000000000000000000001")

    def test_excessive_span_precision_is_a_clean_error(self) -> None:
        # A short exponent spelling must not request unbounded working precision.
        with tempfile.TemporaryDirectory() as tmp:
            cert = Path(tmp) / "Cert.lean"
            cert.write_text("theorem foo : True := trivial\n", encoding="utf-8")
            commands = (
                ("budget", "--density", "1", "--target"),
                ("measure", "--cert", str(cert), "--span"),
            )
            for command in commands:
                with self.subTest(mode=command[0]):
                    proc = run_cli(*command, "1e-20000", "1", "--json")
                    self.assertNotEqual(proc.returncode, 0)
                    self.assertEqual(proc.stdout.strip(), "")
                    self.assertIn("decimal range", proc.stderr)
                    self.assertNotIn("Traceback", proc.stderr)

    def test_budget_accepts_a_target_span_at_the_10000_digit_limit(self) -> None:
        proc = run_cli(
            "budget", "--density", "1", "--target", "1e-10000", "1", "--json",
        )
        self.assertEqual(proc.returncode, 0, proc.stderr)
        payload = strict_json(proc.stdout)
        self.assertEqual(payload["target_span"], "0." + "9" * 10_000)

    def test_budget_rejects_a_target_span_over_the_10000_digit_limit_cleanly(self) -> None:
        proc = run_cli(
            "budget", "--density", "1", "--target", "1e-10001", "1", "--json",
        )
        self.assertNotEqual(proc.returncode, 0)
        self.assertEqual(proc.stdout.strip(), "")
        self.assertIn("decimal range", proc.stderr)
        self.assertNotIn("Traceback", proc.stderr)

    def test_measure_accepts_a_span_at_the_10000_digit_limit(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            cert = Path(tmp) / "Cert.lean"
            cert.write_text("theorem foo : True := trivial\n", encoding="utf-8")
            proc = run_cli(
                "measure", "--cert", str(cert), "--span", "1e-10000", "1", "--json",
            )
        self.assertEqual(proc.returncode, 0, proc.stderr)
        payload = strict_json(proc.stdout)
        self.assertEqual(payload["measure"]["span"], "0." + "9" * 10_000)

    def test_measure_rejects_a_span_over_the_10000_digit_limit_cleanly(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            cert = Path(tmp) / "Cert.lean"
            cert.write_text("theorem foo : True := trivial\n", encoding="utf-8")
            proc = run_cli(
                "measure", "--cert", str(cert), "--span", "1e-10001", "1", "--json",
            )
        self.assertNotEqual(proc.returncode, 0)
        self.assertEqual(proc.stdout.strip(), "")
        self.assertIn("decimal range", proc.stderr)
        self.assertNotIn("Traceback", proc.stderr)

    def test_budget_json(self) -> None:
        proc = run_cli("budget", "--density", "1.3748e-6", "--target", "1e12", "1e13", "--json")
        self.assertEqual(proc.returncode, 0, proc.stderr)
        payload = strict_json(proc.stdout)
        self.assertEqual(payload["cap_bytes"], 2 * 1024 * 1024)
        self.assertEqual(payload["target_span"], "9000000000000")
        self.assertAlmostEqual(payload["over_cap"], 5.9, places=1)
        self.assertAlmostEqual(float(payload["max_span"]) / 1e12, 1.5254, places=3)

    def test_budget_json_without_target_reports_max_span(self) -> None:
        proc = run_cli("budget", "--density", "1.3748e-6", "--json")
        self.assertEqual(proc.returncode, 0, proc.stderr)
        payload = strict_json(proc.stdout)
        self.assertNotIn("required_mib", payload)
        self.assertAlmostEqual(float(payload["max_span"]) / 1e12, 1.5254, places=3)

    def test_budget_overflow_is_a_clean_error(self) -> None:
        # 1e308 * 100 overflows a float; the CLI must fail without printing
        # non-JSON output (strict parsers reject `Infinity`).
        proc = run_cli("budget", "--density", "1e308", "--target", "0", "100", "--json")
        self.assertNotEqual(proc.returncode, 0)
        self.assertEqual(proc.stdout.strip(), "")
        self.assertIn("overflow", proc.stderr)
        self.assertNotIn("Traceback", proc.stderr)

    def test_budget_underflow_is_a_clean_error(self) -> None:
        # 1e-324 is positive but underflows float; a zero density next to a
        # nonzero byte count would be self-contradictory JSON.
        proc = run_cli("budget", "--density", "1e-324", "--target", "0", "1e330", "--json")
        self.assertNotEqual(proc.returncode, 0)
        self.assertEqual(proc.stdout.strip(), "")
        self.assertIn("underflow", proc.stderr)
        self.assertNotIn("Traceback", proc.stderr)

    def test_budget_text(self) -> None:
        proc = run_cli("budget", "--density", "1.3748e-6", "--target", "1e12", "1e13")
        self.assertEqual(proc.returncode, 0, proc.stderr)
        self.assertIn("max span under cap", proc.stdout)
        self.assertIn("over cap", proc.stdout)
        self.assertIn("5.9", proc.stdout.replace(",", ""))

    def test_measure_json_with_target(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            cert = Path(tmp) / "Cert.lean"
            cert.write_text("theorem sU1 : Holds 1 2 3\n" * 4, encoding="utf-8")
            proc = run_cli(
                "measure", "--cert", str(cert), "--span", "0", "100",
                "--target", "1e12", "1e13", "--json",
            )
        self.assertEqual(proc.returncode, 0, proc.stderr)
        payload = strict_json(proc.stdout)
        self.assertEqual(payload["measure"]["records"], 4)
        self.assertEqual(payload["budget"]["target_span"], "9000000000000")

    def test_measure_reports_missing_certificate(self) -> None:
        proc = run_cli("measure", "--cert", "does-not-exist.lean", "--span", "0", "1")
        self.assertNotEqual(proc.returncode, 0)
        self.assertIn("no such file", proc.stderr)
        self.assertNotIn("Traceback", proc.stderr)

    def test_measure_overflow_is_a_clean_error(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            cert = Path(tmp) / "Cert.lean"
            cert.write_text("theorem sU1 : Holds 1 2 3\n", encoding="utf-8")
            proc = run_cli("measure", "--cert", str(cert), "--span", "0", "1e-310", "--json")
        self.assertNotEqual(proc.returncode, 0)
        self.assertEqual(proc.stdout.strip(), "")
        self.assertIn("overflow", proc.stderr)
        self.assertNotIn("Traceback", proc.stderr)

    def test_measure_underflow_is_a_clean_error(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            cert = Path(tmp) / "Cert.lean"
            cert.write_text("theorem foo : True := trivial\n", encoding="utf-8")
            proc = run_cli("measure", "--cert", str(cert), "--span", "0", "1e330", "--json")
        self.assertNotEqual(proc.returncode, 0)
        self.assertEqual(proc.stdout.strip(), "")
        self.assertIn("underflow", proc.stderr)
        self.assertNotIn("Traceback", proc.stderr)

    def test_measure_decimal_division_overflow_is_a_clean_error(self) -> None:
        # 0 < 1e-999999, so hi - lo succeeds; only bytes / span overflows.
        with tempfile.TemporaryDirectory() as tmp:
            cert = Path(tmp) / "Cert.lean"
            cert.write_text("theorem sU1 : Holds 1 2 3\n", encoding="utf-8")
            proc = run_cli("measure", "--cert", str(cert), "--span", "0", "1e-999999", "--json")
        self.assertNotEqual(proc.returncode, 0)
        self.assertEqual(proc.stdout.strip(), "")
        self.assertIn("decimal range", proc.stderr)
        self.assertNotIn("Traceback", proc.stderr)

    def test_measure_rejects_zero_records(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            cert = Path(tmp) / "Cert.lean"
            cert.write_text("theorem sU1 : Holds 1 2 3\n", encoding="utf-8")
            proc = run_cli("measure", "--cert", str(cert), "--span", "0", "64",
                           "--records", "0", "--json")
        self.assertNotEqual(proc.returncode, 0)
        self.assertEqual(proc.stdout.strip(), "")
        self.assertIn("positive", proc.stderr)
        self.assertNotIn("Traceback", proc.stderr)

    def test_budget_target_beyond_decimal_range_is_a_clean_error(self) -> None:
        proc = run_cli("budget", "--density", "1e-6", "--target", "0",
                       "1e999999999999999999", "--json")
        self.assertNotEqual(proc.returncode, 0)
        self.assertEqual(proc.stdout.strip(), "")
        self.assertIn("decimal range", proc.stderr)
        self.assertNotIn("Traceback", proc.stderr)

    def test_budget_required_size_underflow_is_a_clean_error(self) -> None:
        proc = run_cli("budget", "--density", "5e-324", "--target", "0",
                       "1e-999999", "--json")
        self.assertNotEqual(proc.returncode, 0)
        self.assertEqual(proc.stdout.strip(), "")
        self.assertIn("decimal range", proc.stderr)
        self.assertNotIn("Traceback", proc.stderr)


if __name__ == "__main__":
    unittest.main()
