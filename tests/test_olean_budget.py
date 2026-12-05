#!/usr/bin/env python3
"""Offline unit tests for scripts/olean_budget.py."""
from __future__ import annotations

import io
import json
import sys
import tempfile
import unittest
from contextlib import redirect_stderr, redirect_stdout
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
if str(ROOT / "scripts") not in sys.path:
    sys.path.insert(0, str(ROOT / "scripts"))

import olean_budget  # noqa: E402


class OleanBudgetTests(unittest.TestCase):
    def test_check_pass_warn_and_fail(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            d = Path(td)
            small = d / "small.olean"
            small.write_bytes(b"\x00" * 1024)
            res_ok = olean_budget.check_olean(small, cap_bytes=4096, warn_ratio=0.8)
            self.assertEqual(res_ok["status"], "PASS")
            self.assertTrue(res_ok["within_cap"])
            self.assertEqual(res_ok["headroom_bytes"], 3072)

            warn_file = d / "warn.olean"
            warn_file.write_bytes(b"\x00" * 3500)
            res_warn = olean_budget.check_olean(warn_file, cap_bytes=4096, warn_ratio=0.8)
            self.assertEqual(res_warn["status"], "WARN")
            self.assertTrue(res_warn["within_cap"])

            big = d / "big.olean"
            big.write_bytes(b"\x00" * 5000)
            res_fail = olean_budget.check_olean(big, cap_bytes=4096, warn_ratio=0.8)
            self.assertEqual(res_fail["status"], "FAIL")
            self.assertFalse(res_fail["within_cap"])
            self.assertEqual(res_fail["headroom_bytes"], -904)

    def test_check_cli_exit_codes(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            f = Path(td) / "a.olean"
            f.write_bytes(b"x" * 2048)

            buf = io.StringIO()
            with redirect_stdout(buf):
                rc = olean_budget.main(["check", "--olean", str(f), "--cap-bytes", "4096", "--json"])
            self.assertEqual(rc, 0)
            payload = json.loads(buf.getvalue())
            self.assertEqual(payload["size_bytes"], 2048)
            self.assertEqual(payload["status"], "PASS")

            buf2 = io.StringIO()
            with redirect_stdout(buf2):
                rc2 = olean_budget.main(["check", "--olean", str(f), "--cap-bytes", "1024", "--json"])
            self.assertEqual(rc2, 1)
            self.assertEqual(json.loads(buf2.getvalue())["status"], "FAIL")

            err = io.StringIO()
            with redirect_stderr(err):
                rc3 = olean_budget.main(["check", "--olean", str(Path(td) / "missing.olean")])
            self.assertEqual(rc3, 2)

    def test_budget_compression_and_raw_tail_savings(self) -> None:
        res = olean_budget.estimate_budget(
            lanes=131_072,
            residues=24,
            widths=[6, 6, 5, 4, 2],
            page_bits=6_291_456,
            chunk_bits=4_096,
            slot_bits=8,
            base_mib=40.0,
            tail_fill=0.25,
        )
        layouts = res["layouts"]
        self.assertLess(layouts["transposed_3bit"]["bytes"], layouts["raw"]["bytes"])
        self.assertLess(layouts["transposed_raw_tail"]["bytes"], layouts["transposed_3bit"]["bytes"])
        self.assertGreater(res["raw_tail_savings_mib"], 0.0)
        self.assertTrue(layouts["transposed_raw_tail"]["within_cap"])

    def test_budget_cli_json_and_validation(self) -> None:
        buf = io.StringIO()
        with redirect_stdout(buf):
            rc = olean_budget.main(
                [
                    "budget",
                    "--lanes",
                    "8192",
                    "--residues",
                    "98",
                    "--page-bits",
                    "6291456",
                    "--widths",
                    "6",
                    "--json",
                ]
            )
        self.assertEqual(rc, 0)
        data = json.loads(buf.getvalue())
        self.assertIn("layouts", data)
        self.assertEqual(data["inputs"]["lanes"], 8192)
        self.assertIn(data["recommended"], data["layouts"])

        err = io.StringIO()
        with redirect_stderr(err):
            rc_bad = olean_budget.main(
                [
                    "budget",
                    "--lanes",
                    "8192",
                    "--residues",
                    "8",
                    "--widths",
                    "12",
                    "--slot-bits",
                    "8",
                ]
            )
        self.assertEqual(rc_bad, 2)

    def test_snippet_generation_and_validation(self) -> None:
        buf = io.StringIO()
        with redirect_stdout(buf):
            rc = olean_budget.main(["snippet", "--module", "GoldbachCircleToolkit.BitPlaneBookKit", "--min-val", "500"])
        self.assertEqual(rc, 0)
        text = buf.getvalue()
        self.assertIn("import GoldbachCircleToolkit.BitPlaneBookKit", text)
        self.assertIn("n ≥ 500", text)

        with self.assertRaises(ValueError):
            olean_budget.build_audit_snippet("Bad;Module")


if __name__ == "__main__":
    unittest.main()
