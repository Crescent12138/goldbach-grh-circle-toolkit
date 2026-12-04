#!/usr/bin/env python3
"""scripts/cert_tools.py 的离线黑盒测试。

覆盖打包格式的往返、`valid` 的整数判定、上游 tail 引理的解析与真值核对、
分段规划，以及 CLI 的参数校验路径。不联网、不编译 Lean。

运行：
  python -m unittest discover -s tests -p test_cert_tools.py -v
"""
from __future__ import annotations

import contextlib
import io
import re
import sys
import tempfile
import unittest
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(REPO_ROOT / "scripts"))

import cert_tools  # noqa: E402


class PackedFormatTests(unittest.TestCase):
    def test_roundtrip_small(self) -> None:
        table = cert_tools.sieve(300)
        primes = cert_tools.primes_between(table, 100, 300)
        value, digits = cert_tools.encode_packed(primes, 100)
        self.assertEqual(cert_tools.decode_packed(digits, 100, len(primes)), primes)
        self.assertEqual(int(digits, 16), value)

    def test_first_gap_is_least_significant_byte(self) -> None:
        # Primes 101 and 103 after lo=100: gaps 1 and 2, so the numeral is 0x0201.
        _, digits = cert_tools.encode_packed([101, 103], 100)
        self.assertEqual(digits, "201")

    def test_gap_must_fit_one_byte(self) -> None:
        with self.assertRaises(ValueError):
            cert_tools.encode_packed([1000], 100)

    def test_decode_rejects_extra_bytes(self) -> None:
        with self.assertRaises(ValueError):
            cert_tools.decode_packed("0102ff", 100, 1)

    def test_weight_and_valid(self) -> None:
        self.assertEqual(cert_tools.weight(1000), 10 ** 18 // 1000 ** 2)
        self.assertTrue(cert_tools.valid(100002, 681725751999))

    def test_parse_and_check_reference_lemma(self) -> None:
        table = cert_tools.sieve(300)
        primes = cert_tools.primes_between(table, 100, 300)
        _, digits = cert_tools.encode_packed(primes, 100)
        total = sum(cert_tools.weight(p) for p in primes)
        text = (
            "private theorem tail0001 : %d ≤ tailSum 100 := by\n"
            "  have h : packedSum 300 %d 100 0x%s = some %d := by\n"
            "    decide +kernel\n" % (total, len(primes), digits, total)
        )
        parsed = cert_tools.parse_reference(text)
        self.assertIn("tail0001", parsed)
        entry = parsed["tail0001"]
        self.assertEqual(entry["lo"], 100)
        self.assertEqual(entry["fuel"], len(primes))
        self.assertEqual(cert_tools.check_lemma(entry, table), primes)

    def test_check_lemma_detects_bad_weight(self) -> None:
        table = cert_tools.sieve(300)
        primes = cert_tools.primes_between(table, 100, 300)
        _, digits = cert_tools.encode_packed(primes, 100)
        bogus = {"lo": 100, "hi": 300, "fuel": len(primes), "hex": digits, "slice": 1, "total": 1, "a": 100}
        with self.assertRaises(ValueError):
            cert_tools.check_lemma(bogus, table)


def _synthetic_chain(table: bytearray, top: int, bounds: list[int],
                     tail_height: int | None = None, typed: bool = False) -> str:
    """Build a two-or-more lemma chain text the parser accepts.

    `tail_height` defaults to `top`; pass a different value to model a chain whose
    declared summation bound disagrees with the highest packed slice. `typed`
    switches the `tailSum` declaration to the explicit-return-type spelling.
    """
    if tail_height is None:
        tail_height = top
    if typed:
        header = "private def tailSum (a : ℕ) : ℕ := localSum a %d\n" % tail_height
    else:
        header = "private abbrev tailSum (a : ℕ) := localSum a %d\n" % tail_height
    parts = [header]
    prev_total = 0
    for i in range(len(bounds) - 1, -1, -1):
        a = bounds[i]
        hi = top if i == len(bounds) - 1 else bounds[i + 1]
        primes = cert_tools.primes_between(table, a, hi)
        _, digits = cert_tools.encode_packed(primes, a)
        slice_sum = sum(cert_tools.weight(p) for p in primes)
        prev_total += slice_sum
        parts.append(
            "private theorem tail%04d : %d ≤ tailSum %d := by\n"
            "  have h : packedSum %d %d %d 0x%s = some %d := by\n"
            "    decide +kernel\n" % (i, prev_total, a, hi, len(primes), a, digits, slice_sum)
        )
    return "".join(parts)


class ReferenceChainTests(unittest.TestCase):
    def test_chain_verifies_when_consistent(self) -> None:
        table = cert_tools.sieve(300)
        text = _synthetic_chain(table, 300, [100, 200])
        summary = cert_tools.verify_reference(text)
        self.assertEqual(summary["lemmas"], 2)

    def test_chain_rejects_tampered_cumulative_bound(self) -> None:
        # The reviewer's experiment: bump one lemma's declared lower bound while
        # leaving its packed slice untouched. Only the chain recursion catches it.
        table = cert_tools.sieve(300)
        text = _synthetic_chain(table, 300, [100, 200])
        tampered, count = re.subn(r"tail0001 : \d+", "tail0001 : 999999999999999", text)
        self.assertEqual(count, 1)
        with self.assertRaises(ValueError):
            cert_tools.verify_reference(tampered)

    def test_chain_rejects_tampered_statement_start(self) -> None:
        # Reviewer's second experiment: move only the `tailSum` argument of one
        # lemma and keep the packed slice as is. The slice still decodes, but the
        # stated interval no longer matches the data.
        table = cert_tools.sieve(300)
        text = _synthetic_chain(table, 300, [100, 200])
        tampered, count = re.subn(r"tailSum 100\b", "tailSum 150", text)
        self.assertEqual(count, 1)
        with self.assertRaises(ValueError) as caught:
            cert_tools.verify_reference(tampered)
        self.assertIn("packed slice starts at", str(caught.exception))

    def test_chain_rejects_gap_between_slices(self) -> None:
        table = cert_tools.sieve(300)
        text = _synthetic_chain(table, 300, [100, 200])
        # Shorten the lower slice so it no longer touches the next one.
        tampered, count = re.subn(r"packedSum 200 (\d+) 100 ", r"packedSum 190 \1 100 ", text)
        self.assertEqual(count, 1)
        with self.assertRaises(ValueError) as caught:
            cert_tools.verify_reference(tampered)
        self.assertIn("ends at", str(caught.exception))

    def test_chain_accepts_explicitly_typed_tail_height(self) -> None:
        # A legal `def tailSum (a : ℕ) : ℕ := localSum a N` must be read too;
        # otherwise the top-endpoint check would be skipped silently.
        table = cert_tools.sieve(300)
        text = _synthetic_chain(table, 300, [100, 200], typed=True)
        self.assertEqual(cert_tools.parse_tail_height(text), 300)
        summary = cert_tools.verify_reference(text)
        self.assertEqual(summary["lemmas"], 2)

    def test_chain_rejects_tail_height_mismatch(self) -> None:
        table = cert_tools.sieve(300)
        # The chain packs up to 300 but declares a summation bound of 290.
        text = _synthetic_chain(table, 300, [100, 200], tail_height=290)
        with self.assertRaises(ValueError) as caught:
            cert_tools.verify_reference(text)
        self.assertIn("tailSum sums up to", str(caught.exception))

    def test_chain_rejects_missing_tail_height(self) -> None:
        table = cert_tools.sieve(300)
        text = _synthetic_chain(table, 300, [100, 200])
        stripped, count = re.subn(r"private abbrev tailSum[^\n]*\n", "", text)
        self.assertEqual(count, 1)
        with self.assertRaises(ValueError) as caught:
            cert_tools.verify_reference(stripped)
        self.assertIn("cannot read the tailSum upper bound", str(caught.exception))


class PlanTests(unittest.TestCase):
    def test_single_segment_when_accept_always(self) -> None:
        segments = cert_tools.plan(200, 400, 800, lambda a, b, d: True)
        self.assertEqual(segments, [(200, 400)])

    def test_multiple_segments_when_width_limited(self) -> None:
        segments = cert_tools.plan(200, 400, 800, lambda a, b, d: b - a <= 50)
        self.assertEqual(segments[0][0], 200)
        self.assertEqual(segments[-1][1], 400)
        for i in range(len(segments) - 1):
            self.assertEqual(segments[i][1], segments[i + 1][0])
        self.assertTrue(all(b - a <= 50 for a, b in segments))

    def test_accept_sees_tail_sum(self) -> None:
        seen = {}

        def accept(a: int, b: int, d: int) -> bool:
            seen["d"] = d
            return True

        cert_tools.plan(200, 260, 400, accept)
        self.assertGreater(seen["d"], 0)

    def test_impossible_range_raises_instead_of_emitting_bad_segments(self) -> None:
        with self.assertRaises(ValueError):
            cert_tools.plan(200, 400, 800, lambda a, b, d: False)


class CliTests(unittest.TestCase):
    def test_rejects_out_of_range_bounds(self) -> None:
        stderr = io.StringIO()
        with contextlib.redirect_stderr(stderr):
            code = cert_tools.main(["plan", "--lo", "100", "--hi", "200", "--top", "300"])
        self.assertEqual(code, 1)
        self.assertIn("ERROR", stderr.getvalue())

    def test_missing_lemma_is_reported(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "sample.lean"
            path.write_text("theorem nothing : True := by trivial\n", encoding="utf-8")
            stderr = io.StringIO()
            with contextlib.redirect_stderr(stderr):
                code = cert_tools.main(["verify-reference", "--file", str(path), "--lemma", "tail1045"])
        self.assertEqual(code, 1)
        self.assertIn("not found", stderr.getvalue())

    def test_emit_writes_lf_only_file(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            out = Path(tmp) / "cert.lean"
            with contextlib.redirect_stdout(io.StringIO()):
                code = cert_tools.main(
                    ["emit", "--lo", "100002", "--hi", "106752", "--top", "1000000", "--out", str(out)]
                )
            self.assertEqual(code, 0)
            raw = out.read_bytes()
        self.assertNotIn(b"\r", raw)
        self.assertIn(b"square_tail", raw)
        # The emitted text is a fragment appended below the certificate helpers,
        # so it must not carry its own import line.
        self.assertNotIn(b"\nimport ", raw)

    def test_emit_proves_later_segments_from_the_negated_cases(self) -> None:
        # The first branch may use the hypothesis; later branches must close the
        # lower bound from the preceding `by_cases` negation, not from `hlo`.
        segments = [(100_002, 106_752), (106_752, 115_692), (115_692, 316_228)]
        table = cert_tools.sieve(120_000)
        text = cert_tools.emit_segments(segments, 120_000, table, 100_002)
        lines = [line for line in text.splitlines() if "exact page_result" in line]
        self.assertEqual(len(lines), 3)
        self.assertIn("(a := 100002)", lines[0])
        self.assertIn("exact_mod_cast hlo", lines[0])
        for line in lines[1:]:
            self.assertNotIn("exact_mod_cast hlo", line)
            self.assertIn("not_le.mp", line)
            self.assertIn("simpa using h", line)
        self.assertIn("unfold valid; decide +kernel", text)
        self.assertIn("≤ 5000000", text)
        self.assertNotIn("decide : 120000 ≤ 120000", text)

    def test_emit_is_refused_when_the_range_cannot_be_covered(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            out = Path(tmp) / "cert.lean"
            stderr = io.StringIO()
            with contextlib.redirect_stderr(stderr):
                code = cert_tools.main(
                    ["emit", "--lo", "31623", "--hi", "32000", "--top", "33000", "--out", str(out)]
                )
        self.assertEqual(code, 1)
        self.assertIn("ERROR", stderr.getvalue())
        self.assertFalse(out.exists())


if __name__ == "__main__":
    unittest.main()
