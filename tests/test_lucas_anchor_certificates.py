"""Tests for scripts/lucas_anchor_certificates.py (stdlib unittest, offline)."""
from __future__ import annotations

import contextlib
import io
import random
import sys
import unittest
from pathlib import Path
from unittest import mock

ROOT = Path(__file__).resolve().parents[1]
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from scripts.lucas_anchor_certificates import (  # noqa: E402
    NORMNUM_BOUND,
    closure,
    factorize,
    is_prime,
    lean_block,
    lean_block_dag,
    lucas_witness,
    main,
)


def rng() -> random.Random:
    return random.Random(20261201)


class IsPrimeTest(unittest.TestCase):
    def test_small_primes(self):
        for p in (2, 3, 5, 7, 11, 13, 97, 101, 1009):
            self.assertTrue(is_prime(p), p)

    def test_small_composites_and_units(self):
        for n in (0, 1, -7, 4, 9, 100, 1024):
            self.assertFalse(is_prime(n), n)

    def test_carmichael_numbers_are_rejected(self):
        for n in (561, 1105, 1729, 2465):
            self.assertFalse(is_prime(n), n)

    def test_large_prime_and_its_square(self):
        p = 2 ** 31 - 1
        self.assertTrue(is_prime(p))
        self.assertFalse(is_prime(p * p))


class FactorizeTest(unittest.TestCase):
    def test_one_is_empty(self):
        self.assertEqual(factorize(1, rng()), {})

    def test_prime(self):
        self.assertEqual(factorize(97, rng()), {97: 1})

    def test_prime_power(self):
        self.assertEqual(factorize(2 ** 10, rng()), {2: 10})

    def test_composite_reconstructs(self):
        factors = factorize(2 ** 3 * 3 ** 2 * 101, rng())
        self.assertEqual(factors, {2: 3, 3: 2, 101: 1})
        product = 1
        for q, e in factors.items():
            self.assertTrue(is_prime(q), q)
            product *= q ** e
        self.assertEqual(product, 2 ** 3 * 3 ** 2 * 101)

    def test_semiprime(self):
        self.assertEqual(factorize(1009 * 1013, rng()), {1009: 1, 1013: 1})


class LucasWitnessTest(unittest.TestCase):
    def check_witness(self, p: int) -> None:
        root, factors = lucas_witness(p, rng())
        self.assertGreaterEqual(root, 2)
        self.assertLess(root, 10_000)
        self.assertEqual(pow(root, p - 1, p), 1)
        self.assertEqual(factors, sorted(factorize(p - 1, rng())))
        for q in factors:
            self.assertTrue(is_prime(q), q)
            self.assertEqual((p - 1) % q, 0)
            self.assertNotEqual(pow(root, (p - 1) // q, p), 1)

    def test_witnesses_for_several_primes(self):
        for p in (101, 1009, 10_007, 1_000_003):
            self.check_witness(p)

    def test_composite_raises(self):
        with self.assertRaises(ValueError):
            lucas_witness(100, rng())


class ClosureTest(unittest.TestCase):
    def test_small_primes_need_no_witness(self):
        self.assertEqual(closure([101, 1009], rng()), {})

    def test_closure_covers_all_large_factors(self):
        p = 1_000_003
        need = closure([p], rng())
        self.assertIn(p, need)
        for q, (root, factors) in need.items():
            self.assertGreaterEqual(q, NORMNUM_BOUND)
            self.assertEqual(pow(root, q - 1, q), 1)
            for f in factors:
                self.assertTrue(is_prime(f), f)
                if f >= NORMNUM_BOUND:
                    self.assertIn(f, need)

    def test_closure_is_idempotent(self):
        self.assertEqual(closure([1_000_003], rng()), closure([1_000_003], rng()))


class LeanBlockTest(unittest.TestCase):
    def test_formats_one_witness(self):
        self.assertEqual(
            lean_block({101: (2, [2, 5])}),
            "    .lucas { root := 2, primeFactors := [2, 5] },",
        )

    def test_sorts_by_prime(self):
        text = lean_block({1009: (11, [2, 3, 7]), 101: (2, [2, 5])})
        self.assertTrue(text.startswith("    .lucas { root := 2, primeFactors := [2, 5] },"))
        self.assertTrue(text.endswith("    .lucas { root := 11, primeFactors := [2, 3, 7] },"))

    def test_empty(self):
        self.assertEqual(lean_block({}), "")

    def test_dag_skips_small_primes(self):
        self.assertEqual(lean_block_dag([101], 1000, [899], rng()), "")

    def test_dag_labels_anchor_by_offset(self):
        text = lean_block_dag([1_000_003], 2_000_000, [999_997], rng())
        self.assertIn("-- anchor 2000000 - 999997", text)


class MainTest(unittest.TestCase):
    def run_main(self, argv: list[str]) -> tuple[int, str, str]:
        out, err = io.StringIO(), io.StringIO()
        with mock.patch.object(sys, "argv", ["lucas_anchor_certificates.py", *argv]):
            with contextlib.redirect_stdout(out), contextlib.redirect_stderr(err):
                code = main()
        return code, out.getvalue(), err.getvalue()

    def test_check_mode_on_prime(self):
        code, out, err = self.run_main(["--prime", "101", "--check"])
        self.assertEqual(code, 0)
        self.assertEqual(out, "")
        self.assertIn("prime 101", err)

    def test_composite_is_rejected(self):
        code, _, err = self.run_main(["--prime", "100", "--check"])
        self.assertEqual(code, 1)
        self.assertIn("COMPOSITE 100", err)

    def test_nothing_to_certify(self):
        code, _, err = self.run_main([])
        self.assertEqual(code, 2)
        self.assertIn("nothing to certify", err)

    def test_f03_conflicts_with_base(self):
        code, _, err = self.run_main(["--f03", "--base", "1000"])
        self.assertEqual(code, 2)
        self.assertIn("mutually exclusive", err)


if __name__ == "__main__":
    unittest.main()
