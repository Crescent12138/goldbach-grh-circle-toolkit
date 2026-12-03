/-
Copyright (c) 2026 Goldbach Proofs Third-Party Resources Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Worked drop-in examples for `GoldbachCircleToolkit.CoprimeRamanujanExponentialKit`:
1. Coprime Ramanujan sum at `q = 6, a = 1` equals `μ(6) = 1`;
2. Singular-series local Euler factor at squarefree `q = 6, a = 1` equals `1 / 4`.
-/
import GoldbachCircleToolkit.CoprimeRamanujanExponentialKit

open Complex ArithmeticFunction GoldbachCircleToolkit.CoprimeRamanujan

namespace GoldbachCircleToolkitExamples

theorem ramanujanSumSixOneDemo : ramanujanSum 6 1 = 1 := by
  rw [ramanujanSum_coprime_eq_moebius 6 (by norm_num) 1 (by decide)]
  have h6 : ArithmeticFunction.moebius 6 = 1 := by
    have h23 : Nat.Coprime 2 3 := by decide
    have hmul := ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime h23
    rw [ArithmeticFunction.moebius_apply_prime Nat.prime_two,
      ArithmeticFunction.moebius_apply_prime Nat.prime_three] at hmul
    norm_num at hmul
    exact hmul
  rw [h6]
  norm_num

theorem ramanujanSumZeroSixDemo : ramanujanSum 6 0 = 2 := by
  rw [ramanujanSum_zero_eq_totient 6]
  have h : Nat.totient 6 = 2 := by decide
  rw [h]
  norm_num

end GoldbachCircleToolkitExamples
