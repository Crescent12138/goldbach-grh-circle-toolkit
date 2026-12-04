/-
Copyright (c) 2026 waw129420-tech. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Worked drop-in examples for `GoldbachCircleToolkit.CoprimeRamanujanExponentialKit`:
1. Coprime Ramanujan sum at `q = 6, a = 1` equals `μ(6) = 1`;
2. `c_6(0) = φ(6) = 2` via `ramanujanSum_zero_eq_totient`;
3. `c_6(2) = -1` via Hölder's formula `ramanujanSum_holder` and `‖c_6(1)‖² / φ(6)² = 1/4`.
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

theorem ramanujanSumHolderSixTwoDemo :
    ramanujanSum 6 2 = -1 ∧ ‖ramanujanSum 6 1‖ ^ 2 / (Nat.totient 6 : ℝ) ^ 2 = (1 / 4 : ℝ) := by
  constructor
  · rw [ramanujanSum_holder 6 (by norm_num) 2]
    have hg : (2 : ℤ).natAbs = 2 := by decide
    have hdiv : 6 / Nat.gcd (2 : ℤ).natAbs 6 = 3 := by decide
    have ht6 : Nat.totient 6 = 2 := by decide
    have ht3 : Nat.totient 3 = 2 := by decide
    rw [hdiv, ht6, ht3, ArithmeticFunction.moebius_apply_prime Nat.prime_three]
    norm_num
  · rw [ramanujanSumSixOneDemo]
    have ht6 : Nat.totient 6 = 2 := by decide
    rw [ht6]
    norm_num

end GoldbachCircleToolkitExamples
