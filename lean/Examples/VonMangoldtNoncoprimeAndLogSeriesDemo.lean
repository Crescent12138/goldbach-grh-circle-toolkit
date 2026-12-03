/-
Copyright (c) 2026 Goldbach Proofs Third-Party Resources Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Worked drop-in examples for `GoldbachCircleToolkit.VonMangoldtNoncoprimeAndLogSeriesKit`:
1. Certified lower bound `2 / 3 ≤ Real.log 2` from the 1-term partial sum of `hasSum_log` at `a = 1`;
2. Non-coprime von Mangoldt upper bound at `N = 8, q = 2`.
-/
import GoldbachCircleToolkit.VonMangoldtNoncoprimeAndLogSeriesKit

open Real GoldbachCircleToolkit.VonMangoldtLogSeries

namespace GoldbachCircleToolkitExamples

theorem logTwoLowerBoundDemo : (2 / 3 : ℝ) ≤ Real.log 2 := by
  have h := log_one_add_inv_ge_partial_sum (a := 1) (by norm_num) 1
  norm_num at h
  exact h

theorem vonMangoldtNoncoprimeDemo :
    (∑ n ∈ (Finset.Icc 1 8).filter (fun n => ¬ Nat.Coprime n 2),
      ArithmeticFunction.vonMangoldt n) ≤ 3 * Real.log 2 := by
  have h := vonMangoldt_noncoprime_sum_le_nat 8 2 (by norm_num)
  have hlog : Nat.log 2 8 = 3 := by decide
  rw [hlog] at h
  norm_num at h
  exact h

end GoldbachCircleToolkitExamples
