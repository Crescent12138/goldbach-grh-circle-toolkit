/-
Copyright (c) 2026 Goldbach Proofs Third-Party Resources Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Worked drop-in examples for `GoldbachCircleToolkit.ContinuousParsevalTrigKit`:
1. Continuous Parseval identity on `[0, 1]` for a two-frequency exponential sum `e(0) + e(t)` giving `2`;
2. Continuous orthogonality on `[-1/2, 1/2]` for `k = 1` giving `0`.
-/
import GoldbachCircleToolkit.ContinuousParsevalTrigKit

open Complex Set intervalIntegral GoldbachCircleToolkit.ContinuousParseval

namespace GoldbachCircleToolkitExamples

theorem continuousParsevalTwoFreqDemo :
    (∫ t : ℝ in (0 : ℝ)..1,
      ‖∑ n ∈ ({0, 1} : Finset ℕ), (1 : ℂ) * eChar ((n : ℝ) * t)‖ ^ 2) = 2 := by
  rw [continuous_parseval_nat ({0, 1} : Finset ℕ) (fun _ => 1)]
  norm_num

theorem centeredUnitIntervalOrthogonalityDemo :
    (∫ t : ℝ in (-1 / 2 : ℝ)..(-1 / 2 + 1), eChar ((1 : ℤ) * t)) = 0 := by
  simpa using integral_eChar_int_shift (-1 / 2 : ℝ) 1

end GoldbachCircleToolkitExamples
