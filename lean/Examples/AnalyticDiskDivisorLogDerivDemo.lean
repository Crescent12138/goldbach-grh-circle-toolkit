/-
Copyright (c) 2026 Goldbach Proofs Third-Party Resources Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Worked drop-in examples for `GoldbachCircleToolkit.AnalyticDiskDivisorLogDerivKit`:
1. Logarithmic derivative of a two-point divisor polynomial `divisorPoly {0, 1} (fun _ => 1)` at `z = 2`;
2. Borel–Carathéodory disk bound applied to `h(z) = z` on `Metric.closedBall 0 1 ⊆ Metric.closedBall 0 2`.
-/
import GoldbachCircleToolkit.AnalyticDiskDivisorLogDerivKit

open Complex Set Metric GoldbachCircleToolkit.AnalyticDiskDivisor

namespace GoldbachCircleToolkitExamples

theorem divisorLogDerivTwoPointsDemo :
    logDeriv (divisorPoly ({0, 1} : Finset ℂ) (fun _ => 1)) 2 = (3 / 2 : ℂ) := by
  have h2 : (2 : ℂ) ∉ ({0, 1} : Finset ℂ) := by norm_num
  rw [logDeriv_divisorPoly h2]
  have h01 : (0 : ℂ) ≠ 1 := zero_ne_one
  rw [Finset.sum_pair h01]
  norm_num

theorem borelCaratheodoryIdDiskDemo :
    ∀ z ∈ Metric.closedBall (0 : ℂ) 1, ‖z‖ ≤ 4 := by
  have hbc := borel_caratheodory_disk (h := fun z : ℂ => z) (c := 0) (r := 1) (R := 2) (A := 2)
    (by norm_num) (by norm_num) differentiable_id.diffContOnCl (fun z hz => by
      have hle : ‖z‖ ≤ 2 := by simpa [Metric.mem_closedBall] using hz
      exact le_trans (Complex.re_le_norm z) hle)
  intro z hz
  have h := hbc z hz
  simp only [sub_zero, zero_re] at h
  linarith

end GoldbachCircleToolkitExamples
