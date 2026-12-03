/-
Copyright (c) 2026 waw129420-tech. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Worked drop-in examples for `GoldbachCircleToolkit.AnalyticDiskDivisorLogDerivKit`:
1. Logarithmic derivative of a two-point divisor polynomial `divisorPoly {0, 1} (fun _ => 1)` at `z = 2`;
2. Blaschke–Jensen zero-count bound applied to `f(z) = z ^ 2 - 1` on `Metric.closedBall 0 1 ⊆ Metric.ball 0 3`.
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

theorem jensenPolynomialZeroCountDemo :
    (({1, -1} : Finset ℂ).card : ℝ) ≤ Real.log 10 / Real.log 3 := by
  have hf : DiffContOnCl ℂ (fun z : ℂ => z ^ 2 - 1) (Metric.ball 0 3) :=
    ((differentiable_id.pow 2).sub (differentiable_const 1)).diffContOnCl
  have hZ : ∀ ρ ∈ ({1, -1} : Finset ℂ), ρ ∈ Metric.closedBall (0 : ℂ) 1 ∧ ρ ^ 2 - 1 = 0 := by
    intro ρ hρ
    simp only [Finset.mem_insert, Finset.mem_singleton] at hρ
    rcases hρ with rfl | rfl <;> simp [Metric.mem_closedBall, dist_zero_right]
  have hbound : ∀ z ∈ Metric.sphere (0 : ℂ) 3, ‖z ^ 2 - 1‖ ≤ 10 := by
    intro z hz
    have hz_norm : ‖z‖ = 3 := by simpa [Metric.mem_sphere, dist_zero_right] using hz
    calc ‖z ^ 2 - 1‖ ≤ ‖z ^ 2‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = ‖z‖ ^ 2 + 1 := by simp [norm_pow]
      _ = 10 := by rw [hz_norm]; norm_num
  have hjb := jensen_zeros_card_bound (f := fun z : ℂ => z ^ 2 - 1) (c := 0)
    (r := 1) (R := 3) (M := 10) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hf ({1, -1} : Finset ℂ) hZ hbound
  simpa using hjb

end GoldbachCircleToolkitExamples
