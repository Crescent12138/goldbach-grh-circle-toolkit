/-
Copyright (c) 2026 ha123-png. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Standalone drop-in example shard for `FejerWindowVarianceKit`.
-/
import GoldbachCircleToolkit.FejerWindowVarianceKit

namespace GoldbachCircleToolkitExamples

open Finset GoldbachCircleToolkit
open scoped BigOperators

/-- A finite Fourier peak is bounded by autocorrelations with the same frequency
on each lag. The factor covers partial windows at both ends of the sequence. -/
theorem fejerWindowFourierDemo {n R : ℕ} (hR : 0 < R) (c : ℕ → ℂ) (θ : ℝ) :
    (R : ℝ) / ((n : ℝ) + R) * ‖∑ k ∈ range (n + 1), c k * phase ((k : ℝ) * θ)‖ ^ 2 ≤
      fejerGram n R (fun k l =>
        (c k * (starRingEnd ℂ) (c l) * phase (((k : ℝ) - (l : ℝ)) * θ)).re) := by
  let f (k : ℕ) := c k * phase ((k : ℝ) * θ)
  have hphase (k l : ℕ) : phase (((k : ℝ) - (l : ℝ)) * θ) =
      phase ((k : ℝ) * θ) * (starRingEnd ℂ) (phase ((l : ℝ) * θ)) := by
    rw [sub_mul, sub_eq_add_neg, phase_add, phase_neg]
  calc
    _ ≤ fejerGram n R (fun k l => (f k * (starRingEnd ℂ) (f l)).re) :=
      fejerGram_ge_scaled_norm_sq hR f
    _ = _ := by
      apply congrArg (fejerGram n R)
      funext k l
      dsimp only [f]
      rw [map_mul, hphase]
      apply congrArg Complex.re
      ring

end GoldbachCircleToolkitExamples
