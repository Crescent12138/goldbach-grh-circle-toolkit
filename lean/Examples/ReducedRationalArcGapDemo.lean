import GoldbachCircleToolkit.ReducedRationalArcGap

namespace GoldbachCircleToolkitExamples

open GoldbachCircleToolkit

/-- The interval `[1/16, 1/8]` misses every reduced arc of order at most four
with radius `1 / (32 * q)`, including the arc about zero. -/
theorem reducedArcGapDemo (t : ℝ) (ht : t ∈ Set.Icc (1 / 16 : ℝ) (1 / 8 : ℝ)) :
    ¬ ∃ q a : ℕ, 1 ≤ q ∧ (q : ℝ) ≤ 4 ∧ a ≤ q ∧ a.Coprime q ∧
      |t - (a : ℝ) / (q : ℝ)| ≤ 1 / ((q : ℝ) * 32) :=
  not_exists_reduced_arc_near_zero (n := 32) (D := 16) (B := 4) (H := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ht.1 (by linarith only [ht.2])

end GoldbachCircleToolkitExamples
