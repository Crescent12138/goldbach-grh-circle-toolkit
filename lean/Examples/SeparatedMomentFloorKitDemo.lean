import GoldbachCircleToolkit.SeparatedMomentFloorKit

namespace GoldbachCircleToolkit.SeparatedMomentFloorKit
section
open SeparatedMomentFloor

/-- The small-signal regime can include a negative moment. -/
theorem zero_signal_floor_example :
    -(7 * (1 / 14 : ℝ) * (cutoff (7 * (1 / 14))) ^ 6) * (1 / 4) ^ 8 ≤
      -(1 / 14) * (1 / 4) ^ 8 := by
  exact (floor_and_half (x := 0) (u := 1 / 4) (A := 1 / 14) (P := -(1 / 14) * (1 / 4) ^ 8)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [Finset.sum_range_succ])).1

/-- A nonzero error at the explicit cutoff still preserves half the signal. -/
theorem positive_at_cutoff_example {P : ℝ} (hP : |P - 1| ≤ 1 / 16) : (1 : ℝ) ^ 8 / 2 ≤ P := by
  exact half_pow_le_of_small_parameter (γ := 1) (x := 1) (u := 1 / 2) (A := 1 / 7)
    (by norm_num) le_rfl (by norm_num) (by norm_num)
    (by norm_num [cutoff, max_def]) (by
      norm_num [Finset.sum_range_succ]
      linarith only [hP])
end

end GoldbachCircleToolkit.SeparatedMomentFloorKit
