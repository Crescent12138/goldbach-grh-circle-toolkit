import GoldbachCircleToolkit.ArithmeticProgressionLogSumKit
namespace GoldbachCircleToolkitExamples
open GoldbachCircleToolkit.ArithmeticProgressionLogSum Finset
-- Empty tail, i.e. the inclusive progression has just its starting point.
theorem logSumEmptyTailDemo {r c : ℝ} (hr : 0 < r) (hc : 0 < c) :
    Real.log r ≤ Real.log r ∧ Real.log r ≤ Real.log r := by
  have h := inclusive_log_sum_bounds hr hc 0; simp only [Nat.cast_zero, zero_mul, add_zero, sub_self, zero_div, mul_zero, sub_zero, sum_range_zero] at h; exact h
-- Neither start nor step needs to be integral.
theorem logSumHalfStepDemo : let c : ℝ := 1/2; let r : ℝ := 3/4; let b := r+2*c
          let A := Real.log r + (logPrimitive c b-logPrimitive c r)/c
          let S := Real.log r + ∑ j ∈ range 2, Real.log (r+((j:ℝ)+1)*c)
          A-c/4*(1/r-1/b) ≤ S ∧ S ≤ A := by
  exact inclusive_log_sum_bounds (r:=3/4) (c:=1/2) (by norm_num) (by norm_num) 2
end GoldbachCircleToolkitExamples
