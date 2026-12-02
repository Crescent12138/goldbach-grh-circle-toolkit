import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

namespace ApNumericBudget

/-- There is room for ten square roots throughout the frozen range. -/
theorem ten_sqrt {x : ℝ} (hx : 10^12 ≤ x) :
    10*Real.sqrt x ≤ x/(3360*Real.log x) := by
  have hxpos : 0 < x := by linarith
  have hs := Real.sqrt_nonneg x
  have hss := Real.sq_sqrt hxpos.le
  have hbase : (10^6:ℝ) ≤ Real.sqrt x := by nlinarith
  have hpos : 0 < Real.sqrt x := by linarith
  have hlogbase : Real.log (10^6:ℝ) ≤ 14 := by
    calc
      _ ≤ Real.log ((2:ℝ)^20) := Real.log_le_log (by norm_num) (by norm_num)
      _ = 20 * Real.log 2 := by rw [Real.log_pow]; norm_num
      _ ≤ 14 := by linarith only [Real.log_two_lt_d9]
  have hratio := Real.log_le_sub_one_of_pos (div_pos hpos (by norm_num : (0:ℝ)<10^6))
  rw [Real.log_div hpos.ne' (by norm_num),Real.log_sqrt hxpos.le] at hratio
  norm_num at hratio hbase hlogbase
  have hl : 33600*Real.log x ≤ Real.sqrt x := by linarith only [hratio,hlogbase,hbase]
  have hden : 0 < 3360 * Real.log x := mul_pos (by norm_num) (Real.log_pos (by linarith))
  apply (le_div_iff₀ hden).mpr
  nlinarith only [mul_le_mul_of_nonneg_right hl hs,hss]

/-- Allows reusing a published or certified local square-root estimate even after
    discarding the total weight of all powers of a single prime. -/
theorem with_log {x : ℝ} (hx : 10^12 ≤ x) :
    2*Real.sqrt x + Real.log x ≤ x/(3360*Real.log x) := by
  have hx0 : 0 < x := by linarith
  have hp := Real.sqrt_pos.2 hx0
  have h := Real.log_le_sub_one_of_pos hp
  rw [Real.log_sqrt hx0.le] at h
  exact (show 2*Real.sqrt x+Real.log x ≤ 10*Real.sqrt x by linarith).trans (ten_sqrt hx)

end ApNumericBudget

theorem Conjectures.Cuts.ResearchApNumericBudget :
    ∀ x : ℝ, 10^12 ≤ x → 10*Real.sqrt x ≤ x/(3360*Real.log x) ∧
      2*Real.sqrt x+Real.log x ≤ x/(3360*Real.log x) :=
  fun _ hx => ⟨ApNumericBudget.ten_sqrt hx, ApNumericBudget.with_log hx⟩

#print axioms Conjectures.Cuts.ResearchApNumericBudget
