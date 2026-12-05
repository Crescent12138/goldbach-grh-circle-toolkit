import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

/-! # Logarithmic sums on a positive arithmetic progression

The approximation uses only the first and last point; its error stays uniformly bounded
as the number of summands increases. No integrality assumption is made on the step.
-/
namespace GoldbachCircleToolkit.ArithmeticProgressionLogSum
open Real Finset
noncomputable section

/-- Endpoint primitive for right-endpoint logarithmic sums. -/
def logPrimitive (c t : ℝ) := (t + c/2) * Real.log t - t

private lemma one_step {c t : ℝ} (ht : 0 < t) (hc : 0 < c) :
    0 ≤ logPrimitive c (t+c) - logPrimitive c t - c * Real.log (t+c) ∧
    logPrimitive c (t+c) - logPrimitive c t - c * Real.log (t+c) ≤ c^2/4 * (1/t - 1/(t+c)) := by
  let z := c/(2*t+c)
  have hz : 0 ≤ z := by dsimp [z]; positivity
  have hz' : z < 1 := (div_lt_one (by positivity : 0 < 2*t+c)).2 (by linarith)
  have hz2 : 0 < 1-z^2 := by nlinarith [mul_pos (sub_pos.mpr hz') (by linarith : 0 < 1+z)]
  have ratio : (1+z)/(1-z) = (t+c)/t := by dsimp [z]; field_simp; ring
  have lo := Real.sum_range_le_log_div hz hz' 1
  have hi := Real.log_div_le_sum_range_add hz hz' 1
  simp only [sum_range_one, mul_zero, zero_add, pow_one, Nat.cast_zero, one_div, mul_one, div_one, ratio] at lo hi
  rw [Real.log_div (by positivity) ht.ne'] at lo hi
  have identity : logPrimitive c (t+c) - logPrimitive c t - c*Real.log (t+c) =
      (2*t+c) * ((1/2:ℝ)*(Real.log (t+c)-Real.log t)) - c := by unfold logPrimitive; ring
  have main : (2*t+c)*z=c := by dsimp [z]; field_simp
  have remn : (2*t+c)*(z^3/(1-z^2)) = c^2/4*(1/t-1/(t+c)) := by
    apply (mul_left_inj' hz2.ne').mp; rw [mul_assoc, div_mul_cancel₀ _ hz2.ne']; dsimp [z]; field_simp; ring
  rw [identity]
  constructor
  · linarith [mul_le_mul_of_nonneg_left lo (by positivity : 0 ≤ 2*t+c)]
  · have h := mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ 2*t+c)
    norm_num at h
    rw [mul_add, main] at h
    linarith [remn]

/-- Telescoping remainder for the right endpoints `r+c, ..., r+m*c`. -/
theorem log_sum_remainder {r c : ℝ} (hr : 0 < r) (hc : 0 < c) (m : ℕ) :
    let b := r+(m:ℝ)*c
    let S := ∑ j ∈ range m, Real.log (r+((j:ℝ)+1)*c)
    0 ≤ logPrimitive c b-logPrimitive c r-c*S ∧ logPrimitive c b-logPrimitive c r-c*S ≤ c^2/4*(1/r-1/b) := by
  dsimp only
  induction m with
  | zero => simp
  | succ m ih =>
    let t := r+(m:ℝ)*c
    have h := one_step (c:=c) (t:=t) (by dsimp [t]; positivity) hc
    have hb : r+((m:ℝ)+1)*c=t+c := by dsimp [t]; ring
    rw [Nat.cast_succ, sum_range_succ, hb, mul_add]; change _ ∧ _ at ih
    change 0 ≤ logPrimitive c t-logPrimitive c r-_ ∧ logPrimitive c t-logPrimitive c r-_ ≤ c^2/4*(1/r-1/t) at ih
    constructor <;> linarith

/-- Two-sided enclosure for the *inclusive* sum `log r + … + log (r+m*c)`.
The approximant involves two endpoint logs even for a long progression. -/
theorem inclusive_log_sum_bounds {r c : ℝ} (hr : 0 < r) (hc : 0 < c) (m : ℕ) :
    let b := r + (m : ℝ) * c
    let A := Real.log r + (logPrimitive c b - logPrimitive c r) / c
    let S := Real.log r + ∑ j ∈ range m, Real.log (r + ((j : ℝ) + 1) * c)
    A - c / 4 * (1/r - 1/b) ≤ S ∧ S ≤ A := by
  dsimp only
  obtain ⟨h₁, h₂⟩ := log_sum_remainder hr hc m
  have cancel : c * ((logPrimitive c (r + (m:ℝ)*c) - logPrimitive c r)/c) =
      logPrimitive c (r + (m:ℝ)*c) - logPrimitive c r := by field_simp
  constructor <;> apply (mul_le_mul_iff_of_pos_left hc).mp <;> simp only [mul_sub, mul_add, cancel] <;> nlinarith
end
end GoldbachCircleToolkit.ArithmeticProgressionLogSum
