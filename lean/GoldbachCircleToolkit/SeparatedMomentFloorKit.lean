import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
/-! An explicit eighth-moment lower bound with a separated error parameter. -/

namespace GoldbachCircleToolkit.SeparatedMomentFloorKit
section
/-! Algebraic floor and positive regime for a separated eighth moment. -/

namespace SeparatedMomentFloor

/-- Once the signal exceeds this multiple of the error scale, half of its eighth power survives. -/
noncomputable def cutoff (B : ℝ) : ℝ := max 1 (2 * B)

/-- A sixth-power envelope gives a global eighth-power floor and a positive regime. -/
theorem floor_and_half_of_max_error {P x u B : ℝ}
    (hx : 0 ≤ x) (hu : 0 ≤ u) (hB : 0 ≤ B)
    (herr : |P - x ^ 8| ≤ B * (max x u) ^ 6 * u ^ 2) :
    -(B * (cutoff B) ^ 6) * u ^ 8 ≤ P ∧
      (cutoff B * u ≤ x → x ^ 8 / 2 ≤ P) := by
  have hcut_one : 1 ≤ cutoff B := le_max_left _ _
  have hcut_nonneg : 0 ≤ cutoff B := zero_le_one.trans hcut_one
  have hu_cut : u ≤ cutoff B * u := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hcut_one hu
  have hcut_sq : 2 * B ≤ (cutoff B) ^ 2 := by
    calc
      2 * B ≤ cutoff B := le_max_right _ _
      _ ≤ cutoff B * cutoff B := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hcut_one hcut_nonneg
      _ = (cutoff B) ^ 2 := by rw [pow_two]
  have hlow : x ^ 8 - B * (max x u) ^ 6 * u ^ 2 ≤ P := by
    linarith only [(abs_le.mp herr).1]
  have hhalf (hcut : cutoff B * u ≤ x) : x ^ 8 / 2 ≤ P := by
    have hu_le_x : u ≤ x := hu_cut.trans hcut
    have hbu : 2 * B * u ^ 2 ≤ x ^ 2 := by
      calc
        _ ≤ (cutoff B) ^ 2 * u ^ 2 := mul_le_mul_of_nonneg_right hcut_sq (sq_nonneg u)
        _ = (cutoff B * u) ^ 2 := (mul_pow ..).symm
        _ ≤ _ := pow_le_pow_left₀ (mul_nonneg hcut_nonneg hu) hcut 2
    have hprod := mul_le_mul_of_nonneg_right hbu (pow_nonneg hx 6)
    have hrem : x ^ 8 / 2 ≤ x ^ 8 - B * x ^ 6 * u ^ 2 := by nlinarith only [hprod]
    exact hrem.trans (by simpa only [max_eq_left hu_le_x] using hlow)
  refine ⟨?_, hhalf⟩
  by_cases hcut : cutoff B * u ≤ x
  · have hfloor_nonpos : -(B * (cutoff B) ^ 6) * u ^ 8 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (mul_nonneg hB (pow_nonneg hcut_nonneg 6)))
        (pow_nonneg hu 8)
    exact hfloor_nonpos.trans ((div_nonneg (pow_nonneg hx 8) (by norm_num)).trans (hhalf hcut))
  · have hmax : max x u ≤ cutoff B * u := max_le (le_of_not_ge hcut) hu_cut
    have hp := pow_le_pow_left₀ (hx.trans (le_max_left x u)) hmax 6
    have herr_small : B * (max x u) ^ 6 * u ^ 2 ≤ B * (cutoff B) ^ 6 * u ^ 8 := by
      calc
        _ ≤ B * (cutoff B * u) ^ 6 * u ^ 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp hB) (sq_nonneg u)
        _ = _ := by ring
    nlinarith only [hlow, herr_small, pow_nonneg hx 8]

/-- The seven error monomials all contain two powers of the error scale. -/
theorem sum_monomials_le_max_envelope {x u : ℝ} (hx : 0 ≤ x) (hu : 0 ≤ u) :
    (∑ r ∈ Finset.range 7, x ^ r * u ^ (8 - r)) ≤ 7 * (max x u) ^ 6 * u ^ 2 := by
  calc
    _ ≤ ∑ _ ∈ Finset.range 7, (max x u) ^ 6 * u ^ 2 := by
      refine Finset.sum_le_sum fun r hr => ?_
      have hr₆ : r ≤ 6 := by
        have h := Finset.mem_range.mp hr
        omega
      have hpow_x := pow_le_pow_left₀ hx (le_max_left x u) r
      have hpow_u := pow_le_pow_left₀ hu (le_max_right x u) (6 - r)
      calc
        x ^ r * u ^ (8 - r) = x ^ r * u ^ (6 - r) * u ^ 2 := by
          rw [show 8 - r = (6 - r) + 2 by omega, pow_add, mul_assoc]
        _ ≤ ((max x u) ^ r * (max x u) ^ (6 - r)) * u ^ 2 :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul hpow_x hpow_u (pow_nonneg hu _) (pow_nonneg (hx.trans (le_max_left x u)) _))
            (sq_nonneg u)
        _ = (max x u) ^ 6 * u ^ 2 := by rw [← pow_add, Nat.add_sub_of_le hr₆]
    _ = _ := by simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_ofNat, mul_assoc]

/-- The original seven-term error gives an explicit global floor and a sufficient signal size. -/
theorem floor_and_half {P x u A : ℝ} (hx : 0 ≤ x) (hu : 0 ≤ u) (hA : 0 ≤ A)
    (herr : |P - x ^ 8| ≤ A * ∑ r ∈ Finset.range 7, x ^ r * u ^ (8 - r)) :
    -(7 * A * (cutoff (7 * A)) ^ 6) * u ^ 8 ≤ P ∧
      (cutoff (7 * A) * u ≤ x → x ^ 8 / 2 ≤ P) := by
  have herror : |P - x ^ 8| ≤ (7 * A) * (max x u) ^ 6 * u ^ 2 := by
    calc
      _ ≤ A * ∑ r ∈ Finset.range 7, x ^ r * u ^ (8 - r) := herr
      _ ≤ A * (7 * (max x u) ^ 6 * u ^ 2) :=
        mul_le_mul_of_nonneg_left (sum_monomials_le_max_envelope hx hu) hA
      _ = _ := by ring
  exact floor_and_half_of_max_error hx hu (mul_nonneg (by norm_num) hA) herror

/-- A fixed lower bound on the signal gives uniform positivity below an explicit error scale. -/
theorem half_pow_le_of_small_parameter {P x u A γ : ℝ}
    (hγ : 0 ≤ γ) (hγx : γ ≤ x) (hu : 0 ≤ u) (hA : 0 ≤ A)
    (hsmall : u ≤ γ / cutoff (7 * A))
    (herr : |P - x ^ 8| ≤ A * ∑ r ∈ Finset.range 7, x ^ r * u ^ (8 - r)) :
    γ ^ 8 / 2 ≤ P := by
  have hcut_pos : 0 < cutoff (7 * A) := zero_lt_one.trans_le (le_max_left _ _)
  have hcut : cutoff (7 * A) * u ≤ x := by
    rw [mul_comm]
    exact ((le_div_iff₀ hcut_pos).mp hsmall).trans hγx
  have hhalf := (floor_and_half (hγ.trans hγx) hu hA herr).2 hcut
  exact (div_le_div_of_nonneg_right (pow_le_pow_left₀ hγ hγx 8) (by norm_num)).trans hhalf

end SeparatedMomentFloor
end

end GoldbachCircleToolkit.SeparatedMomentFloorKit
