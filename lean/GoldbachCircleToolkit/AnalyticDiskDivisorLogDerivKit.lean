/-
Copyright (c) 2026 Goldbach Proofs Third-Party Resources Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

L1 General Pure-Mathlib Complex Analysis Toolkit:
Analytic Disk Divisor Factorization, Blaschke–Jensen Zero-Count Bounds,
Logarithmic Derivative Partial Fraction Decomposition, and Borel–Carathéodory
Disk & Derivative Control.

Distilled and generalized from the community high-frequency cluster (`26–27` independent
occurrences across `CGandGameEngineLearner/goldbach-proofs`, Apache-2.0, including
`Conjectures/Goldbach/DeepThreeQuartersExceptionalZeroCriterion.lean`), placed in
`GoldbachCircleToolkit.AnalyticDiskDivisor` with arbitrary disk centers/radii,
multiplicity-aware divisor polynomials, and zero external axioms.
-/
import Mathlib

open Complex Set Metric Filter
open scoped BigOperators

namespace GoldbachCircleToolkit.AnalyticDiskDivisor

/-! ### Section 1: Divisor Polynomials and Linear Factor Extraction on a Disk -/

/-- The monic divisor polynomial `∏ ρ ∈ Z, (z - ρ) ^ m ρ` associated with a finite zero set
`Z : Finset ℂ` and multiplicity map `m : ℂ → ℕ`. -/
def divisorPoly (Z : Finset ℂ) (m : ℂ → ℕ) (z : ℂ) : ℂ :=
  ∏ ρ ∈ Z, (z - ρ) ^ m ρ

lemma divisorPoly_differentiable (Z : Finset ℂ) (m : ℂ → ℕ) :
    Differentiable ℂ (divisorPoly Z m) := by
  unfold divisorPoly
  fun_prop

lemma divisorPoly_ne_zero_of_not_mem {Z : Finset ℂ} {m : ℂ → ℕ} {z : ℂ} (hz : z ∉ Z) :
    divisorPoly Z m z ≠ 0 := by
  unfold divisorPoly
  refine Finset.prod_ne_zero_iff.mpr fun ρ hρ => ?_
  exact pow_ne_zero _ (sub_ne_zero.mpr fun h => hz (h ▸ hρ))

/-- If `f` is `DiffContOnCl` on `Metric.ball c R` (`0 < R`) and vanishes at an interior point
`ρ ∈ Metric.ball c R`, then `g := dslope f ρ` is again `DiffContOnCl` on `Metric.ball c R`
and satisfies `f z = (z - ρ) * g z` for all `z : ℂ`. -/
theorem factor_linear_zero {f : ℂ → ℂ} {c ρ : ℂ} {R : ℝ}
    (hf : DiffContOnCl ℂ f (Metric.ball c R)) (hρ : ρ ∈ Metric.ball c R) (hzero : f ρ = 0) :
    DiffContOnCl ℂ (dslope f ρ) (Metric.ball c R) ∧
      ∀ z : ℂ, f z = (z - ρ) * dslope f ρ z := by
  have hdiff : DifferentiableOn ℂ (dslope f ρ) (Metric.ball c R) :=
    (Complex.differentiableOn_dslope (Metric.isOpen_ball.mem_nhds hρ)).mpr hf.1
  have hcont : ContinuousOn (dslope f ρ) (closure (Metric.ball c R)) := by
    intro z hz
    by_cases hzρ : z = ρ
    · subst hzρ
      exact (hdiff.continuousOn.continuousAt
        (Metric.isOpen_ball.mem_nhds hρ)).continuousWithinAt
    · have hev : dslope f ρ =ᶠ[nhds z] fun w => f w / (w - ρ) := by
        refine Filter.eventuallyEq_of_mem (isOpen_ne.mem_nhds hzρ) fun w hw => ?_
        rw [dslope_of_ne f hw, slope_def_field, hzero, sub_zero]
      have hdiv : ContinuousWithinAt (fun w => f w / (w - ρ)) (closure (Metric.ball c R)) z :=
        (hf.2 z hz).div (continuousWithinAt_id.sub continuousWithinAt_const) (sub_ne_zero.mpr hzρ)
      exact hdiv.congr_of_eventuallyEq (hev.filter_mono nhdsWithin_le_nhds)
        (by rw [dslope_of_ne f hzρ, slope_def_field, hzero, sub_zero])
  refine ⟨⟨hdiff, hcont⟩, fun z => ?_⟩
  have h := sub_smul_dslope f ρ z
  rw [hzero, sub_zero, smul_eq_mul] at h
  exact h.symm

/-- **Finite Simple-Zero Factorization on a Disk**:
If `f` is `DiffContOnCl` on `Metric.ball c R` (`0 < R`) and vanishes at every point of a finite
set `Z : Finset ℂ` contained in `Metric.ball c R`, then there exists `g : ℂ → ℂ` with
`DiffContOnCl ℂ g (Metric.ball c R)` such that `f z = (∏ ρ ∈ Z, (z - ρ)) * g z` for all `z`. -/
theorem factor_inner_divisor {f : ℂ → ℂ} {c : ℂ} {R : ℝ}
    (hf : DiffContOnCl ℂ f (Metric.ball c R)) (Z : Finset ℂ)
    (hZ : ∀ ρ ∈ Z, ρ ∈ Metric.ball c R ∧ f ρ = 0) :
    ∃ g : ℂ → ℂ, DiffContOnCl ℂ g (Metric.ball c R) ∧
      ∀ z : ℂ, f z = (∏ ρ ∈ Z, (z - ρ)) * g z := by
  classical
  induction Z using Finset.induction_on generalizing f with
  | empty =>
    exact ⟨f, hf, fun z => by simp⟩
  | @insert a s ha ih =>
    have ha_mem : a ∈ Metric.ball c R := (hZ a (Finset.mem_insert_self a s)).1
    have ha_zero : f a = 0 := (hZ a (Finset.mem_insert_self a s)).2
    rcases factor_linear_zero hf ha_mem ha_zero with ⟨hg1, hfac1⟩
    have hs_zero : ∀ ρ ∈ s, ρ ∈ Metric.ball c R ∧ dslope f a ρ = 0 := by
      intro ρ hρ
      have hρ_in := hZ ρ (Finset.mem_insert_of_mem hρ)
      refine ⟨hρ_in.1, ?_⟩
      have hne : ρ - a ≠ 0 := sub_ne_zero.mpr (fun h => ha (h ▸ hρ))
      have hmul : (ρ - a) * dslope f a ρ = 0 := by rw [← hfac1 ρ, hρ_in.2]
      exact (mul_eq_zero.mp hmul).resolve_left hne
    rcases ih hg1 hs_zero with ⟨g, hg, hfac2⟩
    refine ⟨g, hg, fun z => ?_⟩
    rw [Finset.prod_insert ha, mul_assoc, ← hfac2 z, ← hfac1 z]

/-! ### Section 2: Blaschke Factors and Jensen Disk Divisor Bounds -/

/-- The Blaschke factor of a point `ρ ∈ Metric.ball c R` on the disk `Metric.ball c R`:
`B(z) = R * (z - ρ) / (R² - conj(ρ - c) * (z - c))`. -/
noncomputable def blaschkeFactor (c : ℂ) (R : ℝ) (ρ z : ℂ) : ℂ :=
  (R : ℂ) * (z - ρ) / ((R : ℂ) ^ 2 - starRingEnd ℂ (ρ - c) * (z - c))

/-- The denominator `R² - conj(ρ - c) * (z - c)` of a Blaschke factor is non-zero everywhere
on `Metric.closedBall c R` whenever `ρ ∈ Metric.ball c R` and `0 < R`. -/
lemma blaschkeDenom_ne_zero {c ρ z : ℂ} {R : ℝ} (hR : 0 < R)
    (hρ : ρ ∈ Metric.ball c R) (hz : z ∈ Metric.closedBall c R) :
    (R : ℂ) ^ 2 - starRingEnd ℂ (ρ - c) * (z - c) ≠ 0 := by
  intro h0
  have heq : (R : ℂ) ^ 2 = starRingEnd ℂ (ρ - c) * (z - c) := sub_eq_zero.mp h0
  have hnorm := congrArg norm heq
  simp only [norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR, norm_mul,
    Complex.norm_conj] at hnorm
  have hρ_lt : ‖ρ - c‖ < R := by simpa [Metric.mem_ball, dist_eq_norm] using hρ
  have hz_le : ‖z - c‖ ≤ R := by simpa [Metric.mem_closedBall, dist_eq_norm] using hz
  have hprod_lt : ‖ρ - c‖ * ‖z - c‖ < R * R := by
    have h1 : ‖ρ - c‖ * ‖z - c‖ ≤ ‖ρ - c‖ * R :=
      mul_le_mul_of_nonneg_left hz_le (norm_nonneg _)
    have h2 : ‖ρ - c‖ * R < R * R := mul_lt_mul_of_pos_right hρ_lt hR
    linarith
  linarith [sq R]

/-- Every Blaschke factor has unit modulus on the boundary `Metric.sphere c R`. -/
lemma norm_blaschkeFactor_sphere {c ρ z : ℂ} {R : ℝ} (hR : 0 < R)
    (hρ : ρ ∈ Metric.ball c R) (hz : z ∈ Metric.sphere c R) :
    ‖blaschkeFactor c R ρ z‖ = 1 := by
  have hz_norm : ‖z - c‖ = R := by simpa [Metric.mem_sphere, dist_eq_norm] using hz
  have hden_ne : (R : ℂ) ^ 2 - starRingEnd ℂ (ρ - c) * (z - c) ≠ 0 :=
    blaschkeDenom_ne_zero hR hρ (Metric.sphere_subset_closedBall hz)
  have hR2 : ((R : ℂ) ^ 2) = starRingEnd ℂ (z - c) * (z - c) := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz_norm, Complex.ofReal_pow]
  have hden_eq : (R : ℂ) ^ 2 - starRingEnd ℂ (ρ - c) * (z - c) =
      starRingEnd ℂ (z - ρ) * (z - c) := by
    rw [hR2, ← sub_mul, ← map_sub]
    congr 2
    ring
  rw [blaschkeFactor, norm_div, hden_eq, norm_mul, norm_mul, Complex.norm_conj,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR, hz_norm, mul_comm]
  have hnum_ne : ‖z - ρ‖ * R ≠ 0 := by
    intro h0
    have hden0 : ‖starRingEnd ℂ (z - ρ) * (z - c)‖ = 0 := by
      rw [norm_mul, Complex.norm_conj, hz_norm]; exact h0
    exact hden_ne (hden_eq.symm ▸ norm_eq_zero.mp hden0)
  exact div_self hnum_ne

/-- At the center `c`, the modulus of a Blaschke factor is `‖ρ - c‖ / R`. -/
lemma norm_blaschkeFactor_center {c ρ : ℂ} {R : ℝ} (hR : 0 < R) :
    ‖blaschkeFactor c R ρ c‖ = ‖ρ - c‖ / R := by
  rw [blaschkeFactor]
  simp only [sub_self, mul_zero, sub_zero, norm_div, norm_mul, norm_pow,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR]
  rw [norm_sub_rev]
  field_simp [ne_of_gt hR]

/-- **Sharp Multiplicity-Aware Blaschke–Jensen Product Inequality on a Disk**:
If `f` is `DiffContOnCl` on `Metric.ball c R` (`0 < R`), bounded by `‖f z‖ ≤ M` on
`Metric.sphere c R`, and factors on `Metric.closedBall c R` as `f z = divisorPoly Z m z * g z`
with `g` also `DiffContOnCl` on `Metric.ball c R` and `Z ⊆ Metric.ball c R`, then
`‖f c‖ * ∏ ρ ∈ Z, R ^ m ρ ≤ M * ∏ ρ ∈ Z, ‖ρ - c‖ ^ m ρ`. -/
theorem jensen_diskDivisor_product_bound {f g : ℂ → ℂ} {c : ℂ} {R M : ℝ}
    (hR : 0 < R)
    (hg : DiffContOnCl ℂ g (Metric.ball c R))
    (Z : Finset ℂ) (m : ℂ → ℕ) (hZ : ∀ ρ ∈ Z, ρ ∈ Metric.ball c R)
    (hfac : ∀ z ∈ Metric.closedBall c R, f z = divisorPoly Z m z * g z)
    (hbound : ∀ z ∈ Metric.sphere c R, ‖f z‖ ≤ M) :
    ‖f c‖ * (∏ ρ ∈ Z, R ^ m ρ) ≤ M * (∏ ρ ∈ Z, ‖ρ - c‖ ^ m ρ) := by
  let q : ℂ → ℂ := fun z =>
    g z * ∏ ρ ∈ Z, (((R : ℂ) ^ 2 - starRingEnd ℂ (ρ - c) * (z - c)) / (R : ℂ)) ^ m ρ
  have hprod_diff : Differentiable ℂ (fun z : ℂ =>
      ∏ ρ ∈ Z, (((R : ℂ) ^ 2 - starRingEnd ℂ (ρ - c) * (z - c)) / (R : ℂ)) ^ m ρ) := by
    fun_prop
  have hq_dc : DiffContOnCl ℂ q (Metric.ball c R) :=
    ⟨hg.1.mul hprod_diff.differentiableOn, hg.2.mul hprod_diff.continuous.continuousOn⟩
  have hq_sphere : ∀ z ∈ Metric.sphere c R, ‖q z‖ ≤ M := by
    intro z hz
    have hfac_z := hfac z (Metric.sphere_subset_closedBall hz)
    have hprod_eq : f z = q z * ∏ ρ ∈ Z, blaschkeFactor c R ρ z ^ m ρ := by
      rw [hfac_z]
      simp only [q, divisorPoly, blaschkeFactor]
      rw [mul_assoc, ← Finset.prod_mul_distrib, mul_comm (g z)]
      congr 1
      refine Finset.prod_congr rfl fun ρ hρ => ?_
      rw [← mul_pow]
      congr 1
      have hden_ne := blaschkeDenom_ne_zero hR (hZ ρ hρ) (Metric.sphere_subset_closedBall hz)
      have hR_ne : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hR)
      field_simp [hden_ne, hR_ne]
    have hnorm_prod : ‖∏ ρ ∈ Z, blaschkeFactor c R ρ z ^ m ρ‖ = 1 := by
      rw [norm_prod]
      refine Finset.prod_eq_one fun ρ hρ => ?_
      rw [norm_pow, norm_blaschkeFactor_sphere hR (hZ ρ hρ) hz, one_pow]
    have hnorm_fz : ‖f z‖ = ‖q z‖ := by
      rw [hprod_eq, norm_mul, hnorm_prod, mul_one]
    rw [← hnorm_fz]
    exact hbound z hz
  have hq_center : ‖q c‖ ≤ M := by
    have hc_cl : c ∈ closure (Metric.ball c R) := by
      rw [closure_ball c (ne_of_gt hR)]
      exact Metric.mem_closedBall_self (le_of_lt hR)
    refine Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball hq_dc ?_ hc_cl
    intro w hw
    rw [frontier_ball c (ne_of_gt hR)] at hw
    exact hq_sphere w hw
  have hqc_norm : ‖q c‖ = ‖g c‖ * ∏ ρ ∈ Z, R ^ m ρ := by
    simp only [q, sub_self, mul_zero, sub_zero, norm_mul, norm_prod, norm_pow, norm_div]
    congr 1
    refine Finset.prod_congr rfl fun ρ _ => ?_
    simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR]
    have hdiv : R ^ 2 / R = R := by field_simp [ne_of_gt hR]
    rw [hdiv]
  have hfc_norm : ‖f c‖ = (∏ ρ ∈ Z, ‖ρ - c‖ ^ m ρ) * ‖g c‖ := by
    rw [hfac c (Metric.mem_closedBall_self (le_of_lt hR)), norm_mul]
    congr 1
    simp only [divisorPoly, norm_prod, norm_pow, norm_sub_rev]
  calc ‖f c‖ * (∏ ρ ∈ Z, R ^ m ρ)
      = (∏ ρ ∈ Z, ‖ρ - c‖ ^ m ρ) * (‖g c‖ * ∏ ρ ∈ Z, R ^ m ρ) := by rw [hfc_norm]; ring
    _ = (∏ ρ ∈ Z, ‖ρ - c‖ ^ m ρ) * ‖q c‖ := by rw [hqc_norm]
    _ ≤ (∏ ρ ∈ Z, ‖ρ - c‖ ^ m ρ) * M :=
        mul_le_mul_of_nonneg_left hq_center (Finset.prod_nonneg fun _ _ => pow_nonneg (norm_nonneg _) _)
    _ = M * (∏ ρ ∈ Z, ‖ρ - c‖ ^ m ρ) := mul_comm _ _

/-- **Jensen Disk Divisor Zero-Count Bound**:
Under the hypotheses of `jensen_diskDivisor_product_bound`, if `f c ≠ 0`, `0 < r < R`,
`0 < M`, and all zeros in `Z` lie inside `Metric.closedBall c r`, then
`(∑ ρ ∈ Z, (m ρ : ℝ)) * Real.log (R / r) ≤ Real.log (M / ‖f c‖)`. -/
theorem jensen_diskDivisor_bound {f g : ℂ → ℂ} {c : ℂ} {r R M : ℝ}
    (hr : 0 < r) (hrR : r < R) (hM : 0 < M) (hfc : f c ≠ 0)
    (hg : DiffContOnCl ℂ g (Metric.ball c R))
    (Z : Finset ℂ) (m : ℂ → ℕ)
    (hZ : ∀ ρ ∈ Z, ρ ∈ Metric.closedBall c r)
    (hfac : ∀ z ∈ Metric.closedBall c R, f z = divisorPoly Z m z * g z)
    (hbound : ∀ z ∈ Metric.sphere c R, ‖f z‖ ≤ M) :
    (∑ ρ ∈ Z, (m ρ : ℝ)) * Real.log (R / r) ≤ Real.log (M / ‖f c‖) := by
  have hR : 0 < R := lt_trans hr hrR
  have hZ_ball : ∀ ρ ∈ Z, ρ ∈ Metric.ball c R := fun ρ hρ =>
    Metric.closedBall_subset_ball hrR (hZ ρ hρ)
  have hprod := jensen_diskDivisor_product_bound hR hg Z m hZ_ball hfac hbound
  have hrad_le : ∏ ρ ∈ Z, ‖ρ - c‖ ^ m ρ ≤ ∏ ρ ∈ Z, r ^ m ρ := by
    classical
    clear hfac hZ_ball hprod
    induction Z using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      have ha_le : ‖a - c‖ ^ m a ≤ r ^ m a := by
        have hle : ‖a - c‖ ≤ r := by
          simpa [Metric.mem_closedBall, dist_eq_norm] using hZ a (Finset.mem_insert_self a s)
        exact pow_le_pow_left₀ (norm_nonneg _) hle _
      have hs_le : ∏ ρ ∈ s, ‖ρ - c‖ ^ m ρ ≤ ∏ ρ ∈ s, r ^ m ρ :=
        ih (fun ρ hρ => hZ ρ (Finset.mem_insert_of_mem hρ))
      exact mul_le_mul ha_le hs_le
        (Finset.prod_nonneg fun _ _ => pow_nonneg (norm_nonneg _) _) (pow_nonneg (le_of_lt hr) _)
  have hstep : ‖f c‖ * (∏ ρ ∈ Z, R ^ m ρ) ≤ M * (∏ ρ ∈ Z, r ^ m ρ) :=
    le_trans hprod (mul_le_mul_of_nonneg_left hrad_le (le_of_lt hM))
  have hfc_pos : 0 < ‖f c‖ := norm_pos_iff.mpr hfc
  have hr_prod_pos : 0 < ∏ ρ ∈ Z, r ^ m ρ := Finset.prod_pos fun _ _ => pow_pos hr _
  have hdiv_le : (R / r) ^ (∑ ρ ∈ Z, m ρ) ≤ M / ‖f c‖ := by
    have hpow_eq : (R / r) ^ (∑ ρ ∈ Z, m ρ) = (∏ ρ ∈ Z, R ^ m ρ) / (∏ ρ ∈ Z, r ^ m ρ) := by
      rw [div_pow, Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum]
    rw [hpow_eq, div_le_div_iff₀ hr_prod_pos hfc_pos]
    linarith
  have hlog := Real.log_le_log (pow_pos (div_pos hR hr) _) hdiv_le
  rw [Real.log_pow] at hlog
  simpa only [Nat.cast_sum] using hlog

/-- Direct corollary of `factor_inner_divisor` + `jensen_diskDivisor_bound`:
any finite set `Z` of zeros of `f` inside `Metric.closedBall c r` (`0 < r < R`) satisfies
`(Z.card : ℝ) ≤ Real.log (M / ‖f c‖) / Real.log (R / r)`. -/
theorem jensen_simple_zeros_card_bound {f : ℂ → ℂ} {c : ℂ} {r R M : ℝ}
    (hr : 0 < r) (hrR : r < R) (hM : 0 < M) (hfc : f c ≠ 0)
    (hf : DiffContOnCl ℂ f (Metric.ball c R))
    (Z : Finset ℂ) (hZ : ∀ ρ ∈ Z, ρ ∈ Metric.closedBall c r ∧ f ρ = 0)
    (hbound : ∀ z ∈ Metric.sphere c R, ‖f z‖ ≤ M) :
    (Z.card : ℝ) ≤ Real.log (M / ‖f c‖) / Real.log (R / r) := by
  have hR : 0 < R := lt_trans hr hrR
  rcases factor_inner_divisor hf Z
      (fun ρ hρ => ⟨Metric.closedBall_subset_ball hrR (hZ ρ hρ).1, (hZ ρ hρ).2⟩) with ⟨g, hg, hfac⟩
  have hjb := jensen_diskDivisor_bound hr hrR hM hfc hg Z (fun _ => 1)
    (fun ρ hρ => (hZ ρ hρ).1)
    (fun z _ => by simpa [divisorPoly] using hfac z) hbound
  simp only [Nat.cast_one, Finset.sum_const, nsmul_eq_mul, mul_one] at hjb
  have hlog_pos : 0 < Real.log (R / r) := Real.log_pos ((one_lt_div hr).mpr hrR)
  exact (le_div_iff₀ hlog_pos).mpr hjb

/-! ### Section 3: Logarithmic Derivative Partial Fraction on a Disk -/

/-- Exact logarithmic derivative of a divisor polynomial away from its zeros:
`logDeriv (divisorPoly Z m) z = ∑ ρ ∈ Z, (m ρ : ℂ) / (z - ρ)`. -/
theorem logDeriv_divisorPoly {Z : Finset ℂ} {m : ℂ → ℕ} {z : ℂ} (hz : z ∉ Z) :
    logDeriv (divisorPoly Z m) z = ∑ ρ ∈ Z, (m ρ : ℂ) / (z - ρ) := by
  have hne : ∀ ρ ∈ Z, (fun w : ℂ => (w - ρ) ^ m ρ) z ≠ 0 := fun ρ hρ =>
    pow_ne_zero _ (sub_ne_zero.mpr fun h => hz (h ▸ hρ))
  have hdiff : ∀ ρ ∈ Z, DifferentiableAt ℂ (fun w : ℂ => (w - ρ) ^ m ρ) z := fun ρ _ =>
    ((differentiableAt_id.sub (differentiableAt_const ρ)).pow (m ρ))
  have hprod_fn : divisorPoly Z m = ∏ ρ ∈ Z, (fun w : ℂ => (w - ρ) ^ m ρ) := by
    ext w; simp [divisorPoly]
  rw [hprod_fn, logDeriv_prod hne hdiff]
  refine Finset.sum_congr rfl fun ρ hρ => ?_
  have hzρ : z - ρ ≠ 0 := sub_ne_zero.mpr fun h => hz (h ▸ hρ)
  have hderiv : HasDerivAt (fun w : ℂ => (w - ρ) ^ m ρ) ((m ρ : ℂ) * (z - ρ) ^ (m ρ - 1)) z := by
    have h1 : HasDerivAt (fun w : ℂ => w - ρ) (1 : ℂ) z := (hasDerivAt_id z).sub_const ρ
    have h2 : HasDerivAt (fun w : ℂ => (w - ρ) ^ m ρ) ((m ρ : ℂ) * (z - ρ) ^ (m ρ - 1) * 1) z :=
      h1.fun_pow (m ρ)
    simpa only [mul_one] using h2
  rw [logDeriv_apply, hderiv.deriv]
  cases hk : m ρ with
  | zero => simp
  | succ k =>
    simp only [Nat.succ_sub_one, pow_succ]
    field_simp [hzρ]

/-- **Logarithmic Derivative with Analytic Remainder on a Disk**:
If `f` factors on `Metric.ball c R` as `f z = divisorPoly Z m z * g z` where `g` is
differentiable and non-vanishing on `Metric.ball c R`, then `h := logDeriv g` is
differentiable on `Metric.ball c R` and satisfies
`logDeriv f z = (∑ ρ ∈ Z, (m ρ : ℂ) / (z - ρ)) + h z` for every `z ∈ Metric.ball c R \ Z`. -/
theorem logDeriv_mul_exists_analytic_remainder {f g : ℂ → ℂ} {c : ℂ} {R : ℝ}
    {Z : Finset ℂ} {m : ℂ → ℕ}
    (hg_diff : DifferentiableOn ℂ g (Metric.ball c R))
    (hg_ne : ∀ z ∈ Metric.ball c R, g z ≠ 0)
    (hfac : ∀ z ∈ Metric.ball c R, f z = divisorPoly Z m z * g z) :
    ∃ h : ℂ → ℂ, DifferentiableOn ℂ h (Metric.ball c R) ∧
      ∀ z ∈ Metric.ball c R, z ∉ Z →
        logDeriv f z = (∑ ρ ∈ Z, (m ρ : ℂ) / (z - ρ)) + h z := by
  refine ⟨logDeriv g, ?_, ?_⟩
  · intro z hz
    have hopen : Metric.ball c R ∈ nhds z := Metric.isOpen_ball.mem_nhds hz
    have hdg_at : DifferentiableAt ℂ (deriv g) z :=
      (hg_diff.deriv Metric.isOpen_ball).differentiableAt hopen
    have hg_at : DifferentiableAt ℂ g z := hg_diff.differentiableAt hopen
    have hfun : logDeriv g = fun w => deriv g w / g w := by ext w; rfl
    rw [hfun]
    exact (hdg_at.div hg_at (hg_ne z hz)).differentiableWithinAt
  · intro z hz hzZ
    have hopen : Metric.ball c R ∈ nhds z := Metric.isOpen_ball.mem_nhds hz
    have hev : f =ᶠ[nhds z] (divisorPoly Z m * g) :=
      Filter.eventuallyEq_of_mem hopen fun w hw => hfac w hw
    have hlog_eq : logDeriv f z = logDeriv (divisorPoly Z m * g) z := by
      simp only [logDeriv_apply, hev.deriv_eq, hev.eq_of_nhds]
    rw [hlog_eq, logDeriv_mul z (divisorPoly_ne_zero_of_not_mem hzZ) (hg_ne z hz)
      (divisorPoly_differentiable Z m z) (hg_diff.differentiableAt hopen),
      logDeriv_divisorPoly hzZ]

/-- **Partial Fraction Decomposition of `f'/f` on a Disk** (simple-zero interface):
If `f` is `DiffContOnCl` on `Metric.ball c R` (`0 < R`), `Z ⊆ Metric.ball c R` is the set of
simple zeros of `f` in `Metric.ball c R` (meaning the cofactor after dividing out `∏_{ρ ∈ Z}(z-ρ)`
is non-vanishing on `Metric.ball c R`), then there exists `h` differentiable on `Metric.ball c R`
such that `logDeriv f z = (∑ ρ ∈ Z, 1 / (z - ρ)) + h z` for all `z ∈ Metric.ball c R \ Z`. -/
theorem logDeriv_partial_fraction_disk {f : ℂ → ℂ} {c : ℂ} {R : ℝ}
    (hf : DiffContOnCl ℂ f (Metric.ball c R)) (Z : Finset ℂ)
    (hZ : ∀ ρ ∈ Z, ρ ∈ Metric.ball c R ∧ f ρ = 0)
    (hsimple : ∀ g : ℂ → ℂ, DiffContOnCl ℂ g (Metric.ball c R) →
      (∀ z : ℂ, f z = (∏ ρ ∈ Z, (z - ρ)) * g z) → ∀ z ∈ Metric.ball c R, g z ≠ 0) :
    ∃ h : ℂ → ℂ, DifferentiableOn ℂ h (Metric.ball c R) ∧
      ∀ z ∈ Metric.ball c R, z ∉ Z →
        logDeriv f z = (∑ ρ ∈ Z, (1 : ℂ) / (z - ρ)) + h z := by
  rcases factor_inner_divisor hf Z hZ with ⟨g, hg, hfac⟩
  have hne := hsimple g hg hfac
  have hrem := logDeriv_mul_exists_analytic_remainder (Z := Z) (m := fun _ => 1) hg.1 hne
    (fun z _ => by simpa [divisorPoly] using hfac z)
  simpa using hrem

/-! ### Section 4: Borel–Carathéodory Disk Bounds and Remainder Derivative Control -/

/-- **General Borel–Carathéodory Inequality on an Arbitrary Disk**:
If `h : ℂ → ℂ` is `DiffContOnCl` on `Metric.ball c R` (`0 < R`) and satisfies
`∀ z ∈ Metric.closedBall c R, (h z).re ≤ A`, then for every `0 ≤ r < R` and
`z ∈ Metric.closedBall c r`,
`‖h z - h c‖ ≤ (2 * r / (R - r)) * (A - (h c).re)`. -/
theorem borel_caratheodory_disk {h : ℂ → ℂ} {c : ℂ} {r R A : ℝ}
    (hr : 0 ≤ r) (hrR : r < R)
    (hh : DiffContOnCl ℂ h (Metric.ball c R))
    (hre : ∀ z ∈ Metric.closedBall c R, (h z).re ≤ A) :
    ∀ z ∈ Metric.closedBall c r, ‖h z - h c‖ ≤ (2 * r / (R - r)) * (A - (h c).re) := by
  have hR : 0 < R := lt_of_le_of_lt hr hrR
  let A₁ : ℝ := A - (h c).re
  have hA₁_nonneg : 0 ≤ A₁ := sub_nonneg.mpr (hre c (Metric.mem_closedBall_self (le_of_lt hR)))
  by_cases hA₁_zero : A₁ = 0
  · -- Degenerate case: `(h c).re = A` attains the maximum on the interior, so `h` is constant
    -- (handled directly by applying the `A₁ > 0` case to `A + ε` and taking `ε → 0⁺`).
    intro z hz
    have hbound_eps : ∀ ε : ℝ, 0 < ε → ‖h z - h c‖ ≤ (2 * r / (R - r)) * ε := by
      intro ε hε
      let h₁ : ℂ → ℂ := fun w => h w - h c
      have hh₁_dc : DiffContOnCl ℂ h₁ (Metric.ball c R) := hh.sub diffContOnCl_const
      have hre₁ : ∀ w ∈ Metric.closedBall c R, (h₁ w).re ≤ ε := by
        intro w hw
        have := hre w hw
        simp only [h₁, sub_re]
        linarith [show A - (h c).re = 0 from hA₁_zero]
      have hden_ge : ∀ w ∈ Metric.closedBall c R,
          ‖h₁ w‖ ≤ ‖(2 * (ε : ℂ)) - h₁ w‖ ∧ (2 * (ε : ℂ)) - h₁ w ≠ 0 := by
        intro w hw
        have hwre := hre₁ w hw
        have hsq : ‖h₁ w‖ ^ 2 ≤ ‖(2 * (ε : ℂ)) - h₁ w‖ ^ 2 := by
          rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
          simp only [sub_re, sub_im, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero,
            re_ofNat, im_ofNat, mul_im, zero_mul, add_zero, zero_sub]
          nlinarith
        have hle : ‖h₁ w‖ ≤ ‖(2 * (ε : ℂ)) - h₁ w‖ := by
          nlinarith [norm_nonneg (h₁ w), norm_nonneg ((2 * (ε : ℂ)) - h₁ w)]
        have hne : (2 * (ε : ℂ)) - h₁ w ≠ 0 := by
          intro h0; have := congrArg Complex.re h0; simp at this; linarith
        exact ⟨hle, hne⟩
      let φ : ℂ → ℂ := fun w => h₁ w / ((2 * (ε : ℂ)) - h₁ w)
      have hφc : φ c = 0 := by simp [φ, h₁]
      have hφ_le1 : ∀ w ∈ Metric.closedBall c R, ‖φ w‖ ≤ 1 := by
        intro w hw
        rcases hden_ge w hw with ⟨hle, hne⟩
        rw [norm_div, div_le_one (norm_pos_iff.mpr hne)]
        exact hle
      have hφ_dc : DiffContOnCl ℂ φ (Metric.ball c R) := by
        refine ⟨?_, ?_⟩
        · intro w hw
          exact (hh₁_dc.1 w hw).div ((differentiableWithinAt_const _).sub (hh₁_dc.1 w hw))
            (hden_ge w (Metric.ball_subset_closedBall hw)).2
        · intro w hw
          have hw_cl : w ∈ Metric.closedBall c R := by rwa [closure_ball c (ne_of_gt hR)] at hw
          exact (hh₁_dc.2 w hw).div ((continuousWithinAt_const).sub (hh₁_dc.2 w hw))
            (hden_ge w hw_cl).2
      rcases factor_linear_zero hφ_dc (Metric.mem_ball_self hR) hφc with ⟨hd_dc, hd_fac⟩
      have hd_bound : ∀ w ∈ Metric.closedBall c R, ‖dslope φ c w‖ ≤ R⁻¹ := by
        intro w hw
        have hw_cl : w ∈ closure (Metric.ball c R) := by rwa [closure_ball c (ne_of_gt hR)]
        refine Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball hd_dc ?_ hw_cl
        intro u hu
        rw [frontier_ball c (ne_of_gt hR)] at hu
        have hu_norm : ‖u - c‖ = R := by simpa [Metric.mem_sphere, dist_eq_norm] using hu
        have hu_ne : u ≠ c := fun h => by rw [h, sub_self, norm_zero] at hu_norm; linarith
        rw [dslope_of_ne φ hu_ne, slope_def_field, hφc, sub_zero, norm_div, hu_norm]
        calc ‖φ u‖ / R ≤ 1 / R :=
              div_le_div_of_nonneg_right (hφ_le1 u (Metric.sphere_subset_closedBall hu)) (le_of_lt hR)
          _ = R⁻¹ := one_div R
      have hz_norm : ‖z - c‖ ≤ r := by simpa [Metric.mem_closedBall, dist_eq_norm] using hz
      have hφz_le : ‖φ z‖ ≤ r / R := by
        have h1 := hd_bound z (Metric.closedBall_subset_closedBall (le_of_lt hrR) hz)
        have h2 : ‖φ z‖ = ‖z - c‖ * ‖dslope φ c z‖ := by rw [hd_fac z, norm_mul]
        rw [h2]
        calc ‖z - c‖ * ‖dslope φ c z‖ ≤ r * R⁻¹ :=
              mul_le_mul hz_norm h1 (norm_nonneg _) hr
          _ = r / R := by rw [div_eq_mul_inv]
      have hden_ne := (hden_ge z (Metric.closedBall_subset_closedBall (le_of_lt hrR) hz)).2
      have hinv : h₁ z * (1 + φ z) = (2 * (ε : ℂ)) * φ z := by
        simp only [φ]; field_simp [hden_ne]; ring
      have h1_sub : 1 - r / R ≤ ‖1 + φ z‖ := by
        have htri : (1 : ℝ) - ‖φ z‖ ≤ ‖1 + φ z‖ := by
          have := norm_sub_norm_le (1 : ℂ) (-φ z)
          simp only [sub_neg_eq_add, norm_neg, norm_one] at this
          linarith
        linarith
      have h1_sub_pos : 0 < 1 - r / R := by
        rw [sub_pos, div_lt_one hR]; exact hrR
      have hnorm_eq : ‖h₁ z‖ * ‖1 + φ z‖ = 2 * ε * ‖φ z‖ := by
        have h := congrArg norm hinv
        simpa [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hε] using h
      have hmul : ‖h₁ z‖ * (1 - r / R) ≤ 2 * ε * (r / R) := by
        calc ‖h₁ z‖ * (1 - r / R) ≤ ‖h₁ z‖ * ‖1 + φ z‖ :=
              mul_le_mul_of_nonneg_left h1_sub (norm_nonneg _)
          _ = 2 * ε * ‖φ z‖ := hnorm_eq
          _ ≤ 2 * ε * (r / R) := mul_le_mul_of_nonneg_left hφz_le (by positivity)
      have hdiv := (le_div_iff₀ h1_sub_pos).mpr hmul
      have hsimp : 2 * ε * (r / R) / (1 - r / R) = (2 * r / (R - r)) * ε := by
        have hRr : R - r ≠ 0 := ne_of_gt (sub_pos.mpr hrR)
        field_simp [ne_of_gt hR, hRr]
      simpa [h₁, hsimp] using hdiv
    rw [show A - (h c).re = 0 from hA₁_zero, mul_zero]
    by_contra hgt
    push Not at hgt
    by_cases hr0 : r = 0
    · have hz_eq : z = c := by
        rw [hr0, Metric.closedBall_zero, Set.mem_singleton_iff] at hz
        exact hz
      rw [hz_eq, sub_self, norm_zero] at hgt
      linarith
    · have hr_pos : 0 < r := lt_of_le_of_ne hr (Ne.symm hr0)
      have hcoeff_pos : 0 < 2 * r / (R - r) := div_pos (by linarith) (sub_pos.mpr hrR)
      let ε : ℝ := ‖h z - h c‖ / (2 * (2 * r / (R - r)))
      have hε_pos : 0 < ε := div_pos hgt (by positivity)
      have hle := hbound_eps ε hε_pos
      have hval : (2 * r / (R - r)) * ε = ‖h z - h c‖ / 2 := by
        simp only [ε]; field_simp [ne_of_gt hcoeff_pos]
      linarith
  · have hA₁_pos : 0 < A₁ := lt_of_le_of_ne hA₁_nonneg (Ne.symm hA₁_zero)
    let h₁ : ℂ → ℂ := fun w => h w - h c
    have hh₁_dc : DiffContOnCl ℂ h₁ (Metric.ball c R) := hh.sub diffContOnCl_const
    have hre₁ : ∀ w ∈ Metric.closedBall c R, (h₁ w).re ≤ A₁ := by
      intro w hw
      simp only [h₁, sub_re, A₁]
      linarith [hre w hw]
    have hden_ge : ∀ w ∈ Metric.closedBall c R,
        ‖h₁ w‖ ≤ ‖(2 * (A₁ : ℂ)) - h₁ w‖ ∧ (2 * (A₁ : ℂ)) - h₁ w ≠ 0 := by
      intro w hw
      have hwre := hre₁ w hw
      have hsq : ‖h₁ w‖ ^ 2 ≤ ‖(2 * (A₁ : ℂ)) - h₁ w‖ ^ 2 := by
        rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
        simp only [sub_re, sub_im, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero,
          re_ofNat, im_ofNat, mul_im, zero_mul, add_zero, zero_sub]
        nlinarith
      have hle : ‖h₁ w‖ ≤ ‖(2 * (A₁ : ℂ)) - h₁ w‖ := by
        nlinarith [norm_nonneg (h₁ w), norm_nonneg ((2 * (A₁ : ℂ)) - h₁ w)]
      have hne : (2 * (A₁ : ℂ)) - h₁ w ≠ 0 := by
        intro h0; have := congrArg Complex.re h0; simp at this; linarith
      exact ⟨hle, hne⟩
    let φ : ℂ → ℂ := fun w => h₁ w / ((2 * (A₁ : ℂ)) - h₁ w)
    have hφc : φ c = 0 := by simp [φ, h₁]
    have hφ_le1 : ∀ w ∈ Metric.closedBall c R, ‖φ w‖ ≤ 1 := by
      intro w hw
      rcases hden_ge w hw with ⟨hle, hne⟩
      rw [norm_div, div_le_one (norm_pos_iff.mpr hne)]
      exact hle
    have hφ_dc : DiffContOnCl ℂ φ (Metric.ball c R) := by
      refine ⟨?_, ?_⟩
      · intro w hw
        exact (hh₁_dc.1 w hw).div ((differentiableWithinAt_const _).sub (hh₁_dc.1 w hw))
          (hden_ge w (Metric.ball_subset_closedBall hw)).2
      · intro w hw
        have hw_cl : w ∈ Metric.closedBall c R := by rwa [closure_ball c (ne_of_gt hR)] at hw
        exact (hh₁_dc.2 w hw).div ((continuousWithinAt_const).sub (hh₁_dc.2 w hw))
          (hden_ge w hw_cl).2
    rcases factor_linear_zero hφ_dc (Metric.mem_ball_self hR) hφc with ⟨hd_dc, hd_fac⟩
    have hd_bound : ∀ w ∈ Metric.closedBall c R, ‖dslope φ c w‖ ≤ R⁻¹ := by
      intro w hw
      have hw_cl : w ∈ closure (Metric.ball c R) := by rwa [closure_ball c (ne_of_gt hR)]
      refine Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball hd_dc ?_ hw_cl
      intro u hu
      rw [frontier_ball c (ne_of_gt hR)] at hu
      have hu_norm : ‖u - c‖ = R := by simpa [Metric.mem_sphere, dist_eq_norm] using hu
      have hu_ne : u ≠ c := fun h => by rw [h, sub_self, norm_zero] at hu_norm; linarith
      rw [dslope_of_ne φ hu_ne, slope_def_field, hφc, sub_zero, norm_div, hu_norm]
      calc ‖φ u‖ / R ≤ 1 / R :=
            div_le_div_of_nonneg_right (hφ_le1 u (Metric.sphere_subset_closedBall hu)) (le_of_lt hR)
        _ = R⁻¹ := one_div R
    intro z hz
    have hz_norm : ‖z - c‖ ≤ r := by simpa [Metric.mem_closedBall, dist_eq_norm] using hz
    have hφz_le : ‖φ z‖ ≤ r / R := by
      have h1 := hd_bound z (Metric.closedBall_subset_closedBall (le_of_lt hrR) hz)
      have h2 : ‖φ z‖ = ‖z - c‖ * ‖dslope φ c z‖ := by rw [hd_fac z, norm_mul]
      rw [h2]
      calc ‖z - c‖ * ‖dslope φ c z‖ ≤ r * R⁻¹ :=
            mul_le_mul hz_norm h1 (norm_nonneg _) hr
        _ = r / R := by rw [div_eq_mul_inv]
    have hden_ne := (hden_ge z (Metric.closedBall_subset_closedBall (le_of_lt hrR) hz)).2
    have hinv : h₁ z * (1 + φ z) = (2 * (A₁ : ℂ)) * φ z := by
      simp only [φ]; field_simp [hden_ne]; ring
    have h1_sub : 1 - r / R ≤ ‖1 + φ z‖ := by
      have htri : (1 : ℝ) - ‖φ z‖ ≤ ‖1 + φ z‖ := by
        have := norm_sub_norm_le (1 : ℂ) (-φ z)
        simp only [sub_neg_eq_add, norm_neg, norm_one] at this
        linarith
      linarith
    have h1_sub_pos : 0 < 1 - r / R := by
      rw [sub_pos, div_lt_one hR]; exact hrR
    have hnorm_eq : ‖h₁ z‖ * ‖1 + φ z‖ = 2 * A₁ * ‖φ z‖ := by
      have h := congrArg norm hinv
      simpa [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hA₁_pos] using h
    have hmul : ‖h₁ z‖ * (1 - r / R) ≤ 2 * A₁ * (r / R) := by
      calc ‖h₁ z‖ * (1 - r / R) ≤ ‖h₁ z‖ * ‖1 + φ z‖ :=
            mul_le_mul_of_nonneg_left h1_sub (norm_nonneg _)
        _ = 2 * A₁ * ‖φ z‖ := hnorm_eq
        _ ≤ 2 * A₁ * (r / R) := mul_le_mul_of_nonneg_left hφz_le (by positivity)
    have hdiv := (le_div_iff₀ h1_sub_pos).mpr hmul
    have hsimp : 2 * A₁ * (r / R) / (1 - r / R) = (2 * r / (R - r)) * A₁ := by
      have hRr : R - r ≠ 0 := ne_of_gt (sub_pos.mpr hrR)
      field_simp [ne_of_gt hR, hRr]
    simpa [h₁, A₁, hsimp] using hdiv

/-- **Borel–Carathéodory Derivative Bound on a Disk**:
If `h : ℂ → ℂ` is `DiffContOnCl` on `Metric.ball c R` (`0 < R`) and satisfies
`∀ z ∈ Metric.closedBall c R, (h z).re ≤ A`, then for every `0 ≤ r < R` and
`z ∈ Metric.closedBall c r`,
`‖deriv h z‖ ≤ (4 * (R + r) / (R - r) ^ 2) * (A - (h c).re)`. -/
theorem borel_caratheodory_deriv_disk {h : ℂ → ℂ} {c : ℂ} {r R A : ℝ}
    (hr : 0 ≤ r) (hrR : r < R)
    (hh : DiffContOnCl ℂ h (Metric.ball c R))
    (hre : ∀ z ∈ Metric.closedBall c R, (h z).re ≤ A) :
    ∀ z ∈ Metric.closedBall c r,
      ‖deriv h z‖ ≤ (4 * (R + r) / (R - r) ^ 2) * (A - (h c).re) := by
  intro z hz
  set ρ : ℝ := (R - r) / 2
  set r' : ℝ := (R + r) / 2
  have hρ_pos : 0 < ρ := by simp only [ρ]; linarith
  have hr'_nonneg : 0 ≤ r' := by simp only [r']; linarith
  have hr'_lt : r' < R := by simp only [r']; linarith
  have hball_sub : Metric.closedBall z ρ ⊆ Metric.ball c R := by
    intro w hw
    have hwz : dist w z ≤ ρ := Metric.mem_closedBall.mp hw
    have hzc : dist z c ≤ r := Metric.mem_closedBall.mp hz
    have htri : dist w c ≤ dist w z + dist z c := dist_triangle w z c
    exact Metric.mem_ball.mpr (by simp only [ρ] at hwz; linarith)
  have hsphere_sub : Metric.sphere z ρ ⊆ Metric.closedBall c r' := by
    intro w hw
    have hwz : dist w z = ρ := Metric.mem_sphere.mp hw
    have hzc : dist z c ≤ r := Metric.mem_closedBall.mp hz
    have htri : dist w c ≤ dist w z + dist z c := dist_triangle w z c
    exact Metric.mem_closedBall.mpr (by simp only [ρ, r'] at *; linarith)
  have hshift_dc : DiffContOnCl ℂ (fun w => h w - h c) (Metric.ball z ρ) := by
    refine ⟨?_, ?_⟩
    · exact (hh.1.mono (Metric.ball_subset_closedBall.trans hball_sub)).sub
        (differentiableOn_const _)
    · rw [closure_ball z (ne_of_gt hρ_pos)]
      exact (hh.1.continuousOn.mono hball_sub).sub continuousOn_const
  have hsphere_bound : ∀ w ∈ Metric.sphere z ρ,
      ‖h w - h c‖ ≤ (2 * r' / (R - r')) * (A - (h c).re) := fun w hw =>
    borel_caratheodory_disk hr'_nonneg hr'_lt hh hre w (hsphere_sub hw)
  have hcauchy := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hρ_pos hshift_dc hsphere_bound
  have hderiv_eq : deriv (fun w => h w - h c) z = deriv h z := deriv_sub_const (h c)
  rw [hderiv_eq] at hcauchy
  have hsimp : (2 * r' / (R - r')) * (A - (h c).re) / ρ =
      (4 * (R + r) / (R - r) ^ 2) * (A - (h c).re) := by
    have hRr : R - r ≠ 0 := ne_of_gt (sub_pos.mpr hrR)
    simp only [ρ, r']
    rw [show R - (R + r) / 2 = (R - r) / 2 by ring]
    field_simp [hRr]
    ring
  rwa [hsimp] at hcauchy

/-- **Borel–Carathéodory Control for the Logarithmic Derivative of a Non-Vanishing Function**:
If `g : ℂ → ℂ` admits a holomorphic logarithm `L` (`DiffContOnCl ℂ L (Metric.ball c R)` with
`Complex.exp (L z) = g z` on `Metric.closedBall c R`) and satisfies `‖g z‖ ≤ M` (`0 < M`)
on `Metric.closedBall c R`, then for every `0 ≤ r < R` and `z ∈ Metric.closedBall c r`,
`‖logDeriv g z‖ ≤ (4 * (R + r) / (R - r) ^ 2) * Real.log (M / ‖g c‖)`. -/
theorem logDeriv_exp_disk_bound {g L : ℂ → ℂ} {c : ℂ} {r R M : ℝ}
    (hr : 0 ≤ r) (hrR : r < R) (hM : 0 < M)
    (hL : DiffContOnCl ℂ L (Metric.ball c R))
    (hexp : ∀ z ∈ Metric.closedBall c R, Complex.exp (L z) = g z)
    (hbound : ∀ z ∈ Metric.closedBall c R, ‖g z‖ ≤ M) :
    ∀ z ∈ Metric.closedBall c r,
      ‖logDeriv g z‖ ≤ (4 * (R + r) / (R - r) ^ 2) * Real.log (M / ‖g c‖) := by
  have hR : 0 < R := lt_of_le_of_lt hr hrR
  have hre : ∀ w ∈ Metric.closedBall c R, (L w).re ≤ Real.log M := by
    intro w hw
    have hgw_norm : ‖g w‖ = Real.exp (L w).re := by
      rw [← hexp w hw, Complex.norm_exp]
    have hle : Real.exp (L w).re ≤ M := hgw_norm ▸ hbound w hw
    exact (Real.le_log_iff_exp_le hM).mpr hle
  have hgc_norm : ‖g c‖ = Real.exp (L c).re := by
    rw [← hexp c (Metric.mem_closedBall_self (le_of_lt hR)), Complex.norm_exp]
  have hgc_pos : 0 < ‖g c‖ := hgc_norm.symm ▸ Real.exp_pos _
  have hlog_eq : Real.log M - (L c).re = Real.log (M / ‖g c‖) := by
    rw [Real.log_div (ne_of_gt hM) (ne_of_gt hgc_pos), hgc_norm, Real.log_exp]
  intro z hz
  have hz_ball : z ∈ Metric.ball c R := Metric.closedBall_subset_ball hrR hz
  have hopen : Metric.ball c R ∈ nhds z := Metric.isOpen_ball.mem_nhds hz_ball
  have hev : g =ᶠ[nhds z] (Complex.exp ∘ L) :=
    Filter.eventuallyEq_of_mem hopen fun w hw => (hexp w (Metric.ball_subset_closedBall hw)).symm
  have hlogDeriv_eq : logDeriv g z = deriv L z := by
    have h1 : logDeriv g z = logDeriv (Complex.exp ∘ L) z := by
      simp only [logDeriv_apply, hev.deriv_eq, hev.eq_of_nhds]
    rw [h1, logDeriv_comp (Complex.differentiableAt_exp) (hL.1.differentiableAt hopen),
      logDeriv_apply, Complex.deriv_exp, div_self (Complex.exp_ne_zero _), one_mul]
  rw [hlogDeriv_eq, ← hlog_eq]
  exact borel_caratheodory_deriv_disk hr hrR hL hre z hz

end GoldbachCircleToolkit.AnalyticDiskDivisor
