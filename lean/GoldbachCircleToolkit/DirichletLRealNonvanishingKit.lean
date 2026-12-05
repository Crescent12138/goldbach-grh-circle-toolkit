/-
Copyright (c) 2026 waw129420-tech. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

L2 General Pure-Mathlib Analytic Number Theory Toolkit:
Real-Axis Non-Vanishing (No-Siegel-Zero) and Open Right-Half-Plane Integral
Representation for Non-Principal Dirichlet L-Functions (`DirichletCharacter.LFunction`).

Provides:
1. Exact periodicity modulo `d` of partial sums of non-principal Dirichlet characters
   (`char_partial_sum_mod`).
2. Analytic continuation of the Abel-summation / Mellin partial-sum integral representation
   `L(s, χ) = s * ∫_{1}^{∞} (∑_{k ≤ ⌊t⌋} χ(k)) * t^{-(s+1)} dt` throughout the entire open
   right half-plane `0 < Re(s)` (`nonprincipal_LFunction_eq_partial_integral`), together with
   the explicit strip growth bound `‖L(s, χ)‖ ≤ ‖s‖ * d / Re(s)`
   (`nonprincipal_LFunction_norm_le_of_re_pos`) and real-part formula on `σ > 0`
   (`nonprincipal_LFunction_re_eq_partial_integral`).
3. General real-axis positivity and non-vanishing criterion: any non-principal character `χ`
   whose partial sums have nonnegative real part satisfies `Re(L(σ, χ)) > 0` and
   `L(σ, χ) ≠ 0` for every real `σ > 0` (`LFunction_re_pos_of_nonneg_partial_sums`,
   `LFunction_ne_zero_of_nonneg_partial_sums`).
4. Four-shift pairing positivity and non-vanishing for the even primitive character mod `8`
   (`LFunction_re_pos_mod8_even`, `LFunction_ne_zero_mod8_even`), non-existence of real
   primitive characters mod `16` (`no_real_primitive_mod_16`), and complete elimination of
   real zeros on `(0, ∞)` for all real primitive characters of conductors `d ∈ {4, 7, 8, 16}`
   (`no_real_zero_for_real_primitive_mod_4_7_8_16`).

Pure Mathlib + `GoldbachCircleToolkit.DirichletLRightHalfPlaneKit`, zero external axioms.
-/
import Mathlib
import GoldbachCircleToolkit.DirichletLRightHalfPlaneKit

open Complex Filter Finset MeasureTheory Set Asymptotics
open scoped BigOperators Topology

namespace GoldbachCircleToolkit.DirichletLRealNonvanishing

open GoldbachCircleToolkit.DirichletLRightHalfPlane

/-! ### Section 1: Character Partial-Sum Periodicity -/

/-- Exact periodicity modulo `d` of partial sums of a non-principal Dirichlet character
modulo `d`: `∑ k ∈ Icc 1 N, χ(k) = ∑ k ∈ Icc 1 (N % d), χ(k)`. -/
theorem char_partial_sum_mod {d : ℕ} [NeZero d] (χ : DirichletCharacter ℂ d) (hne : χ ≠ 1)
    (N : ℕ) :
    (∑ k ∈ Finset.Icc 1 N, χ (k : ZMod d)) =
      ∑ k ∈ Finset.Icc 1 (N % d), χ (k : ZMod d) := by
  have hzero_block : (∑ k ∈ Finset.Icc 1 d, χ (k : ZMod d)) = 0 := by
    have hbij : (∑ k ∈ Finset.Icc 1 d, χ (k : ZMod d)) = ∑ x : ZMod d, χ x := by
      refine Finset.sum_nbij (fun k : ℕ => (k : ZMod d)) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro k1 hk1 k2 hk2 h
        have h1 := Finset.mem_Icc.mp (Finset.mem_coe.mp hk1)
        have h2 := Finset.mem_Icc.mp (Finset.mem_coe.mp hk2)
        have hm : k1 % d = k2 % d := (ZMod.natCast_eq_natCast_iff' k1 k2 d).mp h
        by_cases h1d : k1 = d
        · have h2m : k2 % d = 0 := by rw [← hm, h1d, Nat.mod_self]
          have hdvd : d ∣ k2 := Nat.dvd_of_mod_eq_zero h2m
          have hle : d ≤ k2 := Nat.le_of_dvd (by omega) hdvd
          omega
        · by_cases h2d : k2 = d
          · have h1m : k1 % d = 0 := by rw [hm, h2d, Nat.mod_self]
            have hdvd : d ∣ k1 := Nat.dvd_of_mod_eq_zero h1m
            have hle : d ≤ k1 := Nat.le_of_dvd (by omega) hdvd
            omega
          · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hm
            exact hm
      · intro x _
        by_cases hx : x.val = 0
        · refine ⟨d, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨NeZero.pos d, le_rfl⟩), ?_⟩
          have hx0 : x = 0 := by
            rw [← ZMod.natCast_zmod_val x, hx]; simp
          dsimp only
          rw [hx0, ZMod.natCast_self]
        · refine ⟨x.val, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, (ZMod.val_lt x).le⟩), ?_⟩
          exact ZMod.natCast_zmod_val x
      · intro _ _; rfl
    rw [hbij]
    exact MulChar.sum_eq_zero_of_ne_one hne
  induction N using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hnd : n < d
    · rw [Nat.mod_eq_of_lt hnd]
    · have hdn : d ≤ n := Nat.le_of_not_lt hnd
      have hsplit : Finset.Icc 1 n = Finset.Icc 1 d ∪ Finset.Icc (d + 1) n := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_union]; omega
      have hdisj : Disjoint (Finset.Icc 1 d) (Finset.Icc (d + 1) n) := by
        rw [Finset.disjoint_left]; intro k h1 h2
        simp only [Finset.mem_Icc] at h1 h2; omega
      rw [hsplit, Finset.sum_union hdisj, hzero_block, zero_add]
      have hshift :
          (∑ k ∈ Finset.Icc (d + 1) n, χ (k : ZMod d)) =
          ∑ k ∈ Finset.Icc 1 (n - d), χ (k : ZMod d) := by
        refine Finset.sum_nbij (fun k => k - d) ?_ ?_ ?_ ?_
        · intro k hk; simp only [Finset.mem_Icc] at hk ⊢; omega
        · intro k1 hk1 k2 hk2 h
          simp only [Finset.mem_coe, Finset.mem_Icc] at hk1 hk2
          dsimp only at h
          omega
        · intro k hk
          simp only [Finset.mem_coe, Finset.mem_Icc] at hk
          refine ⟨k + d, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩), ?_⟩
          dsimp only; omega
        · intro k hk
          have hkd : d ≤ k := by have := (Finset.mem_Icc.mp hk).1; omega
          have heq : (k : ZMod d) = ((k - d : ℕ) : ZMod d) := by
            rw [ZMod.natCast_eq_natCast_iff']
            have : k = (k - d) + d := by omega
            conv_lhs => rw [this]
            rw [Nat.add_mod_right]
          rw [heq]
      rw [hshift, ih (n - d) (by have := NeZero.pos d; omega), Nat.mod_eq_sub_mod hdn]

/-! ### Section 2: Open Right-Half-Plane Integral Representation & Growth Bound -/

private noncomputable def charPartialSum {d : ℕ} (χ : DirichletCharacter ℂ d) (t : ℝ) : ℂ :=
  ∑ k ∈ Finset.Icc 1 ⌊t⌋₊, χ (k : ZMod d)

private theorem charPartialSum_measurable {d : ℕ} (χ : DirichletCharacter ℂ d) :
    Measurable (charPartialSum χ) :=
  (Measurable.of_discrete (f := fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, χ (k : ZMod d))).comp
    (Measurable.nat_floor measurable_id)

private noncomputable def charPartialMellin {d : ℕ} (χ : DirichletCharacter ℂ d) : ℝ → ℂ :=
  (Ioi (1 : ℝ)).indicator (charPartialSum χ)

private theorem charPartialMellin_eq {d : ℕ} (χ : DirichletCharacter ℂ d) (s : ℂ) :
    mellin (charPartialMellin χ) (-s) =
      ∫ t in Ioi (1 : ℝ), charPartialSum χ t * (t : ℂ) ^ (-(s + 1)) := by
  have hf : (fun t : ℝ => (t : ℂ) ^ (-s - 1) • charPartialMellin χ t) =
      (Ioi (1 : ℝ)).indicator (fun t : ℝ => charPartialSum χ t * (t : ℂ) ^ (-(s + 1))) := by
    funext t
    by_cases ht : t ∈ Ioi (1 : ℝ) <;>
      simp [charPartialMellin, Set.indicator, ht, smul_eq_mul, show -s - 1 = -(s + 1) by ring,
        mul_comm]
  rw [mellin, hf, setIntegral_indicator measurableSet_Ioi,
    Set.inter_eq_right.mpr (Set.Ioi_subset_Ioi (by norm_num : (0 : ℝ) ≤ 1))]

/-- Analytic continuation of the Abel-summation partial-sum integral representation of
`DirichletCharacter.LFunction χ s` for any non-principal `χ` throughout the entire open
right half-plane `0 < s.re`:
`L(s, χ) = s * ∫_{1}^{∞} (∑_{k=1}^{⌊t⌋} χ(k)) * t^{-(s+1)} dt`. -/
theorem nonprincipal_LFunction_eq_partial_integral {d : ℕ} [NeZero d]
    (χ : DirichletCharacter ℂ d) (hne : χ ≠ 1) (s : ℂ) (hs : 0 < s.re) :
    χ.LFunction s = s * ∫ t in Ioi (1 : ℝ),
      (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, χ (k : ZMod d)) * (t : ℂ) ^ (-(s + 1)) := by
  let F := charPartialMellin χ
  have hbound (t : ℝ) : ‖F t‖ ≤ (d : ℝ) := by
    by_cases ht : t ∈ Ioi (1 : ℝ)
    · simpa [F, charPartialMellin, Set.indicator_of_mem ht, charPartialSum] using
        dirichletChar_partial_sum_norm_le hne ⌊t⌋₊
    · simp [F, charPartialMellin, Set.indicator_of_notMem ht]
  have hmeas : Measurable F := (charPartialSum_measurable χ).indicator measurableSet_Ioi
  have hloc : LocallyIntegrableOn F (Ioi 0) := by
    apply (locallyIntegrableOn_iff isOpen_Ioi.isLocallyClosed).2
    intro K _ hK
    exact Measure.integrableOn_of_bounded hK.measure_lt_top.ne hmeas.aestronglyMeasurable
      (Eventually.of_forall hbound)
  have htop : F =O[atTop] (fun t : ℝ => t ^ (-(0 : ℝ))) := by
    apply Asymptotics.IsBigO.of_bound (d : ℝ)
    exact Eventually.of_forall (fun t => by simpa using hbound t)
  have hbot (b : ℝ) : F =O[𝓝[>] 0] (fun t : ℝ => t ^ (-b)) := by
    apply Asymptotics.IsBigO.of_bound 0
    have hsm : ∀ᶠ t : ℝ in 𝓝[>] 0, t < 1 :=
      nhdsWithin_le_nhds (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num))
    filter_upwards [hsm] with t ht
    simp [F, charPartialMellin, not_lt.mpr ht.le]
  let U := {z : ℂ | 0 < z.re}
  have ho : IsOpen U := continuous_re.isOpen_preimage (Ioi (0 : ℝ)) isOpen_Ioi
  have hd : AnalyticOnNhd ℂ (fun z : ℂ => z * mellin F (-z)) U := by
    apply DifferentiableOn.analyticOnNhd _ ho
    intro z hz
    have hm := mellin_differentiableAt_of_isBigO_rpow (s := -z) hloc htop
      (show (-z).re < 0 by simpa using (show 0 < z.re from hz)) (hbot ((-z).re - 1)) (by linarith)
    exact (differentiableAt_id.mul (hm.comp z differentiableAt_id.neg)).differentiableWithinAt
  have hχ : AnalyticOnNhd ℂ χ.LFunction U :=
    (χ.differentiable_LFunction hne).differentiableOn.analyticOnNhd ho
  have hagree : χ.LFunction =ᶠ[𝓝 (2 : ℂ)] fun z => z * mellin F (-z) := by
    filter_upwards [(continuous_re.isOpen_preimage (Ioi (1 : ℝ)) isOpen_Ioi).mem_nhds
      (show 1 < (2 : ℂ).re by norm_num)] with z hz
    have hO : (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, χ (k : ZMod d))
        =O[atTop] (fun n : ℕ => (n : ℝ) ^ (0 : ℝ)) := by
      apply Asymptotics.IsBigO.of_bound (d : ℝ)
      exact Eventually.of_forall (fun n => by simpa using dirichletChar_partial_sum_norm_le hne n)
    rw [show F = charPartialMellin χ from rfl, charPartialMellin_eq, χ.LFunction_eq_LSeries hz]
    exact LSeries_eq_mul_integral _ le_rfl (zero_lt_one.trans hz)
      (χ.LSeriesSummable_of_one_lt_re hz) hO
  have hh := hχ.eqOn_of_preconnected_of_eventuallyEq hd (convex_halfSpace_re_gt 0).isPreconnected
    (show (2 : ℂ) ∈ U by change 0 < (2 : ℂ).re; norm_num) hagree hs
  simpa only [F, charPartialMellin_eq, charPartialSum] using hh

/-- Explicit growth bound for `DirichletCharacter.LFunction χ s` throughout the open right
half-plane `0 < s.re`: `‖L(s, χ)‖ ≤ ‖s‖ * d / s.re`. -/
theorem nonprincipal_LFunction_norm_le_of_re_pos {d : ℕ} [NeZero d]
    (χ : DirichletCharacter ℂ d) (hne : χ ≠ 1) (s : ℂ) (hs : 0 < s.re) :
    ‖χ.LFunction s‖ ≤ ‖s‖ * (d : ℝ) / s.re := by
  rw [nonprincipal_LFunction_eq_partial_integral χ hne s hs, norm_mul, mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  have he : -(s.re + 1) < -1 := by linarith
  calc
    ‖∫ t in Ioi (1 : ℝ), (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, χ (k : ZMod d)) * (t : ℂ) ^ (-(s + 1))‖
      ≤ ∫ t in Ioi (1 : ℝ), (d : ℝ) * t ^ (-(s.re + 1)) := by
        apply norm_integral_le_of_norm_le
          ((integrableOn_Ioi_rpow_of_lt he zero_lt_one).const_mul (d : ℝ))
        filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
        have ht0 : (0 : ℝ) < t := zero_lt_one.trans ht
        rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht0]
        have hre : (-(s + 1)).re = -(s.re + 1) := by simp
        rw [hre]
        exact mul_le_mul_of_nonneg_right (dirichletChar_partial_sum_norm_le hne ⌊t⌋₊)
          (Real.rpow_nonneg ht0.le _)
    _ = (d : ℝ) * ∫ t in Ioi (1 : ℝ), t ^ (-(s.re + 1)) := integral_const_mul _ _
    _ = (d : ℝ) * (-(1 : ℝ) ^ (-(s.re + 1) + 1) / (-(s.re + 1) + 1)) := by
        rw [integral_Ioi_rpow_of_lt he zero_lt_one]
    _ = (d : ℝ) / s.re := by
        have h1 : (1 : ℝ) ^ (-(s.re + 1) + 1) = 1 := Real.one_rpow _
        have hden : -(s.re + 1) + 1 = -s.re := by ring
        rw [h1, hden]
        field_simp [hs.ne']

/-- Real-part integral representation of `L(σ, χ)` for real `σ > 0` and non-principal `χ`. -/
theorem nonprincipal_LFunction_re_eq_partial_integral
    {d : ℕ} [NeZero d] (χ : DirichletCharacter ℂ d) (hne : χ ≠ 1)
    {σ : ℝ} (hσ : 0 < σ) :
    (χ.LFunction (σ : ℂ)).re =
      σ * ∫ t in Ioi (1 : ℝ),
        (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, χ (k : ZMod d)).re * t ^ (-(σ + 1)) := by
  have hL := nonprincipal_LFunction_eq_partial_integral χ hne (σ : ℂ) (by simpa using hσ)
  rw [hL, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  congr 1
  have hintC : IntegrableOn
      (fun t : ℝ => (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, χ (k : ZMod d)) * (t : ℂ) ^ (-((σ : ℂ) + 1)))
      (Ioi (1 : ℝ)) := by
    have hboundC : ∀ t ∈ Ioi (1 : ℝ),
        ‖(∑ k ∈ Finset.Icc 1 ⌊t⌋₊, χ (k : ZMod d)) * (t : ℂ) ^ (-((σ : ℂ) + 1))‖ ≤
        (d : ℝ) * t ^ (-(σ + 1)) := by
      intro t ht
      have ht0 : 0 < t := by linarith [Set.mem_Ioi.mp ht]
      rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht0]
      have hre_exp : (-((σ : ℂ) + 1)).re = -(σ + 1) := by simp
      rw [hre_exp]
      exact mul_le_mul_of_nonneg_right (dirichletChar_partial_sum_norm_le hne ⌊t⌋₊)
        (Real.rpow_nonneg ht0.le _)
    have hdom : IntegrableOn (fun t : ℝ => (d : ℝ) * t ^ (-(σ + 1))) (Ioi (1 : ℝ)) :=
      (integrableOn_Ioi_rpow_of_lt (by linarith : -(σ + 1) < -1) (by norm_num)).const_mul _
    have hmeas : AEStronglyMeasurable
        (fun t : ℝ => (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, χ (k : ZMod d)) * (t : ℂ) ^ (-((σ : ℂ) + 1)))
        (volume.restrict (Ioi (1 : ℝ))) := by
      have h1 : Measurable (fun t : ℝ => ∑ k ∈ Finset.Icc 1 ⌊t⌋₊, χ (k : ZMod d)) :=
        (Measurable.of_discrete (f := fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, χ (k : ZMod d))).comp
          (Measurable.nat_floor measurable_id)
      have h2 : Measurable (fun t : ℝ => (t : ℂ) ^ (-((σ : ℂ) + 1))) :=
        Complex.measurable_ofReal.pow_const _
      exact (h1.mul h2).aestronglyMeasurable
    exact hdom.mono' hmeas (ae_restrict_of_forall_mem measurableSet_Ioi hboundC)
  have hcomm := (Complex.reCLM.integral_comp_comm hintC).symm
  change Complex.reCLM (∫ t in Ioi (1 : ℝ),
      (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, χ (k : ZMod d)) * (t : ℂ) ^ (-((σ : ℂ) + 1))) = _
  rw [hcomm]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  have ht0 : 0 < t := by linarith [Set.mem_Ioi.mp ht]
  have hcpow : (t : ℂ) ^ (-((σ : ℂ) + 1)) = ((t ^ (-(σ + 1)) : ℝ) : ℂ) := by
    rw [show -((σ : ℂ) + 1) = ((-(σ + 1) : ℝ) : ℂ) by push_cast; ring]
    exact (Complex.ofReal_cpow ht0.le _).symm
  change ((∑ k ∈ Finset.Icc 1 ⌊t⌋₊, χ (k : ZMod d)) * (t : ℂ) ^ (-((σ : ℂ) + 1))).re = _
  rw [hcpow, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]

/-! ### Section 3: General Real-Axis Positivity & Non-Vanishing Criterion -/

/-- Any non-principal Dirichlet character whose partial sums have nonnegative real part
satisfies `0 < (L(σ, χ)).re` for every real `σ > 0`. -/
theorem LFunction_re_pos_of_nonneg_partial_sums
    {d : ℕ} [NeZero d] (χ : DirichletCharacter ℂ d) (hne : χ ≠ 1)
    (hnonneg : ∀ N : ℕ, 0 ≤ (∑ k ∈ Finset.Icc 1 N, χ (k : ZMod d)).re)
    {σ : ℝ} (hσ : 0 < σ) :
    0 < (χ.LFunction (σ : ℂ)).re := by
  rw [nonprincipal_LFunction_re_eq_partial_integral χ hne hσ]
  let g : ℝ → ℝ := fun t =>
    (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, χ (k : ZMod d)).re * t ^ (-(σ + 1))
  have hg_nonneg : ∀ t ∈ Ioi (1 : ℝ), 0 ≤ g t := by
    intro t ht
    have ht0 : 0 < t := by linarith [Set.mem_Ioi.mp ht]
    exact mul_nonneg (hnonneg ⌊t⌋₊) (Real.rpow_nonneg ht0.le _)
  have hsub_int : IntegrableOn g (Ioi (1 : ℝ)) := by
    have hbound : ∀ t ∈ Ioi (1 : ℝ), ‖g t‖ ≤ (d : ℝ) * t ^ (-(σ + 1)) := by
      intro t ht
      have ht0 : 0 < t := by linarith [Set.mem_Ioi.mp ht]
      have hre_le : |(∑ k ∈ Finset.Icc 1 ⌊t⌋₊, χ (k : ZMod d)).re| ≤ (d : ℝ) :=
        (Complex.abs_re_le_norm _).trans (dirichletChar_partial_sum_norm_le hne ⌊t⌋₊)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg ht0.le _)]
      exact mul_le_mul_of_nonneg_right hre_le (Real.rpow_nonneg ht0.le _)
    have hdom : IntegrableOn (fun t : ℝ => (d : ℝ) * t ^ (-(σ + 1))) (Ioi (1 : ℝ)) :=
      (integrableOn_Ioi_rpow_of_lt (by linarith : -(σ + 1) < -1) (by norm_num)).const_mul _
    have hmeas : AEStronglyMeasurable g (volume.restrict (Ioi (1 : ℝ))) := by
      have h1 : Measurable (fun t : ℝ => (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, χ (k : ZMod d)).re) :=
        (Measurable.of_discrete (f := fun n : ℕ => (∑ k ∈ Finset.Icc 1 n, χ (k : ZMod d)).re)).comp
          (Measurable.nat_floor measurable_id)
      exact (h1.mul (measurable_id.pow_const _)).aestronglyMeasurable
    exact hdom.mono' hmeas (ae_restrict_of_forall_mem measurableSet_Ioi hbound)
  have hIoo_sub : Ioo (1 : ℝ) 2 ⊆ Ioi (1 : ℝ) := fun _ ht => ht.1
  have hIoo_int : IntegrableOn g (Ioo (1 : ℝ) 2) := hsub_int.mono_set hIoo_sub
  have h12 : (∫ t in Ioo (1 : ℝ) 2, g t) ≤ ∫ t in Ioi (1 : ℝ), g t :=
    setIntegral_mono_set hsub_int (ae_restrict_of_forall_mem measurableSet_Ioi hg_nonneg)
      (Filter.Eventually.of_forall hIoo_sub)
  have hlow : ∀ t ∈ Ioo (1 : ℝ) 2, (2 : ℝ) ^ (-(σ + 1)) ≤ g t := by
    intro t ht
    have hfl1 : ⌊t⌋₊ = 1 :=
      (Nat.floor_eq_iff (by linarith [ht.1])).mpr ⟨by norm_num; linarith [ht.1], by norm_num; exact ht.2⟩
    have hchi1 : (∑ k ∈ Finset.Icc (1 : ℕ) 1, χ (k : ZMod d)).re = 1 := by simp [map_one]
    dsimp only [g]
    rw [hfl1, hchi1, one_mul]
    exact Real.rpow_le_rpow_of_nonpos (by linarith [ht.1]) ht.2.le (by linarith)
  have hconst_int : IntegrableOn (fun _ : ℝ => (2 : ℝ) ^ (-(σ + 1))) (Ioo (1 : ℝ) 2) :=
    integrableOn_const (by simp)
  have hpos12 : 0 < ∫ t in Ioo (1 : ℝ) 2, g t := by
    have hle := setIntegral_mono_on hconst_int hIoo_int measurableSet_Ioo hlow
    have hval : (∫ _t in Ioo (1 : ℝ) 2, (2 : ℝ) ^ (-(σ + 1))) = (2 : ℝ) ^ (-(σ + 1)) := by
      simp
      ring
    rw [hval] at hle
    exact lt_of_lt_of_le (Real.rpow_pos_of_pos (by norm_num) _) hle
  exact mul_pos hσ (lt_of_lt_of_le hpos12 h12)

/-- Any non-principal Dirichlet character whose partial sums have nonnegative real part
has `L(σ, χ) ≠ 0` for every real `σ > 0` (no real zero on `(0, 1)`). -/
theorem LFunction_ne_zero_of_nonneg_partial_sums
    {d : ℕ} [NeZero d] (χ : DirichletCharacter ℂ d) (hne : χ ≠ 1)
    (hnonneg : ∀ N : ℕ, 0 ≤ (∑ k ∈ Finset.Icc 1 N, χ (k : ZMod d)).re)
    {σ : ℝ} (hσ : 0 < σ) :
    χ.LFunction (σ : ℂ) ≠ 0 := by
  intro hzero
  have hpos := LFunction_re_pos_of_nonneg_partial_sums χ hne hnonneg hσ
  rw [hzero, Complex.zero_re] at hpos
  exact lt_irrefl 0 hpos

/-! ### Section 4: Four-Shift Pairing for `χ_{8,+}` & Real Primitive Conductors `4, 7, 8, 16` -/

/-- Strictly positive real part of `L(σ, χ_{8,+})` for every real `σ > 0` via the 4-shift
pairing: the partial sums `(1, 1, 0, 0, -1, -1, 0, 0)` mod 8 pair every negative block at
`u + 4` strictly below the positive block at `u`. -/
theorem LFunction_re_pos_mod8_even
    (χ : DirichletCharacter ℂ 8) (hne : χ ≠ 1)
    (h3 : χ (3 : ZMod 8) = -1) (h5 : χ (5 : ZMod 8) = -1)
    {σ : ℝ} (hσ : 0 < σ) :
    0 < (χ.LFunction (σ : ℂ)).re := by
  rw [nonprincipal_LFunction_re_eq_partial_integral χ hne hσ]
  have h1 : χ (1 : ZMod 8) = 1 := map_one χ
  have h2 : χ (2 : ZMod 8) = 0 := χ.map_nonunit (by decide : ¬ IsUnit (2 : ZMod 8))
  have h4 : χ (4 : ZMod 8) = 0 := χ.map_nonunit (by decide : ¬ IsUnit (4 : ZMod 8))
  have h6 : χ (6 : ZMod 8) = 0 := χ.map_nonunit (by decide : ¬ IsUnit (6 : ZMod 8))
  have h7 : χ (7 : ZMod 8) = 1 := by
    have h35 : (7 : ZMod 8) = (3 : ZMod 8) * (5 : ZMod 8) := by decide
    rw [h35, map_mul, h3, h5]; ring
  have hS : ∀ N : ℕ,
      (∑ k ∈ Finset.Icc 1 N, χ (k : ZMod 8)).re =
        (if N % 8 = 1 ∨ N % 8 = 2 then (1 : ℝ) else 0) -
        (if N % 8 = 5 ∨ N % 8 = 6 then (1 : ℝ) else 0) := by
    intro N
    rw [char_partial_sum_mod χ hne N]
    have hlt : N % 8 < 8 := Nat.mod_lt N (by decide)
    interval_cases hr : (N % 8)
    · simp
    · simp [h1]
    · rw [show Finset.Icc (1 : ℕ) 2 = {1, 2} by decide]
      simp [h1, h2]
    · rw [show Finset.Icc (1 : ℕ) 3 = {1, 2, 3} by decide]
      simp [h1, h2, h3]
    · rw [show Finset.Icc (1 : ℕ) 4 = {1, 2, 3, 4} by decide]
      simp [h1, h2, h3, h4]
    · rw [show Finset.Icc (1 : ℕ) 5 = {1, 2, 3, 4, 5} by decide]
      simp [h1, h2, h3, h4, h5]
    · rw [show Finset.Icc (1 : ℕ) 6 = {1, 2, 3, 4, 5, 6} by decide]
      simp [h1, h2, h3, h4, h5, h6]
    · rw [show Finset.Icc (1 : ℕ) 7 = {1, 2, 3, 4, 5, 6, 7} by decide]
      simp [h1, h2, h3, h4, h5, h6, h7]
  let gp : ℝ → ℝ := fun t => (if ⌊t⌋₊ % 8 = 1 ∨ ⌊t⌋₊ % 8 = 2 then (1 : ℝ) else 0) * t ^ (-(σ + 1))
  let gm : ℝ → ℝ := fun t => (if ⌊t⌋₊ % 8 = 5 ∨ ⌊t⌋₊ % 8 = 6 then (1 : ℝ) else 0) * t ^ (-(σ + 1))
  have hdom : IntegrableOn (fun t : ℝ => t ^ (-(σ + 1))) (Ioi (1 : ℝ)) :=
    integrableOn_Ioi_rpow_of_lt (by linarith : -(σ + 1) < -1) (by norm_num)
  have hgp_int : IntegrableOn gp (Ioi (1 : ℝ)) := by
    have h1m : Measurable (fun t : ℝ => if ⌊t⌋₊ % 8 = 1 ∨ ⌊t⌋₊ % 8 = 2 then (1 : ℝ) else 0) :=
      (Measurable.of_discrete (f := fun n : ℕ => if n % 8 = 1 ∨ n % 8 = 2 then (1 : ℝ) else 0)).comp
        (Measurable.nat_floor measurable_id)
    have hmeas : AEStronglyMeasurable gp (volume.restrict (Ioi (1 : ℝ))) :=
      (h1m.mul (measurable_id.pow_const _)).aestronglyMeasurable
    refine hdom.mono' hmeas (ae_restrict_of_forall_mem measurableSet_Ioi ?_)
    intro t ht
    have ht0 : 0 < t := by linarith [Set.mem_Ioi.mp ht]
    dsimp only [gp]
    split_ifs <;> simp [Real.rpow_nonneg ht0.le, abs_of_nonneg]
  have hgm_int : IntegrableOn gm (Ioi (1 : ℝ)) := by
    have h1m : Measurable (fun t : ℝ => if ⌊t⌋₊ % 8 = 5 ∨ ⌊t⌋₊ % 8 = 6 then (1 : ℝ) else 0) :=
      (Measurable.of_discrete (f := fun n : ℕ => if n % 8 = 5 ∨ n % 8 = 6 then (1 : ℝ) else 0)).comp
        (Measurable.nat_floor measurable_id)
    have hmeas : AEStronglyMeasurable gm (volume.restrict (Ioi (1 : ℝ))) :=
      (h1m.mul (measurable_id.pow_const _)).aestronglyMeasurable
    refine hdom.mono' hmeas (ae_restrict_of_forall_mem measurableSet_Ioi ?_)
    intro t ht
    have ht0 : 0 < t := by linarith [Set.mem_Ioi.mp ht]
    dsimp only [gm]
    split_ifs <;> simp [Real.rpow_nonneg ht0.le, abs_of_nonneg]
  have hsplit_int :
      (∫ t in Ioi (1 : ℝ),
        (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, χ (k : ZMod 8)).re * t ^ (-(σ + 1))) =
      (∫ t in Ioi (1 : ℝ), gp t) - (∫ t in Ioi (1 : ℝ), gm t) := by
    rw [← integral_sub hgp_int hgm_int]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t _
    dsimp only
    rw [hS ⌊t⌋₊]
    dsimp only [gp, gm]
    ring
  have hgm_Ioi5 : (∫ t in Ioi (1 : ℝ), gm t) = ∫ t in Ioi (5 : ℝ), gm t := by
    have hunion : Ioi (1 : ℝ) = Ioo (1 : ℝ) 5 ∪ Ici (5 : ℝ) := by
      ext t; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioo, Set.mem_Ici]
      constructor
      · intro h; by_cases h5 : t < 5; exact Or.inl ⟨h, h5⟩; exact Or.inr (le_of_not_gt h5)
      · rintro (⟨h, _⟩ | h); exact h; linarith
    have hdisj : Disjoint (Ioo (1 : ℝ) 5) (Ici (5 : ℝ)) := by
      rw [Set.disjoint_left]; intro t h1 h2
      simp only [Set.mem_Ioo, Set.mem_Ici] at h1 h2; linarith
    have hIoo_sub : Ioo (1 : ℝ) 5 ⊆ Ioi (1 : ℝ) := fun _ h => h.1
    have hIci_sub : Ici (5 : ℝ) ⊆ Ioi (1 : ℝ) := fun t ht => by
      simp only [Set.mem_Ici] at ht
      simp only [Set.mem_Ioi]
      linarith
    rw [hunion, setIntegral_union hdisj measurableSet_Ici (hgm_int.mono_set hIoo_sub)
      (hgm_int.mono_set hIci_sub)]
    have hzero_Ioo : (∫ t in Ioo (1 : ℝ) 5, gm t) = 0 := by
      apply setIntegral_eq_zero_of_forall_eq_zero
      intro t ht
      have hge1 : 1 ≤ ⌊t⌋₊ := Nat.le_floor ht.1.le
      have hlt5 : ⌊t⌋₊ < 5 := (Nat.floor_lt (by linarith [ht.1])).mpr ht.2
      dsimp only [gm]
      have hcond : ¬ (⌊t⌋₊ % 8 = 5 ∨ ⌊t⌋₊ % 8 = 6) := by omega
      simp [hcond]
    rw [hzero_Ioo, zero_add, integral_Ici_eq_integral_Ioi]
  have hind_shift : (fun u : ℝ => (Ioi (5 : ℝ)).indicator gm (u + 4)) =
      (Ioi (1 : ℝ)).indicator (fun u : ℝ => gm (u + 4)) := by
    ext u
    by_cases hu : 1 < u
    · have hu5 : 5 < u + 4 := by linarith
      simp [Set.indicator_of_mem (Set.mem_Ioi.mpr hu), Set.indicator_of_mem (Set.mem_Ioi.mpr hu5)]
    · have hu5 : ¬ (5 < u + 4) := by linarith
      simp [Set.indicator_of_notMem (show u ∉ Ioi (1 : ℝ) from hu),
        Set.indicator_of_notMem (show u + 4 ∉ Ioi (5 : ℝ) from hu5)]
  have hgm_shift : (∫ t in Ioi (5 : ℝ), gm t) = ∫ u in Ioi (1 : ℝ), gm (u + 4) := by
    rw [← integral_indicator measurableSet_Ioi,
      ← MeasureTheory.integral_add_right_eq_self (fun t => (Ioi (5 : ℝ)).indicator gm t) (4 : ℝ),
      hind_shift, integral_indicator measurableSet_Ioi]
  have hgm_shift_int : IntegrableOn (fun u : ℝ => gm (u + 4)) (Ioi (1 : ℝ)) := by
    have hIoi5_sub : Ioi (5 : ℝ) ⊆ Ioi (1 : ℝ) := fun t ht => by
      simp only [Set.mem_Ioi] at ht ⊢; linarith
    have hint5 : Integrable ((Ioi (5 : ℝ)).indicator gm) :=
      (integrable_indicator_iff measurableSet_Ioi).mpr (hgm_int.mono_set hIoi5_sub)
    have hint_comp : Integrable (fun u : ℝ => (Ioi (5 : ℝ)).indicator gm (u + 4)) :=
      hint5.comp_add_right (4 : ℝ)
    rw [hind_shift] at hint_comp
    exact (integrable_indicator_iff measurableSet_Ioi).mp hint_comp
  let hdiff : ℝ → ℝ := fun u => gp u - gm (u + 4)
  have hhdiff_int : IntegrableOn hdiff (Ioi (1 : ℝ)) := hgp_int.sub hgm_shift_int
  have hhdiff_eq : ∀ u ∈ Ioi (1 : ℝ),
      hdiff u = (if ⌊u⌋₊ % 8 = 1 ∨ ⌊u⌋₊ % 8 = 2 then (1 : ℝ) else 0) *
        (u ^ (-(σ + 1)) - (u + 4) ^ (-(σ + 1))) := by
    intro u hu
    have hu0 : 0 ≤ u := by linarith [Set.mem_Ioi.mp hu]
    have hfl4 : ⌊u + 4⌋₊ = ⌊u⌋₊ + 4 := by
      rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num]
      exact Nat.floor_add_natCast hu0 4
    have hiff : (⌊u + 4⌋₊ % 8 = 5 ∨ ⌊u + 4⌋₊ % 8 = 6) ↔ (⌊u⌋₊ % 8 = 1 ∨ ⌊u⌋₊ % 8 = 2) := by
      rw [hfl4]; omega
    dsimp only [hdiff, gp, gm]
    simp only [hiff]
    ring
  have hhdiff_nonneg : ∀ u ∈ Ioi (1 : ℝ), 0 ≤ hdiff u := by
    intro u hu
    rw [hhdiff_eq u hu]
    have hu0 : 0 < u := by linarith [Set.mem_Ioi.mp hu]
    have hdec : (u + 4) ^ (-(σ + 1)) ≤ u ^ (-(σ + 1)) :=
      Real.rpow_le_rpow_of_nonpos hu0 (by linarith) (by linarith)
    split_ifs <;> linarith
  have hIoo_sub : Ioo (1 : ℝ) 2 ⊆ Ioi (1 : ℝ) := fun _ ht => ht.1
  have h12 : (∫ u in Ioo (1 : ℝ) 2, hdiff u) ≤ ∫ u in Ioi (1 : ℝ), hdiff u :=
    setIntegral_mono_set hhdiff_int (ae_restrict_of_forall_mem measurableSet_Ioi hhdiff_nonneg)
      (Filter.Eventually.of_forall hIoo_sub)
  have hlow : ∀ u ∈ Ioo (1 : ℝ) 2, (2 : ℝ) ^ (-(σ + 1)) - (5 : ℝ) ^ (-(σ + 1)) ≤ hdiff u := by
    intro u hu
    rw [hhdiff_eq u hu.1]
    have hfl1 : ⌊u⌋₊ = 1 :=
      (Nat.floor_eq_iff (by linarith [hu.1])).mpr ⟨by norm_num; linarith [hu.1], by norm_num; exact hu.2⟩
    rw [hfl1]
    simp only [show (1 : ℕ) % 8 = 1 by decide, true_or, ↓reduceIte, one_mul]
    have h1u : (2 : ℝ) ^ (-(σ + 1)) ≤ u ^ (-(σ + 1)) :=
      Real.rpow_le_rpow_of_nonpos (by linarith [hu.1]) hu.2.le (by linarith)
    have h2u : (u + 4) ^ (-(σ + 1)) ≤ (5 : ℝ) ^ (-(σ + 1)) :=
      Real.rpow_le_rpow_of_nonpos (by norm_num) (by linarith [hu.1]) (by linarith)
    linarith
  have hconst_pos : 0 < (2 : ℝ) ^ (-(σ + 1)) - (5 : ℝ) ^ (-(σ + 1)) := by
    have hlt : (5 : ℝ) ^ (-(σ + 1)) < (2 : ℝ) ^ (-(σ + 1)) :=
      Real.rpow_lt_rpow_of_neg (by norm_num) (by norm_num) (by linarith)
    linarith
  have hpos12 : 0 < ∫ u in Ioo (1 : ℝ) 2, hdiff u := by
    have hconst_int : IntegrableOn (fun _ : ℝ => (2 : ℝ) ^ (-(σ + 1)) - (5 : ℝ) ^ (-(σ + 1)))
        (Ioo (1 : ℝ) 2) := integrableOn_const (by simp)
    have hle := setIntegral_mono_on hconst_int (hhdiff_int.mono_set hIoo_sub) measurableSet_Ioo hlow
    have hval : (∫ _u in Ioo (1 : ℝ) 2, ((2 : ℝ) ^ (-(σ + 1)) - (5 : ℝ) ^ (-(σ + 1)))) =
        (2 : ℝ) ^ (-(σ + 1)) - (5 : ℝ) ^ (-(σ + 1)) := by
      simp
      ring
    rw [hval] at hle
    exact lt_of_lt_of_le hconst_pos hle
  have hint_pos : 0 < ∫ t in Ioi (1 : ℝ),
      (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, χ (k : ZMod 8)).re * t ^ (-(σ + 1)) := by
    rw [hsplit_int, hgm_Ioi5, hgm_shift, ← integral_sub hgp_int hgm_shift_int]
    exact lt_of_lt_of_le hpos12 h12
  exact mul_pos hσ hint_pos

/-- Non-vanishing of `L(σ, χ_{8,+})` for every real `σ > 0`. -/
theorem LFunction_ne_zero_mod8_even
    (χ : DirichletCharacter ℂ 8) (hne : χ ≠ 1)
    (h3 : χ (3 : ZMod 8) = -1) (h5 : χ (5 : ZMod 8) = -1)
    {σ : ℝ} (hσ : 0 < σ) :
    χ.LFunction (σ : ℂ) ≠ 0 := by
  intro hzero
  have hpos := LFunction_re_pos_mod8_even χ hne h3 h5 hσ
  rw [hzero, Complex.zero_re] at hpos
  exact lt_irrefl 0 hpos

/-- No real-valued primitive Dirichlet character exists of conductor `16`:
every quadratic character mod `16` satisfies `χ(9) = χ(3)² = 1` and thus factors through `8`. -/
theorem no_real_primitive_mod_16 (χ : DirichletCharacter ℂ 16)
    (hquad : ∀ x : ZMod 16, χ x = 0 ∨ χ x = 1 ∨ χ x = -1) :
    ¬ χ.IsPrimitive := by
  intro hprim
  have h8 : χ.FactorsThrough 8 := by
    refine (DirichletCharacter.factorsThrough_iff_ker_unitsMap (χ := χ) (by decide : 8 ∣ 16)).mpr ?_
    intro u hu
    have hmap : ZMod.castHom (by decide : 8 ∣ 16) (ZMod 8) (u : ZMod 16) = 1 := by
      simpa [ZMod.unitsMap_def] using congrArg Units.val hu
    have hval : (u : ZMod 16).val < 16 := ZMod.val_lt _
    have hcast : ((u : ZMod 16).val : ZMod 16) = (u : ZMod 16) := ZMod.natCast_zmod_val _
    have hmod8 : (u : ZMod 16).val % 8 = 1 := by
      have hval8 : ((u : ZMod 16).val : ZMod 8) = 1 := by
        have h1 := congrArg (ZMod.castHom (by decide : 8 ∣ 16) (ZMod 8)) hcast
        rw [map_natCast] at h1
        exact h1.trans hmap
      rw [← ZMod.val_natCast (n := 8), hval8]
      decide
    have hcases : (u : ZMod 16) = 1 ∨ (u : ZMod 16) = 9 := by
      have hv : (u : ZMod 16).val = 1 ∨ (u : ZMod 16).val = 9 := by omega
      rcases hv with hv1 | hv9
      · left; rw [← hcast, hv1]; rfl
      · right; rw [← hcast, hv9]; rfl
    change (MulChar.toUnitHom χ u) = 1
    apply Units.ext
    change χ (u : ZMod 16) = 1
    rcases hcases with hu1 | hu9
    · rw [hu1, map_one]
    · rw [hu9]
      have h9 : (9 : ZMod 16) = (3 : ZMod 16) * (3 : ZMod 16) := by decide
      rw [h9, map_mul]
      have h3u : IsUnit (3 : ZMod 16) := (ZMod.isUnit_iff_coprime 3 16).mpr (by decide)
      have h3ne : χ (3 : ZMod 16) ≠ 0 := by
        have hn := χ.unit_norm_eq_one h3u.unit
        intro hz
        rw [h3u.unit_spec, hz, norm_zero] at hn
        norm_num at hn
      rcases hquad (3 : ZMod 16) with h0 | h1 | hm1
      · exact absurd h0 h3ne
      · rw [h1, mul_one]
      · rw [hm1]; ring
  have hle : χ.conductor ≤ 8 := Nat.sInf_le h8
  rw [DirichletCharacter.isPrimitive_def] at hprim
  omega

/-- Complete no-Siegel-zero verification for all real primitive Dirichlet characters
of conductors `d ∈ {4, 7, 8, 16}`: `L(σ, χ) ≠ 0` for every real `σ > 0`. -/
theorem no_real_zero_for_real_primitive_mod_4_7_8_16
    {d : ℕ} [NeZero d] (hd : d = 4 ∨ d = 7 ∨ d = 8 ∨ d = 16)
    (χ : DirichletCharacter ℂ d) (hprim : χ.IsPrimitive)
    (hquad : ∀ x : ZMod d, χ x = 0 ∨ χ x = 1 ∨ χ x = -1)
    {σ : ℝ} (hσ : 0 < σ) :
    χ.LFunction (σ : ℂ) ≠ 0 := by
  rcases hd with rfl | rfl | rfl | rfl
  · -- d = 4
    have hne : χ ≠ 1 := by
      intro h1
      rw [h1, DirichletCharacter.isPrimitive_def, DirichletCharacter.conductor_one] at hprim
      norm_num at hprim
    have h1 : χ (1 : ZMod 4) = 1 := map_one χ
    have h2 : χ (2 : ZMod 4) = 0 := χ.map_nonunit (by decide : ¬ IsUnit (2 : ZMod 4))
    have h3 : χ (3 : ZMod 4) = -1 := by
      have h3u : IsUnit (3 : ZMod 4) := (ZMod.isUnit_iff_coprime 3 4).mpr (by decide)
      have h3ne : χ (3 : ZMod 4) ≠ 0 := by
        have hn := χ.unit_norm_eq_one h3u.unit
        intro hz; rw [h3u.unit_spec, hz, norm_zero] at hn; norm_num at hn
      rcases hquad (3 : ZMod 4) with h0' | h1' | hm1
      · exact absurd h0' h3ne
      · exfalso
        apply hne
        ext u
        have hlt : (u : ZMod 4).val < 4 := ZMod.val_lt _
        have hcast : ((u : ZMod 4).val : ZMod 4) = (u : ZMod 4) := ZMod.natCast_zmod_val _
        have hu : IsUnit (u : ZMod 4) := u.isUnit
        rw [MulChar.one_apply hu, ← hcast]
        interval_cases hv : (u : ZMod 4).val
        · exfalso; rw [← hcast] at hu; exact (by decide : ¬ IsUnit (0 : ZMod 4)) hu
        · exact h1
        · exfalso; rw [← hcast] at hu; exact (by decide : ¬ IsUnit (2 : ZMod 4)) hu
        · exact h1'
      · exact hm1
    apply LFunction_ne_zero_of_nonneg_partial_sums χ hne _ hσ
    intro N
    rw [char_partial_sum_mod χ hne N]
    have hlt : N % 4 < 4 := Nat.mod_lt N (by decide)
    interval_cases hr : (N % 4)
    · simp
    · simp [h1]
    · rw [show Finset.Icc (1 : ℕ) 2 = {1, 2} by decide]; simp [h1, h2]
    · rw [show Finset.Icc (1 : ℕ) 3 = {1, 2, 3} by decide]; simp [h1, h2, h3]
  · -- d = 7
    have hne : χ ≠ 1 := by
      intro h1
      rw [h1, DirichletCharacter.isPrimitive_def, DirichletCharacter.conductor_one] at hprim
      norm_num at hprim
    have h1 : χ (1 : ZMod 7) = 1 := map_one χ
    have h3 : χ (3 : ZMod 7) = -1 := by
      have h3u : IsUnit (3 : ZMod 7) := (ZMod.isUnit_iff_coprime 3 7).mpr (by decide)
      have h3ne : χ (3 : ZMod 7) ≠ 0 := by
        have hn := χ.unit_norm_eq_one h3u.unit
        intro hz; rw [h3u.unit_spec, hz, norm_zero] at hn; norm_num at hn
      rcases hquad (3 : ZMod 7) with h0' | h1' | hm1
      · exact absurd h0' h3ne
      · exfalso
        have h2' : χ (2 : ZMod 7) = 1 := by
          rw [show (2 : ZMod 7) = (3 : ZMod 7) * (3 : ZMod 7) by decide, map_mul, h1', mul_one]
        have h6' : χ (6 : ZMod 7) = 1 := by
          rw [show (6 : ZMod 7) = (2 : ZMod 7) * (3 : ZMod 7) by decide, map_mul, h2', h1', mul_one]
        have h4' : χ (4 : ZMod 7) = 1 := by
          rw [show (4 : ZMod 7) = (6 : ZMod 7) * (3 : ZMod 7) by decide, map_mul, h6', h1', mul_one]
        have h5' : χ (5 : ZMod 7) = 1 := by
          rw [show (5 : ZMod 7) = (4 : ZMod 7) * (3 : ZMod 7) by decide, map_mul, h4', h1', mul_one]
        apply hne
        ext u
        have hlt : (u : ZMod 7).val < 7 := ZMod.val_lt _
        have hcast : ((u : ZMod 7).val : ZMod 7) = (u : ZMod 7) := ZMod.natCast_zmod_val _
        have hu : IsUnit (u : ZMod 7) := u.isUnit
        rw [MulChar.one_apply hu, ← hcast]
        interval_cases hv : (u : ZMod 7).val
        · exfalso; rw [← hcast] at hu; exact (by decide : ¬ IsUnit (0 : ZMod 7)) hu
        · exact h1
        · exact h2'
        · exact h1'
        · exact h4'
        · exact h5'
        · exact h6'
      · exact hm1
    have h2 : χ (2 : ZMod 7) = 1 := by
      rw [show (2 : ZMod 7) = (3 : ZMod 7) * (3 : ZMod 7) by decide, map_mul, h3]; ring
    have h6 : χ (6 : ZMod 7) = -1 := by
      rw [show (6 : ZMod 7) = (2 : ZMod 7) * (3 : ZMod 7) by decide, map_mul, h2, h3]; ring
    have h4 : χ (4 : ZMod 7) = 1 := by
      rw [show (4 : ZMod 7) = (6 : ZMod 7) * (3 : ZMod 7) by decide, map_mul, h6, h3]; ring
    have h5 : χ (5 : ZMod 7) = -1 := by
      rw [show (5 : ZMod 7) = (4 : ZMod 7) * (3 : ZMod 7) by decide, map_mul, h4, h3]; ring
    apply LFunction_ne_zero_of_nonneg_partial_sums χ hne _ hσ
    intro N
    rw [char_partial_sum_mod χ hne N]
    have hlt : N % 7 < 7 := Nat.mod_lt N (by decide)
    interval_cases hr : (N % 7)
    · simp
    · simp [h1]
    · rw [show Finset.Icc (1 : ℕ) 2 = {1, 2} by decide]; simp [h1, h2]
    · rw [show Finset.Icc (1 : ℕ) 3 = {1, 2, 3} by decide]; simp [h1, h2, h3]
    · rw [show Finset.Icc (1 : ℕ) 4 = {1, 2, 3, 4} by decide]; simp [h1, h2, h3, h4]
    · rw [show Finset.Icc (1 : ℕ) 5 = {1, 2, 3, 4, 5} by decide]; simp [h1, h2, h3, h4, h5]
    · rw [show Finset.Icc (1 : ℕ) 6 = {1, 2, 3, 4, 5, 6} by decide]; simp [h1, h2, h3, h4, h5, h6]
  · -- d = 8
    have hne : χ ≠ 1 := by
      intro h1
      rw [h1, DirichletCharacter.isPrimitive_def, DirichletCharacter.conductor_one] at hprim
      norm_num at hprim
    have h1 : χ (1 : ZMod 8) = 1 := map_one χ
    have h2 : χ (2 : ZMod 8) = 0 := χ.map_nonunit (by decide : ¬ IsUnit (2 : ZMod 8))
    have h4 : χ (4 : ZMod 8) = 0 := χ.map_nonunit (by decide : ¬ IsUnit (4 : ZMod 8))
    have h6 : χ (6 : ZMod 8) = 0 := χ.map_nonunit (by decide : ¬ IsUnit (6 : ZMod 8))
    have h5 : χ (5 : ZMod 8) = -1 := by
      have h5u : IsUnit (5 : ZMod 8) := (ZMod.isUnit_iff_coprime 5 8).mpr (by decide)
      have h5ne : χ (5 : ZMod 8) ≠ 0 := by
        have hn := χ.unit_norm_eq_one h5u.unit
        intro hz; rw [h5u.unit_spec, hz, norm_zero] at hn; norm_num at hn
      rcases hquad (5 : ZMod 8) with h0' | h1' | hm1
      · exact absurd h0' h5ne
      · exfalso
        have h4fac : χ.FactorsThrough 4 := by
          refine (DirichletCharacter.factorsThrough_iff_ker_unitsMap (χ := χ) (by decide : 4 ∣ 8)).mpr ?_
          intro u hu
          have hmap : ZMod.castHom (by decide : 4 ∣ 8) (ZMod 4) (u : ZMod 8) = 1 := by
            simpa [ZMod.unitsMap_def] using congrArg Units.val hu
          have hval : (u : ZMod 8).val < 8 := ZMod.val_lt _
          have hcast : ((u : ZMod 8).val : ZMod 8) = (u : ZMod 8) := ZMod.natCast_zmod_val _
          have hmod4 : (u : ZMod 8).val % 4 = 1 := by
            have hval4 : ((u : ZMod 8).val : ZMod 4) = 1 := by
              have h1c := congrArg (ZMod.castHom (by decide : 4 ∣ 8) (ZMod 4)) hcast
              rw [map_natCast] at h1c
              exact h1c.trans hmap
            rw [← ZMod.val_natCast (n := 4), hval4]
            decide
          have hv : (u : ZMod 8).val = 1 ∨ (u : ZMod 8).val = 5 := by omega
          change (MulChar.toUnitHom χ u) = 1
          apply Units.ext
          change χ (u : ZMod 8) = 1
          rcases hv with hv1 | hv5
          · rw [← hcast, hv1]; exact h1
          · rw [← hcast, hv5]; exact h1'
        have hle : χ.conductor ≤ 4 := Nat.sInf_le h4fac
        rw [DirichletCharacter.isPrimitive_def] at hprim
        omega
      · exact hm1
    have h3u : IsUnit (3 : ZMod 8) := (ZMod.isUnit_iff_coprime 3 8).mpr (by decide)
    have h3ne : χ (3 : ZMod 8) ≠ 0 := by
      have hn := χ.unit_norm_eq_one h3u.unit
      intro hz; rw [h3u.unit_spec, hz, norm_zero] at hn; norm_num at hn
    rcases hquad (3 : ZMod 8) with h30 | h3p | h3m
    · exact absurd h30 h3ne
    · -- χ_{8,-}: 1, 0, 1, 0, -1, 0, -1, 0
      have h7 : χ (7 : ZMod 8) = -1 := by
        rw [show (7 : ZMod 8) = (3 : ZMod 8) * (5 : ZMod 8) by decide, map_mul, h3p, h5]; ring
      apply LFunction_ne_zero_of_nonneg_partial_sums χ hne _ hσ
      intro N
      rw [char_partial_sum_mod χ hne N]
      have hlt : N % 8 < 8 := Nat.mod_lt N (by decide)
      interval_cases hr : (N % 8)
      · simp
      · simp [h1]
      · rw [show Finset.Icc (1 : ℕ) 2 = {1, 2} by decide]; simp [h1, h2]
      · rw [show Finset.Icc (1 : ℕ) 3 = {1, 2, 3} by decide]; simp [h1, h2, h3p]
      · rw [show Finset.Icc (1 : ℕ) 4 = {1, 2, 3, 4} by decide]; simp [h1, h2, h3p, h4]
      · rw [show Finset.Icc (1 : ℕ) 5 = {1, 2, 3, 4, 5} by decide]; simp [h1, h2, h3p, h4, h5]
      · rw [show Finset.Icc (1 : ℕ) 6 = {1, 2, 3, 4, 5, 6} by decide]; simp [h1, h2, h3p, h4, h5, h6]
      · rw [show Finset.Icc (1 : ℕ) 7 = {1, 2, 3, 4, 5, 6, 7} by decide]; simp [h1, h2, h3p, h4, h5, h6, h7]
    · -- χ_{8,+}: 1, 0, -1, 0, -1, 0, 1, 0
      exact LFunction_ne_zero_mod8_even χ hne h3m h5 hσ
  · -- d = 16
    exact absurd hprim (no_real_primitive_mod_16 χ hquad)

end GoldbachCircleToolkit.DirichletLRealNonvanishing
