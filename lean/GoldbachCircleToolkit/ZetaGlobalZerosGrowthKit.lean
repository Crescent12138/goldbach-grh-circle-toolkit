/-
Copyright (c) 2026 waw129420-tech. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

GoldbachCircleToolkit.ZetaGlobalZerosGrowthKit: 临界带全非平凡零点对称性、全局正则乘积 P_all(s)、ξ(s) 与 P_all(s) 的无条件 3/2 阶增长界及 -ζ'/ζ 代数桥接
-/
import GoldbachCircleToolkit.ZetaCriticalLineHadamardKit

open Complex Metric Finset Filter Topology

namespace ZetaZeroDensityFoundation

/-!
## Part 8: Full Critical-Strip Non-Trivial Zeros & Global Hadamard Canonical Product (Unconditional)

We lift Parts 5–7 from the upper critical line (`Re s = 1/2, Im s ≥ 4`) to **ALL non-trivial zeros**
of `riemannZeta` in the entire critical strip `0 < Re ρ < 1`, unconditionally:
1. `stripZerosIn_finite`: finiteness of non-trivial zeros in every horizontal strip `a ≤ Im ρ ≤ b`;
2. `nontrivialZetaZero_symm_conj`, `nontrivialZetaZero_symm_one_sub`,
   `nontrivialZetaZero_symm_one_sub_conj`: conjugation and functional-equation symmetries of
   non-trivial zeros;
3. `riemann_von_mangoldt_strip_local_unconditional`: unconditional full-strip local zero count
   `#(stripZerosFinset T (T + 1)) ≤ 2 * Real.log (132 * T) / Real.log (31 / 30)` for all `T ≥ 4`
   (using `1 - conj ρ` reflection to map the left half `(0, 1/2)` into the right half `[1/2, 1)`,
   which sits inside the exact Jensen disk `closedBall (2 + I * T) (15 / 8)`!);
4. `summable_nontrivialZetaZeros_inv_norm_sq`: unconditional convergence of `∑' ρ, ‖ρ‖⁻²` over
   ALL non-trivial zeros `ρ` of `riemannZeta`;
5. `multipliable_hadamardProduct_allZeros`, `differentiable_hadamardProduct_allZeros`,
   `hadamardProduct_allZeros_eq_zero_iff`, `hadamardProduct_allZeros_logDeriv`,
   `summable_hadamard_partial_fraction_allZeros`: full unconditional Weierstrass–Hadamard
   canonical product `P_all(s) = ∏' ρ, E₁(s / ρ)` over all non-trivial zeros (entire, exact zero
   locus, exact logarithmic derivative);
6. `riemannXi_eq_zero_iff_hadamardProduct_allZeros_eq_zero`: **global zero-matching theorem** on
   all of `ℂ`: `riemannXi s = 0 ↔ hadamardProductAllZeros s = 0` for EVERY `s : ℂ`!
-/

/-- The subtype of ALL non-trivial zeros of `riemannZeta` in the open critical strip `0 < Re ρ < 1`. -/
abbrev NontrivialZetaZero : Type :=
  {ρ : ℂ // 0 < ρ.re ∧ ρ.re < 1 ∧ riemannZeta ρ = 0}

/-- All non-trivial zeros of `riemannZeta` with imaginary part in `[a, b]`. -/
def stripZerosIn (a b : ℝ) : Set ℂ :=
  {z : ℂ | 0 < z.re ∧ z.re < 1 ∧ a ≤ z.im ∧ z.im ≤ b ∧ riemannZeta z = 0}

/-- Right-half critical-strip zeros (`1/2 ≤ Re z < 1`, `a ≤ Im z ≤ b`). -/
def rightStripZerosIn (a b : ℝ) : Set ℂ :=
  {z : ℂ | 1 / 2 ≤ z.re ∧ z.re < 1 ∧ a ≤ z.im ∧ z.im ≤ b ∧ riemannZeta z = 0}

/-- **Finiteness of Non-Trivial Zeros in Every Horizontal Strip `[a, b]`**. -/
theorem stripZerosIn_finite (a b : ℝ) : (stripZerosIn a b).Finite := by
  let ψ : ℝ × ℝ → ℂ := fun p => (p.1 : ℂ) + Complex.I * (p.2 : ℂ)
  have hψ_cont : Continuous ψ :=
    (Complex.continuous_ofReal.comp continuous_fst).add
      (continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd))
  have hcomp : IsCompact (ψ '' (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc a b)) :=
    (isCompact_Icc.prod isCompact_Icc).image hψ_cont
  have hfin : ((ψ '' (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc a b)) ∩ riemannZetaZeros).Finite :=
    hcomp.inter_riemannZetaZeros_finite
  refine hfin.subset fun z hz => ?_
  refine ⟨⟨(z.re, z.im), ⟨⟨le_of_lt hz.1, le_of_lt hz.2.1⟩, ⟨hz.2.2.1, hz.2.2.2.1⟩⟩, ?_⟩, hz.2.2.2.2⟩
  apply Complex.ext <;> simp [ψ]

/-- Finite set of non-trivial zeros of `riemannZeta` with `Im z ∈ [a, b]`. -/
noncomputable def stripZerosFinset (a b : ℝ) : Finset ℂ :=
  (stripZerosIn_finite a b).toFinset

/-- Finite set of right-half critical-strip zeros with `Im z ∈ [a, b]`. -/
noncomputable def rightStripZerosFinset (a b : ℝ) : Finset ℂ :=
  ((stripZerosIn_finite a b).subset (t := rightStripZerosIn a b) fun _ hz =>
    ⟨by linarith [hz.1], hz.2.1, hz.2.2.1, hz.2.2.2.1, hz.2.2.2.2⟩).toFinset

/-- Complex conjugation preserves non-trivial zeros of `riemannZeta`. -/
theorem nontrivialZetaZero_symm_conj {ρ : ℂ} (h0 : 0 < ρ.re) (h1 : ρ.re < 1)
    (hz : riemannZeta ρ = 0) :
    0 < (starRingEnd ℂ ρ).re ∧ (starRingEnd ℂ ρ).re < 1 ∧
      riemannZeta (starRingEnd ℂ ρ) = 0 := by
  refine ⟨by simpa using h0, by simpa using h1, ?_⟩
  rw [riemannZeta_conj, hz, map_zero]

/-- Functional equation symmetry `ρ ↦ 1 - ρ` preserves non-trivial zeros of `riemannZeta`. -/
theorem nontrivialZetaZero_symm_one_sub {ρ : ℂ} (h0 : 0 < ρ.re) (h1 : ρ.re < 1)
    (hz : riemannZeta ρ = 0) :
    0 < (1 - ρ).re ∧ (1 - ρ).re < 1 ∧ riemannZeta (1 - ρ) = 0 := by
  have hre0 : 0 < (1 - ρ).re := by simp; linarith
  have hre1 : (1 - ρ).re < 1 := by simp; linarith
  refine ⟨hre0, hre1, ?_⟩
  rw [← riemannXi_zero_iff_riemannZeta_zero hre0 hre1, riemannXi_one_sub,
    riemannXi_zero_iff_riemannZeta_zero h0 h1]
  exact hz

/-- Reflection `ρ ↦ 1 - conj ρ` preserves non-trivial zeros and preserves imaginary part. -/
theorem nontrivialZetaZero_symm_one_sub_conj {ρ : ℂ} (h0 : 0 < ρ.re) (h1 : ρ.re < 1)
    (hz : riemannZeta ρ = 0) :
    0 < (1 - starRingEnd ℂ ρ).re ∧ (1 - starRingEnd ℂ ρ).re < 1 ∧
      (1 - starRingEnd ℂ ρ).im = ρ.im ∧ riemannZeta (1 - starRingEnd ℂ ρ) = 0 := by
  have hc := nontrivialZetaZero_symm_conj h0 h1 hz
  have hs := nontrivialZetaZero_symm_one_sub hc.1 hc.2.1 hc.2.2
  exact ⟨hs.1, hs.2.1, by simp, hs.2.2⟩

/-- Right-half critical-strip zero count bound on `[T, T + 1]` for all `T ≥ 4` (unconditional). -/
private lemma rightStripZeros_card_le_unconditional {T : ℝ} (hT : 4 ≤ T) :
    ((rightStripZerosFinset T (T + 1)).card : ℝ) ≤
      Real.log (132 * T) / Real.log (31 / 30) := by
  let c : ℂ := (2 : ℂ) + Complex.I * (T : ℂ)
  let B : Set ℂ := closedBall c (15 / 8)
  let D : Function.locallyFinsuppWithin B ℤ := MeromorphicOn.divisor riemannZeta B
  have han3 : AnalyticOnNhd ℂ riemannZeta (closedBall c 3) :=
    riemannZeta_analyticOnNhd_jensen_ball hT
  have hanR : AnalyticOnNhd ℂ riemannZeta (closedBall c |(31 / 16 : ℝ)|) := by
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 31 / 16)]
    exact han3.mono (closedBall_subset_closedBall (by norm_num))
  have hanB : AnalyticOnNhd ℂ riemannZeta B :=
    han3.mono (closedBall_subset_closedBall (by norm_num))
  have hne : riemannZeta c ≠ 0 := riemannZeta_ne_zero_re_two T
  have hM : (1 : ℝ) ≤ 33 * T := by linarith
  have hjensen := hanR.sum_divisor_le (r := (15 / 8 : ℝ)) (R := (31 / 16 : ℝ)) (M := 33 * T)
    (by norm_num) (by norm_num) hM hne
    (fun z hz => by
      have hz' : z ∈ sphere c (31 / 16) := by
        simpa [abs_of_pos (by norm_num : (0 : ℝ) < 31 / 16)] using hz
      exact riemannZeta_norm_le_on_jensen_sphere hT hz')
  have h14 : (1 / 4 : ℝ) ≤ ‖riemannZeta c‖ := riemannZeta_norm_ge_quarter_re_two T
  have hratio_eq : (31 / 16 : ℝ) / (15 / 8 : ℝ) = 31 / 30 := by norm_num
  have hlog31_pos : 0 < Real.log (31 / 30 : ℝ) := Real.log_pos (by norm_num)
  have hlog_le : Real.log (33 * T / ‖riemannZeta c‖) ≤ Real.log (132 * T) := by
    apply Real.log_le_log (div_pos (by linarith) (by linarith))
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  have hjensen' : ((∑ᶠ u, D u : ℤ) : ℝ) ≤ Real.log (132 * T) / Real.log (31 / 30) := by
    rw [hratio_eq, abs_of_pos (by norm_num : (0 : ℝ) < 15 / 8)] at hjensen
    exact le_trans hjensen (div_le_div_of_nonneg_right hlog_le (le_of_lt hlog31_pos))
  have hD_nonneg : ∀ u, 0 ≤ D u := by
    intro u
    by_cases hu : u ∈ B
    · change 0 ≤ (MeromorphicOn.divisor riemannZeta B) u
      rw [MeromorphicOn.AnalyticOnNhd.divisor_apply hanB hu]
      cases analyticOrderAt riemannZeta u <;> simp
    · rw [D.apply_eq_zero_of_notMem hu]
  -- Every right-half strip zero z ∈ [1/2, 1) × [T, T+1] lies in closedBall c (15/8) and has D z ≥ 1
  have hD_ge_one : ∀ z ∈ rightStripZerosFinset T (T + 1), (1 : ℤ) ≤ D z := by
    intro z hz
    have hmem : 1 / 2 ≤ z.re ∧ z.re < 1 ∧ T ≤ z.im ∧ z.im ≤ T + 1 ∧ riemannZeta z = 0 := by
      simpa [rightStripZerosFinset, rightStripZerosIn] using hz
    have hzB : z ∈ B := by
      rw [Metric.mem_closedBall, dist_eq_norm]
      have hsq : ‖z - c‖ ^ 2 ≤ (15 / 8 : ℝ) ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        have hre : (z - c).re = z.re - 2 := by simp [c]
        have him : (z - c).im = z.im - T := by simp [c]
        rw [hre, him]
        nlinarith [hmem.1, hmem.2.1, hmem.2.2.1, hmem.2.2.2.1]
      nlinarith [norm_nonneg (z - c)]
    change (1 : ℤ) ≤ (MeromorphicOn.divisor riemannZeta B) z
    rw [MeromorphicOn.AnalyticOnNhd.divisor_apply hanB hzB]
    have han_pt : AnalyticAt ℂ riemannZeta z := hanB z hzB
    have hnot_zero : ¬ riemannZeta =ᶠ[𝓝 z] 0 := by
      intro hzero
      have hconn : IsConnected (({1}ᶜ : Set ℂ)) := isConnected_compl_singleton_of_one_lt_rank (by simp) 1
      have hdiff_compl : DifferentiableOn ℂ riemannZeta ({1}ᶜ : Set ℂ) :=
        fun w hw => (differentiableAt_riemannZeta (Set.mem_compl_singleton_iff.mp hw)).differentiableWithinAt
      have han_compl : AnalyticOnNhd ℂ riemannZeta ({1}ᶜ : Set ℂ) :=
        fun w hw => hdiff_compl.analyticAt (isOpen_compl_singleton.mem_nhds hw)
      have hz_ne1 : z ≠ 1 := by
        intro h1; have hre := congrArg Complex.re h1; simp at hre; linarith [hmem.2.1]
      have heq0 : Set.EqOn riemannZeta 0 ({1}ᶜ : Set ℂ) :=
        han_compl.eqOn_zero_of_preconnected_of_eventuallyEq_zero hconn.isPreconnected hz_ne1 hzero
      have hc_ne1 : c ∈ ({1}ᶜ : Set ℂ) := by
        intro h1; have hre := congrArg Complex.re h1; simp [c] at hre
      exact hne (heq0 hc_ne1)
    have hord_ne_top : analyticOrderAt riemannZeta z ≠ ⊤ :=
      analyticOrderAt_eq_top.not.mpr hnot_zero
    have hord_ne_zero : analyticOrderAt riemannZeta z ≠ 0 := by
      intro h0; exact ((han_pt.analyticOrderAt_eq_zero).mp h0) hmem.2.2.2.2
    cases h : analyticOrderAt riemannZeta z with
    | top => exact absurd h hord_ne_top
    | coe n =>
      simp only [ENat.map_natCast, WithTop.untop₀_coe]
      by_contra hlt
      have hn0 : n = 0 := by omega
      subst hn0
      exact hord_ne_zero h
  have hsupp_fin : (Function.support (D : ℂ → ℤ)).Finite :=
    D.finiteSupport (isCompact_closedBall c (15 / 8))
  have hS_le_finsum : ((rightStripZerosFinset T (T + 1)).card : ℤ) ≤ ∑ᶠ u, D u := by
    have hsub : (rightStripZerosFinset T (T + 1) : Set ℂ) ⊆ Function.support (D : ℂ → ℤ) :=
      fun z hz => ne_of_gt (lt_of_lt_of_le zero_lt_one (hD_ge_one z hz))
    have h1 : ((rightStripZerosFinset T (T + 1)).card : ℤ) ≤
        ∑ u ∈ rightStripZerosFinset T (T + 1), D u := by
      calc ((rightStripZerosFinset T (T + 1)).card : ℤ)
          = ∑ _u ∈ rightStripZerosFinset T (T + 1), (1 : ℤ) := by simp
        _ ≤ ∑ u ∈ rightStripZerosFinset T (T + 1), D u := Finset.sum_le_sum hD_ge_one
    have h2 : ∑ u ∈ rightStripZerosFinset T (T + 1), D u ≤ ∑ u ∈ hsupp_fin.toFinset, D u :=
      Finset.sum_le_sum_of_subset_of_nonneg (fun z hz => hsupp_fin.mem_toFinset.mpr (hsub hz))
        (fun u _ _ => hD_nonneg u)
    have h3 : ∑ u ∈ hsupp_fin.toFinset, D u = ∑ᶠ u, D u :=
      (finsum_eq_sum_of_support_subset _ fun u hu => hsupp_fin.mem_toFinset.mpr hu).symm
    omega
  have hcard_le_real : ((rightStripZerosFinset T (T + 1)).card : ℝ) ≤ ((∑ᶠ u, D u : ℤ) : ℝ) := by
    exact_mod_cast hS_le_finsum
  exact le_trans hcard_le_real hjensen'

/-- **UNCONDITIONAL Full Critical-Strip Local Riemann–von Mangoldt Theorem**:
    For every `T ≥ 4`, the number of ALL non-trivial zeros of `riemannZeta` in the full
    unit critical strip `(0, 1) × [T, T + 1]` satisfies
      `#(stripZerosFinset T (T + 1)) ≤ 2 * Real.log (132 * T) / Real.log (31 / 30)`. -/
theorem riemann_von_mangoldt_strip_local_unconditional {T : ℝ} (hT : 4 ≤ T) :
    ((stripZerosFinset T (T + 1)).card : ℝ) ≤
      2 * Real.log (132 * T) / Real.log (31 / 30) := by
  classical
  let L : Finset ℂ := (stripZerosFinset T (T + 1)).filter (fun z => z.re < 1 / 2)
  let R : Finset ℂ := (stripZerosFinset T (T + 1)).filter (fun z => ¬ z.re < 1 / 2)
  have hsplit : (stripZerosFinset T (T + 1)).card = L.card + R.card := by
    simpa [L, R] using (Finset.card_filter_add_card_filter_not
      (s := stripZerosFinset T (T + 1)) (p := fun z : ℂ => z.re < 1 / 2)).symm
  have hR_sub : R ⊆ rightStripZerosFinset T (T + 1) := by
    intro z hz
    simp only [R, Finset.mem_filter, stripZerosFinset, Set.Finite.mem_toFinset, stripZerosIn,
      Set.mem_ofPred_eq, not_lt] at hz
    simp only [rightStripZerosFinset, Set.Finite.mem_toFinset, rightStripZerosIn, Set.mem_ofPred_eq]
    exact ⟨hz.2, hz.1.2.1, hz.1.2.2.1, hz.1.2.2.2.1, hz.1.2.2.2.2⟩
  have hL_le : L.card ≤ (rightStripZerosFinset T (T + 1)).card := by
    let g : ℂ → ℂ := fun z => 1 - starRingEnd ℂ z
    have hg_inj : Function.Injective g := by
      intro z₁ z₂ h
      have h1 : starRingEnd ℂ z₁ = starRingEnd ℂ z₂ := sub_right_inj.mp h
      exact (starRingEnd ℂ).injective h1
    have hg_sub : L.image g ⊆ rightStripZerosFinset T (T + 1) := by
      intro w hw
      rcases Finset.mem_image.mp hw with ⟨z, hz, rfl⟩
      simp only [L, Finset.mem_filter, stripZerosFinset, Set.Finite.mem_toFinset, stripZerosIn,
        Set.mem_ofPred_eq] at hz
      have hsym := nontrivialZetaZero_symm_one_sub_conj hz.1.1 hz.1.2.1 hz.1.2.2.2.2
      simp only [rightStripZerosFinset, Set.Finite.mem_toFinset, rightStripZerosIn, Set.mem_ofPred_eq]
      refine ⟨?_, hsym.2.1, by rw [hsym.2.2.1]; exact hz.1.2.2.1,
        by rw [hsym.2.2.1]; exact hz.1.2.2.2.1, hsym.2.2.2⟩
      have : (g z).re = 1 - z.re := by simp [g]
      linarith [hz.2]
    rw [← Finset.card_image_of_injective L hg_inj]
    exact Finset.card_le_card hg_sub
  have hR_le : R.card ≤ (rightStripZerosFinset T (T + 1)).card := Finset.card_le_card hR_sub
  have hcard_le : ((stripZerosFinset T (T + 1)).card : ℝ) ≤
      2 * ((rightStripZerosFinset T (T + 1)).card : ℝ) := by
    have : (stripZerosFinset T (T + 1)).card ≤ 2 * (rightStripZerosFinset T (T + 1)).card := by omega
    exact_mod_cast this
  have hbound := rightStripZeros_card_le_unconditional hT
  linarith [show 2 * Real.log (132 * T) / Real.log (31 / 30) =
    2 * (Real.log (132 * T) / Real.log (31 / 30)) by ring]

/-- Auxiliary summability over the upper strip `4 ≤ Im ρ`. -/
private lemma summable_nontrivialUpper_inv_norm_sq :
    Summable (fun ρ : {ρ : NontrivialZetaZero // 4 ≤ ρ.1.im} => (‖ρ.1.1‖ ^ 2)⁻¹) := by
  let B : ℝ := ∑' k : ℕ,
    2 * (Real.log (132 * ((k + 4 : ℕ) : ℝ)) / (((k + 4 : ℕ) : ℝ) ^ 2 * Real.log (31 / 30)))
  have hmaj : Summable (fun k : ℕ =>
      2 * (Real.log (132 * ((k + 4 : ℕ) : ℝ)) / (((k + 4 : ℕ) : ℝ) ^ 2 * Real.log (31 / 30)))) :=
    summable_rvM_inv_sq_majorant.mul_left 2
  refine summable_of_sum_le (c := B) (fun _ => inv_nonneg.mpr (sq_nonneg _)) fun s => ?_
  let M : ℝ := s.sum (fun ρ => ρ.1.1.im)
  have hM_ge : ∀ ρ ∈ s, ρ.1.1.im ≤ M := fun ρ hρ =>
    Finset.single_le_sum (f := fun x : {ρ : NontrivialZetaZero // 4 ≤ ρ.1.im} => x.1.1.im)
      (fun a _ => by linarith [a.2]) hρ
  let N : ℕ := max 5 (Nat.ceil M + 1)
  have hρ_lt_N : ∀ ρ ∈ s, ρ.1.1.im < (N : ℝ) := by
    intro ρ hρ
    have h1 : ρ.1.1.im ≤ M := hM_ge ρ hρ
    have h2 : M ≤ (Nat.ceil M : ℝ) := Nat.le_ceil M
    have h3 : ((Nat.ceil M + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast le_max_right 5 (Nat.ceil M + 1)
    push_cast at h3
    linarith
  let S_c : Finset ℂ := s.image (fun ρ => ρ.1.1)
  have hsum_img : (∑ ρ ∈ s, (‖ρ.1.1‖ ^ 2)⁻¹) ≤ ∑ z ∈ S_c, (z.im ^ 2)⁻¹ := by
    have hinj : Set.InjOn (fun ρ : {ρ : NontrivialZetaZero // 4 ≤ ρ.1.im} => ρ.1.1) s := by
      intro a _ b _ h
      exact Subtype.ext (Subtype.ext h)
    rw [Finset.sum_image hinj]
    refine Finset.sum_le_sum fun ρ _ => ?_
    have him_pos : 0 < ρ.1.1.im ^ 2 := sq_pos_of_pos (by linarith [ρ.2])
    have hle : ρ.1.1.im ≤ ‖ρ.1.1‖ := by
      have h1 := Complex.abs_im_le_norm ρ.1.1
      rwa [abs_of_nonneg (by linarith [ρ.2])] at h1
    exact inv_anti₀ him_pos (by nlinarith [ρ.2])
  have hsub_union : S_c ⊆ (Finset.Ico 4 N).biUnion (fun k => stripZerosFinset (k : ℝ) ((k : ℝ) + 1)) := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨ρ, hρ, rfl⟩
    simp only [Finset.mem_biUnion, Finset.mem_Ico, stripZerosFinset, Set.Finite.mem_toFinset,
      stripZerosIn, Set.mem_ofPred_eq]
    let k : ℕ := Nat.floor ρ.1.1.im
    have hk4 : 4 ≤ k := Nat.le_floor (by exact_mod_cast ρ.2)
    have hkN : k < N := (Nat.floor_lt (by linarith [ρ.2])).mpr (hρ_lt_N ρ hρ)
    exact ⟨k, ⟨hk4, hkN⟩, ρ.1.2.1, ρ.1.2.2.1,
      Nat.floor_le (by linarith [ρ.2]), le_of_lt (Nat.lt_floor_add_one ρ.1.1.im), ρ.1.2.2.2⟩
  have hle_union :
      (∑ z ∈ S_c, (z.im ^ 2)⁻¹) ≤
      ∑ k ∈ Finset.Ico 4 N, ∑ z ∈ stripZerosFinset (k : ℝ) ((k : ℝ) + 1), (z.im ^ 2)⁻¹ := by
    calc (∑ z ∈ S_c, (z.im ^ 2)⁻¹)
        ≤ ∑ z ∈ (Finset.Ico 4 N).biUnion (fun k => stripZerosFinset (k : ℝ) ((k : ℝ) + 1)),
            (z.im ^ 2)⁻¹ :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub_union (fun _ _ _ => inv_nonneg.mpr (sq_nonneg _))
      _ ≤ ∑ k ∈ Finset.Ico 4 N, ∑ z ∈ stripZerosFinset (k : ℝ) ((k : ℝ) + 1), (z.im ^ 2)⁻¹ := by
          classical
          have hbi : ∀ (t : Finset ℕ),
              (∑ z ∈ t.biUnion (fun k => stripZerosFinset (k : ℝ) ((k : ℝ) + 1)), (z.im ^ 2)⁻¹) ≤
              ∑ k ∈ t, ∑ z ∈ stripZerosFinset (k : ℝ) ((k : ℝ) + 1), (z.im ^ 2)⁻¹ := by
            intro t
            refine Finset.induction_on t (by simp) ?_
            intro a u ha ih
            rw [Finset.biUnion_insert, Finset.sum_insert ha]
            have hunion := Finset.sum_union_inter
              (s₁ := stripZerosFinset (a : ℝ) ((a : ℝ) + 1))
              (s₂ := u.biUnion (fun k => stripZerosFinset (k : ℝ) ((k : ℝ) + 1)))
              (f := fun z : ℂ => (z.im ^ 2)⁻¹)
            have hinter : 0 ≤ ∑ z ∈ stripZerosFinset (a : ℝ) ((a : ℝ) + 1) ∩
                u.biUnion (fun k => stripZerosFinset (k : ℝ) ((k : ℝ) + 1)), (z.im ^ 2)⁻¹ :=
              Finset.sum_nonneg (fun _ _ => inv_nonneg.mpr (sq_nonneg _))
            linarith
          exact hbi (Finset.Ico 4 N)
  have hle_units :
      (∑ k ∈ Finset.Ico 4 N, ∑ z ∈ stripZerosFinset (k : ℝ) ((k : ℝ) + 1), (z.im ^ 2)⁻¹) ≤
      ∑ k ∈ Finset.Ico 4 N,
        2 * (Real.log (132 * (k : ℝ)) / ((k : ℝ) ^ 2 * Real.log (31 / 30))) := by
    refine Finset.sum_le_sum fun k hk => ?_
    have hk4 : 4 ≤ k := (Finset.mem_Ico.mp hk).1
    have hk4_r : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk4
    have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
    have hk2_pos : 0 < (k : ℝ) ^ 2 := sq_pos_of_pos hk_pos
    calc (∑ z ∈ stripZerosFinset (k : ℝ) ((k : ℝ) + 1), (z.im ^ 2)⁻¹)
        ≤ ∑ _z ∈ stripZerosFinset (k : ℝ) ((k : ℝ) + 1), ((k : ℝ) ^ 2)⁻¹ := by
          refine Finset.sum_le_sum fun z hz => ?_
          have hmem : (k : ℝ) ≤ z.im := by
            simp only [stripZerosFinset, Set.Finite.mem_toFinset, stripZerosIn,
              Set.mem_ofPred_eq] at hz
            exact hz.2.2.1
          exact inv_anti₀ hk2_pos (by nlinarith)
      _ = ((stripZerosFinset (k : ℝ) ((k : ℝ) + 1)).card : ℝ) * ((k : ℝ) ^ 2)⁻¹ := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 * Real.log (132 * (k : ℝ)) / Real.log (31 / 30)) * ((k : ℝ) ^ 2)⁻¹ :=
          mul_le_mul_of_nonneg_right (riemann_von_mangoldt_strip_local_unconditional hk4_r)
            (inv_nonneg.mpr (le_of_lt hk2_pos))
      _ = 2 * (Real.log (132 * (k : ℝ)) / ((k : ℝ) ^ 2 * Real.log (31 / 30))) := by ring
  have hshift_eq :
      (∑ k ∈ Finset.Ico 4 N,
        2 * (Real.log (132 * (k : ℝ)) / ((k : ℝ) ^ 2 * Real.log (31 / 30)))) =
      ∑ j ∈ Finset.range (N - 4),
        2 * (Real.log (132 * ((j + 4 : ℕ) : ℝ)) / (((j + 4 : ℕ) : ℝ) ^ 2 * Real.log (31 / 30))) := by
    refine Finset.sum_bij (fun k _ => k - 4) ?_ ?_ ?_ ?_
    · intro k hk; simp only [Finset.mem_Ico] at hk; simp only [Finset.mem_range]; omega
    · intro k₁ hk₁ k₂ hk₂ h; simp only [Finset.mem_Ico] at hk₁ hk₂; omega
    · intro j hj; simp only [Finset.mem_range] at hj
      exact ⟨j + 4, by simp only [Finset.mem_Ico]; omega, by omega⟩
    · intro k hk; simp only [Finset.mem_Ico] at hk
      have : k - 4 + 4 = k := by omega
      rw [this]
  have hle_B :
      (∑ j ∈ Finset.range (N - 4),
        2 * (Real.log (132 * ((j + 4 : ℕ) : ℝ)) /
          (((j + 4 : ℕ) : ℝ) ^ 2 * Real.log (31 / 30)))) ≤ B :=
    hmaj.sum_le_tsum (Finset.range (N - 4)) (fun j _ => by
      apply mul_nonneg (by norm_num)
      apply div_nonneg
      · exact Real.log_nonneg (by
          have h4 : (4 : ℝ) ≤ ((j + 4 : ℕ) : ℝ) := by exact_mod_cast (by omega : 4 ≤ j + 4)
          linarith)
      · positivity)
  linarith

/-- **UNCONDITIONAL Convergence of `∑' ρ, ‖ρ‖⁻²` over ALL Non-Trivial Zeros of `riemannZeta`**:
    Zero hypotheses, covering the entire critical strip `0 < Re ρ < 1` and all `Im ρ ∈ ℝ`. -/
theorem summable_nontrivialZetaZeros_inv_norm_sq :
    Summable (fun ρ : NontrivialZetaZero => (‖ρ.1‖ ^ 2)⁻¹) := by
  classical
  let U : Set NontrivialZetaZero := {ρ | 4 ≤ ρ.1.im}
  let D : Set NontrivialZetaZero := {ρ | ρ.1.im ≤ -4}
  let M : Set NontrivialZetaZero := {ρ | -4 < ρ.1.im ∧ ρ.1.im < 4}
  have hU : Summable (fun ρ : U => (‖ρ.1.1‖ ^ 2)⁻¹) := summable_nontrivialUpper_inv_norm_sq
  have hD : Summable (fun ρ : D => (‖ρ.1.1‖ ^ 2)⁻¹) := by
    let φ : D → U := fun ρ =>
      ⟨⟨starRingEnd ℂ ρ.1.1, nontrivialZetaZero_symm_conj ρ.1.2.1 ρ.1.2.2.1 ρ.1.2.2.2⟩,
        by
          have hle : ρ.1.1.im ≤ -4 := ρ.2
          show 4 ≤ (starRingEnd ℂ ρ.1.1).im
          simp; linarith⟩
    have hφ_inj : Function.Injective φ := by
      intro a b h
      have h1 : starRingEnd ℂ a.1.1 = starRingEnd ℂ b.1.1 :=
        congrArg (fun x : U => x.1.1) h
      exact Subtype.ext (Subtype.ext ((starRingEnd ℂ).injective h1))
    have hcomp := hU.comp_injective hφ_inj
    refine hcomp.congr fun ρ => ?_
    simp [φ]
  have hM_fin : M.Finite := by
    have hsub : Subtype.val '' M ⊆ stripZerosIn (-4) 4 := by
      rintro z ⟨ρ, hρ, rfl⟩
      exact ⟨ρ.2.1, ρ.2.2.1, le_of_lt hρ.1, le_of_lt hρ.2, ρ.2.2.2⟩
    exact Set.Finite.of_finite_image ((stripZerosIn_finite (-4) 4).subset hsub)
      Subtype.val_injective.injOn
  have hM : Summable (fun ρ : M => (‖ρ.1.1‖ ^ 2)⁻¹) := by
    have : Finite M := hM_fin.to_subtype
    exact Summable.of_finite
  -- Bound any finite sum over NontrivialZetaZero by the sum of the 3 convergent parts
  let C : ℝ := (∑' ρ : U, (‖ρ.1.1‖ ^ 2)⁻¹) + (∑' ρ : D, (‖ρ.1.1‖ ^ 2)⁻¹) +
    (∑' ρ : M, (‖ρ.1.1‖ ^ 2)⁻¹)
  refine summable_of_sum_le (c := C) (fun _ => inv_nonneg.mpr (sq_nonneg _)) fun s => ?_
  let sU := s.filter (fun ρ => 4 ≤ ρ.1.im)
  let sD := s.filter (fun ρ => ρ.1.im ≤ -4)
  let sM := s.filter (fun ρ => -4 < ρ.1.im ∧ ρ.1.im < 4)
  have hsub : s ⊆ sU ∪ (sD ∪ sM) := by
    intro ρ hρ
    simp only [Finset.mem_union, sU, sD, sM, Finset.mem_filter]
    by_cases h1 : 4 ≤ ρ.1.im
    · exact Or.inl ⟨hρ, h1⟩
    · by_cases h2 : ρ.1.im ≤ -4
      · exact Or.inr (Or.inl ⟨hρ, h2⟩)
      · exact Or.inr (Or.inr ⟨hρ, by linarith, by linarith⟩)
  have hsplit_le : (∑ ρ ∈ s, (‖ρ.1‖ ^ 2)⁻¹) ≤
      (∑ ρ ∈ sU, (‖ρ.1‖ ^ 2)⁻¹) + (∑ ρ ∈ sD, (‖ρ.1‖ ^ 2)⁻¹) + (∑ ρ ∈ sM, (‖ρ.1‖ ^ 2)⁻¹) := by
    have h1 := Finset.sum_le_sum_of_subset_of_nonneg
      (f := fun ρ : NontrivialZetaZero => (‖ρ.1‖ ^ 2)⁻¹) hsub
      (fun _ _ _ => inv_nonneg.mpr (sq_nonneg _))
    have h2 := Finset.sum_union_inter (s₁ := sU) (s₂ := sD ∪ sM)
      (f := fun ρ : NontrivialZetaZero => (‖ρ.1‖ ^ 2)⁻¹)
    have h3 := Finset.sum_union_inter (s₁ := sD) (s₂ := sM)
      (f := fun ρ : NontrivialZetaZero => (‖ρ.1‖ ^ 2)⁻¹)
    have hi1 : 0 ≤ ∑ ρ ∈ sU ∩ (sD ∪ sM), (‖ρ.1‖ ^ 2)⁻¹ :=
      Finset.sum_nonneg (fun _ _ => inv_nonneg.mpr (sq_nonneg _))
    have hi2 : 0 ≤ ∑ ρ ∈ sD ∩ sM, (‖ρ.1‖ ^ 2)⁻¹ :=
      Finset.sum_nonneg (fun _ _ => inv_nonneg.mpr (sq_nonneg _))
    linarith
  have hleU : (∑ ρ ∈ sU, (‖ρ.1‖ ^ 2)⁻¹) ≤ ∑' ρ : U, (‖ρ.1.1‖ ^ 2)⁻¹ := by
    let tU : Finset U := sU.attach.image
      (fun (x : {x // x ∈ sU}) => (⟨x.1, (Finset.mem_filter.mp x.2).2⟩ : U))
    have heq : (∑ ρ ∈ sU, (‖ρ.1‖ ^ 2)⁻¹) = ∑ ρ ∈ tU, (‖ρ.1.1‖ ^ 2)⁻¹ := by
      refine Finset.sum_bij (fun ρ hρ => (⟨ρ, (Finset.mem_filter.mp hρ).2⟩ : U)) ?_ ?_ ?_ ?_
      · intro ρ hρ
        exact Finset.mem_image.mpr ⟨⟨ρ, hρ⟩, Finset.mem_attach _ _, rfl⟩
      · intro a _ b _ h
        exact congrArg Subtype.val h
      · intro y hy
        rcases Finset.mem_image.mp hy with ⟨x, _, rfl⟩
        exact ⟨x.1, x.2, rfl⟩
      · intro _ _; rfl
    rw [heq]
    exact hU.sum_le_tsum tU (fun _ _ => inv_nonneg.mpr (sq_nonneg _))
  have hleD : (∑ ρ ∈ sD, (‖ρ.1‖ ^ 2)⁻¹) ≤ ∑' ρ : D, (‖ρ.1.1‖ ^ 2)⁻¹ := by
    let tD : Finset D := sD.attach.image
      (fun (x : {x // x ∈ sD}) => (⟨x.1, (Finset.mem_filter.mp x.2).2⟩ : D))
    have heq : (∑ ρ ∈ sD, (‖ρ.1‖ ^ 2)⁻¹) = ∑ ρ ∈ tD, (‖ρ.1.1‖ ^ 2)⁻¹ := by
      refine Finset.sum_bij (fun ρ hρ => (⟨ρ, (Finset.mem_filter.mp hρ).2⟩ : D)) ?_ ?_ ?_ ?_
      · intro ρ hρ
        exact Finset.mem_image.mpr ⟨⟨ρ, hρ⟩, Finset.mem_attach _ _, rfl⟩
      · intro a _ b _ h
        exact congrArg Subtype.val h
      · intro y hy
        rcases Finset.mem_image.mp hy with ⟨x, _, rfl⟩
        exact ⟨x.1, x.2, rfl⟩
      · intro _ _; rfl
    rw [heq]
    exact hD.sum_le_tsum tD (fun _ _ => inv_nonneg.mpr (sq_nonneg _))
  have hleM : (∑ ρ ∈ sM, (‖ρ.1‖ ^ 2)⁻¹) ≤ ∑' ρ : M, (‖ρ.1.1‖ ^ 2)⁻¹ := by
    let tM : Finset M := sM.attach.image
      (fun (x : {x // x ∈ sM}) => (⟨x.1, (Finset.mem_filter.mp x.2).2⟩ : M))
    have heq : (∑ ρ ∈ sM, (‖ρ.1‖ ^ 2)⁻¹) = ∑ ρ ∈ tM, (‖ρ.1.1‖ ^ 2)⁻¹ := by
      refine Finset.sum_bij (fun ρ hρ => (⟨ρ, (Finset.mem_filter.mp hρ).2⟩ : M)) ?_ ?_ ?_ ?_
      · intro ρ hρ
        exact Finset.mem_image.mpr ⟨⟨ρ, hρ⟩, Finset.mem_attach _ _, rfl⟩
      · intro a _ b _ h
        exact congrArg Subtype.val h
      · intro y hy
        rcases Finset.mem_image.mp hy with ⟨x, _, rfl⟩
        exact ⟨x.1, x.2, rfl⟩
      · intro _ _; rfl
    rw [heq]
    exact hM.sum_le_tsum tM (fun _ _ => inv_nonneg.mpr (sq_nonneg _))
  linarith

/-- Every non-trivial zero of `riemannZeta` is nonzero (since `0 < ρ.re`). -/
lemma nontrivialZetaZero_ne_zero (ρ : NontrivialZetaZero) : ρ.1 ≠ 0 := by
  intro h0
  have := ρ.2.1
  rw [h0] at this
  simp at this

/-- For any bound `B : ℝ`, only finitely many non-trivial zeros satisfy `‖ρ‖ ≤ B`. -/
lemma finite_nontrivialZetaZeros_norm_le (B : ℝ) :
    {ρ : NontrivialZetaZero | ‖ρ.1‖ ≤ B}.Finite := by
  have hsub : Subtype.val '' {ρ : NontrivialZetaZero | ‖ρ.1‖ ≤ B} ⊆ stripZerosIn (-B) B := by
    rintro z ⟨ρ, hρ, rfl⟩
    have him : |ρ.1.im| ≤ B := le_trans (Complex.abs_im_le_norm ρ.1) hρ
    exact ⟨ρ.2.1, ρ.2.2.1, (abs_le.mp him).1, (abs_le.mp him).2, ρ.2.2.2⟩
  exact Set.Finite.of_finite_image ((stripZerosIn_finite (-B) B).subset hsub)
    Subtype.val_injective.injOn

/-- The full Hadamard partial-fraction sum over ALL non-trivial zeros of `riemannZeta`. -/
noncomputable def hadamardPartialFractionAllZeros (s : ℂ) : ℂ :=
  ∑' ρ : NontrivialZetaZero, ((1 : ℂ) / (s - ρ.1) + 1 / ρ.1)

/-- The full Weierstrass/Hadamard genus-1 canonical product over ALL non-trivial zeros of `riemannZeta`. -/
noncomputable def hadamardProductAllZeros (s : ℂ) : ℂ :=
  ∏' ρ : NontrivialZetaZero, weierstrassE1 (s / ρ.1)

/-- **UNCONDITIONAL Absolute Convergence of the Full Hadamard Partial-Fraction Series**
    over ALL non-trivial zeros of `riemannZeta`. -/
theorem summable_hadamard_partial_fraction_allZeros (s : ℂ) :
    Summable (fun ρ : NontrivialZetaZero => ‖(1 : ℂ) / (s - ρ.1) + 1 / ρ.1‖) := by
  have hbase : Summable (fun ρ : NontrivialZetaZero => (2 * ‖s‖) * (‖ρ.1‖ ^ 2)⁻¹) :=
    summable_nontrivialZetaZeros_inv_norm_sq.mul_left (2 * ‖s‖)
  let bad : Set NontrivialZetaZero := {ρ | ‖ρ.1‖ ≤ 2 * ‖s‖}
  have hbad_fin : bad.Finite := finite_nontrivialZetaZeros_norm_le (2 * ‖s‖)
  have hle_cof : ∀ᶠ (ρ : NontrivialZetaZero) in Filter.cofinite,
      ‖(1 : ℂ) / (s - ρ.1) + 1 / ρ.1‖ ≤ (2 * ‖s‖) * (‖ρ.1‖ ^ 2)⁻¹ := by
    have hmem_cof : badᶜ ∈ Filter.cofinite := by rw [Filter.mem_cofinite, compl_compl]; exact hbad_fin
    filter_upwards [hmem_cof] with ρ hρ_not_bad
    have hgt : 2 * ‖s‖ < ‖ρ.1‖ := not_le.mp hρ_not_bad
    have hz_pos : 0 < ‖ρ.1‖ := norm_pos_iff.mpr (nontrivialZetaZero_ne_zero ρ)
    have hz_ne : ρ.1 ≠ 0 := nontrivialZetaZero_ne_zero ρ
    have hsub_ge : ‖ρ.1‖ / 2 ≤ ‖s - ρ.1‖ := by
      have htri : ‖ρ.1‖ - ‖s‖ ≤ ‖ρ.1 - s‖ := norm_sub_norm_le ρ.1 s
      rw [norm_sub_rev] at htri
      linarith
    have hsub_ne : s - ρ.1 ≠ 0 := norm_ne_zero_iff.mp (by linarith)
    have halg : (1 : ℂ) / (s - ρ.1) + 1 / ρ.1 = s / ((s - ρ.1) * ρ.1) := by
      rw [div_add_div _ _ hsub_ne hz_ne]; ring
    rw [halg, norm_div, norm_mul]
    have hden_ge : ‖ρ.1‖ ^ 2 / 2 ≤ ‖s - ρ.1‖ * ‖ρ.1‖ := by nlinarith
    calc ‖s‖ / (‖s - ρ.1‖ * ‖ρ.1‖)
        ≤ ‖s‖ / (‖ρ.1‖ ^ 2 / 2) :=
          div_le_div_of_nonneg_left (norm_nonneg s) (by positivity) hden_ge
      _ = (2 * ‖s‖) * (‖ρ.1‖ ^ 2)⁻¹ := by field_simp [ne_of_gt hz_pos]
  exact Summable.of_norm_bounded_eventually (g := fun ρ => (2 * ‖s‖) * (‖ρ.1‖ ^ 2)⁻¹) hbase
    (by filter_upwards [hle_cof] with ρ hρ; simpa only [Real.norm_eq_abs, abs_norm] using hρ)

/-- Local factorization of `hadamardProductAllZeros` on `Metric.ball s₀ 1`. -/
private lemma hadamardProduct_allZeros_local_decomp (s₀ : ℂ) :
    ∃ (F : Finset NontrivialZetaZero),
      (∀ ρ : NontrivialZetaZero, ‖ρ.1‖ ≤ 4 * (‖s₀‖ + 1) → ρ ∈ F) ∧
      (∀ s ∈ Metric.ball s₀ 1,
        HasProd
          (fun ρ : NontrivialZetaZero => weierstrassE1 (s / ρ.1))
          ((∏ ρ ∈ F, weierstrassE1 (s / ρ.1)) *
            Complex.exp (∑' ρ : {ρ : NontrivialZetaZero // ρ ∉ F},
              Complex.log (weierstrassE1 (s / ρ.1.1))))) ∧
      (∀ s ∈ Metric.ball s₀ 1,
        HasDerivAt
          (fun w => ∑' ρ : {ρ : NontrivialZetaZero // ρ ∉ F},
            Complex.log (weierstrassE1 (w / ρ.1.1)))
          (∑' ρ : {ρ : NontrivialZetaZero // ρ ∉ F},
            ((1 : ℂ) / (s - ρ.1.1) + 1 / ρ.1.1)) s) := by
  classical
  let R : ℝ := ‖s₀‖ + 1
  have hR_pos : 0 < R := by positivity
  let S : Set NontrivialZetaZero := {ρ | ‖ρ.1‖ ≤ 4 * R}
  have hS_fin : S.Finite := finite_nontrivialZetaZeros_norm_le (4 * R)
  let F : Finset NontrivialZetaZero := hS_fin.toFinset
  have hmemF : ∀ ρ : NontrivialZetaZero, ρ ∈ F ↔ ‖ρ.1‖ ≤ 4 * R := by
    intro ρ; simp [F, S]
  have htail_est : ∀ s ∈ Metric.ball s₀ 1, ∀ ρ : {ρ : NontrivialZetaZero // ρ ∉ F},
      ‖s‖ < R ∧
      4 * R < ‖ρ.1.1‖ ∧
      ‖weierstrassE1 (s / ρ.1.1) - 1‖ ≤ (R ^ 2 * Real.exp 1 / 2) * (‖ρ.1.1‖ ^ 2)⁻¹ ∧
      ‖weierstrassE1 (s / ρ.1.1) - 1‖ ≤ 1 / 2 ∧
      weierstrassE1 (s / ρ.1.1) ∈ Complex.slitPlane ∧
      weierstrassE1 (s / ρ.1.1) ≠ 0 ∧
      ‖Complex.log (weierstrassE1 (s / ρ.1.1))‖ ≤ (R ^ 2 * Real.exp 1) * (‖ρ.1.1‖ ^ 2)⁻¹ ∧
      s ≠ ρ.1.1 ∧
      ‖(1 : ℂ) / (s - ρ.1.1) + 1 / ρ.1.1‖ ≤ (2 * R) * (‖ρ.1.1‖ ^ 2)⁻¹ := by
    intro s hs ρ
    have hs_norm : ‖s‖ < R := by
      have hdist : ‖s - s₀‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hs
      have htri : ‖s‖ ≤ ‖s₀‖ + ‖s - s₀‖ := norm_le_insert' s s₀
      linarith
    have hρ_gt : 4 * R < ‖ρ.1.1‖ := not_le.mp ((hmemF ρ.1).not.mp ρ.2)
    have hρ_pos : 0 < ‖ρ.1.1‖ := by linarith
    have hratio : ‖s / ρ.1.1‖ < 1 / 4 := by
      rw [norm_div, div_lt_iff₀ hρ_pos]; linarith
    have hE1_le : ‖weierstrassE1 (s / ρ.1.1) - 1‖ ≤
        (R ^ 2 * Real.exp 1 / 2) * (‖ρ.1.1‖ ^ 2)⁻¹ := by
      calc ‖weierstrassE1 (s / ρ.1.1) - 1‖
          ≤ (1 / 2 : ℝ) * ‖s / ρ.1.1‖ ^ 2 * Real.exp ‖s / ρ.1.1‖ := weierstrassE1_norm_sub_one_le _
        _ ≤ (1 / 2 : ℝ) * (R / ‖ρ.1.1‖) ^ 2 * Real.exp 1 := by
            have hsq : ‖s / ρ.1.1‖ ^ 2 ≤ (R / ‖ρ.1.1‖) ^ 2 := by
              rw [norm_div]
              exact pow_le_pow_left₀ (div_nonneg (norm_nonneg s) (le_of_lt hρ_pos))
                (div_le_div_of_nonneg_right (le_of_lt hs_norm) (le_of_lt hρ_pos)) 2
            have hexp : Real.exp ‖s / ρ.1.1‖ ≤ Real.exp 1 := Real.exp_le_exp.mpr (by linarith)
            exact mul_le_mul (by linarith) hexp (le_of_lt (Real.exp_pos _)) (by positivity)
        _ = (R ^ 2 * Real.exp 1 / 2) * (‖ρ.1.1‖ ^ 2)⁻¹ := by rw [div_pow]; ring
    have hexp1_le : Real.exp (1 : ℝ) ≤ 3 := by have := Real.exp_one_lt_d9; linarith
    have hE1_half : ‖weierstrassE1 (s / ρ.1.1) - 1‖ ≤ 1 / 2 := by
      have hsq_ge : 16 * R ^ 2 ≤ ‖ρ.1.1‖ ^ 2 := by nlinarith
      have hinv_le : (‖ρ.1.1‖ ^ 2)⁻¹ ≤ (16 * R ^ 2)⁻¹ := inv_anti₀ (by positivity) hsq_ge
      calc ‖weierstrassE1 (s / ρ.1.1) - 1‖
          ≤ (R ^ 2 * Real.exp 1 / 2) * (‖ρ.1.1‖ ^ 2)⁻¹ := hE1_le
        _ ≤ (R ^ 2 * Real.exp 1 / 2) * (16 * R ^ 2)⁻¹ :=
            mul_le_mul_of_nonneg_left hinv_le (by positivity)
        _ = Real.exp 1 / 32 := by field_simp [ne_of_gt hR_pos]; ring
        _ ≤ 1 / 2 := by linarith
    have hslit : weierstrassE1 (s / ρ.1.1) ∈ Complex.slitPlane := by
      rw [Complex.mem_slitPlane_iff]
      left
      have hre : |(weierstrassE1 (s / ρ.1.1) - 1).re| ≤ ‖weierstrassE1 (s / ρ.1.1) - 1‖ :=
        Complex.abs_re_le_norm _
      have hsub_re : (weierstrassE1 (s / ρ.1.1) - 1).re = (weierstrassE1 (s / ρ.1.1)).re - 1 := by simp
      rw [hsub_re] at hre
      linarith [neg_abs_le ((weierstrassE1 (s / ρ.1.1)).re - 1)]
    have hne0 : weierstrassE1 (s / ρ.1.1) ≠ 0 := Complex.slitPlane_ne_zero hslit
    have hlog_le : ‖Complex.log (weierstrassE1 (s / ρ.1.1))‖ ≤
        (R ^ 2 * Real.exp 1) * (‖ρ.1.1‖ ^ 2)⁻¹ := by
      set u : ℂ := weierstrassE1 (s / ρ.1.1) - 1
      have h1u : weierstrassE1 (s / ρ.1.1) = 1 + u := by simp [u]
      rw [h1u]
      have hlog1 := Complex.norm_log_one_add_le (by linarith : ‖u‖ < 1)
      have h1mu : (1 - ‖u‖)⁻¹ ≤ 2 := by
        rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
      have hu_sq : ‖u‖ ^ 2 * (1 - ‖u‖)⁻¹ / 2 ≤ ‖u‖ := by
        have h1 : ‖u‖ ^ 2 * (1 - ‖u‖)⁻¹ ≤ ‖u‖ ^ 2 * 2 :=
          mul_le_mul_of_nonneg_left h1mu (sq_nonneg ‖u‖)
        nlinarith [norm_nonneg u]
      linarith
    have hsne : s ≠ ρ.1.1 := by intro heq; rw [heq] at hs_norm; linarith
    have hpf_le : ‖(1 : ℂ) / (s - ρ.1.1) + 1 / ρ.1.1‖ ≤ (2 * R) * (‖ρ.1.1‖ ^ 2)⁻¹ := by
      have hz_ne : ρ.1.1 ≠ 0 := nontrivialZetaZero_ne_zero ρ.1
      have hsub_ne : s - ρ.1.1 ≠ 0 := sub_ne_zero.mpr hsne
      have hsub_ge : ‖ρ.1.1‖ / 2 ≤ ‖s - ρ.1.1‖ := by
        have htri : ‖ρ.1.1‖ - ‖s‖ ≤ ‖ρ.1.1 - s‖ := norm_sub_norm_le _ _
        rw [norm_sub_rev] at htri; linarith
      have halg : (1 : ℂ) / (s - ρ.1.1) + 1 / ρ.1.1 = s / ((s - ρ.1.1) * ρ.1.1) := by
        rw [div_add_div _ _ hsub_ne hz_ne]; ring
      rw [halg, norm_div, norm_mul]
      have hden_ge : ‖ρ.1.1‖ ^ 2 / 2 ≤ ‖s - ρ.1.1‖ * ‖ρ.1.1‖ := by nlinarith
      calc ‖s‖ / (‖s - ρ.1.1‖ * ‖ρ.1.1‖)
          ≤ R / (‖ρ.1.1‖ ^ 2 / 2) :=
            div_le_div₀ (le_of_lt hR_pos) (le_of_lt hs_norm) (by positivity) hden_ge
        _ = (2 * R) * (‖ρ.1.1‖ ^ 2)⁻¹ := by field_simp [ne_of_gt hρ_pos]
    exact ⟨hs_norm, hρ_gt, hE1_le, hE1_half, hslit, hne0, hlog_le, hsne, hpf_le⟩
  have hlog_summable : ∀ s ∈ Metric.ball s₀ 1,
      Summable (fun ρ : {ρ : NontrivialZetaZero // ρ ∉ F} =>
        Complex.log (weierstrassE1 (s / ρ.1.1))) := by
    intro s hs
    have hbase : Summable (fun ρ : {ρ : NontrivialZetaZero // ρ ∉ F} =>
        (R ^ 2 * Real.exp 1) * (‖ρ.1.1‖ ^ 2)⁻¹) :=
      (summable_nontrivialZetaZeros_inv_norm_sq.comp_injective Subtype.val_injective).mul_left _
    exact Summable.of_norm_bounded hbase (fun ρ => (htail_est s hs ρ).2.2.2.2.2.2.1)
  refine ⟨F, fun ρ hρ => (hmemF ρ).mpr hρ, ?_, ?_⟩
  · intro s hs
    have htail_exp : HasProd
        (fun ρ : {ρ : NontrivialZetaZero // ρ ∉ F} => weierstrassE1 (s / ρ.1.1))
        (Complex.exp (∑' ρ : {ρ : NontrivialZetaZero // ρ ∉ F},
          Complex.log (weierstrassE1 (s / ρ.1.1)))) := by
      refine (hlog_summable s hs).hasSum.cexp.congr_fun fun ρ => ?_
      exact (Complex.exp_log (htail_est s hs ρ).2.2.2.2.2.1).symm
    have hfin_hasProd : HasProd
        (fun ρ : {ρ : NontrivialZetaZero // ρ ∈ (F : Set NontrivialZetaZero)} =>
          weierstrassE1 (s / ρ.1.1))
        (∏ ρ ∈ F, weierstrassE1 (s / ρ.1)) := by
      have hft := hasProd_fintype
        (fun ρ : {ρ : NontrivialZetaZero // ρ ∈ F} => weierstrassE1 (s / ρ.1.1))
      have hprod_eq : (∏ ρ : {ρ : NontrivialZetaZero // ρ ∈ F}, weierstrassE1 (s / ρ.1.1)) =
          ∏ ρ ∈ F, weierstrassE1 (s / ρ.1) :=
        Finset.prod_coe_sort F (fun ρ => weierstrassE1 (s / ρ.1))
      rw [hprod_eq] at hft
      exact hft
    exact HasProd.mul_compl (s := (F : Set NontrivialZetaZero)) hfin_hasProd htail_exp
  · intro s hs
    have hu : Summable (fun ρ : {ρ : NontrivialZetaZero // ρ ∉ F} =>
        (2 * R) * (‖ρ.1.1‖ ^ 2)⁻¹) :=
      (summable_nontrivialZetaZeros_inv_norm_sq.comp_injective Subtype.val_injective).mul_left _
    refine hasDerivAt_tsum_of_isPreconnected
      (g := fun (ρ : {ρ : NontrivialZetaZero // ρ ∉ F}) (w : ℂ) =>
        Complex.log (weierstrassE1 (w / ρ.1.1)))
      (g' := fun (ρ : {ρ : NontrivialZetaZero // ρ ∉ F}) (w : ℂ) =>
        (1 : ℂ) / (w - ρ.1.1) + 1 / ρ.1.1)
      hu Metric.isOpen_ball (convex_ball s₀ 1).isPreconnected ?_ ?_
      (Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1))
      (hlog_summable s₀ (Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1))) hs
    · intro ρ w hw
      have hest := htail_est w hw ρ
      exact hasDerivAt_log_weierstrassE1 (nontrivialZetaZero_ne_zero ρ.1)
        hest.2.2.2.2.2.2.2.1 hest.2.2.2.2.1
    · intro ρ w hw
      exact (htail_est w hw ρ).2.2.2.2.2.2.2.2

/-- **UNCONDITIONAL Convergence of the Full Hadamard Canonical Product** over ALL non-trivial zeros. -/
theorem multipliable_hadamardProduct_allZeros (s : ℂ) :
    Multipliable (fun ρ : NontrivialZetaZero => weierstrassE1 (s / ρ.1)) := by
  rcases hadamardProduct_allZeros_local_decomp s with ⟨_, _, hprod, _⟩
  exact ⟨_, hprod s (Metric.mem_ball_self (by norm_num))⟩

/-- **ENTIRETY OF THE FULL HADAMARD CANONICAL PRODUCT (UNCONDITIONAL)**:
    `hadamardProductAllZeros` is differentiable everywhere on `ℂ`. -/
theorem differentiable_hadamardProduct_allZeros :
    Differentiable ℂ hadamardProductAllZeros := by
  intro s₀
  rcases hadamardProduct_allZeros_local_decomp s₀ with ⟨F, _, hfact, hderiv⟩
  have hmem : s₀ ∈ Metric.ball s₀ 1 := Metric.mem_ball_self (by norm_num)
  have hfin_diff : DifferentiableAt ℂ (fun w => ∏ ρ ∈ F, weierstrassE1 (w / ρ.1)) s₀ := by
    refine differentiableAt_finset_prod F _ s₀ fun ρ _ => ?_
    have hdiv : DifferentiableAt ℂ (fun z => z / ρ.1) s₀ := differentiableAt_id.div_const _
    exact ((differentiableAt_const 1).sub hdiv).mul (Complex.differentiableAt_exp.comp s₀ hdiv)
  have hexp_diff : DifferentiableAt ℂ
      (fun w => Complex.exp (∑' ρ : {ρ : NontrivialZetaZero // ρ ∉ F},
        Complex.log (weierstrassE1 (w / ρ.1.1)))) s₀ :=
    (hderiv s₀ hmem).cexp.differentiableAt
  have hev : hadamardProductAllZeros =ᶠ[nhds s₀]
      (fun w => (∏ ρ ∈ F, weierstrassE1 (w / ρ.1)) *
        Complex.exp (∑' ρ : {ρ : NontrivialZetaZero // ρ ∉ F},
          Complex.log (weierstrassE1 (w / ρ.1.1)))) :=
    Filter.eventuallyEq_of_mem (Metric.ball_mem_nhds s₀ (by norm_num))
      (fun s hs => (hfact s hs).tprod_eq)
  exact (hfin_diff.mul hexp_diff).congr_of_eventuallyEq hev

/-- **EXACT ZERO LOCUS OF THE FULL HADAMARD CANONICAL PRODUCT (UNCONDITIONAL)**:
    `hadamardProductAllZeros s = 0 ↔ ∃ ρ : NontrivialZetaZero, s = ρ.1`. -/
theorem hadamardProduct_allZeros_eq_zero_iff (s : ℂ) :
    hadamardProductAllZeros s = 0 ↔ ∃ ρ : NontrivialZetaZero, s = ρ.1 := by
  rcases hadamardProduct_allZeros_local_decomp s with ⟨F, hF_cover, hfact, _⟩
  rw [hadamardProductAllZeros, (hfact s (Metric.mem_ball_self (by norm_num))).tprod_eq]
  rw [mul_eq_zero, or_iff_left (Complex.exp_ne_zero _), Finset.prod_eq_zero_iff]
  constructor
  · rintro ⟨ρ, _, h0⟩
    rw [weierstrassE1_eq_zero_iff] at h0
    have hne := nontrivialZetaZero_ne_zero ρ
    exact ⟨ρ, by rw [← div_mul_cancel₀ s hne, h0, one_mul]⟩
  · rintro ⟨ρ, rfl⟩
    have hmem : ρ ∈ F := hF_cover ρ (by linarith [norm_nonneg ρ.1])
    refine ⟨ρ, hmem, ?_⟩
    rw [weierstrassE1_eq_zero_iff, div_self (nontrivialZetaZero_ne_zero ρ)]

/-- **EXACT FULL HADAMARD LOGARITHMIC DERIVATIVE IDENTITY (UNCONDITIONAL)**:
    For every `s : ℂ` not a non-trivial zero of `riemannZeta`,
      `deriv hadamardProductAllZeros s / hadamardProductAllZeros s = hadamardPartialFractionAllZeros s`. -/
theorem hadamardProduct_allZeros_logDeriv {s : ℂ}
    (hs : ∀ ρ : NontrivialZetaZero, s ≠ ρ.1) :
    deriv hadamardProductAllZeros s / hadamardProductAllZeros s =
      hadamardPartialFractionAllZeros s := by
  rcases hadamardProduct_allZeros_local_decomp s with ⟨F, _, hfact, hderiv⟩
  have hmem : s ∈ Metric.ball s 1 := Metric.mem_ball_self (by norm_num)
  have hfin_ne : ∀ ρ ∈ F, weierstrassE1 (s / ρ.1) ≠ 0 := by
    intro ρ _ h0
    rw [weierstrassE1_eq_zero_iff] at h0
    exact hs ρ (by rw [← div_mul_cancel₀ s (nontrivialZetaZero_ne_zero ρ), h0, one_mul])
  have hfin_hd : HasDerivAt
      (fun w => ∏ ρ ∈ F, weierstrassE1 (w / ρ.1))
      ((∏ ρ ∈ F, weierstrassE1 (s / ρ.1)) *
        ∑ ρ ∈ F, ((1 : ℂ) / (s - ρ.1) + 1 / ρ.1)) s := by
    have hraw := hasDerivAt_finset_prod_logDeriv F
      (fun ρ w => weierstrassE1 (w / ρ.1))
      (fun ρ => deriv (fun w => weierstrassE1 (w / ρ.1)) s) s
      (fun ρ _ => by
        have hdiv : DifferentiableAt ℂ (fun z => z / ρ.1) s := differentiableAt_id.div_const _
        exact (((differentiableAt_const 1).sub hdiv).mul
          (Complex.differentiableAt_exp.comp s hdiv)).hasDerivAt)
      hfin_ne
    convert hraw using 2
    refine Finset.sum_congr rfl fun ρ _ => ?_
    exact (weierstrassE1_logDeriv (nontrivialZetaZero_ne_zero ρ) (hs ρ)).symm
  have hexp_hd := (hderiv s hmem).cexp
  have hev : hadamardProductAllZeros =ᶠ[nhds s]
      (fun w => (∏ ρ ∈ F, weierstrassE1 (w / ρ.1)) *
        Complex.exp (∑' ρ : {ρ : NontrivialZetaZero // ρ ∉ F},
          Complex.log (weierstrassE1 (w / ρ.1.1)))) :=
    Filter.eventuallyEq_of_mem (Metric.ball_mem_nhds s (by norm_num))
      (fun w hw => (hfact w hw).tprod_eq)
  have hP_hd := (hfin_hd.mul hexp_hd).congr_of_eventuallyEq hev
  rw [hP_hd.deriv, hadamardProductAllZeros, (hfact s hmem).tprod_eq]
  have hPfin_ne : (∏ ρ ∈ F, weierstrassE1 (s / ρ.1)) ≠ 0 := Finset.prod_ne_zero_iff.mpr hfin_ne
  have hPexp_ne : Complex.exp (∑' ρ : {ρ : NontrivialZetaZero // ρ ∉ F},
      Complex.log (weierstrassE1 (s / ρ.1.1))) ≠ 0 := Complex.exp_ne_zero _
  have hsum_full : Summable (fun ρ : NontrivialZetaZero => ((1 : ℂ) / (s - ρ.1) + 1 / ρ.1)) :=
    (summable_hadamard_partial_fraction_allZeros s).of_norm
  have hsum_tail : HasSum
      (fun ρ : {ρ : NontrivialZetaZero // ρ ∉ F} => ((1 : ℂ) / (s - ρ.1.1) + 1 / ρ.1.1))
      (∑' ρ : {ρ : NontrivialZetaZero // ρ ∉ F}, ((1 : ℂ) / (s - ρ.1.1) + 1 / ρ.1.1)) :=
    (hsum_full.comp_injective Subtype.val_injective).hasSum
  have hsum_fin : HasSum
      (fun ρ : {ρ : NontrivialZetaZero // ρ ∈ (F : Set NontrivialZetaZero)} =>
        ((1 : ℂ) / (s - ρ.1.1) + 1 / ρ.1.1))
      (∑ ρ ∈ F, ((1 : ℂ) / (s - ρ.1) + 1 / ρ.1)) := by
    have hft := hasSum_fintype
      (fun ρ : {ρ : NontrivialZetaZero // ρ ∈ F} => ((1 : ℂ) / (s - ρ.1.1) + 1 / ρ.1.1))
    have hsum_eq : (∑ ρ : {ρ : NontrivialZetaZero // ρ ∈ F},
        ((1 : ℂ) / (s - ρ.1.1) + 1 / ρ.1.1)) =
        ∑ ρ ∈ F, ((1 : ℂ) / (s - ρ.1) + 1 / ρ.1) :=
      Finset.sum_coe_sort F (fun ρ => ((1 : ℂ) / (s - ρ.1) + 1 / ρ.1))
    rw [hsum_eq] at hft
    exact hft
  have hsum_split :
      (∑ ρ ∈ F, ((1 : ℂ) / (s - ρ.1) + 1 / ρ.1)) +
      (∑' ρ : {ρ : NontrivialZetaZero // ρ ∉ F}, ((1 : ℂ) / (s - ρ.1.1) + 1 / ρ.1.1)) =
      hadamardPartialFractionAllZeros s :=
    (HasSum.add_compl (s := (F : Set NontrivialZetaZero)) hsum_fin hsum_tail).tsum_eq.symm
  rw [← hsum_split]
  set A : ℂ := ∏ ρ ∈ F, weierstrassE1 (s / ρ.1)
  set B : ℂ := Complex.exp (∑' ρ : {ρ : NontrivialZetaZero // ρ ∉ F},
    Complex.log (weierstrassE1 (s / ρ.1.1)))
  have hAB : A * B ≠ 0 := mul_ne_zero hPfin_ne hPexp_ne
  rw [div_eq_iff hAB]
  ring

/-- Helper: `riemannXi s ≠ 0` whenever `1 ≤ s.re`. -/
lemma riemannXi_ne_zero_of_one_le_re {s : ℂ} (hs : 1 ≤ s.re) : riemannXi s ≠ 0 := by
  by_cases hs1 : s = 1
  · subst hs1
    simp [riemannXi]
  · have hs0 : s ≠ 0 := by intro h0; rw [h0] at hs; simp at hs; linarith
    rw [riemannXi_eq_mul_completedRiemannZeta hs0 hs1]
    have hsub : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
    have hgamma : Complex.Gammaℝ s ≠ 0 := Complex.Gammaℝ_ne_zero_of_re_pos (by linarith)
    have hzeta : riemannZeta s ≠ 0 := riemannZeta_ne_zero_of_one_le_re hs
    have hcomp_ne : completedRiemannZeta s ≠ 0 := by
      intro h0
      have := riemannZeta_def_of_ne_zero hs0
      rw [h0, zero_div] at this
      exact hzeta this
    exact mul_ne_zero (mul_ne_zero hs0 hsub) hcomp_ne

/-- **GLOBAL ZERO-MATCHING THEOREM FOR HADAMARD FACTORIZATION OF `ξ(s)` (UNCONDITIONAL)**:
    For EVERY `s : ℂ` (on the entire complex plane!),
      `riemannXi s = 0 ↔ hadamardProductAllZeros s = 0`. -/
theorem riemannXi_eq_zero_iff_hadamardProduct_allZeros_eq_zero (s : ℂ) :
    riemannXi s = 0 ↔ hadamardProductAllZeros s = 0 := by
  rw [hadamardProduct_allZeros_eq_zero_iff]
  by_cases h1 : 1 ≤ s.re
  · constructor
    · intro h0; exact absurd h0 (riemannXi_ne_zero_of_one_le_re h1)
    · rintro ⟨ρ, rfl⟩; linarith [ρ.2.2.1]
  · by_cases h0 : s.re ≤ 0
    · have h1s : 1 ≤ (1 - s).re := by simp; linarith
      constructor
      · intro hxi
        rw [← riemannXi_one_sub] at hxi
        exact absurd hxi (riemannXi_ne_zero_of_one_le_re h1s)
      · rintro ⟨ρ, rfl⟩; linarith [ρ.2.1]
    · push Not at h1 h0
      rw [riemannXi_zero_iff_riemannZeta_zero h0 h1]
      constructor
      · intro hz; exact ⟨⟨s, h0, h1, hz⟩, rfl⟩
      · rintro ⟨ρ, rfl⟩; exact ρ.2.2.2


/-!
## Part 9: Unconditional Order-3/2 Global Growth Bounds for `ξ(s)` & `P_all(s)`,
##         and Exact Algebraic Bridge for `-ζ'(s)/ζ(s)`

We establish the complete analytic growth foundations required for Hadamard's factorization
theorem (order `< 2` forces `deg(log(ξ / P_all)) ≤ 1`) and the exact partial-fraction bridge
to `-ζ'(s)/ζ(s)`:
1. `norm_complex_Gamma_le_real_Gamma_re`: `‖Complex.Gamma s‖ ≤ Real.Gamma s.re` for `0 < s.re`;
2. `real_Gamma_le_exp_three_halves`: `Real.Gamma x ≤ 4 * Real.exp (2 * (x + 1)^(3/2))` for `1/4 ≤ x`;
3. `riemannXi_norm_le_order_three_halves`: **unconditional global growth bound**
   `‖riemannXi s‖ ≤ Real.exp (12 * (‖s‖ + 2)^(3/2))` for ALL `s : ℂ`;
4. `hadamardProductAllZeros_norm_le_order_three_halves`: **unconditional global growth bound**
   `∃ C > 0, ∀ s : ℂ, ‖hadamardProductAllZeros s‖ ≤ Real.exp (C * (‖s‖ + 2)^(3/2))`;
5. `neg_riemannZeta_logDeriv_eq_of_re_pos`: exact logarithmic derivative identity relating
   `-ζ'(s)/ζ(s)` to `1/(s-1) + 1/s - (log π)/2 + (1/2) * Γ'(s/2)/Γ(s/2) - ξ'(s)/ξ(s)` for all
   `0 < s.re, s ≠ 1, ζ(s) ≠ 0`;
6. `neg_riemannZeta_logDeriv_partial_fraction_of_xi_hadamard`: immediate partial-fraction
   expansion of `-ζ'(s)/ζ(s)` from the Hadamard logarithmic derivative of `ξ(s)`.
-/

/-- For `0 < s.re`, `‖Complex.Gamma s‖ ≤ Real.Gamma s.re`. -/
theorem norm_complex_Gamma_le_real_Gamma_re {s : ℂ} (hs : 0 < s.re) :
    ‖Complex.Gamma s‖ ≤ Real.Gamma s.re := by
  rw [Complex.Gamma_eq_integral hs, Real.Gamma_eq_integral hs]
  unfold Complex.GammaIntegral
  calc ‖∫ t in Set.Ioi (0 : ℝ), (Real.exp (-t) : ℂ) * (t : ℂ) ^ (s - 1)‖
      ≤ ∫ t in Set.Ioi (0 : ℝ), ‖(Real.exp (-t) : ℂ) * (t : ℂ) ^ (s - 1)‖ :=
        MeasureTheory.norm_integral_le_integral_norm _
    _ = ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t) * t ^ (s.re - 1) := by
        refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
        have ht_pos : (0 : ℝ) < t := ht
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
          Complex.norm_cpow_eq_rpow_re_of_pos ht_pos]
        simp

/-- Convexity bound: `Real.Gamma y ≤ 1` for all `y ∈ [1, 2]`. -/
private lemma real_Gamma_le_one_of_Icc {y : ℝ} (h1 : 1 ≤ y) (h2 : y ≤ 2) :
    Real.Gamma y ≤ 1 := by
  have ha : 0 ≤ 2 - y := by linarith
  have hb : 0 ≤ y - 1 := by linarith
  have hab : (2 - y) + (y - 1) = 1 := by ring
  have hconv := Real.convexOn_Gamma.2 (by norm_num : (1 : ℝ) ∈ Set.Ioi 0)
    (by norm_num : (2 : ℝ) ∈ Set.Ioi 0) ha hb hab
  have hcomb : (2 - y) • (1 : ℝ) + (y - 1) • (2 : ℝ) = y := by simp; ring
  rw [hcomb, Real.Gamma_one, Real.Gamma_two] at hconv
  simp only [smul_eq_mul, mul_one] at hconv
  linarith

/-- Elementary log bound: `Real.log u ≤ 2 * u ^ (1 / 2 : ℝ)` for all `u > 0`. -/
private lemma real_log_le_two_rpow_half {u : ℝ} (hu : 0 < u) :
    Real.log u ≤ 2 * u ^ (1 / 2 : ℝ) := by
  have hsq : Real.log (Real.sqrt u) ≤ Real.sqrt u :=
    le_trans (Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hu)) (by linarith)
  rw [Real.log_sqrt (le_of_lt hu), Real.sqrt_eq_rpow] at hsq
  linarith

lemma mul_sqrt_eq_rpow_three_halves {u : ℝ} (hu : 0 < u) :
    u * Real.sqrt u = u ^ (3 / 2 : ℝ) := by
  rw [Real.sqrt_eq_rpow]
  nth_rw 1 [← Real.rpow_one u]
  rw [← Real.rpow_add hu]
  norm_num

/-- Elementary growth bound for `Real.Gamma x` on `[1 / 4, ∞)`:
    `Real.Gamma x ≤ 4 * Real.exp (2 * (x + 1) ^ (3 / 2 : ℝ))`. -/
theorem real_Gamma_le_exp_three_halves {x : ℝ} (hx : 1 / 4 ≤ x) :
    Real.Gamma x ≤ 4 * Real.exp (2 * (x + 1) ^ (3 / 2 : ℝ)) := by
  have hx_pos : 0 < x := by linarith
  by_cases hx1 : x < 1
  · have hrec : Real.Gamma (x + 1) = x * Real.Gamma x := Real.Gamma_add_one (ne_of_gt hx_pos)
    have hle1 : Real.Gamma (x + 1) ≤ 1 := real_Gamma_le_one_of_Icc (by linarith) (by linarith)
    have hG_le4 : Real.Gamma x ≤ 4 := by
      have : x * Real.Gamma x ≤ 1 := by linarith
      have hG_pos : 0 < Real.Gamma x := Real.Gamma_pos_of_pos hx_pos
      nlinarith
    have hexp_ge1 : (1 : ℝ) ≤ Real.exp (2 * (x + 1) ^ (3 / 2 : ℝ)) :=
      Real.one_le_exp (by positivity)
    linarith
  · push Not at hx1
    let m : ℕ := Nat.floor x - 1
    let y : ℝ := x - (m : ℝ)
    have hfl_ge1 : 1 ≤ Nat.floor x := Nat.le_floor (by exact_mod_cast hx1)
    have hm_cast : (m : ℝ) = (Nat.floor x : ℝ) - 1 := by
      simp only [m]
      rw [Nat.cast_sub hfl_ge1]; norm_num
    have hy1 : 1 ≤ y := by
      have := Nat.floor_le (le_of_lt hx_pos)
      dsimp [y]; linarith
    have hy2 : y ≤ 2 := by
      have := Nat.lt_floor_add_one x
      dsimp [y]; linarith
    have hstep : ∀ k : ℕ, Real.Gamma (y + (k : ℝ)) ≤ (y + (k : ℝ)) ^ k := by
      intro k
      induction k with
      | zero =>
        simpa using real_Gamma_le_one_of_Icc hy1 hy2
      | succ k ih =>
        have hpos : 0 < y + (k : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) k]
        have hcast : y + ((k + 1 : ℕ) : ℝ) = (y + (k : ℝ)) + 1 := by push_cast; ring
        rw [hcast, Real.Gamma_add_one (ne_of_gt hpos)]
        have h1 : (y + (k : ℝ)) * Real.Gamma (y + (k : ℝ)) ≤
            (y + (k : ℝ)) * (y + (k : ℝ)) ^ k :=
          mul_le_mul_of_nonneg_left ih (le_of_lt hpos)
        have h2 : (y + (k : ℝ)) ^ (k + 1) ≤ (y + (k : ℝ) + 1) ^ (k + 1) :=
          pow_le_pow_left₀ (le_of_lt hpos) (by linarith) (k + 1)
        calc (y + (k : ℝ)) * Real.Gamma (y + (k : ℝ))
            ≤ (y + (k : ℝ)) * (y + (k : ℝ)) ^ k := h1
          _ = (y + (k : ℝ)) ^ (k + 1) := by rw [pow_succ']
          _ ≤ (y + (k : ℝ) + 1) ^ (k + 1) := h2
    have hxy : y + (m : ℝ) = x := by dsimp [y]; ring
    have hGx_le : Real.Gamma x ≤ x ^ m := by
      have := hstep m
      rwa [hxy] at this
    have hm_le_x : (m : ℝ) ≤ x := by
      have := Nat.floor_le (le_of_lt hx_pos)
      linarith
    have hpow_le : x ^ m ≤ Real.exp (2 * (x + 1) ^ (3 / 2 : ℝ)) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos hx_pos]
      apply Real.exp_le_exp.mpr
      have hlog : Real.log x ≤ 2 * (x + 1) ^ (1 / 2 : ℝ) :=
        le_trans (Real.log_le_log hx_pos (by linarith)) (real_log_le_two_rpow_half (by linarith))
      have hmul : Real.log x * (m : ℝ) ≤ (2 * (x + 1) ^ (1 / 2 : ℝ)) * (x + 1) := by
        have hlog_nn : 0 ≤ Real.log x := Real.log_nonneg hx1
        exact mul_le_mul hlog (by linarith) (Nat.cast_nonneg m) (by positivity)
      have hpow_add : (x + 1) ^ (1 / 2 : ℝ) * (x + 1) = (x + 1) ^ (3 / 2 : ℝ) := by
        rw [mul_comm, ← Real.sqrt_eq_rpow]
        exact mul_sqrt_eq_rpow_three_halves (by linarith)
      linarith
    have hexp_pos : 0 < Real.exp (2 * (x + 1) ^ (3 / 2 : ℝ)) := Real.exp_pos _
    linarith

/-- Helper: global growth bound for `riemannXi s` on the right half-plane `1 / 2 ≤ s.re`. -/
private lemma riemannXi_norm_le_of_half_le_re {s : ℂ} (hs : 1 / 2 ≤ s.re) :
    ‖riemannXi s‖ ≤ Real.exp (6 * (‖s‖ + 2) ^ (3 / 2 : ℝ)) := by
  by_cases hs1 : s = 1
  · subst hs1
    simp only [riemannXi, sub_self, mul_zero, zero_mul, zero_add, norm_one]
    exact Real.one_le_exp (by positivity)
  · have hs0 : s ≠ 0 := by intro h0; rw [h0] at hs; simp at hs; linarith
    have hs_re_pos : 0 < s.re := by linarith
    rw [riemannXi_eq_mul_completedRiemannZeta hs0 hs1]
    have hcomp_eq : completedRiemannZeta s = Complex.Gammaℝ s * riemannZeta s := by
      have hdef := riemannZeta_def_of_ne_zero hs0
      have hGne : Complex.Gammaℝ s ≠ 0 := Complex.Gammaℝ_ne_zero_of_re_pos hs_re_pos
      rw [hdef, mul_div_cancel₀ _ hGne]
    rw [hcomp_eq, Complex.Gammaℝ_def]
    have hrew : s * (s - 1) * ((Real.pi : ℂ) ^ (-s / 2) * Complex.Gamma (s / 2) * riemannZeta s) =
        s * (Real.pi : ℂ) ^ (-s / 2) * Complex.Gamma (s / 2) * ((s - 1) * riemannZeta s) := by ring
    rw [hrew, norm_mul, norm_mul, norm_mul]
    have hzeta_bound : ‖(s - 1) * riemannZeta s‖ ≤ 4 * (‖s‖ + 1) ^ 2 := by
      rw [norm_mul]
      have hz := riemannZeta_norm_le_of_re_pos hs_re_pos hs1
      have hs1_ne : ‖s - 1‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hs1)
      have hs1_le : ‖s - 1‖ ≤ ‖s‖ + 1 := by simpa using norm_sub_le s 1
      have hdiv_le : ‖s‖ / s.re ≤ 2 * ‖s‖ := by
        rw [div_le_iff₀ hs_re_pos]; nlinarith [norm_nonneg s]
      have h1 : ‖s - 1‖ * ‖riemannZeta s‖ ≤ ‖s - 1‖ * (1 + 1 / ‖s - 1‖ + 2 * ‖s‖) :=
        mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
      have h2 : ‖s - 1‖ * (1 + 1 / ‖s - 1‖ + 2 * ‖s‖) = ‖s - 1‖ + 1 + 2 * ‖s - 1‖ * ‖s‖ := by
        field_simp [hs1_ne]
      nlinarith [norm_nonneg s, norm_nonneg (s - 1)]
    have hpi_le : ‖(Real.pi : ℂ) ^ (-s / 2)‖ ≤ 1 := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos]
      have hre : (-s / 2).re ≤ 0 := by simp; linarith
      exact Real.rpow_le_one_of_one_le_of_nonpos (le_trans (by norm_num) Real.two_le_pi) hre
    have hGamma_le : ‖Complex.Gamma (s / 2)‖ ≤ 4 * Real.exp (2 * (‖s‖ + 2) ^ (3 / 2 : ℝ)) := by
      have hs2_re : 1 / 4 ≤ (s / 2).re := by simp; linarith
      have h1 := norm_complex_Gamma_le_real_Gamma_re (by linarith : 0 < (s / 2).re)
      have h2 := real_Gamma_le_exp_three_halves hs2_re
      have hre_le : (s / 2).re + 1 ≤ ‖s‖ + 2 := by
        have hre : (s / 2).re = s.re / 2 := by simp
        have hle := Complex.re_le_norm s
        linarith [norm_nonneg s]
      have hexp_mono : Real.exp (2 * ((s / 2).re + 1) ^ (3 / 2 : ℝ)) ≤
          Real.exp (2 * (‖s‖ + 2) ^ (3 / 2 : ℝ)) := by
        apply Real.exp_le_exp.mpr
        have hp := Real.rpow_le_rpow (by linarith) hre_le (by norm_num : (0 : ℝ) ≤ 3 / 2)
        linarith
      linarith
    have hprod_le : ‖s‖ * ‖(Real.pi : ℂ) ^ (-s / 2)‖ * ‖Complex.Gamma (s / 2)‖ *
        ‖(s - 1) * riemannZeta s‖ ≤
        16 * (‖s‖ + 2) ^ 3 * Real.exp (2 * (‖s‖ + 2) ^ (3 / 2 : ℝ)) := by
      have ha : ‖s‖ * ‖(Real.pi : ℂ) ^ (-s / 2)‖ ≤ ‖s‖ + 2 := by
        calc ‖s‖ * ‖(Real.pi : ℂ) ^ (-s / 2)‖ ≤ ‖s‖ * 1 :=
              mul_le_mul_of_nonneg_left hpi_le (norm_nonneg s)
          _ ≤ ‖s‖ + 2 := by linarith
      have hb : ‖s‖ * ‖(Real.pi : ℂ) ^ (-s / 2)‖ * ‖Complex.Gamma (s / 2)‖ ≤
          (‖s‖ + 2) * (4 * Real.exp (2 * (‖s‖ + 2) ^ (3 / 2 : ℝ))) :=
        mul_le_mul ha hGamma_le (norm_nonneg _) (by positivity)
      have hc : ‖(s - 1) * riemannZeta s‖ ≤ 4 * (‖s‖ + 2) ^ 2 := by
        nlinarith [norm_nonneg s]
      have hd := mul_le_mul hb hc (norm_nonneg _) (by positivity)
      linarith
    let u : ℝ := ‖s‖ + 2
    have hu2 : 2 ≤ u := by dsimp [u]; linarith [norm_nonneg s]
    have hu_pos : 0 < u := by linarith
    have hpoly_le : 16 * u ^ 3 ≤ Real.exp (4 * u ^ (3 / 2 : ℝ)) := by
      have h16_le : (16 : ℝ) ≤ u ^ 4 := by simpa [show (16 : ℝ) = 2 ^ 4 by norm_num] using pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hu2 4
      have h16u3 : 16 * u ^ 3 ≤ u ^ 7 := by nlinarith
      have hu7 : u ^ 7 ≤ Real.exp (4 * u ^ (3 / 2 : ℝ)) := by
        rw [← Real.rpow_natCast, Real.rpow_def_of_pos hu_pos]
        apply Real.exp_le_exp.mpr
        have hlog2 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
        have hlog_half : Real.log u ≤ u / 2 := by
          have h1 := Real.log_le_sub_one_of_pos (by linarith : 0 < u / 2)
          rw [Real.log_div (ne_of_gt hu_pos) (by norm_num)] at h1
          linarith
        have hu_le : u ≤ u ^ (3 / 2 : ℝ) := by
          have h1 : u = u ^ (1 : ℝ) := (Real.rpow_one u).symm
          conv_lhs => rw [h1]
          exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
        push_cast
        linarith
      exact le_trans h16u3 hu7
    calc ‖s‖ * ‖(Real.pi : ℂ) ^ (-s / 2)‖ * ‖Complex.Gamma (s / 2)‖ * ‖(s - 1) * riemannZeta s‖
        ≤ 16 * u ^ 3 * Real.exp (2 * u ^ (3 / 2 : ℝ)) := hprod_le
      _ ≤ Real.exp (4 * u ^ (3 / 2 : ℝ)) * Real.exp (2 * u ^ (3 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_right hpoly_le (le_of_lt (Real.exp_pos _))
      _ = Real.exp (6 * u ^ (3 / 2 : ℝ)) := by rw [← Real.exp_add]; congr 1; ring

/-- **UNCONDITIONAL GLOBAL ORDER-3/2 GROWTH BOUND FOR `riemannXi`** on ALL of `ℂ`:
    For EVERY `s : ℂ`, `‖riemannXi s‖ ≤ Real.exp (12 * (‖s‖ + 2) ^ (3 / 2 : ℝ))`. -/
theorem riemannXi_norm_le_order_three_halves (s : ℂ) :
    ‖riemannXi s‖ ≤ Real.exp (12 * (‖s‖ + 2) ^ (3 / 2 : ℝ)) := by
  by_cases hre : 1 / 2 ≤ s.re
  · calc ‖riemannXi s‖
        ≤ Real.exp (6 * (‖s‖ + 2) ^ (3 / 2 : ℝ)) := riemannXi_norm_le_of_half_le_re hre
      _ ≤ Real.exp (12 * (‖s‖ + 2) ^ (3 / 2 : ℝ)) := by
          apply Real.exp_le_exp.mpr
          have : 0 ≤ (‖s‖ + 2) ^ (3 / 2 : ℝ) := by positivity
          linarith
  · have hre' : 1 / 2 ≤ (1 - s).re := by simp; linarith
    rw [← riemannXi_one_sub]
    calc ‖riemannXi (1 - s)‖
        ≤ Real.exp (6 * (‖1 - s‖ + 2) ^ (3 / 2 : ℝ)) := riemannXi_norm_le_of_half_le_re hre'
      _ ≤ Real.exp (12 * (‖s‖ + 2) ^ (3 / 2 : ℝ)) := by
          apply Real.exp_le_exp.mpr
          have h1s : ‖1 - s‖ + 2 ≤ (3 / 2 : ℝ) * (‖s‖ + 2) := by
            have htri : ‖1 - s‖ ≤ 1 + ‖s‖ := by simpa using norm_sub_le (1 : ℂ) s
            linarith [norm_nonneg s]
          have hp1 : (‖1 - s‖ + 2) ^ (3 / 2 : ℝ) ≤ ((3 / 2 : ℝ) * (‖s‖ + 2)) ^ (3 / 2 : ℝ) :=
            Real.rpow_le_rpow (by positivity) h1s (by norm_num)
          rw [Real.mul_rpow (by norm_num) (by positivity)] at hp1
          have h32_le : (3 / 2 : ℝ) ^ (3 / 2 : ℝ) ≤ 2 := by
            have hsq : ((3 / 2 : ℝ) ^ (3 / 2 : ℝ)) ^ 2 = (3 / 2 : ℝ) ^ 3 := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
              norm_num
            have hcube : (3 / 2 : ℝ) ^ 3 ≤ 2 ^ 2 := by norm_num
            nlinarith [Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 2) (3 / 2 : ℝ)]
          have hmul : (3 / 2 : ℝ) ^ (3 / 2 : ℝ) * (‖s‖ + 2) ^ (3 / 2 : ℝ) ≤
              2 * (‖s‖ + 2) ^ (3 / 2 : ℝ) :=
            mul_le_mul_of_nonneg_right h32_le (by positivity)
          linarith

/-- Global exponential bound for `weierstrassE1`: `‖E₁(z)‖ ≤ exp (2 * ‖z‖)` for ALL `z : ℂ`. -/
private lemma weierstrassE1_norm_le_exp_two_norm (z : ℂ) :
    ‖weierstrassE1 z‖ ≤ Real.exp (2 * ‖z‖) := by
  unfold weierstrassE1
  rw [norm_mul, Complex.norm_exp]
  have h1 : ‖1 - z‖ ≤ Real.exp ‖z‖ := by
    have htri : ‖(1 : ℂ) - z‖ ≤ ‖z‖ + 1 := by
      have := norm_sub_le (1 : ℂ) z; simp at this; linarith
    exact le_trans htri (Real.add_one_le_exp ‖z‖)
  have h2 : Real.exp z.re ≤ Real.exp ‖z‖ := Real.exp_le_exp.mpr (Complex.re_le_norm z)
  calc ‖1 - z‖ * Real.exp z.re
      ≤ Real.exp ‖z‖ * Real.exp ‖z‖ := mul_le_mul h1 h2 (le_of_lt (Real.exp_pos _)) (by positivity)
    _ = Real.exp (2 * ‖z‖) := by rw [← Real.exp_add]; congr 1; ring

/-- Small-argument quadratic exponential bound: `‖E₁(z)‖ ≤ exp (‖z‖^2)` whenever `‖z‖ ≤ 1 / 2`. -/
private lemma weierstrassE1_norm_le_exp_sq {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) :
    ‖weierstrassE1 z‖ ≤ Real.exp (‖z‖ ^ 2) := by
  have htri : ‖weierstrassE1 z‖ ≤ 1 + ‖weierstrassE1 z - 1‖ := by
    have := norm_le_insert' (weierstrassE1 z) 1
    simpa [add_comm] using this
  have hE1 := weierstrassE1_norm_sub_one_le z
  have hexp_half : Real.exp ‖z‖ ≤ 2 := by
    have h1 : Real.exp ‖z‖ ≤ Real.exp (1 / 2 : ℝ) := Real.exp_le_exp.mpr hz
    have h2 : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by
      rw [← Real.exp_nat_mul]; norm_num
    have h3 : Real.exp (1 : ℝ) < 4 := by have := Real.exp_one_lt_d9; linarith
    nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  have hquad : ‖weierstrassE1 z - 1‖ ≤ ‖z‖ ^ 2 := by
    have h1 : (1 / 2 : ℝ) * ‖z‖ ^ 2 * Real.exp ‖z‖ ≤ (1 / 2 : ℝ) * ‖z‖ ^ 2 * 2 :=
      mul_le_mul_of_nonneg_left hexp_half (by positivity)
    linarith
  calc ‖weierstrassE1 z‖
      ≤ ‖z‖ ^ 2 + 1 := by linarith
    _ ≤ Real.exp (‖z‖ ^ 2) := Real.add_one_le_exp _

/-- General norm-exponential bound for convergent infinite products. -/
private lemma norm_tprod_le_exp_tsum {ι : Type*} {f : ι → ℂ} {a : ι → ℝ}
    (hf : Multipliable f) (ha_nn : ∀ i, 0 ≤ a i) (ha_sum : Summable a)
    (hle : ∀ i, ‖f i‖ ≤ Real.exp (a i)) :
    ‖∏' i, f i‖ ≤ Real.exp (∑' i, a i) := by
  have hprod_norm := hf.hasProd.norm
  refine le_of_tendsto hprod_norm (Filter.Eventually.of_forall fun t => ?_)
  rw [norm_prod]
  have hfin_le : ∏ i ∈ t, ‖f i‖ ≤ ∏ i ∈ t, Real.exp (a i) := by
    classical
    induction t using Finset.induction_on with
    | empty => simp
    | @insert x s hx ih =>
      rw [Finset.prod_insert hx, Finset.prod_insert hx]
      exact mul_le_mul (hle x) ih (Finset.prod_nonneg (fun _ _ => norm_nonneg _))
        (le_of_lt (Real.exp_pos _))
  calc ∏ i ∈ t, ‖f i‖
      ≤ ∏ i ∈ t, Real.exp (a i) := hfin_le
    _ = Real.exp (∑ i ∈ t, a i) := (Real.exp_sum t a).symm
    _ ≤ Real.exp (∑' i, a i) :=
        Real.exp_le_exp.mpr (ha_sum.sum_le_tsum t (fun i _ => ha_nn i))

/-- Telescoping upper bound: `∑ k ∈ Finset.Ico 4 M, (Real.sqrt k)⁻¹ ≤ 2 * Real.sqrt M`. -/
private lemma sum_inv_sqrt_le (M : ℕ) :
    (∑ k ∈ Finset.Ico 4 M, (Real.sqrt (k : ℝ))⁻¹) ≤ 2 * Real.sqrt (M : ℝ) := by
  by_cases hM : M ≤ 4
  · have : Finset.Ico 4 M = ∅ := Finset.Ico_eq_empty (by omega)
    rw [this, Finset.sum_empty]; positivity
  · push Not at hM
    have hstep : ∀ k ∈ Finset.Ico 4 M,
        (Real.sqrt (k : ℝ))⁻¹ ≤ 2 * (Real.sqrt (k : ℝ) - Real.sqrt ((k - 1 : ℕ) : ℝ)) := by
      intro k hk
      have hk4 : 4 ≤ k := (Finset.mem_Ico.mp hk).1
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
      have hk1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k - 1)
      have hsq_pos : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr hk_pos
      have hdiff : Real.sqrt (k : ℝ) ^ 2 - Real.sqrt ((k - 1 : ℕ) : ℝ) ^ 2 = 1 := by
        rw [Real.sq_sqrt (le_of_lt hk_pos), Real.sq_sqrt (le_of_lt hk1_pos),
          Nat.cast_sub (by omega : 1 ≤ k)]
        simp
      have hsq1_le : Real.sqrt ((k - 1 : ℕ) : ℝ) ≤ Real.sqrt (k : ℝ) :=
        Real.sqrt_le_sqrt (by exact_mod_cast (by omega : k - 1 ≤ k))
      have hsub_ge : 1 ≤ (Real.sqrt (k : ℝ) - Real.sqrt ((k - 1 : ℕ) : ℝ)) * (2 * Real.sqrt (k : ℝ)) := by
        nlinarith
      rw [inv_le_iff_one_le_mul₀' hsq_pos]
      linarith
    have htele : ∀ n : ℕ, 4 ≤ n →
        (∑ k ∈ Finset.Ico 4 n, 2 * (Real.sqrt (k : ℝ) - Real.sqrt ((k - 1 : ℕ) : ℝ))) =
        2 * (Real.sqrt ((n - 1 : ℕ) : ℝ) - Real.sqrt (3 : ℝ)) := by
      intro n hn
      induction n with
      | zero => omega
      | succ n ih =>
        by_cases hn4 : n = 3
        · subst hn4; simp
        · have hn_ge : 4 ≤ n := by omega
          rw [Finset.sum_Ico_succ_top hn_ge, ih hn_ge]
          have hsub : n + 1 - 1 = n := by omega
          rw [hsub]; ring
    calc (∑ k ∈ Finset.Ico 4 M, (Real.sqrt (k : ℝ))⁻¹)
        ≤ ∑ k ∈ Finset.Ico 4 M, 2 * (Real.sqrt (k : ℝ) - Real.sqrt ((k - 1 : ℕ) : ℝ)) :=
          Finset.sum_le_sum hstep
      _ = 2 * (Real.sqrt ((M - 1 : ℕ) : ℝ) - Real.sqrt (3 : ℝ)) := htele M (by omega)
      _ ≤ 2 * Real.sqrt (M : ℝ) := by
          have h1 : Real.sqrt ((M - 1 : ℕ) : ℝ) ≤ Real.sqrt (M : ℝ) :=
            Real.sqrt_le_sqrt (by exact_mod_cast (by omega : M - 1 ≤ M))
          have h2 : 0 ≤ Real.sqrt (3 : ℝ) := Real.sqrt_nonneg 3
          linarith

/-- Telescoping tail bound: for `M ≥ 4` and any `N`,
    `∑ k ∈ Finset.Ico M N, ((k : ℝ) ^ (3 / 2 : ℝ))⁻¹ ≤ 2 / Real.sqrt (M - 1)`. -/
private lemma sum_inv_rpow_three_halves_tail_le {M N : ℕ} (hM : 4 ≤ M) :
    (∑ k ∈ Finset.Ico M N, ((k : ℝ) ^ (3 / 2 : ℝ))⁻¹) ≤
      2 / Real.sqrt ((M - 1 : ℕ) : ℝ) := by
  by_cases hMN : N ≤ M
  · have : Finset.Ico M N = ∅ := Finset.Ico_eq_empty (by omega)
    rw [this, Finset.sum_empty]; positivity
  · push Not at hMN
    have hstep : ∀ k ∈ Finset.Ico M N,
        ((k : ℝ) ^ (3 / 2 : ℝ))⁻¹ ≤
          2 * ((Real.sqrt ((k - 1 : ℕ) : ℝ))⁻¹ - (Real.sqrt (k : ℝ))⁻¹) := by
      intro k hk
      have hkM : M ≤ k := (Finset.mem_Ico.mp hk).1
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
      have hk1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k - 1)
      have hsq_pos : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr hk_pos
      have hsq1_pos : 0 < Real.sqrt ((k - 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr hk1_pos
      have hk32 : (k : ℝ) ^ (3 / 2 : ℝ) = (k : ℝ) * Real.sqrt (k : ℝ) :=
        (mul_sqrt_eq_rpow_three_halves hk_pos).symm
      rw [hk32]
      have hdiff_sq : Real.sqrt (k : ℝ) ^ 2 - Real.sqrt ((k - 1 : ℕ) : ℝ) ^ 2 = 1 := by
        rw [Real.sq_sqrt (le_of_lt hk_pos), Real.sq_sqrt (le_of_lt hk1_pos),
          Nat.cast_sub (by omega : 1 ≤ k)]
        simp
      have hsq1_le : Real.sqrt ((k - 1 : ℕ) : ℝ) ≤ Real.sqrt (k : ℝ) :=
        Real.sqrt_le_sqrt (by exact_mod_cast (by omega : k - 1 ≤ k))
      have hsub_ge : 1 ≤ (Real.sqrt (k : ℝ) - Real.sqrt ((k - 1 : ℕ) : ℝ)) * (2 * Real.sqrt (k : ℝ)) := by
        nlinarith
      have hden_pos : 0 < (k : ℝ) * Real.sqrt (k : ℝ) := mul_pos hk_pos hsq_pos
      have hgoal : ((k : ℝ) * Real.sqrt (k : ℝ))⁻¹ ≤
          2 * (Real.sqrt (k : ℝ) - Real.sqrt ((k - 1 : ℕ) : ℝ)) /
            (Real.sqrt ((k - 1 : ℕ) : ℝ) * Real.sqrt (k : ℝ)) := by
        rw [inv_eq_one_div, div_le_div_iff₀ hden_pos (mul_pos hsq1_pos hsq_pos)]
        have hk_eq : (k : ℝ) = Real.sqrt (k : ℝ) * Real.sqrt (k : ℝ) :=
          (Real.mul_self_sqrt (le_of_lt hk_pos)).symm
        nlinarith
      have halg : 2 * ((Real.sqrt ((k - 1 : ℕ) : ℝ))⁻¹ - (Real.sqrt (k : ℝ))⁻¹) =
          2 * (Real.sqrt (k : ℝ) - Real.sqrt ((k - 1 : ℕ) : ℝ)) /
            (Real.sqrt ((k - 1 : ℕ) : ℝ) * Real.sqrt (k : ℝ)) := by
        field_simp [ne_of_gt hsq1_pos, ne_of_gt hsq_pos]
      linarith
    have htele : ∀ n : ℕ, M ≤ n →
        (∑ k ∈ Finset.Ico M n,
          2 * ((Real.sqrt ((k - 1 : ℕ) : ℝ))⁻¹ - (Real.sqrt (k : ℝ))⁻¹)) =
        2 * ((Real.sqrt ((M - 1 : ℕ) : ℝ))⁻¹ - (Real.sqrt ((n - 1 : ℕ) : ℝ))⁻¹) := by
      intro n hn
      induction n with
      | zero => omega
      | succ n ih =>
        by_cases hnM : n = M - 1
        · have : n + 1 = M := by omega
          rw [this, Finset.Ico_self, Finset.sum_empty]; ring
        · have hn_ge : M ≤ n := by omega
          rw [Finset.sum_Ico_succ_top hn_ge, ih hn_ge]
          have hsub : n + 1 - 1 = n := by omega
          rw [hsub]; ring
    calc (∑ k ∈ Finset.Ico M N, ((k : ℝ) ^ (3 / 2 : ℝ))⁻¹)
        ≤ ∑ k ∈ Finset.Ico M N,
            2 * ((Real.sqrt ((k - 1 : ℕ) : ℝ))⁻¹ - (Real.sqrt (k : ℝ))⁻¹) :=
          Finset.sum_le_sum hstep
      _ = 2 * ((Real.sqrt ((M - 1 : ℕ) : ℝ))⁻¹ - (Real.sqrt ((N - 1 : ℕ) : ℝ))⁻¹) :=
          htele N (by omega)
      _ ≤ 2 / Real.sqrt ((M - 1 : ℕ) : ℝ) := by
          rw [div_eq_mul_inv]
          have : 0 ≤ (Real.sqrt ((N - 1 : ℕ) : ℝ))⁻¹ := inv_nonneg.mpr (Real.sqrt_nonneg _)
          linarith

/-- Helper: upper-strip finite-sum bound for the Weierstrass exponent `a`. -/
private lemma upperStrip_weierstrass_sum_le (s : ℂ) (tU : Finset NontrivialZetaZero)
    (htU : ∀ ρ ∈ tU, 4 ≤ ρ.1.im) :
    (∑ ρ ∈ tU,
      (if ‖ρ.1‖ ≤ 2 * (‖s‖ + 2) then 2 * ‖s‖ / ‖ρ.1‖ else ‖s‖ ^ 2 * (‖ρ.1‖ ^ 2)⁻¹)) ≤
      (10 * (4 * Real.sqrt 132 / Real.log (31 / 30))) * (‖s‖ + 2) ^ (3 / 2 : ℝ) := by
  classical
  let R : ℝ := ‖s‖ + 2
  have hR2 : 2 ≤ R := by dsimp [R]; linarith [norm_nonneg s]
  have hR_pos : 0 < R := by linarith
  let Kden : ℝ := 4 * Real.sqrt 132 / Real.log (31 / 30)
  have hlog31 : 0 < Real.log (31 / 30 : ℝ) := Real.log_pos (by norm_num)
  have hKden_pos : 0 < Kden := by positivity
  let M : ℕ := Nat.ceil (2 * R) + 1
  have hM4 : 4 ≤ M := by
    have h4r : (4 : ℝ) ≤ (Nat.ceil (2 * R) : ℝ) := le_trans (by linarith) (Nat.le_ceil (2 * R))
    have h4n : 4 ≤ Nat.ceil (2 * R) := by exact_mod_cast h4r
    omega
  have hM_gt : 2 * R < (M : ℝ) := by
    have h1 := Nat.le_ceil (2 * R)
    have h2 : (M : ℝ) = (Nat.ceil (2 * R) : ℝ) + 1 := by simp [M]
    linarith
  have hM_le : (M : ℝ) ≤ 3 * R := by
    have h1 : (Nat.ceil (2 * R) : ℝ) < 2 * R + 1 := Nat.ceil_lt_add_one (by linarith)
    have h2 : (M : ℝ) = (Nat.ceil (2 * R) : ℝ) + 1 := by simp [M]
    linarith
  have hM1_ge : 2 * R ≤ ((M - 1 : ℕ) : ℝ) := by
    have hsub : M - 1 = Nat.ceil (2 * R) := by omega
    rw [hsub]
    exact Nat.le_ceil (2 * R)
  let N : ℕ := max M (Nat.ceil (tU.sum (fun ρ => ρ.1.im)) + 1)
  have hMN : M ≤ N := le_max_left _ _
  have hρ_lt_N : ∀ ρ ∈ tU, ρ.1.im < (N : ℝ) := by
    intro ρ hρ
    have h1 : ρ.1.im ≤ tU.sum (fun x => x.1.im) :=
      Finset.single_le_sum (f := fun x : NontrivialZetaZero => x.1.im)
        (fun a ha => by linarith [htU a ha]) hρ
    have h2 : tU.sum (fun x => x.1.im) ≤ (Nat.ceil (tU.sum (fun x => x.1.im)) : ℝ) :=
      Nat.le_ceil _
    have h3 : ((Nat.ceil (tU.sum (fun x => x.1.im)) + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast le_max_right M _
    push_cast at h3
    linarith
  -- Majorize each term by g(z) depending only on z.im
  let g : ℂ → ℝ := fun z => if z.im < (M : ℝ) then 2 * R / z.im else R ^ 2 * (z.im ^ 2)⁻¹
  have hg_nn : ∀ z : ℂ, 0 ≤ z.im → 0 ≤ g z := by
    intro z hz; dsimp [g]; split_ifs <;> positivity
  let S_c : Finset ℂ := tU.image (fun ρ => ρ.1)
  have hle_img :
      (∑ ρ ∈ tU, (if ‖ρ.1‖ ≤ 2 * R then 2 * ‖s‖ / ‖ρ.1‖ else ‖s‖ ^ 2 * (‖ρ.1‖ ^ 2)⁻¹)) ≤
      ∑ z ∈ S_c, g z := by
    rw [Finset.sum_image (fun a _ b _ h => Subtype.ext h)]
    refine Finset.sum_le_sum fun ρ hρ => ?_
    have him4 : 4 ≤ ρ.1.im := htU ρ hρ
    have him_pos : 0 < ρ.1.im := by linarith
    have him_le : ρ.1.im ≤ ‖ρ.1‖ := by
      have h1 := Complex.abs_im_le_norm ρ.1
      rwa [abs_of_nonneg (by linarith)] at h1
    dsimp [g]
    by_cases hlt : ρ.1.im < (M : ℝ)
    · simp only [hlt, ↓reduceIte]
      split_ifs with hle
      · exact div_le_div₀ (by linarith) (by linarith [norm_nonneg s]) him_pos him_le
      · push Not at hle
        have h1 : ‖s‖ ^ 2 * (‖ρ.1‖ ^ 2)⁻¹ ≤ R ^ 2 * (2 * R * ρ.1.im)⁻¹ := by
          have hsq : ‖s‖ ^ 2 ≤ R ^ 2 := by nlinarith [norm_nonneg s]
          have hden : 2 * R * ρ.1.im ≤ ‖ρ.1‖ ^ 2 := by nlinarith
          exact mul_le_mul hsq (inv_anti₀ (by positivity) hden) (by positivity) (by positivity)
        have h2 : R ^ 2 * (2 * R * ρ.1.im)⁻¹ = R / (2 * ρ.1.im) := by
          field_simp [ne_of_gt hR_pos, ne_of_gt him_pos]
        have h3 : R / (2 * ρ.1.im) ≤ 2 * R / ρ.1.im := by
          rw [div_le_div_iff₀ (by positivity) him_pos]; nlinarith
        linarith
    · simp only [hlt, ↓reduceIte]
      push Not at hlt
      have hgt : ¬ ‖ρ.1‖ ≤ 2 * R := by linarith
      simp only [hgt, ↓reduceIte]
      have hsq : ‖s‖ ^ 2 ≤ R ^ 2 := by nlinarith [norm_nonneg s]
      have hinv : (‖ρ.1‖ ^ 2)⁻¹ ≤ (ρ.1.im ^ 2)⁻¹ :=
        inv_anti₀ (sq_pos_of_pos him_pos) (by nlinarith)
      exact mul_le_mul hsq hinv (by positivity) (by positivity)
  have hsub_union : S_c ⊆ (Finset.Ico 4 N).biUnion (fun k => stripZerosFinset (k : ℝ) ((k : ℝ) + 1)) := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨ρ, hρ, rfl⟩
    simp only [Finset.mem_biUnion, Finset.mem_Ico, stripZerosFinset, Set.Finite.mem_toFinset,
      stripZerosIn, Set.mem_ofPred_eq]
    have him4 : 4 ≤ ρ.1.im := htU ρ hρ
    let k : ℕ := Nat.floor ρ.1.im
    have hk4 : 4 ≤ k := Nat.le_floor (by exact_mod_cast him4)
    have hkN : k < N := (Nat.floor_lt (by linarith)).mpr (hρ_lt_N ρ hρ)
    exact ⟨k, ⟨hk4, hkN⟩, ρ.2.1, ρ.2.2.1,
      Nat.floor_le (by linarith), le_of_lt (Nat.lt_floor_add_one ρ.1.im), ρ.2.2.2⟩
  have hle_units :
      (∑ z ∈ S_c, g z) ≤
      ∑ k ∈ Finset.Ico 4 N, ∑ z ∈ stripZerosFinset (k : ℝ) ((k : ℝ) + 1), g z := by
    have hnn_union : ∀ z ∈ (Finset.Ico 4 N).biUnion (fun k => stripZerosFinset (k : ℝ) ((k : ℝ) + 1)),
        0 ≤ g z := by
      intro z hz
      rcases Finset.mem_biUnion.mp hz with ⟨k, hk, hz'⟩
      simp only [stripZerosFinset, Set.Finite.mem_toFinset, stripZerosIn, Set.mem_ofPred_eq] at hz'
      exact hg_nn z (by linarith [Nat.cast_nonneg (α := ℝ) k, hz'.2.2.1])
    calc (∑ z ∈ S_c, g z)
        ≤ ∑ z ∈ (Finset.Ico 4 N).biUnion (fun k => stripZerosFinset (k : ℝ) ((k : ℝ) + 1)), g z :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub_union (fun z hz _ => hnn_union z hz)
      _ ≤ ∑ k ∈ Finset.Ico 4 N, ∑ z ∈ stripZerosFinset (k : ℝ) ((k : ℝ) + 1), g z := by
          have hbi : ∀ (u : Finset ℕ), (∀ k ∈ u, 4 ≤ k) →
              (∑ z ∈ u.biUnion (fun k => stripZerosFinset (k : ℝ) ((k : ℝ) + 1)), g z) ≤
              ∑ k ∈ u, ∑ z ∈ stripZerosFinset (k : ℝ) ((k : ℝ) + 1), g z := by
            intro u hu
            induction u using Finset.induction_on with
            | empty => simp
            | @insert a u ha ih =>
              rw [Finset.biUnion_insert, Finset.sum_insert ha]
              have hunion := Finset.sum_union_inter
                (s₁ := stripZerosFinset (a : ℝ) ((a : ℝ) + 1))
                (s₂ := u.biUnion (fun k => stripZerosFinset (k : ℝ) ((k : ℝ) + 1))) (f := g)
              have hinter : 0 ≤ ∑ z ∈ stripZerosFinset (a : ℝ) ((a : ℝ) + 1) ∩
                  u.biUnion (fun k => stripZerosFinset (k : ℝ) ((k : ℝ) + 1)), g z :=
                Finset.sum_nonneg fun z hz => by
                  have hz1 := (Finset.mem_inter.mp hz).1
                  simp only [stripZerosFinset, Set.Finite.mem_toFinset, stripZerosIn,
                    Set.mem_ofPred_eq] at hz1
                  exact hg_nn z (by linarith [Nat.cast_nonneg (α := ℝ) a, hz1.2.2.1])
              have ih' := ih (fun k hk => hu k (Finset.mem_insert_of_mem hk))
              linarith
          exact hbi (Finset.Ico 4 N) (fun k hk => (Finset.mem_Ico.mp hk).1)
  -- Split Ico 4 N = Ico 4 M ∪ Ico M N
  have hIco_split :
      (∑ k ∈ Finset.Ico 4 N, ∑ z ∈ stripZerosFinset (k : ℝ) ((k : ℝ) + 1), g z) =
      (∑ k ∈ Finset.Ico 4 M, ∑ z ∈ stripZerosFinset (k : ℝ) ((k : ℝ) + 1), g z) +
      (∑ k ∈ Finset.Ico M N, ∑ z ∈ stripZerosFinset (k : ℝ) ((k : ℝ) + 1), g z) :=
    (Finset.sum_Ico_consecutive _ hM4 hMN).symm
  -- Density bound on each unit strip: #(stripZerosFinset k (k+1)) ≤ Kden * Real.sqrt k
  have hstrip_card : ∀ k : ℕ, 4 ≤ k →
      ((stripZerosFinset (k : ℝ) ((k : ℝ) + 1)).card : ℝ) ≤ Kden * Real.sqrt (k : ℝ) := by
    intro k hk4
    have hk4_r : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk4
    have h1 := riemann_von_mangoldt_strip_local_unconditional hk4_r
    have hlog : Real.log (132 * (k : ℝ)) ≤ 2 * Real.sqrt 132 * Real.sqrt (k : ℝ) := by
      have hpos : (0 : ℝ) < 132 * (k : ℝ) := by linarith
      have hsq : Real.log (Real.sqrt (132 * (k : ℝ))) ≤ Real.sqrt (132 * (k : ℝ)) :=
        le_trans (Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hpos)) (by linarith)
      rw [Real.log_sqrt (le_of_lt hpos), Real.sqrt_mul (by norm_num)] at hsq
      linarith
    calc ((stripZerosFinset (k : ℝ) ((k : ℝ) + 1)).card : ℝ)
        ≤ 2 * Real.log (132 * (k : ℝ)) / Real.log (31 / 30) := h1
      _ ≤ 2 * (2 * Real.sqrt 132 * Real.sqrt (k : ℝ)) / Real.log (31 / 30) :=
          div_le_div_of_nonneg_right (by linarith) (le_of_lt hlog31)
      _ = Kden * Real.sqrt (k : ℝ) := by dsimp [Kden]; ring
  -- Part 1: k ∈ Ico 4 M
  have hpart1 :
      (∑ k ∈ Finset.Ico 4 M, ∑ z ∈ stripZerosFinset (k : ℝ) ((k : ℝ) + 1), g z) ≤
      (8 * Kden) * R ^ (3 / 2 : ℝ) := by
    have hsum1 :
        (∑ k ∈ Finset.Ico 4 M, ∑ z ∈ stripZerosFinset (k : ℝ) ((k : ℝ) + 1), g z) ≤
        ∑ k ∈ Finset.Ico 4 M, (2 * Kden * R) * (Real.sqrt (k : ℝ))⁻¹ := by
      refine Finset.sum_le_sum fun k hk => ?_
      have hk4 : 4 ≤ k := (Finset.mem_Ico.mp hk).1
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
      have hsq_pos : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr hk_pos
      have hterm : ∀ z ∈ stripZerosFinset (k : ℝ) ((k : ℝ) + 1), g z ≤ 2 * R / (k : ℝ) := by
        intro z hz
        simp only [stripZerosFinset, Set.Finite.mem_toFinset, stripZerosIn, Set.mem_ofPred_eq] at hz
        have hkz : (k : ℝ) ≤ z.im := hz.2.2.1
        dsimp [g]
        split_ifs with hlt
        · exact div_le_div_of_nonneg_left (by linarith) hk_pos hkz
        · push Not at hlt
          have h1 : R ^ 2 * (z.im ^ 2)⁻¹ ≤ R ^ 2 * (2 * R * (k : ℝ))⁻¹ := by
            have hden : 2 * R * (k : ℝ) ≤ z.im ^ 2 := by nlinarith
            exact mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) hden) (by positivity)
          have h2 : R ^ 2 * (2 * R * (k : ℝ))⁻¹ = R / (2 * (k : ℝ)) := by
            field_simp [ne_of_gt hR_pos, ne_of_gt hk_pos]
          have h3 : R / (2 * (k : ℝ)) ≤ 2 * R / (k : ℝ) := by
            rw [div_le_div_iff₀ (by positivity) hk_pos]; nlinarith
          linarith
      calc (∑ z ∈ stripZerosFinset (k : ℝ) ((k : ℝ) + 1), g z)
          ≤ ∑ _z ∈ stripZerosFinset (k : ℝ) ((k : ℝ) + 1), (2 * R / (k : ℝ)) :=
            Finset.sum_le_sum hterm
        _ = ((stripZerosFinset (k : ℝ) ((k : ℝ) + 1)).card : ℝ) * (2 * R / (k : ℝ)) := by
            simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (Kden * Real.sqrt (k : ℝ)) * (2 * R / (k : ℝ)) :=
            mul_le_mul_of_nonneg_right (hstrip_card k hk4) (by positivity)
        _ = (2 * Kden * R) * (Real.sqrt (k : ℝ))⁻¹ := by
            have hk_eq : (k : ℝ) = Real.sqrt (k : ℝ) * Real.sqrt (k : ℝ) :=
              (Real.mul_self_sqrt (le_of_lt hk_pos)).symm
            field_simp [ne_of_gt hk_pos, ne_of_gt hsq_pos]
            nlinarith
    calc (∑ k ∈ Finset.Ico 4 M, ∑ z ∈ stripZerosFinset (k : ℝ) ((k : ℝ) + 1), g z)
        ≤ (2 * Kden * R) * ∑ k ∈ Finset.Ico 4 M, (Real.sqrt (k : ℝ))⁻¹ := by
          rw [Finset.mul_sum]; exact hsum1
      _ ≤ (2 * Kden * R) * (2 * Real.sqrt (M : ℝ)) :=
          mul_le_mul_of_nonneg_left (sum_inv_sqrt_le M) (by positivity)
      _ ≤ (2 * Kden * R) * (2 * (2 * Real.sqrt R)) := by
          have hsqM : Real.sqrt (M : ℝ) ≤ 2 * Real.sqrt R := by
            have : Real.sqrt (M : ℝ) ≤ Real.sqrt (4 * R) := Real.sqrt_le_sqrt (by linarith)
            rw [Real.sqrt_mul (by norm_num)] at this
            have h4 : Real.sqrt (4 : ℝ) = 2 := by
              rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
            rw [h4] at this; exact this
          exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = (8 * Kden) * R ^ (3 / 2 : ℝ) := by
          rw [← mul_sqrt_eq_rpow_three_halves hR_pos]; ring
  -- Part 2: k ∈ Ico M N
  have hpart2 :
      (∑ k ∈ Finset.Ico M N, ∑ z ∈ stripZerosFinset (k : ℝ) ((k : ℝ) + 1), g z) ≤
      (2 * Kden) * R ^ (3 / 2 : ℝ) := by
    have hsum2 :
        (∑ k ∈ Finset.Ico M N, ∑ z ∈ stripZerosFinset (k : ℝ) ((k : ℝ) + 1), g z) ≤
        ∑ k ∈ Finset.Ico M N, (Kden * R ^ 2) * ((k : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by
      refine Finset.sum_le_sum fun k hk => ?_
      have hkM : M ≤ k := (Finset.mem_Ico.mp hk).1
      have hk4 : 4 ≤ k := le_trans hM4 hkM
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
      have hsq_pos : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr hk_pos
      have hterm : ∀ z ∈ stripZerosFinset (k : ℝ) ((k : ℝ) + 1), g z ≤ R ^ 2 * ((k : ℝ) ^ 2)⁻¹ := by
        intro z hz
        simp only [stripZerosFinset, Set.Finite.mem_toFinset, stripZerosIn, Set.mem_ofPred_eq] at hz
        have hkz : (k : ℝ) ≤ z.im := hz.2.2.1
        have hMz : (M : ℝ) ≤ z.im := le_trans (by exact_mod_cast hkM) hkz
        dsimp [g]
        simp only [not_lt.mpr hMz, ↓reduceIte]
        exact mul_le_mul_of_nonneg_left (inv_anti₀ (sq_pos_of_pos hk_pos) (by nlinarith)) (by positivity)
      calc (∑ z ∈ stripZerosFinset (k : ℝ) ((k : ℝ) + 1), g z)
          ≤ ∑ _z ∈ stripZerosFinset (k : ℝ) ((k : ℝ) + 1), (R ^ 2 * ((k : ℝ) ^ 2)⁻¹) :=
            Finset.sum_le_sum hterm
        _ = ((stripZerosFinset (k : ℝ) ((k : ℝ) + 1)).card : ℝ) * (R ^ 2 * ((k : ℝ) ^ 2)⁻¹) := by
            simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (Kden * Real.sqrt (k : ℝ)) * (R ^ 2 * ((k : ℝ) ^ 2)⁻¹) :=
            mul_le_mul_of_nonneg_right (hstrip_card k hk4) (by positivity)
        _ = (Kden * R ^ 2) * ((k : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by
            have hk32 : (k : ℝ) ^ (3 / 2 : ℝ) = (k : ℝ) * Real.sqrt (k : ℝ) :=
              (mul_sqrt_eq_rpow_three_halves hk_pos).symm
            have hk_eq : (k : ℝ) = Real.sqrt (k : ℝ) * Real.sqrt (k : ℝ) :=
              (Real.mul_self_sqrt (le_of_lt hk_pos)).symm
            rw [hk32]
            field_simp [ne_of_gt hk_pos, ne_of_gt hsq_pos]
            nlinarith
    calc (∑ k ∈ Finset.Ico M N, ∑ z ∈ stripZerosFinset (k : ℝ) ((k : ℝ) + 1), g z)
        ≤ (Kden * R ^ 2) * ∑ k ∈ Finset.Ico M N, ((k : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by
          rw [Finset.mul_sum]; exact hsum2
      _ ≤ (Kden * R ^ 2) * (2 / Real.sqrt ((M - 1 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left (sum_inv_rpow_three_halves_tail_le hM4) (by positivity)
      _ ≤ (Kden * R ^ 2) * (2 / Real.sqrt R) := by
          have hsq : Real.sqrt R ≤ Real.sqrt ((M - 1 : ℕ) : ℝ) := Real.sqrt_le_sqrt (by linarith)
          have hdiv : 2 / Real.sqrt ((M - 1 : ℕ) : ℝ) ≤ 2 / Real.sqrt R :=
            div_le_div_of_nonneg_left (by norm_num) (Real.sqrt_pos.mpr hR_pos) hsq
          exact mul_le_mul_of_nonneg_left hdiv (by positivity)
      _ = (2 * Kden) * R ^ (3 / 2 : ℝ) := by
          have hR32 : R ^ (3 / 2 : ℝ) = R * Real.sqrt R :=
            (mul_sqrt_eq_rpow_three_halves hR_pos).symm
          have hR_eq : R = Real.sqrt R * Real.sqrt R := (Real.mul_self_sqrt (le_of_lt hR_pos)).symm
          rw [hR32]
          field_simp [ne_of_gt (Real.sqrt_pos.mpr hR_pos)]
          nlinarith
  linarith

/-- **UNCONDITIONAL GLOBAL ORDER-3/2 GROWTH BOUND FOR `hadamardProductAllZeros`** on ALL of `ℂ`:
    There exists a universal constant `C > 0` such that for EVERY `s : ℂ`,
      `‖hadamardProductAllZeros s‖ ≤ Real.exp (C * (‖s‖ + 2) ^ (3 / 2 : ℝ))`. -/
theorem hadamardProductAllZeros_norm_le_order_three_halves :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ,
      ‖hadamardProductAllZeros s‖ ≤ Real.exp (C * (‖s‖ + 2) ^ (3 / 2 : ℝ)) := by
  classical
  let Mbox : Set NontrivialZetaZero := {ρ | -4 < ρ.1.im ∧ ρ.1.im < 4}
  have hMbox_fin : Mbox.Finite := by
    have hsub : Subtype.val '' Mbox ⊆ stripZerosIn (-4) 4 := by
      rintro z ⟨ρ, hρ, rfl⟩
      exact ⟨ρ.2.1, ρ.2.2.1, le_of_lt hρ.1, le_of_lt hρ.2, ρ.2.2.2⟩
    exact Set.Finite.of_finite_image ((stripZerosIn_finite (-4) 4).subset hsub)
      Subtype.val_injective.injOn
  let Fmid : Finset NontrivialZetaZero := hMbox_fin.toFinset
  let Cmid : ℝ := ∑ ρ ∈ Fmid, 2 / ‖ρ.1‖
  have hCmid_nn : 0 ≤ Cmid := Finset.sum_nonneg (fun _ _ => by positivity)
  let Kden : ℝ := 4 * Real.sqrt 132 / Real.log (31 / 30)
  have hlog31 : 0 < Real.log (31 / 30 : ℝ) := Real.log_pos (by norm_num)
  have hKden_pos : 0 < Kden := by positivity
  let C : ℝ := Cmid + 20 * Kden + 1
  refine ⟨C, by positivity, fun s => ?_⟩
  let R : ℝ := ‖s‖ + 2
  have hR2 : 2 ≤ R := by dsimp [R]; linarith [norm_nonneg s]
  have hR_pos : 0 < R := by linarith
  let a : NontrivialZetaZero → ℝ :=
    fun ρ => if ‖ρ.1‖ ≤ 2 * R then 2 * ‖s‖ / ‖ρ.1‖ else ‖s‖ ^ 2 * (‖ρ.1‖ ^ 2)⁻¹
  have ha_nn : ∀ ρ, 0 ≤ a ρ := by intro ρ; dsimp [a]; split_ifs <;> positivity
  have ha_le : ∀ ρ, ‖weierstrassE1 (s / ρ.1)‖ ≤ Real.exp (a ρ) := by
    intro ρ
    dsimp [a]
    split_ifs with hle
    · have := weierstrassE1_norm_le_exp_two_norm (s / ρ.1)
      rwa [norm_div, mul_div_assoc'] at this
    · push Not at hle
      have hρ_pos : 0 < ‖ρ.1‖ := by linarith
      have hhalf : ‖s / ρ.1‖ ≤ 1 / 2 := by
        rw [norm_div, div_le_iff₀ hρ_pos]
        dsimp [R] at hle; linarith
      have := weierstrassE1_norm_le_exp_sq hhalf
      rwa [norm_div, div_pow, div_eq_mul_inv] at this
  have ha_sum : Summable a := by
    have hbase : Summable (fun ρ : NontrivialZetaZero => ‖s‖ ^ 2 * (‖ρ.1‖ ^ 2)⁻¹) :=
      summable_nontrivialZetaZeros_inv_norm_sq.mul_left _
    have hfin_diff : ({ρ : NontrivialZetaZero | a ρ ≠ ‖s‖ ^ 2 * (‖ρ.1‖ ^ 2)⁻¹}).Finite := by
      refine (finite_nontrivialZetaZeros_norm_le (2 * R)).subset fun ρ hρ => ?_
      by_contra hnot
      have hgt : ¬ ‖ρ.1‖ ≤ 2 * R := hnot
      exact hρ (by simp [a, hgt])
    exact (summable_congr_cofinite (Filter.mem_cofinite.mpr hfin_diff)).mpr hbase
  have hP_le := norm_tprod_le_exp_tsum (multipliable_hadamardProduct_allZeros s) ha_nn ha_sum ha_le
  refine le_trans hP_le (Real.exp_le_exp.mpr ?_)
  refine le_of_tendsto ha_sum.hasSum (Filter.Eventually.of_forall fun t => ?_)
  let tU := t.filter (fun ρ => 4 ≤ ρ.1.im)
  let tD := t.filter (fun ρ => ρ.1.im ≤ -4)
  let tM := t.filter (fun ρ => -4 < ρ.1.im ∧ ρ.1.im < 4)
  have hsub : t ⊆ tU ∪ (tD ∪ tM) := by
    intro ρ hρ
    simp only [Finset.mem_union, tU, tD, tM, Finset.mem_filter]
    by_cases h1 : 4 ≤ ρ.1.im
    · exact Or.inl ⟨hρ, h1⟩
    · by_cases h2 : ρ.1.im ≤ -4
      · exact Or.inr (Or.inl ⟨hρ, h2⟩)
      · exact Or.inr (Or.inr ⟨hρ, by linarith, by linarith⟩)
  have hsplit_le : (∑ ρ ∈ t, a ρ) ≤ (∑ ρ ∈ tU, a ρ) + (∑ ρ ∈ tD, a ρ) + (∑ ρ ∈ tM, a ρ) := by
    have h1 := Finset.sum_le_sum_of_subset_of_nonneg (f := a) hsub (fun ρ _ _ => ha_nn ρ)
    have h2 := Finset.sum_union_inter (s₁ := tU) (s₂ := tD ∪ tM) (f := a)
    have h3 := Finset.sum_union_inter (s₁ := tD) (s₂ := tM) (f := a)
    have hi1 : 0 ≤ ∑ ρ ∈ tU ∩ (tD ∪ tM), a ρ := Finset.sum_nonneg (fun ρ _ => ha_nn ρ)
    have hi2 : 0 ≤ ∑ ρ ∈ tD ∩ tM, a ρ := Finset.sum_nonneg (fun ρ _ => ha_nn ρ)
    linarith
  have hU_le : (∑ ρ ∈ tU, a ρ) ≤ (10 * Kden) * R ^ (3 / 2 : ℝ) :=
    upperStrip_weierstrass_sum_le s tU (fun ρ hρ => (Finset.mem_filter.mp hρ).2)
  have hD_le : (∑ ρ ∈ tD, a ρ) ≤ (10 * Kden) * R ^ (3 / 2 : ℝ) := by
    let φ : NontrivialZetaZero → NontrivialZetaZero := fun ρ =>
      ⟨starRingEnd ℂ ρ.1, nontrivialZetaZero_symm_conj ρ.2.1 ρ.2.2.1 ρ.2.2.2⟩
    have hφ_inj : Function.Injective φ := fun a b h =>
      Subtype.ext ((starRingEnd ℂ).injective (congrArg Subtype.val h))
    have hφ_norm : ∀ ρ, ‖(φ ρ).1‖ = ‖ρ.1‖ := fun ρ => by simp [φ]
    have heq : (∑ ρ ∈ tD, a ρ) = ∑ ρ ∈ tD.image φ, a ρ := by
      rw [Finset.sum_image (fun x _ y _ h => hφ_inj h)]
      refine Finset.sum_congr rfl fun ρ _ => ?_
      simp [a, hφ_norm]
    rw [heq]
    refine upperStrip_weierstrass_sum_le s (tD.image φ) fun ρ hρ => ?_
    rcases Finset.mem_image.mp hρ with ⟨x, hx, rfl⟩
    have hle4 : x.1.im ≤ -4 := (Finset.mem_filter.mp hx).2
    show 4 ≤ (starRingEnd ℂ x.1).im
    simp; linarith
  have hM_le : (∑ ρ ∈ tM, a ρ) ≤ Cmid * R ^ (3 / 2 : ℝ) := by
    have hsubM : tM ⊆ Fmid := fun ρ hρ => by
      have h := (Finset.mem_filter.mp hρ).2
      exact hMbox_fin.mem_toFinset.mpr h
    have hterm : ∀ ρ ∈ tM, a ρ ≤ R * (2 / ‖ρ.1‖) := by
      intro ρ _
      have hρ_pos : 0 < ‖ρ.1‖ := norm_pos_iff.mpr (nontrivialZetaZero_ne_zero ρ)
      dsimp [a]
      split_ifs with hle
      · rw [mul_div_assoc']
        exact div_le_div_of_nonneg_right (by linarith [norm_nonneg s]) (le_of_lt hρ_pos)
      · push Not at hle
        have h1 : ‖s‖ ^ 2 * (‖ρ.1‖ ^ 2)⁻¹ ≤ R ^ 2 * (2 * R * ‖ρ.1‖)⁻¹ := by
          have hsq : ‖s‖ ^ 2 ≤ R ^ 2 := by nlinarith [norm_nonneg s]
          have hden : 2 * R * ‖ρ.1‖ ≤ ‖ρ.1‖ ^ 2 := by nlinarith
          exact mul_le_mul hsq (inv_anti₀ (by positivity) hden) (by positivity) (by positivity)
        have h2 : R ^ 2 * (2 * R * ‖ρ.1‖)⁻¹ = R / (2 * ‖ρ.1‖) := by
          field_simp [ne_of_gt hR_pos, ne_of_gt hρ_pos]
        have h3 : R / (2 * ‖ρ.1‖) ≤ R * (2 / ‖ρ.1‖) := by
          rw [mul_div_assoc', div_le_div_iff₀ (by positivity) hρ_pos]; nlinarith
        linarith
    have hR_le : R ≤ R ^ (3 / 2 : ℝ) := by
      conv_lhs => rw [← Real.rpow_one R]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    calc (∑ ρ ∈ tM, a ρ)
        ≤ ∑ ρ ∈ tM, R * (2 / ‖ρ.1‖) := Finset.sum_le_sum hterm
      _ ≤ ∑ ρ ∈ Fmid, R * (2 / ‖ρ.1‖) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsubM (fun _ _ _ => by positivity)
      _ = R * Cmid := by rw [← Finset.mul_sum]
      _ ≤ R ^ (3 / 2 : ℝ) * Cmid := mul_le_mul_of_nonneg_right hR_le hCmid_nn
      _ = Cmid * R ^ (3 / 2 : ℝ) := mul_comm _ _
  have hR32_pos : 0 < R ^ (3 / 2 : ℝ) := by positivity
  linarith [show C * R ^ (3 / 2 : ℝ) = Cmid * R ^ (3 / 2 : ℝ) +
    (10 * Kden) * R ^ (3 / 2 : ℝ) + (10 * Kden) * R ^ (3 / 2 : ℝ) + R ^ (3 / 2 : ℝ) by
    dsimp [C]; ring]

/-- **EXACT ALGEBRAIC LOGARITHMIC-DERIVATIVE BRIDGE BETWEEN `-ζ'/ζ` AND `ξ'/ξ` (UNCONDITIONAL)**:
    For every `s : ℂ` with `0 < s.re`, `s ≠ 1`, and `riemannZeta s ≠ 0`:
      `-deriv riemannZeta s / riemannZeta s =
         1 / (s - 1) + 1 / s - (Real.log Real.pi : ℂ) / 2 +
         (1 / 2 : ℂ) * (deriv Complex.Gamma (s / 2) / Complex.Gamma (s / 2)) -
         deriv riemannXi s / riemannXi s`. -/
theorem neg_riemannZeta_logDeriv_eq_of_re_pos {s : ℂ}
    (hre : 0 < s.re) (hs1 : s ≠ 1) (hzeta : riemannZeta s ≠ 0) :
    -deriv riemannZeta s / riemannZeta s =
      1 / (s - 1) + 1 / s - (Real.log Real.pi : ℂ) / 2 +
      (1 / 2 : ℂ) * (deriv Complex.Gamma (s / 2) / Complex.Gamma (s / 2)) -
      deriv riemannXi s / riemannXi s := by
  have hs0 : s ≠ 0 := by intro h0; rw [h0] at hre; simp at hre
  have hsub_ne : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt Real.pi_pos)
  have hpi_pow_ne : (Real.pi : ℂ) ^ (-s / 2) ≠ 0 := by
    rw [Complex.cpow_def_of_ne_zero hpi_ne]; exact Complex.exp_ne_zero _
  have hGamma_ne : Complex.Gamma (s / 2) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by simp; linarith)
  have hGamma_diff : DifferentiableAt ℂ Complex.Gamma (s / 2) := by
    refine Complex.differentiableAt_Gamma (s / 2) fun m hm => ?_
    have h1 := congrArg Complex.re hm
    simp at h1
    linarith [Nat.cast_nonneg (α := ℝ) m]
  -- Local identity: riemannXi w = w * (w - 1) * π^(-w/2) * Γ(w/2) * ζ(w) near s
  have hev : riemannXi =ᶠ[nhds s]
      (fun w : ℂ => w * (w - 1) * (Real.pi : ℂ) ^ (-w / 2) *
        Complex.Gamma (w / 2) * riemannZeta w) := by
    have hopen : IsOpen ({w : ℂ | 0 < w.re} ∩ ({1}ᶜ : Set ℂ)) :=
      (isOpen_lt continuous_const Complex.continuous_re).inter isOpen_compl_singleton
    refine Filter.eventuallyEq_of_mem (hopen.mem_nhds ⟨hre, hs1⟩) fun w hw => ?_
    have hw0 : w ≠ 0 := by intro h0; rw [h0] at hw; simp at hw
    rw [riemannXi_eq_mul_completedRiemannZeta hw0 hw.2]
    have hcomp_eq : completedRiemannZeta w = Complex.Gammaℝ w * riemannZeta w := by
      have hdef := riemannZeta_def_of_ne_zero hw0
      have hGne : Complex.Gammaℝ w ≠ 0 := Complex.Gammaℝ_ne_zero_of_re_pos hw.1
      rw [hdef, mul_div_cancel₀ _ hGne]
    rw [hcomp_eq, Complex.Gammaℝ_def]
    ring
  -- Compute HasDerivAt of each of the 5 factors at s
  have hd1 : HasDerivAt (fun w : ℂ => w) 1 s := hasDerivAt_id' s
  have hd2 : HasDerivAt (fun w : ℂ => w - 1) 1 s := (hasDerivAt_id' s).sub_const 1
  have hd3 : HasDerivAt (fun w : ℂ => (Real.pi : ℂ) ^ (-w / 2))
      ((Real.pi : ℂ) ^ (-s / 2) * (-(Real.log Real.pi : ℂ) / 2)) s := by
    have hfun : (fun w : ℂ => (Real.pi : ℂ) ^ (-w / 2)) =
        fun w : ℂ => Complex.exp ((Real.log Real.pi : ℂ) * (-w / 2)) := by
      ext w
      rw [Complex.cpow_def_of_ne_zero hpi_ne, Complex.ofReal_log (le_of_lt Real.pi_pos)]
    rw [hfun]
    have hneg : HasDerivAt (fun w : ℂ => -w / 2) ((-1 : ℂ) / 2) s :=
      (hasDerivAt_id' s).neg.div_const (2 : ℂ)
    have harg := hneg.const_mul (Real.log Real.pi : ℂ)
    have hexp := harg.cexp
    have hval : Complex.exp ((Real.log Real.pi : ℂ) * (-s / 2)) * ((Real.log Real.pi : ℂ) * ((-1 : ℂ) / 2)) =
        (Real.pi : ℂ) ^ (-s / 2) * (-(Real.log Real.pi : ℂ) / 2) := by
      rw [Complex.cpow_def_of_ne_zero hpi_ne, Complex.ofReal_log (le_of_lt Real.pi_pos)]
      ring
    rwa [hval] at hexp
  have hd4 : HasDerivAt (fun w : ℂ => Complex.Gamma (w / 2))
      (deriv Complex.Gamma (s / 2) * (1 / 2 : ℂ)) s := by
    have hhalf : HasDerivAt (fun w : ℂ => w / 2) (1 / 2 : ℂ) s := by
      simpa using (hasDerivAt_id' s).div_const (2 : ℂ)
    exact hGamma_diff.hasDerivAt.comp s hhalf
  have hd5 : HasDerivAt riemannZeta (deriv riemannZeta s) s :=
    (differentiableAt_riemannZeta hs1).hasDerivAt
  have hd12 := hd1.mul hd2
  have hd123 := hd12.mul hd3
  have hd1234 := hd123.mul hd4
  have hd_all := (hd1234.mul hd5).congr_of_eventuallyEq hev
  rw [hd_all.deriv, hev.eq_of_nhds]
  simp only [Pi.mul_apply]
  field_simp [hs0, hsub_ne, hpi_pow_ne, hGamma_ne, hzeta]
  ring

/-- **HADAMARD PARTIAL-FRACTION EXPANSION OF `-ζ'(s)/ζ(s)`**:
    Given the Hadamard logarithmic derivative `ξ'(s)/ξ(s) = B + ∑' ρ, (1/(s - ρ) + 1/ρ)`,
    `-ζ'(s)/ζ(s)` equals
      `1/(s-1) + 1/s - (log π)/2 - B + (1/2) * Γ'(s/2)/Γ(s/2) - ∑' ρ, (1/(s - ρ) + 1/ρ)`. -/
theorem neg_riemannZeta_logDeriv_partial_fraction_of_xi_hadamard {B s : ℂ}
    (hre : 0 < s.re) (hs1 : s ≠ 1) (hzeta : riemannZeta s ≠ 0)
    (hxi_had : deriv riemannXi s / riemannXi s = B + hadamardPartialFractionAllZeros s) :
    -deriv riemannZeta s / riemannZeta s =
      1 / (s - 1) + 1 / s - (Real.log Real.pi : ℂ) / 2 - B +
      (1 / 2 : ℂ) * (deriv Complex.Gamma (s / 2) / Complex.Gamma (s / 2)) -
      hadamardPartialFractionAllZeros s := by
  rw [neg_riemannZeta_logDeriv_eq_of_re_pos hre hs1 hzeta, hxi_had]
  ring

end ZetaZeroDensityFoundation
