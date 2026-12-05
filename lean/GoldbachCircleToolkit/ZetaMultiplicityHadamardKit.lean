/-
Copyright (c) 2026 waw129420-tech. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

GoldbachCircleToolkit.ZetaMultiplicityHadamardKit: 带重数非平凡零点集 NontrivialZetaZeroMult、重数 Hadamard 乘积、最小模圆周界及无条件 riemannXi_hadamard_factorization 与 -ζ'/ζ Hadamard 展开
-/
import GoldbachCircleToolkit.ZetaGlobalZerosGrowthKit
import GoldbachCircleToolkit.ZetaHadamardClosureKit

open Complex Metric Finset Filter Topology

namespace ZetaZeroDensityFoundation

/-!
## Part 12: Unconditional Multiplicity-Weighted Hadamard Factorization of `ξ(s)` &
Partial-Fraction Expansion of `-ζ'(s)/ζ(s)`

We close Hadamard's factorization theorem for `riemannXi` fully unconditionally:
1. `riemannXiZeroMult`: exact analytic multiplicity `m(ρ) ≥ 1` of every nontrivial zero `ρ`,
   matching `analyticOrderAt riemannZeta ρ` and invariant under `ρ ↦ conj ρ` and `ρ ↦ 1 - ρ`.
2. `riemann_von_mangoldt_strip_mult_unconditional`: unconditional multiplicity-weighted local
   zero-density bound `∑_{ρ ∈ (0,1)×[T,T+1]} m(ρ) ≤ 2 * log (132 T) / log (31/30)` for `T ≥ 4`.
3. `summable_nontrivialZetaZerosMult_inv_rpow_five_quarters`, `..._three_halves`, `..._norm_sq`:
   convergence of `∑ m(ρ) |ρ|^{-5/4}`, `∑ m(ρ) |ρ|^{-3/2}`, and `∑ m(ρ) |ρ|^{-2}`.
4. `hadamardProductMult` & `hadamardPartialFractionMult`: entire multiplicity-weighted canonical product,
   logarithmic derivative, and exact matching of analytic orders `analyticOrderAt hadamardProductMult z = analyticOrderAt riemannXi z`.
5. `hadamardProductMult_min_modulus_circle`: pigeonhole circle minimum-modulus lower bound
   `∃ R ∈ [R₀, 2 R₀], ∀ w ∈ sphere 0 R, exp (-C₁ R^(3/2)) ≤ ‖hadamardProductMult w‖`.
6. `riemannXi_hadamard_factorization`:
   `∃ A B : ℂ, ∀ s : ℂ, riemannXi s = Complex.exp (A + B * s) * hadamardProductMult s`.
7. `riemannXi_logDeriv_hadamard_unconditional` & `neg_riemannZeta_logDeriv_hadamard_unconditional`:
   unconditional partial-fraction expansions of `ξ'(s)/ξ(s)` and `-ζ'(s)/ζ(s)`.
-/

/-- Elementary bound `‖Complex.log (1 + u)‖ ≤ 2 * ‖u‖` for all `‖u‖ ≤ 1 / 2`. -/
private lemma norm_complex_log_one_add_le_two_mul {u : ℂ} (hu : ‖u‖ ≤ 1 / 2) :
    ‖Complex.log (1 + u)‖ ≤ 2 * ‖u‖ := by
  have hlt1 : ‖u‖ < 1 := by linarith
  have hsub := Complex.norm_log_one_add_sub_self_le hlt1
  have htri : ‖Complex.log (1 + u)‖ ≤ ‖u‖ + ‖Complex.log (1 + u) - u‖ :=
    norm_le_insert' _ _
  have hden : 1 / 2 ≤ 1 - ‖u‖ := by linarith
  have hd : 1 - ‖u‖ ≠ 0 := by linarith
  have hsum_eq : ‖u‖ ^ 2 / (1 - ‖u‖) + ‖u‖ = ‖u‖ / (1 - ‖u‖) := by
    field_simp [hd]; ring
  have hsub' : ‖Complex.log (1 + u) - u‖ ≤ ‖u‖ ^ 2 / (1 - ‖u‖) := by
    rw [div_eq_mul_inv]
    have hnn : 0 ≤ ‖u‖ ^ 2 * (1 - ‖u‖)⁻¹ := by positivity
    linarith
  have hdiv_le : ‖u‖ / (1 - ‖u‖) ≤ 2 * ‖u‖ := by
    calc ‖u‖ / (1 - ‖u‖)
        ≤ ‖u‖ / (1 / 2) := div_le_div_of_nonneg_left (norm_nonneg u) (by norm_num) hden
      _ = 2 * ‖u‖ := by ring
  linarith

/-- `riemannXi` is not identically zero in any neighborhood (since `riemannXi 2 ≠ 0`). -/
private lemma riemannXi_not_eventuallyEq_zero (z : ℂ) : ¬ riemannXi =ᶠ[𝓝 z] 0 := by
  intro hzero
  have han : AnalyticOnNhd ℂ riemannXi Set.univ :=
    fun w _ => differentiable_riemannXi.differentiableOn.analyticAt Filter.univ_mem
  have heq0 : Set.EqOn riemannXi 0 Set.univ :=
    han.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ (Set.mem_univ z) hzero
  have h2 : riemannXi (2 : ℂ) ≠ 0 := riemannXi_ne_zero_of_one_le_re (by norm_num)
  exact h2 (heq0 (Set.mem_univ (2 : ℂ)))

/-- Every point `z : ℂ` has finite analytic order for `riemannXi`. -/
private lemma analyticOrderAt_riemannXi_ne_top (z : ℂ) : analyticOrderAt riemannXi z ≠ ⊤ :=
  analyticOrderAt_eq_top.not.mpr (riemannXi_not_eventuallyEq_zero z)

/-- Exact analytic multiplicity of a nontrivial zero of `riemannXi`. -/
noncomputable def riemannXiZeroMult (ρ : NontrivialZetaZero) : ℕ :=
  (analyticOrderAt riemannXi ρ.1).toNat

/-- Every nontrivial zero has multiplicity at least `1`. -/
theorem riemannXiZeroMult_pos (ρ : NontrivialZetaZero) : 1 ≤ riemannXiZeroMult ρ := by
  have han : AnalyticAt ℂ riemannXi ρ.1 :=
    differentiable_riemannXi.differentiableOn.analyticAt Filter.univ_mem
  have hxi0 : riemannXi ρ.1 = 0 :=
    (riemannXi_zero_iff_riemannZeta_zero ρ.2.1 ρ.2.2.1).mpr ρ.2.2.2
  have hne0 : analyticOrderAt riemannXi ρ.1 ≠ 0 := by
    intro h0; exact (han.analyticOrderAt_eq_zero.mp h0) hxi0
  have hneTop : analyticOrderAt riemannXi ρ.1 ≠ ⊤ := analyticOrderAt_riemannXi_ne_top ρ.1
  unfold riemannXiZeroMult
  cases h : analyticOrderAt riemannXi ρ.1 with
  | top => exact absurd h hneTop
  | coe n =>
    simp only [ENat.toNat_natCast]
    by_contra hlt
    have hn0 : n = 0 := by omega
    subst hn0
    exact hne0 h

/-- In the open critical strip `0 < Re z < 1`, `riemannXi` and `riemannZeta` have the exact
    same analytic order at `z`. -/
theorem analyticOrderAt_riemannXi_eq_riemannZeta {z : ℂ} (h0 : 0 < z.re) (h1 : z.re < 1) :
    analyticOrderAt riemannXi z = analyticOrderAt riemannZeta z := by
  let g : ℂ → ℂ := fun w =>
    w * (w - 1) * (Real.pi : ℂ) ^ (-w / 2) * Complex.Gamma (w / 2)
  have hz0 : z ≠ 0 := by intro h; rw [h] at h0; simp at h0
  have hz1 : z ≠ 1 := by intro h; rw [h] at h1; simp at h1
  have hopen : IsOpen ({w : ℂ | 0 < w.re} ∩ ({1}ᶜ : Set ℂ)) :=
    (isOpen_lt continuous_const Complex.continuous_re).inter isOpen_compl_singleton
  have hev : riemannXi =ᶠ[𝓝 z] (g * riemannZeta) := by
    refine Filter.eventuallyEq_of_mem (hopen.mem_nhds ⟨h0, hz1⟩) fun w hw => ?_
    have hw0 : w ≠ 0 := by intro h; rw [h] at hw; simp at hw
    rw [riemannXi_eq_mul_completedRiemannZeta hw0 hw.2]
    have hcomp : completedRiemannZeta w = Complex.Gammaℝ w * riemannZeta w := by
      have hdef := riemannZeta_def_of_ne_zero hw0
      have hGne : Complex.Gammaℝ w ≠ 0 := Complex.Gammaℝ_ne_zero_of_re_pos hw.1
      rw [hdef, mul_div_cancel₀ _ hGne]
    rw [hcomp, Complex.Gammaℝ_def]
    simp only [Pi.mul_apply, g]
    ring
  have hg_diff : DifferentiableOn ℂ g ({w : ℂ | 0 < w.re} ∩ ({1}ᶜ : Set ℂ)) := by
    intro w hw
    have hwre : 0 < w.re := hw.1
    have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt Real.pi_pos)
    have hpow : DifferentiableAt ℂ (fun u : ℂ => (Real.pi : ℂ) ^ (-u / 2)) w := by
      have hfun : (fun u : ℂ => (Real.pi : ℂ) ^ (-u / 2)) =
          fun u : ℂ => Complex.exp ((Real.log Real.pi : ℂ) * (-u / 2)) := by
        ext u; rw [Complex.cpow_def_of_ne_zero hpi_ne, Complex.ofReal_log (le_of_lt Real.pi_pos)]
      rw [hfun]
      exact (((differentiableAt_id.neg.div_const 2).const_mul (Real.log Real.pi : ℂ)).cexp)
    have hGam : DifferentiableAt ℂ (fun u : ℂ => Complex.Gamma (u / 2)) w := by
      have hG : DifferentiableAt ℂ Complex.Gamma (w / 2) := by
        refine Complex.differentiableAt_Gamma (w / 2) fun m hm => ?_
        have hre := congrArg Complex.re hm
        simp at hre
        linarith [hwre, Nat.cast_nonneg (α := ℝ) m]
      exact hG.comp w (differentiableAt_id.div_const 2)
    have hall : DifferentiableAt ℂ g w :=
      ((differentiableAt_id.mul (differentiableAt_id.sub_const 1)).mul hpow).mul hGam
    exact hall.differentiableWithinAt
  have hg_an : AnalyticAt ℂ g z := hg_diff.analyticAt (hopen.mem_nhds ⟨h0, hz1⟩)
  have hzeta_an : AnalyticAt ℂ riemannZeta z := by
    have hdiff : DifferentiableOn ℂ riemannZeta ({1}ᶜ : Set ℂ) :=
      fun w hw => (differentiableAt_riemannZeta (Set.mem_compl_singleton_iff.mp hw)).differentiableWithinAt
    exact hdiff.analyticAt (isOpen_compl_singleton.mem_nhds hz1)
  have hg_ne : g z ≠ 0 := by
    have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt Real.pi_pos)
    have hpow_ne : (Real.pi : ℂ) ^ (-z / 2) ≠ 0 := by
      rw [Complex.cpow_def_of_ne_zero hpi_ne]; exact Complex.exp_ne_zero _
    have hGam_ne : Complex.Gamma (z / 2) ≠ 0 :=
      Complex.Gamma_ne_zero_of_re_pos (by simp; linarith)
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hz0 (sub_ne_zero.mpr hz1)) hpow_ne) hGam_ne
  rw [analyticOrderAt_congr hev, analyticOrderAt_mul hg_an hzeta_an,
    hg_an.analyticOrderAt_eq_zero.mpr hg_ne, zero_add]

/-- Conjugation preserves analyticity: if `g` is analytic at `z`, then
    `w ↦ conj (g (conj w))` is analytic at `conj z`. -/
private lemma analyticAt_conj_comp {g : ℂ → ℂ} {z : ℂ} (hg : AnalyticAt ℂ g z) :
    AnalyticAt ℂ (fun w => starRingEnd ℂ (g (starRingEnd ℂ w))) (starRingEnd ℂ z) := by
  have hev_an : ∀ᶠ u in 𝓝 z, AnalyticAt ℂ g u := hg.eventually_analyticAt
  rcases _root_.mem_nhds_iff.mp hev_an with ⟨U, hU_sub, hU_open, hzU⟩
  let V : Set ℂ := (starRingEnd ℂ) ⁻¹' U
  have hV_open : IsOpen V := hU_open.preimage Complex.continuous_conj
  have hzV : starRingEnd ℂ z ∈ V := by simp [V, hzU]
  have hdiffV : DifferentiableOn ℂ (fun w => starRingEnd ℂ (g (starRingEnd ℂ w))) V := by
    intro w hw
    have hgw : DifferentiableAt ℂ g (starRingEnd ℂ w) := (hU_sub hw).differentiableAt
    have hd : HasDerivAt g (deriv g (starRingEnd ℂ w)) (starRingEnd ℂ w) := hgw.hasDerivAt
    have hd_conj : HasDerivAt (fun u => starRingEnd ℂ (g (starRingEnd ℂ u)))
        (starRingEnd ℂ (deriv g (starRingEnd ℂ w))) w := by
      rw [hasDerivAt_iff_tendsto_slope_zero] at hd ⊢
      have hconj_t : Tendsto (fun t : ℂ => starRingEnd ℂ t) (𝓝[≠] 0) (𝓝[≠] 0) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
        · have h0c : (starRingEnd ℂ) (0 : ℂ) = 0 := map_zero _
          have ht : Tendsto (fun t : ℂ => starRingEnd ℂ t) (𝓝[≠] 0) (𝓝 ((starRingEnd ℂ) 0)) :=
            Complex.continuous_conj.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
          rwa [h0c] at ht
        · refine eventually_nhdsWithin_of_forall fun t ht => ?_
          simpa using (map_ne_zero (starRingEnd ℂ)).mpr ht
      have hcomp := (Complex.continuous_conj.continuousAt.tendsto.comp (hd.comp hconj_t))
      refine hcomp.congr fun t => ?_
      simp only [Function.comp_apply, smul_eq_mul, map_mul, map_inv₀, map_sub, map_add,
        Complex.conj_conj]
    exact hd_conj.differentiableAt.differentiableWithinAt
  exact hdiffV.analyticAt (hV_open.mem_nhds hzV)

/-- Functional-equation symmetry of analytic order for `riemannXi`:
    `analyticOrderAt riemannXi (1 - z) = analyticOrderAt riemannXi z`. -/
private lemma analyticOrderAt_riemannXi_one_sub (z : ℂ) :
    analyticOrderAt riemannXi (1 - z) = analyticOrderAt riemannXi z := by
  have han_z : AnalyticAt ℂ riemannXi z :=
    differentiable_riemannXi.differentiableOn.analyticAt Filter.univ_mem
  have han_1z : AnalyticAt ℂ riemannXi (1 - z) :=
    differentiable_riemannXi.differentiableOn.analyticAt Filter.univ_mem
  have hneTop : analyticOrderAt riemannXi z ≠ ⊤ := analyticOrderAt_riemannXi_ne_top z
  cases hord : analyticOrderAt riemannXi z with
  | top => exact absurd hord hneTop
  | coe n =>
    rcases (han_z.analyticOrderAt_eq_natCast).mp hord with ⟨g, hg_an, hg_ne, hfg⟩
    rw [han_1z.analyticOrderAt_eq_natCast]
    have h11 : (1 : ℂ) - (1 - z) = z := by ring
    refine ⟨fun w => (-1 : ℂ) ^ n * g (1 - w), ?_, ?_, ?_⟩
    · have hsub : AnalyticAt ℂ (fun w : ℂ => 1 - w) (1 - z) :=
        analyticAt_const.sub analyticAt_id
      have hg_an' : AnalyticAt ℂ g ((fun w : ℂ => 1 - w) (1 - z)) := by
        simpa [h11] using hg_an
      exact analyticAt_const.mul (hg_an'.comp hsub)
    · simp only [sub_sub_cancel]
      exact mul_ne_zero (pow_ne_zero n (by norm_num)) hg_ne
    · have htend : Tendsto (fun w : ℂ => 1 - w) (𝓝 (1 - z)) (𝓝 z) := by
        have hcont : ContinuousAt (fun w : ℂ => 1 - w) (1 - z) :=
          (continuous_const.sub continuous_id).continuousAt
        simpa [h11] using hcont.tendsto
      filter_upwards [htend.eventually hfg] with w hw
      rw [← riemannXi_one_sub w, hw]
      simp only [smul_eq_mul]
      have hpow : (1 - w - z) ^ n = (w - (1 - z)) ^ n * (-1 : ℂ) ^ n := by
        rw [← mul_pow]; congr 1; ring
      rw [hpow]; ring

/-- Conjugation symmetry of analytic order for `riemannXi` in the open critical strip:
    `analyticOrderAt riemannXi (conj z) = analyticOrderAt riemannXi z`. -/
private lemma analyticOrderAt_riemannXi_conj {z : ℂ} (h0 : 0 < z.re) (h1 : z.re < 1) :
    analyticOrderAt riemannXi (starRingEnd ℂ z) = analyticOrderAt riemannXi z := by
  have h0c : 0 < (starRingEnd ℂ z).re := by simpa using h0
  have h1c : (starRingEnd ℂ z).re < 1 := by simpa using h1
  rw [analyticOrderAt_riemannXi_eq_riemannZeta h0c h1c,
      analyticOrderAt_riemannXi_eq_riemannZeta h0 h1]
  have hz1 : z ≠ 1 := by intro h; rw [h] at h1; simp at h1
  have hzc1 : starRingEnd ℂ z ≠ 1 := by intro h; rw [h] at h1c; simp at h1c
  have han_z : AnalyticAt ℂ riemannZeta z := by
    have hdiff : DifferentiableOn ℂ riemannZeta ({1}ᶜ : Set ℂ) :=
      fun w hw => (differentiableAt_riemannZeta (Set.mem_compl_singleton_iff.mp hw)).differentiableWithinAt
    exact hdiff.analyticAt (isOpen_compl_singleton.mem_nhds hz1)
  have han_zc : AnalyticAt ℂ riemannZeta (starRingEnd ℂ z) := by
    have hdiff : DifferentiableOn ℂ riemannZeta ({1}ᶜ : Set ℂ) :=
      fun w hw => (differentiableAt_riemannZeta (Set.mem_compl_singleton_iff.mp hw)).differentiableWithinAt
    exact hdiff.analyticAt (isOpen_compl_singleton.mem_nhds hzc1)
  have hneTop : analyticOrderAt riemannZeta z ≠ ⊤ := by
    rw [← analyticOrderAt_riemannXi_eq_riemannZeta h0 h1]
    exact analyticOrderAt_riemannXi_ne_top z
  cases hord : analyticOrderAt riemannZeta z with
  | top => exact absurd hord hneTop
  | coe n =>
    rcases (han_z.analyticOrderAt_eq_natCast).mp hord with ⟨g, hg_an, hg_ne, hfg⟩
    rw [han_zc.analyticOrderAt_eq_natCast]
    refine ⟨fun w => starRingEnd ℂ (g (starRingEnd ℂ w)), analyticAt_conj_comp hg_an, ?_, ?_⟩
    · simp only [Complex.conj_conj]
      exact (map_ne_zero (starRingEnd ℂ)).mpr hg_ne
    · have htend : Tendsto (fun w : ℂ => starRingEnd ℂ w) (𝓝 (starRingEnd ℂ z)) (𝓝 z) := by
        simpa [Complex.conj_conj] using (Complex.continuous_conj.continuousAt (x := starRingEnd ℂ z)).tendsto
      filter_upwards [htend.eventually hfg] with w hw
      have hconj_eq : riemannZeta w = starRingEnd ℂ (riemannZeta (starRingEnd ℂ w)) := by
        rw [riemannZeta_conj, Complex.conj_conj]
      rw [hconj_eq, hw]
      simp only [smul_eq_mul, map_mul, map_pow, map_sub, Complex.conj_conj]

/-- Combined symmetry `z ↦ 1 - conj z` preserves `analyticOrderAt riemannXi` in the open strip. -/
private lemma analyticOrderAt_riemannXi_one_sub_conj {z : ℂ} (h0 : 0 < z.re) (h1 : z.re < 1) :
    analyticOrderAt riemannXi (1 - starRingEnd ℂ z) = analyticOrderAt riemannXi z := by
  rw [analyticOrderAt_riemannXi_one_sub, analyticOrderAt_riemannXi_conj h0 h1]

/-- Right-half critical-strip **multiplicity-weighted** zero count bound on `[T, T + 1]`
    for all `T ≥ 4` (unconditional). -/
private lemma rightStripZeros_mult_sum_le_unconditional {T : ℝ} (hT : 4 ≤ T) :
    (∑ z ∈ rightStripZerosFinset T (T + 1), ((analyticOrderAt riemannXi z).toNat : ℝ)) ≤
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
  have hD_eq : ∀ z ∈ rightStripZerosFinset T (T + 1),
      ((analyticOrderAt riemannXi z).toNat : ℤ) = D z ∧ (1 : ℤ) ≤ D z := by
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
    have hord_eq : analyticOrderAt riemannXi z = analyticOrderAt riemannZeta z :=
      analyticOrderAt_riemannXi_eq_riemannZeta (by linarith [hmem.1]) hmem.2.1
    have hDz : D z = ((analyticOrderAt riemannZeta z).map (Nat.cast : ℕ → ℤ)).untop₀ := by
      change (MeromorphicOn.divisor riemannZeta B) z = _
      exact MeromorphicOn.AnalyticOnNhd.divisor_apply hanB hzB
    have hneTop : analyticOrderAt riemannZeta z ≠ ⊤ := by
      rw [← hord_eq]; exact analyticOrderAt_riemannXi_ne_top z
    have hne0 : analyticOrderAt riemannZeta z ≠ 0 := by
      intro h0
      exact ((hanB z hzB).analyticOrderAt_eq_zero.mp h0) hmem.2.2.2.2
    cases h : analyticOrderAt riemannZeta z with
    | top => exact absurd h hneTop
    | coe n =>
      rw [hord_eq, h, hDz, h]
      simp only [ENat.toNat_natCast, ENat.map_natCast, WithTop.untop₀_coe, true_and]
      by_contra hlt
      have hn0 : n = 0 := by omega
      subst hn0
      exact hne0 h
  have hsupp_fin : (Function.support (D : ℂ → ℤ)).Finite :=
    D.finiteSupport (isCompact_closedBall c (15 / 8))
  have hsum_int : (∑ z ∈ rightStripZerosFinset T (T + 1), ((analyticOrderAt riemannXi z).toNat : ℤ)) ≤
      ∑ᶠ u, D u := by
    have h1 : (∑ z ∈ rightStripZerosFinset T (T + 1), ((analyticOrderAt riemannXi z).toNat : ℤ)) =
        ∑ z ∈ rightStripZerosFinset T (T + 1), D z :=
      Finset.sum_congr rfl fun z hz => (hD_eq z hz).1
    have hsub : (rightStripZerosFinset T (T + 1) : Set ℂ) ⊆ Function.support (D : ℂ → ℤ) :=
      fun z hz => ne_of_gt (lt_of_lt_of_le zero_lt_one (hD_eq z hz).2)
    have h2 : ∑ z ∈ rightStripZerosFinset T (T + 1), D z ≤ ∑ u ∈ hsupp_fin.toFinset, D u :=
      Finset.sum_le_sum_of_subset_of_nonneg (fun z hz => hsupp_fin.mem_toFinset.mpr (hsub hz))
        (fun u _ _ => hD_nonneg u)
    have h3 : ∑ u ∈ hsupp_fin.toFinset, D u = ∑ᶠ u, D u :=
      (finsum_eq_sum_of_support_subset _ fun u hu => hsupp_fin.mem_toFinset.mpr hu).symm
    omega
  have hsum_real : (∑ z ∈ rightStripZerosFinset T (T + 1), ((analyticOrderAt riemannXi z).toNat : ℝ)) ≤
      ((∑ᶠ u, D u : ℤ) : ℝ) := by
    exact_mod_cast hsum_int
  exact le_trans hsum_real hjensen'

/-- **UNCONDITIONAL Multiplicity-Weighted Full Critical-Strip Local Riemann–von Mangoldt Theorem**:
    For every `T ≥ 4`, the sum of analytic multiplicities of all nontrivial zeros of `riemannXi`
    in `(0, 1) × [T, T + 1]` satisfies
      `∑_{z ∈ stripZerosFinset T (T + 1)} m(z) ≤ 2 * log (132 * T) / log (31 / 30)`. -/
theorem riemann_von_mangoldt_strip_mult_unconditional {T : ℝ} (hT : 4 ≤ T) :
    (∑ z ∈ stripZerosFinset T (T + 1), ((analyticOrderAt riemannXi z).toNat : ℝ)) ≤
      2 * Real.log (132 * T) / Real.log (31 / 30) := by
  classical
  let L : Finset ℂ := (stripZerosFinset T (T + 1)).filter (fun z => z.re < 1 / 2)
  let R : Finset ℂ := (stripZerosFinset T (T + 1)).filter (fun z => ¬ z.re < 1 / 2)
  have hsplit : (∑ z ∈ stripZerosFinset T (T + 1), ((analyticOrderAt riemannXi z).toNat : ℝ)) =
      (∑ z ∈ L, ((analyticOrderAt riemannXi z).toNat : ℝ)) +
      (∑ z ∈ R, ((analyticOrderAt riemannXi z).toNat : ℝ)) := by
    simpa [L, R] using (Finset.sum_filter_add_sum_filter_not
      (s := stripZerosFinset T (T + 1)) (p := fun z : ℂ => z.re < 1 / 2)
      (f := fun z : ℂ => ((analyticOrderAt riemannXi z).toNat : ℝ))).symm
  have hR_sub : R ⊆ rightStripZerosFinset T (T + 1) := by
    intro z hz
    simp only [R, Finset.mem_filter, stripZerosFinset, Set.Finite.mem_toFinset, stripZerosIn,
      Set.mem_ofPred_eq, not_lt] at hz
    simp only [rightStripZerosFinset, Set.Finite.mem_toFinset, rightStripZerosIn, Set.mem_ofPred_eq]
    exact ⟨hz.2, hz.1.2.1, hz.1.2.2.1, hz.1.2.2.2.1, hz.1.2.2.2.2⟩
  have hR_le : (∑ z ∈ R, ((analyticOrderAt riemannXi z).toNat : ℝ)) ≤
      ∑ z ∈ rightStripZerosFinset T (T + 1), ((analyticOrderAt riemannXi z).toNat : ℝ) :=
    Finset.sum_le_sum_of_subset_of_nonneg hR_sub (fun _ _ _ => Nat.cast_nonneg _)
  let g : ℂ → ℂ := fun z => 1 - starRingEnd ℂ z
  have hg_inj : Function.Injective g := by
    intro z₁ z₂ h
    exact (starRingEnd ℂ).injective (sub_right_inj.mp h)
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
  have hL_eq : (∑ z ∈ L, ((analyticOrderAt riemannXi z).toNat : ℝ)) =
      ∑ w ∈ L.image g, ((analyticOrderAt riemannXi w).toNat : ℝ) := by
    rw [Finset.sum_image (fun x _ y _ h => hg_inj h)]
    refine Finset.sum_congr rfl fun z hz => ?_
    simp only [L, Finset.mem_filter, stripZerosFinset, Set.Finite.mem_toFinset, stripZerosIn,
      Set.mem_ofPred_eq] at hz
    rw [analyticOrderAt_riemannXi_one_sub_conj hz.1.1 hz.1.2.1]
  have hL_le : (∑ z ∈ L, ((analyticOrderAt riemannXi z).toNat : ℝ)) ≤
      ∑ z ∈ rightStripZerosFinset T (T + 1), ((analyticOrderAt riemannXi z).toNat : ℝ) := by
    rw [hL_eq]
    exact Finset.sum_le_sum_of_subset_of_nonneg hg_sub (fun _ _ _ => Nat.cast_nonneg _)
  have hright := rightStripZeros_mult_sum_le_unconditional hT
  have h2x : 2 * Real.log (132 * T) / Real.log (31 / 30) =
      Real.log (132 * T) / Real.log (31 / 30) + Real.log (132 * T) / Real.log (31 / 30) := by ring
  linarith

/-- Nontrivial zeros of `riemannZeta` indexed with exact analytic multiplicity. -/
abbrev NontrivialZetaZeroMult : Type :=
  Σ ρ : NontrivialZetaZero, Fin (riemannXiZeroMult ρ)

/-- Only finitely many multiplicity-weighted nontrivial zeros lie in any disk `‖ρ‖ ≤ B`. -/
lemma finite_nontrivialZetaZerosMult_norm_le (B : ℝ) :
    {p : NontrivialZetaZeroMult | ‖p.1.1‖ ≤ B}.Finite := by
  have hbase : {ρ : NontrivialZetaZero | ‖ρ.1‖ ≤ B}.Finite :=
    finite_nontrivialZetaZeros_norm_le B
  have hsub : {p : NontrivialZetaZeroMult | ‖p.1.1‖ ≤ B} ⊆
      ⋃ ρ ∈ {ρ : NontrivialZetaZero | ‖ρ.1‖ ≤ B},
        Set.range (fun k : Fin (riemannXiZeroMult ρ) => (⟨ρ, k⟩ : NontrivialZetaZeroMult)) := by
    intro p hp
    exact Set.mem_biUnion hp ⟨p.2, rfl⟩
  exact (hbase.biUnion fun ρ _ => Set.finite_range _).subset hsub

/-- Elementary bound `Real.log u ≤ 8 * u^(1/8)` for all `u > 0`. -/
private lemma real_log_le_eight_rpow_eighth {u : ℝ} (hu : 0 < u) :
    Real.log u ≤ 8 * u ^ (1 / 8 : ℝ) := by
  have h1 : Real.log (u ^ (1 / 8 : ℝ)) ≤ u ^ (1 / 8 : ℝ) := by
    have := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hu (1 / 8 : ℝ))
    linarith
  rw [Real.log_rpow hu] at h1
  linarith

/-- Elementary bound `Real.log u ≤ 5 * u^(1/5)` for all `u > 0`. -/
private lemma real_log_le_five_rpow_fifth {u : ℝ} (hu : 0 < u) :
    Real.log u ≤ 5 * u ^ (1 / 5 : ℝ) := by
  have h1 : Real.log (u ^ (1 / 5 : ℝ)) ≤ u ^ (1 / 5 : ℝ) := by
    have := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hu (1 / 5 : ℝ))
    linarith
  rw [Real.log_rpow hu] at h1
  linarith

/-- **UNCONDITIONAL Multiplicity-Weighted `5/4`-Moment Summability**:
    `∑' p : NontrivialZetaZeroMult, (‖p.1.1‖ ^ (5 / 4 : ℝ))⁻¹` converges. -/
theorem summable_nontrivialZetaZerosMult_inv_rpow_five_quarters :
    Summable (fun p : NontrivialZetaZeroMult => (‖p.1.1‖ ^ (5 / 4 : ℝ))⁻¹) := by
  classical
  have hlog31 : 0 < Real.log (31 / 30 : ℝ) := Real.log_pos (by norm_num)
  have hsum_p : Summable (fun n : ℕ => ((n : ℝ) ^ (9 / 8 : ℝ))⁻¹) :=
    Real.summable_nat_rpow_inv.mpr (by norm_num)
  have hsum_shift : Summable (fun n : ℕ => (((n + 4 : ℕ) : ℝ) ^ (9 / 8 : ℝ))⁻¹) :=
    (summable_nat_add_iff 4).mpr hsum_p
  let C_maj : ℝ := (16 * (132 : ℝ) ^ (1 / 8 : ℝ)) / Real.log (31 / 30)
  have hC_maj_pos : 0 < C_maj := by positivity
  have hsum_maj : Summable (fun n : ℕ => C_maj * (((n + 4 : ℕ) : ℝ) ^ (9 / 8 : ℝ))⁻¹) :=
    hsum_shift.mul_left C_maj
  let F_mid : Finset NontrivialZetaZeroMult :=
    (finite_nontrivialZetaZerosMult_norm_le 5).toFinset
  let B_mid : ℝ := ∑ p ∈ F_mid, (‖p.1.1‖ ^ (5 / 4 : ℝ))⁻¹
  have hpos_bound : ∀ t : Finset NontrivialZetaZeroMult,
      (∀ p ∈ t, 4 < p.1.1.im) →
      (∑ p ∈ t, (‖p.1.1‖ ^ (5 / 4 : ℝ))⁻¹) ≤
        ∑' n : ℕ, C_maj * (((n + 4 : ℕ) : ℝ) ^ (9 / 8 : ℝ))⁻¹ := by
    intro t ht
    by_cases hte : t = ∅
    · subst hte; simp only [Finset.sum_empty]
      exact tsum_nonneg fun n => by positivity
    let N : ℕ := t.sup (fun p => Nat.floor p.1.1.im)
    have hbucket_sub : t ⊆ (Finset.range (N + 1)).biUnion
        (fun k => t.filter (fun p => Nat.floor p.1.1.im = k + 4)) := by
      intro p hp
      have him4 : 4 < p.1.1.im := ht p hp
      have hfl_ge : 4 ≤ Nat.floor p.1.1.im := Nat.le_floor (le_of_lt him4)
      have hfl_le : Nat.floor p.1.1.im ≤ N := Finset.le_sup (f := fun p => Nat.floor p.1.1.im) hp
      refine Finset.mem_biUnion.mpr ⟨Nat.floor p.1.1.im - 4, ?_, ?_⟩
      · exact Finset.mem_range.mpr (by omega)
      · exact Finset.mem_filter.mpr ⟨hp, by omega⟩
    have hstep1 : (∑ p ∈ t, (‖p.1.1‖ ^ (5 / 4 : ℝ))⁻¹) ≤
        ∑ k ∈ Finset.range (N + 1),
          ∑ p ∈ t.filter (fun p => Nat.floor p.1.1.im = k + 4),
            (‖p.1.1‖ ^ (5 / 4 : ℝ))⁻¹ := by
      calc (∑ p ∈ t, (‖p.1.1‖ ^ (5 / 4 : ℝ))⁻¹)
          ≤ ∑ p ∈ (Finset.range (N + 1)).biUnion
              (fun k => t.filter (fun p => Nat.floor p.1.1.im = k + 4)),
              (‖p.1.1‖ ^ (5 / 4 : ℝ))⁻¹ :=
            Finset.sum_le_sum_of_subset_of_nonneg hbucket_sub (fun _ _ _ => by positivity)
        _ = ∑ k ∈ Finset.range (N + 1),
              ∑ p ∈ t.filter (fun p => Nat.floor p.1.1.im = k + 4),
                (‖p.1.1‖ ^ (5 / 4 : ℝ))⁻¹ := by
            refine Finset.sum_biUnion fun i _ j _ hij => ?_
            dsimp [Function.onFun]
            rw [Finset.disjoint_left]
            intro p hpi hpj
            have hi := (Finset.mem_filter.mp hpi).2
            have hj := (Finset.mem_filter.mp hpj).2
            exact hij (by omega)
    have hstep2 : ∀ k ∈ Finset.range (N + 1),
        (∑ p ∈ t.filter (fun p => Nat.floor p.1.1.im = k + 4),
          (‖p.1.1‖ ^ (5 / 4 : ℝ))⁻¹) ≤
        C_maj * (((k + 4 : ℕ) : ℝ) ^ (9 / 8 : ℝ))⁻¹ := by
      intro k _
      let S_k := t.filter (fun p => Nat.floor p.1.1.im = k + 4)
      have hterm_le : ∀ p ∈ S_k,
          (‖p.1.1‖ ^ (5 / 4 : ℝ))⁻¹ ≤ (((k + 4 : ℕ) : ℝ) ^ (5 / 4 : ℝ))⁻¹ := by
        intro p hp
        have hfl : Nat.floor p.1.1.im = k + 4 := (Finset.mem_filter.mp hp).2
        have him_ge : ((k + 4 : ℕ) : ℝ) ≤ p.1.1.im := by
          rw [← hfl]; exact Nat.floor_le (le_of_lt (lt_trans (by norm_num) (ht p (Finset.mem_filter.mp hp).1)))
        have hnorm_ge : ((k + 4 : ℕ) : ℝ) ≤ ‖p.1.1‖ :=
          le_trans him_ge (le_trans (le_abs_self _) (Complex.abs_im_le_norm p.1.1))
        have hk_pos : (0 : ℝ) < ((k + 4 : ℕ) : ℝ) := by positivity
        exact inv_anti₀ (Real.rpow_pos_of_pos hk_pos _)
          (Real.rpow_le_rpow (le_of_lt hk_pos) hnorm_ge (by norm_num))
      have hcard_le : (S_k.card : ℝ) ≤
          2 * Real.log (132 * ((k + 4 : ℕ) : ℝ)) / Real.log (31 / 30) := by
        have hsub_fib : S_k.card ≤
            ∑ z ∈ stripZerosFinset ((k + 4 : ℕ) : ℝ) (((k + 4 : ℕ) : ℝ) + 1),
              (analyticOrderAt riemannXi z).toNat := by
          have himg_sub : S_k.image (fun p => p.1.1) ⊆
              stripZerosFinset ((k + 4 : ℕ) : ℝ) (((k + 4 : ℕ) : ℝ) + 1) := by
            intro z hz
            rcases Finset.mem_image.mp hz with ⟨p, hp, rfl⟩
            have hfl : Nat.floor p.1.1.im = k + 4 := (Finset.mem_filter.mp hp).2
            have him_pos : 0 ≤ p.1.1.im :=
              le_of_lt (lt_trans (by norm_num) (ht p (Finset.mem_filter.mp hp).1))
            have hlo : ((k + 4 : ℕ) : ℝ) ≤ p.1.1.im := by
              rw [← hfl]; exact Nat.floor_le him_pos
            have hhi : p.1.1.im ≤ ((k + 4 : ℕ) : ℝ) + 1 := by
              have hlt := Nat.lt_floor_add_one p.1.1.im
              rw [hfl] at hlt
              linarith
            simp only [stripZerosFinset, Set.Finite.mem_toFinset, stripZerosIn, Set.mem_ofPred_eq]
            exact ⟨p.1.2.1, p.1.2.2.1, hlo, hhi, p.1.2.2.2⟩
          have hfiber_le : ∀ z ∈ S_k.image (fun p => p.1.1),
              (S_k.filter (fun p => p.1.1 = z)).card ≤ (analyticOrderAt riemannXi z).toNat := by
            intro z hz
            rcases Finset.mem_image.mp hz with ⟨p₀, _, rfl⟩
            have hinj : ∀ p ∈ S_k.filter (fun p => p.1.1 = p₀.1.1),
                p.1 = p₀.1 := fun p hp => Subtype.ext (Finset.mem_filter.mp hp).2
            let f : NontrivialZetaZeroMult → Fin (riemannXiZeroMult p₀.1) := fun p =>
              if h : p.1 = p₀.1 then h ▸ p.2 else ⟨0, riemannXiZeroMult_pos p₀.1⟩
            have hf_inj : Set.InjOn f (S_k.filter (fun p => p.1.1 = p₀.1.1)) := by
              intro a ha b hb hab
              have ha' : a.1 = p₀.1 := hinj a ha
              have hb' : b.1 = p₀.1 := hinj b hb
              dsimp [f] at hab
              simp only [ha', hb', ↓reduceDIte] at hab
              cases a with | mk a1 a2 =>
              cases b with | mk b1 b2 =>
              dsimp at ha' hb' hab
              subst ha'; subst hb'
              simp only [Sigma.mk.inj_iff, heq_eq_eq, true_and]
              exact hab
            calc (S_k.filter (fun p => p.1.1 = p₀.1.1)).card
                = ((S_k.filter (fun p => p.1.1 = p₀.1.1)).image f).card :=
                  (Finset.card_image_of_injOn hf_inj).symm
              _ ≤ Fintype.card (Fin (riemannXiZeroMult p₀.1)) := Finset.card_le_univ _
              _ = (analyticOrderAt riemannXi p₀.1.1).toNat := by rw [Fintype.card_fin]; rfl
          calc S_k.card
              = ∑ z ∈ S_k.image (fun p => p.1.1), (S_k.filter (fun p => p.1.1 = z)).card :=
                Finset.card_eq_sum_card_image (fun p => p.1.1) S_k
            _ ≤ ∑ z ∈ S_k.image (fun p => p.1.1), (analyticOrderAt riemannXi z).toNat :=
                Finset.sum_le_sum hfiber_le
            _ ≤ ∑ z ∈ stripZerosFinset ((k + 4 : ℕ) : ℝ) (((k + 4 : ℕ) : ℝ) + 1),
                  (analyticOrderAt riemannXi z).toNat :=
                Finset.sum_le_sum_of_subset himg_sub
        have hcast : (S_k.card : ℝ) ≤
            ∑ z ∈ stripZerosFinset ((k + 4 : ℕ) : ℝ) (((k + 4 : ℕ) : ℝ) + 1),
              ((analyticOrderAt riemannXi z).toNat : ℝ) := by
          exact_mod_cast hsub_fib
        exact le_trans hcast (riemann_von_mangoldt_strip_mult_unconditional (by push_cast; linarith))
      have hk_pos : (0 : ℝ) < ((k + 4 : ℕ) : ℝ) := by positivity
      have hlog_bound : Real.log (132 * ((k + 4 : ℕ) : ℝ)) ≤
          8 * (132 : ℝ) ^ (1 / 8 : ℝ) * ((k + 4 : ℕ) : ℝ) ^ (1 / 8 : ℝ) := by
        have h1 := real_log_le_eight_rpow_eighth (by positivity : (0 : ℝ) < 132 * ((k + 4 : ℕ) : ℝ))
        rw [Real.mul_rpow (by norm_num) (le_of_lt hk_pos)] at h1
        linarith
      have hrpow_comb : ((k + 4 : ℕ) : ℝ) ^ (1 / 8 : ℝ) * (((k + 4 : ℕ) : ℝ) ^ (5 / 4 : ℝ))⁻¹ =
          (((k + 4 : ℕ) : ℝ) ^ (9 / 8 : ℝ))⁻¹ := by
        rw [← Real.rpow_neg (le_of_lt hk_pos), ← Real.rpow_neg (le_of_lt hk_pos),
            ← Real.rpow_add hk_pos]
        congr 1; norm_num
      calc (∑ p ∈ S_k, (‖p.1.1‖ ^ (5 / 4 : ℝ))⁻¹)
          ≤ ∑ _p ∈ S_k, (((k + 4 : ℕ) : ℝ) ^ (5 / 4 : ℝ))⁻¹ := Finset.sum_le_sum hterm_le
        _ = (S_k.card : ℝ) * (((k + 4 : ℕ) : ℝ) ^ (5 / 4 : ℝ))⁻¹ := by simp
        _ ≤ (2 * Real.log (132 * ((k + 4 : ℕ) : ℝ)) / Real.log (31 / 30)) *
              (((k + 4 : ℕ) : ℝ) ^ (5 / 4 : ℝ))⁻¹ :=
            mul_le_mul_of_nonneg_right hcard_le (by positivity)
        _ ≤ (2 * (8 * (132 : ℝ) ^ (1 / 8 : ℝ) * ((k + 4 : ℕ) : ℝ) ^ (1 / 8 : ℝ)) /
              Real.log (31 / 30)) * (((k + 4 : ℕ) : ℝ) ^ (5 / 4 : ℝ))⁻¹ := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hlog31)
        _ = C_maj * (((k + 4 : ℕ) : ℝ) ^ (1 / 8 : ℝ) * (((k + 4 : ℕ) : ℝ) ^ (5 / 4 : ℝ))⁻¹) := by
            dsimp [C_maj]; ring
        _ = C_maj * (((k + 4 : ℕ) : ℝ) ^ (9 / 8 : ℝ))⁻¹ := by rw [hrpow_comb]
    calc (∑ p ∈ t, (‖p.1.1‖ ^ (5 / 4 : ℝ))⁻¹)
        ≤ ∑ k ∈ Finset.range (N + 1), C_maj * (((k + 4 : ℕ) : ℝ) ^ (9 / 8 : ℝ))⁻¹ :=
          le_trans hstep1 (Finset.sum_le_sum hstep2)
      _ ≤ ∑' n : ℕ, C_maj * (((n + 4 : ℕ) : ℝ) ^ (9 / 8 : ℝ))⁻¹ :=
          hsum_maj.sum_le_tsum (Finset.range (N + 1)) (fun _ _ => by positivity)
  have hbound : ∀ s : Finset NontrivialZetaZeroMult,
      (∑ p ∈ s, (‖p.1.1‖ ^ (5 / 4 : ℝ))⁻¹) ≤
        B_mid + 2 * ∑' n : ℕ, C_maj * (((n + 4 : ℕ) : ℝ) ^ (9 / 8 : ℝ))⁻¹ := by
    intro s
    let s_pos := s.filter (fun p => 4 < p.1.1.im)
    let s_neg := s.filter (fun p => p.1.1.im < -4)
    let s_mid := s.filter (fun p => ¬ (4 < p.1.1.im) ∧ ¬ (p.1.1.im < -4))
    have hpart : (∑ p ∈ s, (‖p.1.1‖ ^ (5 / 4 : ℝ))⁻¹) ≤
        (∑ p ∈ s_mid, (‖p.1.1‖ ^ (5 / 4 : ℝ))⁻¹) +
        (∑ p ∈ s_pos, (‖p.1.1‖ ^ (5 / 4 : ℝ))⁻¹) +
        (∑ p ∈ s_neg, (‖p.1.1‖ ^ (5 / 4 : ℝ))⁻¹) := by
      have hsub : s ⊆ s_mid ∪ (s_pos ∪ s_neg) := by
        intro p hp
        by_cases h1 : 4 < p.1.1.im
        · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp, h1⟩))
        · by_cases h2 : p.1.1.im < -4
          · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp, h2⟩))
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp, h1, h2⟩)
      calc (∑ p ∈ s, (‖p.1.1‖ ^ (5 / 4 : ℝ))⁻¹)
          ≤ ∑ p ∈ s_mid ∪ (s_pos ∪ s_neg), (‖p.1.1‖ ^ (5 / 4 : ℝ))⁻¹ :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
        _ = (∑ p ∈ s_mid, (‖p.1.1‖ ^ (5 / 4 : ℝ))⁻¹) +
              ∑ p ∈ s_pos ∪ s_neg, (‖p.1.1‖ ^ (5 / 4 : ℝ))⁻¹ := by
            refine Finset.sum_union ?_
            rw [Finset.disjoint_left]
            intro p hpm hpu
            have hm := (Finset.mem_filter.mp hpm).2
            rcases Finset.mem_union.mp hpu with hp | hn
            · exact hm.1 (Finset.mem_filter.mp hp).2
            · exact hm.2 (Finset.mem_filter.mp hn).2
        _ = (∑ p ∈ s_mid, (‖p.1.1‖ ^ (5 / 4 : ℝ))⁻¹) +
              ((∑ p ∈ s_pos, (‖p.1.1‖ ^ (5 / 4 : ℝ))⁻¹) +
                ∑ p ∈ s_neg, (‖p.1.1‖ ^ (5 / 4 : ℝ))⁻¹) := by
            congr 1
            refine Finset.sum_union ?_
            rw [Finset.disjoint_left]
            intro p hp hn
            have h1 := (Finset.mem_filter.mp hp).2
            have h2 := (Finset.mem_filter.mp hn).2
            linarith
        _ = _ := by ring
    have hmid_le : (∑ p ∈ s_mid, (‖p.1.1‖ ^ (5 / 4 : ℝ))⁻¹) ≤ B_mid := by
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
      intro p hp
      have hmem := (Finset.mem_filter.mp hp).2
      have hre0 : 0 < p.1.1.re := p.1.2.1
      have hre1 : p.1.1.re < 1 := p.1.2.2.1
      have him_le : |p.1.1.im| ≤ 4 := abs_le.mpr ⟨by linarith, by linarith⟩
      have hnorm5 : ‖p.1.1‖ ≤ 5 := by
        have hsq : ‖p.1.1‖ ^ 2 ≤ 5 ^ 2 := by
          rw [Complex.sq_norm, Complex.normSq_apply]
          nlinarith [abs_le.mp him_le]
        nlinarith [norm_nonneg p.1.1]
      exact (Set.Finite.mem_toFinset (finite_nontrivialZetaZerosMult_norm_le 5)).mpr hnorm5
    have hpos_le : (∑ p ∈ s_pos, (‖p.1.1‖ ^ (5 / 4 : ℝ))⁻¹) ≤
        ∑' n : ℕ, C_maj * (((n + 4 : ℕ) : ℝ) ^ (9 / 8 : ℝ))⁻¹ :=
      hpos_bound s_pos (fun p hp => (Finset.mem_filter.mp hp).2)
    let conjMult : NontrivialZetaZeroMult → NontrivialZetaZeroMult := fun p =>
      let ρ' : NontrivialZetaZero :=
        ⟨starRingEnd ℂ p.1.1, nontrivialZetaZero_symm_conj p.1.2.1 p.1.2.2.1 p.1.2.2.2⟩
      have hmult : riemannXiZeroMult p.1 = riemannXiZeroMult ρ' := by
        unfold riemannXiZeroMult
        exact congrArg ENat.toNat (analyticOrderAt_riemannXi_conj p.1.2.1 p.1.2.2.1).symm
      ⟨ρ', hmult ▸ p.2⟩
    have hconj_inj : Function.Injective conjMult := by
      intro a b hab
      have h1 : starRingEnd ℂ a.1.1 = starRingEnd ℂ b.1.1 := congrArg (fun x => x.1.1) hab
      have ha1 : a.1 = b.1 := Subtype.ext ((starRingEnd ℂ).injective h1)
      cases a with | mk a1 a2 =>
      cases b with | mk b1 b2 =>
      dsimp at ha1
      subst ha1
      simp only [conjMult, Sigma.mk.inj_iff, heq_eq_eq, true_and] at hab ⊢
      exact eq_of_heq (by simpa using hab)
    have hneg_le : (∑ p ∈ s_neg, (‖p.1.1‖ ^ (5 / 4 : ℝ))⁻¹) ≤
        ∑' n : ℕ, C_maj * (((n + 4 : ℕ) : ℝ) ^ (9 / 8 : ℝ))⁻¹ := by
      have heq : (∑ p ∈ s_neg, (‖p.1.1‖ ^ (5 / 4 : ℝ))⁻¹) =
          ∑ q ∈ s_neg.image conjMult, (‖q.1.1‖ ^ (5 / 4 : ℝ))⁻¹ := by
        rw [Finset.sum_image (fun x _ y _ h => hconj_inj h)]
        refine Finset.sum_congr rfl fun p _ => ?_
        simp [conjMult]
      rw [heq]
      refine hpos_bound (s_neg.image conjMult) fun q hq => ?_
      rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
      have hlt : p.1.1.im < -4 := (Finset.mem_filter.mp hp).2
      simp only [conjMult, Complex.conj_im]
      linarith
    linarith
  exact summable_of_sum_le (fun _ => by positivity) hbound

/-- Helper: positive uniform lower bound on `‖ρ‖` over all nontrivial zeros. -/
private lemma exists_min_norm_nontrivialZetaZero :
    ∃ r₀ : ℝ, 0 < r₀ ∧ r₀ ≤ 1 ∧ ∀ ρ : NontrivialZetaZero, r₀ ≤ ‖ρ.1‖ := by
  classical
  let F : Finset NontrivialZetaZero := (finite_nontrivialZetaZeros_norm_le 1).toFinset
  by_cases hF : F.Nonempty
  · let r₀ : ℝ := F.inf' hF (fun ρ => ‖ρ.1‖)
    have hr₀_pos : 0 < r₀ := by
      rw [Finset.lt_inf'_iff]
      intro ρ _
      exact norm_pos_iff.mpr (nontrivialZetaZero_ne_zero ρ)
    have hr₀_le1 : r₀ ≤ 1 := by
      rcases hF with ⟨ρ₀, hρ₀⟩
      exact le_trans (Finset.inf'_le (fun ρ => ‖ρ.1‖) hρ₀)
        ((Set.Finite.mem_toFinset (finite_nontrivialZetaZeros_norm_le 1)).mp hρ₀)
    refine ⟨r₀, hr₀_pos, hr₀_le1, fun ρ => ?_⟩
    by_cases hle : ‖ρ.1‖ ≤ 1
    · exact Finset.inf'_le (fun ρ => ‖ρ.1‖)
        ((Set.Finite.mem_toFinset (finite_nontrivialZetaZeros_norm_le 1)).mpr hle)
    · linarith
  · refine ⟨1, zero_lt_one, le_refl 1, fun ρ => ?_⟩
    by_contra hlt
    push Not at hlt
    exact hF ⟨ρ, (Set.Finite.mem_toFinset (finite_nontrivialZetaZeros_norm_le 1)).mpr (le_of_lt hlt)⟩

/-- **UNCONDITIONAL Multiplicity-Weighted `3/2`-Moment Summability**:
    `∑' p : NontrivialZetaZeroMult, (‖p.1.1‖ ^ (3 / 2 : ℝ))⁻¹` converges. -/
theorem summable_nontrivialZetaZerosMult_inv_rpow_three_halves :
    Summable (fun p : NontrivialZetaZeroMult => (‖p.1.1‖ ^ (3 / 2 : ℝ))⁻¹) := by
  rcases exists_min_norm_nontrivialZetaZero with ⟨r₀, hr₀_pos, _, hr₀⟩
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun p => ?_)
    (summable_nontrivialZetaZerosMult_inv_rpow_five_quarters.mul_left ((r₀ ^ (1 / 4 : ℝ))⁻¹))
  have hp_pos : 0 < ‖p.1.1‖ := norm_pos_iff.mpr (nontrivialZetaZero_ne_zero p.1)
  have h1 : r₀ ^ (1 / 4 : ℝ) ≤ ‖p.1.1‖ ^ (1 / 4 : ℝ) :=
    Real.rpow_le_rpow (le_of_lt hr₀_pos) (hr₀ p.1) (by norm_num)
  have h2 : ‖p.1.1‖ ^ (3 / 2 : ℝ) = ‖p.1.1‖ ^ (1 / 4 : ℝ) * ‖p.1.1‖ ^ (5 / 4 : ℝ) := by
    rw [← Real.rpow_add hp_pos]; congr 1; norm_num
  rw [h2, mul_inv]
  exact mul_le_mul_of_nonneg_right
    (inv_anti₀ (Real.rpow_pos_of_pos hr₀_pos _) h1) (by positivity)

/-- **UNCONDITIONAL Multiplicity-Weighted Inverse-Square Summability**:
    `∑' p : NontrivialZetaZeroMult, (‖p.1.1‖ ^ 2)⁻¹` converges. -/
theorem summable_nontrivialZetaZerosMult_inv_norm_sq :
    Summable (fun p : NontrivialZetaZeroMult => (‖p.1.1‖ ^ 2)⁻¹) := by
  rcases exists_min_norm_nontrivialZetaZero with ⟨r₀, hr₀_pos, _, hr₀⟩
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun p => ?_)
    (summable_nontrivialZetaZerosMult_inv_rpow_three_halves.mul_left ((r₀ ^ (1 / 2 : ℝ))⁻¹))
  have hp_pos : 0 < ‖p.1.1‖ := norm_pos_iff.mpr (nontrivialZetaZero_ne_zero p.1)
  have h1 : r₀ ^ (1 / 2 : ℝ) ≤ ‖p.1.1‖ ^ (1 / 2 : ℝ) :=
    Real.rpow_le_rpow (le_of_lt hr₀_pos) (hr₀ p.1) (by norm_num)
  have h2 : ‖p.1.1‖ ^ 2 = ‖p.1.1‖ ^ (1 / 2 : ℝ) * ‖p.1.1‖ ^ (3 / 2 : ℝ) := by
    rw [← Real.rpow_add hp_pos]; norm_num
  rw [h2, mul_inv]
  exact mul_le_mul_of_nonneg_right
    (inv_anti₀ (Real.rpow_pos_of_pos hr₀_pos _) h1) (by positivity)

/-- Multiplicity-weighted Hadamard partial-fraction sum over all nontrivial zeros. -/
noncomputable def hadamardPartialFractionMult (s : ℂ) : ℂ :=
  ∑' p : NontrivialZetaZeroMult, ((1 : ℂ) / (s - p.1.1) + 1 / p.1.1)

/-- Multiplicity-weighted Hadamard canonical product over all nontrivial zeros. -/
noncomputable def hadamardProductMult (s : ℂ) : ℂ :=
  ∏' p : NontrivialZetaZeroMult, weierstrassE1 (s / p.1.1)

/-- Absolute summability of `hadamardPartialFractionMult s` for every `s : ℂ`. -/
theorem summable_hadamard_partial_fraction_mult (s : ℂ) :
    Summable (fun p : NontrivialZetaZeroMult => ‖(1 : ℂ) / (s - p.1.1) + 1 / p.1.1‖) := by
  have hbase : Summable (fun p : NontrivialZetaZeroMult => (2 * ‖s‖) * (‖p.1.1‖ ^ 2)⁻¹) :=
    summable_nontrivialZetaZerosMult_inv_norm_sq.mul_left (2 * ‖s‖)
  let bad : Set NontrivialZetaZeroMult := {p | ‖p.1.1‖ ≤ 2 * ‖s‖}
  have hbad_fin : bad.Finite := finite_nontrivialZetaZerosMult_norm_le (2 * ‖s‖)
  have hle_cof : ∀ᶠ (p : NontrivialZetaZeroMult) in Filter.cofinite,
      ‖(1 : ℂ) / (s - p.1.1) + 1 / p.1.1‖ ≤ (2 * ‖s‖) * (‖p.1.1‖ ^ 2)⁻¹ := by
    have hmem_cof : badᶜ ∈ Filter.cofinite := by rw [Filter.mem_cofinite, compl_compl]; exact hbad_fin
    filter_upwards [hmem_cof] with p hp_not_bad
    have hgt : 2 * ‖s‖ < ‖p.1.1‖ := not_le.mp hp_not_bad
    have hz_pos : 0 < ‖p.1.1‖ := norm_pos_iff.mpr (nontrivialZetaZero_ne_zero p.1)
    have hz_ne : p.1.1 ≠ 0 := nontrivialZetaZero_ne_zero p.1
    have hsub_ge : ‖p.1.1‖ / 2 ≤ ‖s - p.1.1‖ := by
      have htri : ‖p.1.1‖ - ‖s‖ ≤ ‖p.1.1 - s‖ := norm_sub_norm_le p.1.1 s
      rw [norm_sub_rev] at htri
      linarith
    have hsub_ne : s - p.1.1 ≠ 0 := norm_ne_zero_iff.mp (by linarith)
    have halg : (1 : ℂ) / (s - p.1.1) + 1 / p.1.1 = s / ((s - p.1.1) * p.1.1) := by
      rw [div_add_div _ _ hsub_ne hz_ne]; ring
    rw [halg, norm_div, norm_mul]
    have hden_ge : ‖p.1.1‖ ^ 2 / 2 ≤ ‖s - p.1.1‖ * ‖p.1.1‖ := by nlinarith
    calc ‖s‖ / (‖s - p.1.1‖ * ‖p.1.1‖)
        ≤ ‖s‖ / (‖p.1.1‖ ^ 2 / 2) :=
          div_le_div_of_nonneg_left (norm_nonneg s) (by positivity) hden_ge
      _ = (2 * ‖s‖) * (‖p.1.1‖ ^ 2)⁻¹ := by field_simp [ne_of_gt hz_pos]
  exact Summable.of_norm_bounded_eventually (g := fun p => (2 * ‖s‖) * (‖p.1.1‖ ^ 2)⁻¹) hbase
    (by filter_upwards [hle_cof] with p hp; simpa only [Real.norm_eq_abs, abs_norm] using hp)

/-- Local factorization of `hadamardProductMult` on `Metric.ball s₀ 1`. -/
private lemma hadamardProductMult_local_decomp (s₀ : ℂ) :
    ∃ (F : Finset NontrivialZetaZeroMult),
      (∀ p : NontrivialZetaZeroMult, ‖p.1.1‖ ≤ 4 * (‖s₀‖ + 1) → p ∈ F) ∧
      (∀ s ∈ Metric.ball s₀ 1,
        HasProd
          (fun p : NontrivialZetaZeroMult => weierstrassE1 (s / p.1.1))
          ((∏ p ∈ F, weierstrassE1 (s / p.1.1)) *
            Complex.exp (∑' p : {p : NontrivialZetaZeroMult // p ∉ F},
              Complex.log (weierstrassE1 (s / p.1.1.1))))) ∧
      (∀ s ∈ Metric.ball s₀ 1,
        HasDerivAt
          (fun w => ∑' p : {p : NontrivialZetaZeroMult // p ∉ F},
            Complex.log (weierstrassE1 (w / p.1.1.1)))
          (∑' p : {p : NontrivialZetaZeroMult // p ∉ F},
            ((1 : ℂ) / (s - p.1.1.1) + 1 / p.1.1.1)) s) := by
  classical
  let R : ℝ := ‖s₀‖ + 1
  have hR_pos : 0 < R := by positivity
  let S : Set NontrivialZetaZeroMult := {p | ‖p.1.1‖ ≤ 4 * R}
  have hS_fin : S.Finite := finite_nontrivialZetaZerosMult_norm_le (4 * R)
  let F : Finset NontrivialZetaZeroMult := hS_fin.toFinset
  have hmemF : ∀ p : NontrivialZetaZeroMult, p ∈ F ↔ ‖p.1.1‖ ≤ 4 * R := by
    intro p; simp [F, S]
  have htail_est : ∀ s ∈ Metric.ball s₀ 1, ∀ p : {p : NontrivialZetaZeroMult // p ∉ F},
      ‖s‖ < R ∧
      4 * R < ‖p.1.1.1‖ ∧
      ‖weierstrassE1 (s / p.1.1.1) - 1‖ ≤ (R ^ 2 * Real.exp 1 / 2) * (‖p.1.1.1‖ ^ 2)⁻¹ ∧
      ‖weierstrassE1 (s / p.1.1.1) - 1‖ ≤ 1 / 2 ∧
      weierstrassE1 (s / p.1.1.1) ∈ Complex.slitPlane ∧
      weierstrassE1 (s / p.1.1.1) ≠ 0 ∧
      ‖Complex.log (weierstrassE1 (s / p.1.1.1))‖ ≤ (R ^ 2 * Real.exp 1) * (‖p.1.1.1‖ ^ 2)⁻¹ ∧
      s ≠ p.1.1.1 ∧
      ‖(1 : ℂ) / (s - p.1.1.1) + 1 / p.1.1.1‖ ≤ (2 * R) * (‖p.1.1.1‖ ^ 2)⁻¹ := by
    intro s hs p
    have hs_norm : ‖s‖ < R := by
      have hdist : ‖s - s₀‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hs
      have htri : ‖s‖ ≤ ‖s₀‖ + ‖s - s₀‖ := norm_le_insert' s s₀
      linarith
    have hp_gt : 4 * R < ‖p.1.1.1‖ := not_le.mp ((hmemF p.1).not.mp p.2)
    have hp_pos : 0 < ‖p.1.1.1‖ := by linarith
    have hratio : ‖s / p.1.1.1‖ < 1 / 4 := by
      rw [norm_div, div_lt_iff₀ hp_pos]; linarith
    have hE1_le : ‖weierstrassE1 (s / p.1.1.1) - 1‖ ≤
        (R ^ 2 * Real.exp 1 / 2) * (‖p.1.1.1‖ ^ 2)⁻¹ := by
      calc ‖weierstrassE1 (s / p.1.1.1) - 1‖
          ≤ (1 / 2 : ℝ) * ‖s / p.1.1.1‖ ^ 2 * Real.exp ‖s / p.1.1.1‖ := weierstrassE1_norm_sub_one_le _
        _ ≤ (1 / 2 : ℝ) * (R / ‖p.1.1.1‖) ^ 2 * Real.exp 1 := by
            have hsq : ‖s / p.1.1.1‖ ^ 2 ≤ (R / ‖p.1.1.1‖) ^ 2 := by
              rw [norm_div]
              exact pow_le_pow_left₀ (div_nonneg (norm_nonneg s) (le_of_lt hp_pos))
                (div_le_div_of_nonneg_right (le_of_lt hs_norm) (le_of_lt hp_pos)) 2
            have hexp : Real.exp ‖s / p.1.1.1‖ ≤ Real.exp 1 := Real.exp_le_exp.mpr (by linarith)
            exact mul_le_mul (by linarith) hexp (le_of_lt (Real.exp_pos _)) (by positivity)
        _ = (R ^ 2 * Real.exp 1 / 2) * (‖p.1.1.1‖ ^ 2)⁻¹ := by rw [div_pow]; ring
    have hexp1_le : Real.exp (1 : ℝ) ≤ 3 := by have := Real.exp_one_lt_d9; linarith
    have hE1_half : ‖weierstrassE1 (s / p.1.1.1) - 1‖ ≤ 1 / 2 := by
      have hsq_ge : 16 * R ^ 2 ≤ ‖p.1.1.1‖ ^ 2 := by nlinarith
      have hinv_le : (‖p.1.1.1‖ ^ 2)⁻¹ ≤ (16 * R ^ 2)⁻¹ := inv_anti₀ (by positivity) hsq_ge
      calc ‖weierstrassE1 (s / p.1.1.1) - 1‖
          ≤ (R ^ 2 * Real.exp 1 / 2) * (‖p.1.1.1‖ ^ 2)⁻¹ := hE1_le
        _ ≤ (R ^ 2 * 3 / 2) * (16 * R ^ 2)⁻¹ := by
            exact mul_le_mul (by nlinarith) hinv_le (by positivity) (by positivity)
        _ = 3 / 32 := by field_simp [ne_of_gt hR_pos]; ring
        _ ≤ 1 / 2 := by norm_num
    have hslit : weierstrassE1 (s / p.1.1.1) ∈ Complex.slitPlane := by
      rw [Complex.mem_slitPlane_iff]
      left
      have hre : |(weierstrassE1 (s / p.1.1.1) - 1).re| ≤ 1 / 2 :=
        le_trans (Complex.abs_re_le_norm _) hE1_half
      have hre' : (weierstrassE1 (s / p.1.1.1)).re - 1 ≥ -1 / 2 := by
        have := (abs_le.mp hre).1; simp at this; linarith
      linarith
    have hne0 : weierstrassE1 (s / p.1.1.1) ≠ 0 := Complex.slitPlane_ne_zero hslit
    have hlog_le : ‖Complex.log (weierstrassE1 (s / p.1.1.1))‖ ≤
        (R ^ 2 * Real.exp 1) * (‖p.1.1.1‖ ^ 2)⁻¹ := by
      have hlog1 := norm_complex_log_one_add_le_two_mul hE1_half
      rw [add_sub_cancel] at hlog1
      linarith
    have hs_ne : s ≠ p.1.1.1 := by intro h; rw [h] at hs_norm; linarith
    have hpf_le : ‖(1 : ℂ) / (s - p.1.1.1) + 1 / p.1.1.1‖ ≤ (2 * R) * (‖p.1.1.1‖ ^ 2)⁻¹ := by
      have hsub_ge : ‖p.1.1.1‖ / 2 ≤ ‖s - p.1.1.1‖ := by
        have htri : ‖p.1.1.1‖ - ‖s‖ ≤ ‖p.1.1.1 - s‖ := norm_sub_norm_le p.1.1.1 s
        rw [norm_sub_rev] at htri; linarith
      have halg : (1 : ℂ) / (s - p.1.1.1) + 1 / p.1.1.1 = s / ((s - p.1.1.1) * p.1.1.1) := by
        rw [div_add_div _ _ (sub_ne_zero.mpr hs_ne) (nontrivialZetaZero_ne_zero p.1.1)]; ring
      rw [halg, norm_div, norm_mul]
      have hden_ge : ‖p.1.1.1‖ ^ 2 / 2 ≤ ‖s - p.1.1.1‖ * ‖p.1.1.1‖ := by nlinarith
      calc ‖s‖ / (‖s - p.1.1.1‖ * ‖p.1.1.1‖)
          ≤ R / (‖p.1.1.1‖ ^ 2 / 2) := by
            calc ‖s‖ / (‖s - p.1.1.1‖ * ‖p.1.1.1‖)
                ≤ R / (‖s - p.1.1.1‖ * ‖p.1.1.1‖) :=
                  div_le_div_of_nonneg_right (le_of_lt hs_norm) (by positivity)
              _ ≤ R / (‖p.1.1.1‖ ^ 2 / 2) :=
                  div_le_div_of_nonneg_left (le_of_lt hR_pos) (by positivity) hden_ge
        _ = (2 * R) * (‖p.1.1.1‖ ^ 2)⁻¹ := by field_simp [ne_of_gt hp_pos]
    exact ⟨hs_norm, hp_gt, hE1_le, hE1_half, hslit, hne0, hlog_le, hs_ne, hpf_le⟩
  have hlog_summable : ∀ s ∈ Metric.ball s₀ 1,
      Summable (fun p : {p : NontrivialZetaZeroMult // p ∉ F} =>
        Complex.log (weierstrassE1 (s / p.1.1.1))) := by
    intro s hs
    have hbase : Summable (fun p : {p : NontrivialZetaZeroMult // p ∉ F} =>
        (R ^ 2 * Real.exp 1) * (‖p.1.1.1‖ ^ 2)⁻¹) :=
      (summable_nontrivialZetaZerosMult_inv_norm_sq.comp_injective Subtype.val_injective).mul_left _
    exact Summable.of_norm_bounded hbase (fun p => (htail_est s hs p).2.2.2.2.2.2.1)
  refine ⟨F, fun p hp => (hmemF p).mpr hp, ?_, ?_⟩
  · intro s hs
    have htail_hasSum : HasSum
        (fun p : {p : NontrivialZetaZeroMult // p ∉ F} => Complex.log (weierstrassE1 (s / p.1.1.1)))
        (∑' p : {p : NontrivialZetaZeroMult // p ∉ F}, Complex.log (weierstrassE1 (s / p.1.1.1))) :=
      (hlog_summable s hs).hasSum
    have htail_prod : HasProd
        (fun p : {p : NontrivialZetaZeroMult // p ∉ F} => weierstrassE1 (s / p.1.1.1))
        (Complex.exp (∑' p : {p : NontrivialZetaZeroMult // p ∉ F},
          Complex.log (weierstrassE1 (s / p.1.1.1)))) := by
      have hfun : (Complex.exp ∘ fun p : {p : NontrivialZetaZeroMult // p ∉ F} =>
            Complex.log (weierstrassE1 (s / p.1.1.1))) =
          (fun p : {p : NontrivialZetaZeroMult // p ∉ F} => weierstrassE1 (s / p.1.1.1)) :=
        funext fun p => Complex.exp_log (htail_est s hs p).2.2.2.2.2.1
      have hcexp := htail_hasSum.cexp
      rwa [hfun] at hcexp
    have hfin_prod : HasProd
        (fun p : {p : NontrivialZetaZeroMult // p ∈ (F : Set NontrivialZetaZeroMult)} =>
          weierstrassE1 (s / p.1.1.1))
        (∏ p ∈ F, weierstrassE1 (s / p.1.1)) := by
      have hft := hasProd_fintype
        (fun p : {p : NontrivialZetaZeroMult // p ∈ F} => weierstrassE1 (s / p.1.1.1))
      have hprod_eq : (∏ p : {p : NontrivialZetaZeroMult // p ∈ F}, weierstrassE1 (s / p.1.1.1)) =
          ∏ p ∈ F, weierstrassE1 (s / p.1.1) :=
        Finset.prod_coe_sort F (fun p => weierstrassE1 (s / p.1.1))
      rw [hprod_eq] at hft
      exact hft
    exact HasProd.mul_compl (s := (F : Set NontrivialZetaZeroMult)) hfin_prod htail_prod
  · intro s hs
    have hu : Summable (fun p : {p : NontrivialZetaZeroMult // p ∉ F} =>
        (2 * R) * (‖p.1.1.1‖ ^ 2)⁻¹) :=
      (summable_nontrivialZetaZerosMult_inv_norm_sq.comp_injective Subtype.val_injective).mul_left _
    refine hasDerivAt_tsum_of_isPreconnected
      (g := fun (p : {p : NontrivialZetaZeroMult // p ∉ F}) (w : ℂ) =>
        Complex.log (weierstrassE1 (w / p.1.1.1)))
      (g' := fun (p : {p : NontrivialZetaZeroMult // p ∉ F}) (w : ℂ) =>
        (1 : ℂ) / (w - p.1.1.1) + 1 / p.1.1.1)
      hu Metric.isOpen_ball (convex_ball s₀ 1).isPreconnected ?_ ?_
      (Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1))
      (hlog_summable s₀ (Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1))) hs
    · intro p w hw
      have hest := htail_est w hw p
      exact hasDerivAt_log_weierstrassE1 (nontrivialZetaZero_ne_zero p.1.1)
        hest.2.2.2.2.2.2.2.1 hest.2.2.2.2.1
    · intro p w hw
      exact (htail_est w hw p).2.2.2.2.2.2.2.2

/-- **ENTIRETY OF THE MULTIPLICITY-WEIGHTED CANONICAL PRODUCT (UNCONDITIONAL)**. -/
theorem differentiable_hadamardProductMult :
    Differentiable ℂ hadamardProductMult := by
  intro s₀
  rcases hadamardProductMult_local_decomp s₀ with ⟨F, _, hfact, hderiv⟩
  have hmem : s₀ ∈ Metric.ball s₀ 1 := Metric.mem_ball_self (by norm_num)
  have hfin_diff : DifferentiableAt ℂ (fun w => ∏ p ∈ F, weierstrassE1 (w / p.1.1)) s₀ := by
    refine differentiableAt_finset_prod F _ s₀ fun p _ => ?_
    have hdiv : DifferentiableAt ℂ (fun z => z / p.1.1) s₀ := differentiableAt_id.div_const _
    exact ((differentiableAt_const 1).sub hdiv).mul (Complex.differentiableAt_exp.comp s₀ hdiv)
  have hexp_diff : DifferentiableAt ℂ
      (fun w => Complex.exp (∑' p : {p : NontrivialZetaZeroMult // p ∉ F},
        Complex.log (weierstrassE1 (w / p.1.1.1)))) s₀ :=
    (hderiv s₀ hmem).cexp.differentiableAt
  have hev : hadamardProductMult =ᶠ[nhds s₀]
      (fun w => (∏ p ∈ F, weierstrassE1 (w / p.1.1)) *
        Complex.exp (∑' p : {p : NontrivialZetaZeroMult // p ∉ F},
          Complex.log (weierstrassE1 (w / p.1.1.1)))) :=
    Filter.eventuallyEq_of_mem (Metric.ball_mem_nhds s₀ (by norm_num))
      (fun s hs => (hfact s hs).tprod_eq)
  exact (hfin_diff.mul hexp_diff).congr_of_eventuallyEq hev

/-- Exact zero locus of `hadamardProductMult`: vanishes iff `s` is a nontrivial zero. -/
theorem hadamardProductMult_eq_zero_iff (s : ℂ) :
    hadamardProductMult s = 0 ↔ ∃ ρ : NontrivialZetaZero, s = ρ.1 := by
  rcases hadamardProductMult_local_decomp s with ⟨F, hF_cover, hfact, _⟩
  rw [hadamardProductMult, (hfact s (Metric.mem_ball_self (by norm_num))).tprod_eq]
  rw [mul_eq_zero, or_iff_left (Complex.exp_ne_zero _), Finset.prod_eq_zero_iff]
  constructor
  · rintro ⟨p, _, h0⟩
    rw [weierstrassE1_eq_zero_iff] at h0
    have hne := nontrivialZetaZero_ne_zero p.1
    exact ⟨p.1, by rw [← div_mul_cancel₀ s hne, h0, one_mul]⟩
  · rintro ⟨ρ, rfl⟩
    let p : NontrivialZetaZeroMult := ⟨ρ, ⟨0, riemannXiZeroMult_pos ρ⟩⟩
    have hmem : p ∈ F := hF_cover p (by linarith [norm_nonneg ρ.1])
    refine ⟨p, hmem, ?_⟩
    rw [weierstrassE1_eq_zero_iff, div_self (nontrivialZetaZero_ne_zero ρ)]

/-- **EXACT MULTIPLICITY-WEIGHTED HADAMARD LOGARITHMIC DERIVATIVE (UNCONDITIONAL)**:
    For every `s : ℂ` not a nontrivial zero of `riemannZeta`,
      `deriv hadamardProductMult s / hadamardProductMult s = hadamardPartialFractionMult s`. -/
theorem hadamardProductMult_logDeriv {s : ℂ}
    (hs : ∀ ρ : NontrivialZetaZero, s ≠ ρ.1) :
    deriv hadamardProductMult s / hadamardProductMult s =
      hadamardPartialFractionMult s := by
  rcases hadamardProductMult_local_decomp s with ⟨F, _, hfact, hderiv⟩
  have hmem : s ∈ Metric.ball s 1 := Metric.mem_ball_self (by norm_num)
  have hfin_ne : ∀ p ∈ F, weierstrassE1 (s / p.1.1) ≠ 0 := by
    intro p _ h0
    rw [weierstrassE1_eq_zero_iff] at h0
    exact hs p.1 (by rw [← div_mul_cancel₀ s (nontrivialZetaZero_ne_zero p.1), h0, one_mul])
  have hfin_hd : HasDerivAt
      (fun w => ∏ p ∈ F, weierstrassE1 (w / p.1.1))
      ((∏ p ∈ F, weierstrassE1 (s / p.1.1)) *
        ∑ p ∈ F, ((1 : ℂ) / (s - p.1.1) + 1 / p.1.1)) s := by
    have hraw := hasDerivAt_finset_prod_logDeriv F
      (fun p w => weierstrassE1 (w / p.1.1))
      (fun p => deriv (fun w => weierstrassE1 (w / p.1.1)) s) s
      (fun p _ => by
        have hdiv : DifferentiableAt ℂ (fun z => z / p.1.1) s := differentiableAt_id.div_const _
        exact (((differentiableAt_const 1).sub hdiv).mul
          (Complex.differentiableAt_exp.comp s hdiv)).hasDerivAt)
      hfin_ne
    convert hraw using 2
    refine Finset.sum_congr rfl fun p _ => ?_
    exact (weierstrassE1_logDeriv (nontrivialZetaZero_ne_zero p.1) (hs p.1)).symm
  have hexp_hd := (hderiv s hmem).cexp
  have hev : hadamardProductMult =ᶠ[nhds s]
      (fun w => (∏ p ∈ F, weierstrassE1 (w / p.1.1)) *
        Complex.exp (∑' p : {p : NontrivialZetaZeroMult // p ∉ F},
          Complex.log (weierstrassE1 (w / p.1.1.1)))) :=
    Filter.eventuallyEq_of_mem (Metric.ball_mem_nhds s (by norm_num))
      (fun w hw => (hfact w hw).tprod_eq)
  have hP_hd := (hfin_hd.mul hexp_hd).congr_of_eventuallyEq hev
  rw [hP_hd.deriv, hadamardProductMult, (hfact s hmem).tprod_eq]
  have hPfin_ne : (∏ p ∈ F, weierstrassE1 (s / p.1.1)) ≠ 0 := Finset.prod_ne_zero_iff.mpr hfin_ne
  have hPexp_ne : Complex.exp (∑' p : {p : NontrivialZetaZeroMult // p ∉ F},
      Complex.log (weierstrassE1 (s / p.1.1.1))) ≠ 0 := Complex.exp_ne_zero _
  have hsum_full : Summable (fun p : NontrivialZetaZeroMult => ((1 : ℂ) / (s - p.1.1) + 1 / p.1.1)) :=
    (summable_hadamard_partial_fraction_mult s).of_norm
  have hsum_tail : HasSum
      (fun p : {p : NontrivialZetaZeroMult // p ∉ F} => ((1 : ℂ) / (s - p.1.1.1) + 1 / p.1.1.1))
      (∑' p : {p : NontrivialZetaZeroMult // p ∉ F}, ((1 : ℂ) / (s - p.1.1.1) + 1 / p.1.1.1)) :=
    (hsum_full.comp_injective Subtype.val_injective).hasSum
  have hsum_fin : HasSum
      (fun p : {p : NontrivialZetaZeroMult // p ∈ (F : Set NontrivialZetaZeroMult)} =>
        ((1 : ℂ) / (s - p.1.1.1) + 1 / p.1.1.1))
      (∑ p ∈ F, ((1 : ℂ) / (s - p.1.1) + 1 / p.1.1)) := by
    have hft := hasSum_fintype
      (fun p : {p : NontrivialZetaZeroMult // p ∈ F} => ((1 : ℂ) / (s - p.1.1.1) + 1 / p.1.1.1))
    have hsum_eq : (∑ p : {p : NontrivialZetaZeroMult // p ∈ F},
        ((1 : ℂ) / (s - p.1.1.1) + 1 / p.1.1.1)) =
        ∑ p ∈ F, ((1 : ℂ) / (s - p.1.1) + 1 / p.1.1) :=
      Finset.sum_coe_sort F (fun p => ((1 : ℂ) / (s - p.1.1) + 1 / p.1.1))
    rw [hsum_eq] at hft
    exact hft
  have hsum_split :
      (∑ p ∈ F, ((1 : ℂ) / (s - p.1.1) + 1 / p.1.1)) +
      (∑' p : {p : NontrivialZetaZeroMult // p ∉ F}, ((1 : ℂ) / (s - p.1.1.1) + 1 / p.1.1.1)) =
      hadamardPartialFractionMult s :=
    (HasSum.add_compl (s := (F : Set NontrivialZetaZeroMult)) hsum_fin hsum_tail).tsum_eq.symm
  rw [← hsum_split]
  set A : ℂ := ∏ p ∈ F, weierstrassE1 (s / p.1.1)
  set B : ℂ := Complex.exp (∑' p : {p : NontrivialZetaZeroMult // p ∉ F},
    Complex.log (weierstrassE1 (s / p.1.1.1)))
  have hAB : A * B ≠ 0 := mul_ne_zero hPfin_ne hPexp_ne
  rw [div_eq_iff hAB]
  ring

/-- **EXACT ORDER MATCHING**: At every point `z : ℂ`, `hadamardProductMult` and `riemannXi`
    have the exact same analytic order. -/
theorem analyticOrderAt_hadamardProductMult_eq_riemannXi (z : ℂ) :
    analyticOrderAt hadamardProductMult z = analyticOrderAt riemannXi z := by
  classical
  have hanP : AnalyticAt ℂ hadamardProductMult z :=
    differentiable_hadamardProductMult.differentiableOn.analyticAt Filter.univ_mem
  have hanXi : AnalyticAt ℂ riemannXi z :=
    differentiable_riemannXi.differentiableOn.analyticAt Filter.univ_mem
  by_cases hxi0 : riemannXi z = 0
  · have hP0 : hadamardProductMult z = 0 := by
      have hall := (riemannXi_eq_zero_iff_hadamardProduct_allZeros_eq_zero z).mp hxi0
      rw [hadamardProduct_allZeros_eq_zero_iff] at hall
      exact (hadamardProductMult_eq_zero_iff z).mpr hall
    rcases (hadamardProductMult_eq_zero_iff z).mp hP0 with ⟨ρ₀, rfl⟩
    have hneTop : analyticOrderAt riemannXi ρ₀.1 ≠ ⊤ := analyticOrderAt_riemannXi_ne_top ρ₀.1
    have hxi_ord : analyticOrderAt riemannXi ρ₀.1 = (riemannXiZeroMult ρ₀ : ENat) := by
      unfold riemannXiZeroMult
      cases h : analyticOrderAt riemannXi ρ₀.1 with
      | top => exact absurd h hneTop
      | coe n => simp only [ENat.toNat_natCast]
    rw [hxi_ord, hanP.analyticOrderAt_eq_natCast]
    rcases hadamardProductMult_local_decomp ρ₀.1 with ⟨F, hF_cover, hfact, hderiv⟩
    let F_eq := F.filter (fun p => p.1 = ρ₀)
    let F_ne := F.filter (fun p => ¬ p.1 = ρ₀)
    have hcard_eq : F_eq.card = riemannXiZeroMult ρ₀ := by
      have hbij : F_eq = Finset.univ.image (fun k : Fin (riemannXiZeroMult ρ₀) =>
          (⟨ρ₀, k⟩ : NontrivialZetaZeroMult)) := by
        ext p
        simp only [F_eq, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨_, hp1⟩
          cases p with | mk p1 p2 =>
          dsimp at hp1; subst hp1
          exact ⟨p2, rfl⟩
        · rintro ⟨k, rfl⟩
          exact ⟨hF_cover ⟨ρ₀, k⟩ (by linarith [norm_nonneg ρ₀.1]), rfl⟩
      rw [hbij, Finset.card_image_of_injective]
      · simp
      · intro a b hab
        simpa using hab
    let g_rest : ℂ → ℂ := fun w =>
      (-Complex.exp (w / ρ₀.1) / ρ₀.1) ^ (riemannXiZeroMult ρ₀) *
      (∏ p ∈ F_ne, weierstrassE1 (w / p.1.1)) *
      Complex.exp (∑' p : {p : NontrivialZetaZeroMult // p ∉ F},
        Complex.log (weierstrassE1 (w / p.1.1.1)))
    refine ⟨g_rest, ?_, ?_, ?_⟩
    · have hdiff_rest : DifferentiableOn ℂ g_rest (Metric.ball ρ₀.1 1) := by
        intro w hw
        have h1 : DifferentiableAt ℂ (fun u => (-Complex.exp (u / ρ₀.1) / ρ₀.1) ^ (riemannXiZeroMult ρ₀)) w := by
          have hdiv : DifferentiableAt ℂ (fun u => u / ρ₀.1) w := differentiableAt_id.div_const _
          exact (((Complex.differentiableAt_exp.comp w hdiv).neg).div_const _).pow _
        have h2 : DifferentiableAt ℂ (fun u => ∏ p ∈ F_ne, weierstrassE1 (u / p.1.1)) w := by
          refine differentiableAt_finset_prod F_ne _ w fun p _ => ?_
          have hdiv : DifferentiableAt ℂ (fun u => u / p.1.1) w := differentiableAt_id.div_const _
          exact ((differentiableAt_const 1).sub hdiv).mul (Complex.differentiableAt_exp.comp w hdiv)
        have h3 : DifferentiableAt ℂ
            (fun u => Complex.exp (∑' p : {p : NontrivialZetaZeroMult // p ∉ F},
              Complex.log (weierstrassE1 (u / p.1.1.1)))) w :=
          (hderiv w hw).cexp.differentiableAt
        exact ((h1.mul h2).mul h3).differentiableWithinAt
      exact hdiff_rest.analyticAt (Metric.ball_mem_nhds ρ₀.1 (by norm_num : (0 : ℝ) < 1))
    · have hρ0_ne : ρ₀.1 ≠ 0 := nontrivialZetaZero_ne_zero ρ₀
      have h1 : (-Complex.exp (ρ₀.1 / ρ₀.1) / ρ₀.1) ^ (riemannXiZeroMult ρ₀) ≠ 0 :=
        pow_ne_zero _ (div_ne_zero (neg_ne_zero.mpr (Complex.exp_ne_zero _)) hρ0_ne)
      have h2 : (∏ p ∈ F_ne, weierstrassE1 (ρ₀.1 / p.1.1)) ≠ 0 := by
        rw [Finset.prod_ne_zero_iff]
        intro p hp h0
        rw [weierstrassE1_eq_zero_iff] at h0
        have hp_ne : p.1 ≠ ρ₀ := (Finset.mem_filter.mp hp).2
        have heq : ρ₀.1 = p.1.1 := by
          rw [← div_mul_cancel₀ ρ₀.1 (nontrivialZetaZero_ne_zero p.1), h0, one_mul]
        exact hp_ne (Subtype.ext heq.symm)
      exact mul_ne_zero (mul_ne_zero h1 h2) (Complex.exp_ne_zero _)
    · refine Filter.eventually_of_mem (Metric.ball_mem_nhds ρ₀.1 (by norm_num : (0 : ℝ) < 1)) fun w hw => ?_
      rw [hadamardProductMult, (hfact w hw).tprod_eq]
      have hsplit : (∏ p ∈ F, weierstrassE1 (w / p.1.1)) =
          (∏ p ∈ F_eq, weierstrassE1 (w / p.1.1)) * (∏ p ∈ F_ne, weierstrassE1 (w / p.1.1)) :=
        (Finset.prod_filter_mul_prod_filter_not F (fun p => p.1 = ρ₀)
          (fun p => weierstrassE1 (w / p.1.1))).symm
      have hFeq_prod : (∏ p ∈ F_eq, weierstrassE1 (w / p.1.1)) =
          (w - ρ₀.1) ^ (riemannXiZeroMult ρ₀) *
            (-Complex.exp (w / ρ₀.1) / ρ₀.1) ^ (riemannXiZeroMult ρ₀) := by
        have hconst : (∏ p ∈ F_eq, weierstrassE1 (w / p.1.1)) =
            ∏ _p ∈ F_eq, ((w - ρ₀.1) * (-Complex.exp (w / ρ₀.1) / ρ₀.1)) := by
          refine Finset.prod_congr rfl fun p hp => ?_
          have hp1 : p.1 = ρ₀ := (Finset.mem_filter.mp hp).2
          rw [hp1, weierstrassE1]
          have hne : ρ₀.1 ≠ 0 := nontrivialZetaZero_ne_zero ρ₀
          field_simp [hne]; ring
        rw [hconst, Finset.prod_const, hcard_eq, mul_pow]
      rw [hsplit, hFeq_prod]
      simp only [smul_eq_mul, g_rest]
      ring
  · have hP_ne : hadamardProductMult z ≠ 0 := by
      intro h0
      rcases (hadamardProductMult_eq_zero_iff z).mp h0 with ⟨ρ, rfl⟩
      exact hxi0 ((riemannXi_zero_iff_riemannZeta_zero ρ.2.1 ρ.2.2.1).mpr ρ.2.2.2)
    rw [hanP.analyticOrderAt_eq_zero.mpr hP_ne, hanXi.analyticOrderAt_eq_zero.mpr hxi0]

/-- Existence of a nowhere-zero entire quotient `Q` with `riemannXi = Q * hadamardProductMult`. -/
private lemma exists_entire_ne_zero_quotient_riemannXi :
    ∃ Q : ℂ → ℂ, Differentiable ℂ Q ∧ (∀ z : ℂ, Q z ≠ 0) ∧
      (∀ z : ℂ, riemannXi z = Q z * hadamardProductMult z) := by
  have hlocal : ∀ z : ℂ, ∃ q : ℂ → ℂ, AnalyticAt ℂ q z ∧ q z ≠ 0 ∧
      ∀ᶠ w in 𝓝 z, riemannXi w = q w * hadamardProductMult w := by
    intro z
    have hanXi : AnalyticAt ℂ riemannXi z :=
      differentiable_riemannXi.differentiableOn.analyticAt Filter.univ_mem
    have hanP : AnalyticAt ℂ hadamardProductMult z :=
      differentiable_hadamardProductMult.differentiableOn.analyticAt Filter.univ_mem
    have hneTop : analyticOrderAt riemannXi z ≠ ⊤ := analyticOrderAt_riemannXi_ne_top z
    cases hord : analyticOrderAt riemannXi z with
    | top => exact absurd hord hneTop
    | coe n =>
      rcases (hanXi.analyticOrderAt_eq_natCast).mp hord with ⟨g₁, hg₁_an, hg₁_ne, hg₁_eq⟩
      have hordP : analyticOrderAt hadamardProductMult z = (n : ENat) := by
        rw [analyticOrderAt_hadamardProductMult_eq_riemannXi, hord]
      rcases (hanP.analyticOrderAt_eq_natCast).mp hordP with ⟨g₂, hg₂_an, hg₂_ne, hg₂_eq⟩
      refine ⟨fun w => g₁ w / g₂ w, hg₁_an.div hg₂_an hg₂_ne, div_ne_zero hg₁_ne hg₂_ne, ?_⟩
      have hg₂_ev_ne : ∀ᶠ w in 𝓝 z, g₂ w ≠ 0 :=
        hg₂_an.continuousAt.eventually_ne hg₂_ne
      filter_upwards [hg₁_eq, hg₂_eq, hg₂_ev_ne] with w hw1 hw2 hne2
      rw [hw1, hw2]
      simp only [smul_eq_mul]
      field_simp [hne2]
  let Q : ℂ → ℂ := fun z => (hlocal z).choose z
  have hQ_eq : ∀ z : ℂ, riemannXi z = Q z * hadamardProductMult z := by
    intro z
    exact (hlocal z).choose_spec.2.2.self_of_nhds
  have hQ_ne : ∀ z : ℂ, Q z ≠ 0 := fun z => (hlocal z).choose_spec.2.1
  have hQ_diff : Differentiable ℂ Q := by
    intro z
    rcases (hlocal z).choose_spec with ⟨hq_an, hq_ne, hq_eq⟩
    have hP_ne_punct : ∀ᶠ w in 𝓝[≠] z, hadamardProductMult w ≠ 0 := by
      have hfin : {p : NontrivialZetaZeroMult | ‖p.1.1‖ ≤ ‖z‖ + 1}.Finite :=
        finite_nontrivialZetaZerosMult_norm_le (‖z‖ + 1)
      let badPts : Set ℂ := (fun p : NontrivialZetaZeroMult => p.1.1) ''
        {p : NontrivialZetaZeroMult | ‖p.1.1‖ ≤ ‖z‖ + 1} \ {z}
      have hbad_fin : badPts.Finite := (hfin.image _).subset Set.sdiff_subset
      have hopen : IsOpen (Metric.ball z 1 \ badPts) :=
        Metric.isOpen_ball.sdiff hbad_fin.isClosed
      have hz_in : z ∈ Metric.ball z 1 \ badPts :=
        ⟨Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1), fun h => h.2 rfl⟩
      rw [eventually_nhdsWithin_iff]
      filter_upwards [hopen.mem_nhds hz_in] with w hw hw_ne hP0
      rcases (hadamardProductMult_eq_zero_iff w).mp hP0 with ⟨ρ, rfl⟩
      have hdist : ‖ρ.1 - z‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hw.1
      have hnorm : ‖ρ.1‖ ≤ ‖z‖ + 1 := by
        have := norm_le_insert' ρ.1 z; linarith
      have hin_bad : ρ.1 ∈ badPts :=
        ⟨⟨⟨ρ, ⟨0, riemannXiZeroMult_pos ρ⟩⟩, hnorm, rfl⟩, hw_ne⟩
      exact hw.2 hin_bad
    have hQ_ev_eq : Q =ᶠ[𝓝 z] (hlocal z).choose := by
      have hev_punct : ∀ᶠ w in 𝓝[≠] z, Q w = (hlocal z).choose w := by
        filter_upwards [hP_ne_punct, eventually_nhdsWithin_of_eventually_nhds hq_eq] with w hPw hEq
        have h1 : Q w * hadamardProductMult w = (hlocal z).choose w * hadamardProductMult w := by
          rw [← hQ_eq w, hEq]
        exact mul_right_cancel₀ hPw h1
      rw [Filter.EventuallyEq, _root_.eventually_nhds_iff]
      rw [eventually_nhdsWithin_iff, _root_.eventually_nhds_iff] at hev_punct
      rcases hev_punct with ⟨U, hU, hU_open, hzU⟩
      refine ⟨U, fun w hw => ?_, hU_open, hzU⟩
      by_cases hwz : w = z
      · subst hwz; rfl
      · exact hU w hw hwz
    exact hq_an.differentiableAt.congr_of_eventuallyEq hQ_ev_eq
  exact ⟨Q, hQ_diff, hQ_ne, hQ_eq⟩

/-- **MINIMUM MODULUS LOWER BOUND ON A PIGEONHOLE CIRCLE FOR `hadamardProductMult` (UNCONDITIONAL)**:
    There exists `C₁ > 0` such that for every `R₀ ≥ 4`, there exists `R ∈ [R₀, 2 * R₀]` with
      `∀ w ∈ sphere (0 : ℂ) R, Real.exp (-C₁ * R ^ (3 / 2 : ℝ)) ≤ ‖hadamardProductMult w‖`. -/
theorem hadamardProductMult_min_modulus_circle :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ {R₀ : ℝ}, 4 ≤ R₀ →
      ∃ R : ℝ, R₀ ≤ R ∧ R ≤ 2 * R₀ ∧
        ∀ w ∈ Metric.sphere (0 : ℂ) R,
          Real.exp (-C₁ * R ^ (3 / 2 : ℝ)) ≤ ‖hadamardProductMult w‖ := by
  classical
  let S54 : ℝ := ∑' p : NontrivialZetaZeroMult, (‖p.1.1‖ ^ (5 / 4 : ℝ))⁻¹
  let S32 : ℝ := ∑' p : NontrivialZetaZeroMult, (‖p.1.1‖ ^ (3 / 2 : ℝ))⁻¹
  have hS54_nonneg : 0 ≤ S54 := tsum_nonneg fun _ => by positivity
  have hS32_nonneg : 0 ≤ S32 := tsum_nonneg fun _ => by positivity
  let CK : ℝ := (S54 + 1) * (4 : ℝ) ^ (5 / 4 : ℝ)
  have hCK_pos : 0 < CK := by positivity
  let C₁ : ℝ := 5 * CK * (8 * CK) ^ (1 / 5 : ℝ) + 6 * S32 + 1
  refine ⟨C₁, by positivity, fun {R₀} hR₀ => ?_⟩
  have hR₀_pos : 0 < R₀ := by linarith
  let F : Finset NontrivialZetaZeroMult := (finite_nontrivialZetaZerosMult_norm_le (4 * R₀)).toFinset
  have hmemF : ∀ p : NontrivialZetaZeroMult, p ∈ F ↔ ‖p.1.1‖ ≤ 4 * R₀ := fun p => by
    simp [F]
  let K : ℕ := F.card
  have hK_le : (K : ℝ) ≤ S54 * (4 * R₀) ^ (5 / 4 : ℝ) := by
    have h1 : (K : ℝ) = ∑ _p ∈ F, (1 : ℝ) := by simp [K]
    rw [h1]
    have h2 : (∑ _p ∈ F, (1 : ℝ)) ≤
        ∑ p ∈ F, (4 * R₀) ^ (5 / 4 : ℝ) * (‖p.1.1‖ ^ (5 / 4 : ℝ))⁻¹ := by
      refine Finset.sum_le_sum fun p hp => ?_
      have hle : ‖p.1.1‖ ≤ 4 * R₀ := (hmemF p).mp hp
      have hp_pos : 0 < ‖p.1.1‖ := norm_pos_iff.mpr (nontrivialZetaZero_ne_zero p.1)
      have hrp : ‖p.1.1‖ ^ (5 / 4 : ℝ) ≤ (4 * R₀) ^ (5 / 4 : ℝ) :=
        Real.rpow_le_rpow (le_of_lt hp_pos) hle (by norm_num)
      rw [← div_eq_mul_inv, one_le_div (Real.rpow_pos_of_pos hp_pos _)]
      exact hrp
    rw [← Finset.mul_sum] at h2
    have h3 : (∑ p ∈ F, (‖p.1.1‖ ^ (5 / 4 : ℝ))⁻¹) ≤ S54 :=
      summable_nontrivialZetaZerosMult_inv_rpow_five_quarters.sum_le_tsum F (fun _ _ => by positivity)
    calc (∑ _p ∈ F, (1 : ℝ))
        ≤ (4 * R₀) ^ (5 / 4 : ℝ) * ∑ p ∈ F, (‖p.1.1‖ ^ (5 / 4 : ℝ))⁻¹ := h2
      _ ≤ (4 * R₀) ^ (5 / 4 : ℝ) * S54 :=
          mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = S54 * (4 * R₀) ^ (5 / 4 : ℝ) := by ring
  let L_int : ℝ := R₀ / ((K : ℝ) + 1)
  have hL_pos : 0 < L_int := by positivity
  let idx : NontrivialZetaZeroMult → ℕ := fun p => Nat.floor ((‖p.1.1‖ - R₀) / L_int)
  have hcard_lt : (F.image idx).card < (Finset.range (K + 1)).card := by
    calc (F.image idx).card ≤ F.card := Finset.card_image_le
      _ = K := rfl
      _ < K + 1 := Nat.lt_succ_self K
      _ = (Finset.range (K + 1)).card := (Finset.card_range (K + 1)).symm
  rcases Finset.exists_mem_notMem_of_card_lt_card hcard_lt with ⟨j, hj_mem, hj_not⟩
  have hj_lt : j < K + 1 := Finset.mem_range.mp hj_mem
  let R : ℝ := R₀ + ((j : ℝ) + 1 / 2) * L_int
  have hR_ge : R₀ ≤ R := by
    have : 0 ≤ ((j : ℝ) + 1 / 2) * L_int := by positivity
    dsimp [R]; linarith
  have hR_le : R ≤ 2 * R₀ := by
    have hj_le : (j : ℝ) + 1 / 2 ≤ (K : ℝ) + 1 := by
      have : (j : ℝ) + 1 ≤ (K : ℝ) + 1 := by exact_mod_cast hj_lt
      linarith
    have hmul : ((j : ℝ) + 1 / 2) * L_int ≤ R₀ := by
      calc ((j : ℝ) + 1 / 2) * L_int
          ≤ ((K : ℝ) + 1) * (R₀ / ((K : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_right hj_le (le_of_lt hL_pos)
        _ = R₀ := mul_div_cancel₀ R₀ (by positivity)
    dsimp [R]; linarith
  have hR_pos : 0 < R := by linarith
  have hsep : ∀ p ∈ F, L_int / 2 ≤ |R - ‖p.1.1‖| := by
    intro p hp
    by_cases hlo : ‖p.1.1‖ < R₀ + (j : ℝ) * L_int
    · have hdiff : L_int / 2 < R - ‖p.1.1‖ := by dsimp [R]; linarith
      exact le_trans (le_of_lt hdiff) (le_abs_self _)
    · push Not at hlo
      by_cases hhi : R₀ + ((j : ℝ) + 1) * L_int ≤ ‖p.1.1‖
      · have hdiff : L_int / 2 ≤ ‖p.1.1‖ - R := by dsimp [R]; linarith
        rw [abs_sub_comm]
        exact le_trans hdiff (le_abs_self _)
      · push Not at hhi
        exfalso
        apply hj_not
        refine Finset.mem_image.mpr ⟨p, hp, ?_⟩
        dsimp [idx]
        rw [Nat.floor_eq_iff (div_nonneg (by nlinarith) (le_of_lt hL_pos))]
        constructor
        · rw [le_div_iff₀ hL_pos]; linarith
        · rw [div_lt_iff₀ hL_pos]; linarith
  refine ⟨R, hR_ge, hR_le, fun w hw => ?_⟩
  have hw_norm : ‖w‖ = R := by simpa [Metric.mem_sphere, dist_eq_norm] using hw
  have htail_est : ∀ p : {p : NontrivialZetaZeroMult // p ∉ F},
      ‖Complex.log (weierstrassE1 (w / p.1.1.1))‖ ≤ 2 * R ^ (3 / 2 : ℝ) * (‖p.1.1.1‖ ^ (3 / 2 : ℝ))⁻¹ ∧
      weierstrassE1 (w / p.1.1.1) ≠ 0 := by
    intro p
    have hp_gt : 4 * R₀ < ‖p.1.1.1‖ := not_le.mp ((hmemF p.1).not.mp p.2)
    have hp_pos : 0 < ‖p.1.1.1‖ := by linarith
    have hratio : ‖w / p.1.1.1‖ < 1 / 2 := by
      rw [norm_div, hw_norm, div_lt_iff₀ hp_pos]; linarith
    have hexp_half : Real.exp (1 / 2 : ℝ) ≤ 2 := by
      have h1 : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by
        rw [← Real.exp_nat_mul]; norm_num
      have h2 : Real.exp (1 : ℝ) < 4 := by have := Real.exp_one_lt_d9; linarith
      nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    have hE1_le : ‖weierstrassE1 (w / p.1.1.1) - 1‖ ≤ ‖w / p.1.1.1‖ ^ 2 := by
      calc ‖weierstrassE1 (w / p.1.1.1) - 1‖
          ≤ (1 / 2 : ℝ) * ‖w / p.1.1.1‖ ^ 2 * Real.exp ‖w / p.1.1.1‖ := weierstrassE1_norm_sub_one_le _
        _ ≤ (1 / 2 : ℝ) * ‖w / p.1.1.1‖ ^ 2 * 2 := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact le_trans (Real.exp_le_exp.mpr (le_of_lt hratio)) hexp_half
        _ = ‖w / p.1.1.1‖ ^ 2 := by ring
    have hE1_half : ‖weierstrassE1 (w / p.1.1.1) - 1‖ ≤ 1 / 2 := by
      have : ‖w / p.1.1.1‖ ^ 2 ≤ (1 / 2) ^ 2 := by nlinarith [norm_nonneg (w / p.1.1.1)]
      linarith
    have hne0 : weierstrassE1 (w / p.1.1.1) ≠ 0 := by
      intro h0; rw [h0] at hE1_half; simp at hE1_half; linarith
    have hlog_le : ‖Complex.log (weierstrassE1 (w / p.1.1.1))‖ ≤ 2 * ‖w / p.1.1.1‖ ^ 2 := by
      have h1 := norm_complex_log_one_add_le_two_mul hE1_half
      rw [add_sub_cancel] at h1
      linarith
    have hrpow_le : ‖w / p.1.1.1‖ ^ 2 ≤ R ^ (3 / 2 : ℝ) * (‖p.1.1.1‖ ^ (3 / 2 : ℝ))⁻¹ := by
      rw [norm_div, hw_norm]
      have hq_le1 : R / ‖p.1.1.1‖ ≤ 1 := by rw [div_le_one hp_pos]; linarith
      have hq_pos : 0 < R / ‖p.1.1.1‖ := div_pos hR_pos hp_pos
      have h1 : (R / ‖p.1.1.1‖) ^ (2 : ℝ) ≤ (R / ‖p.1.1.1‖) ^ (3 / 2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_ge hq_pos hq_le1 (by norm_num)
      rw [Real.rpow_two, Real.div_rpow (le_of_lt hR_pos) (le_of_lt hp_pos), div_eq_mul_inv] at h1
      exact h1
    exact ⟨by linarith, hne0⟩
  have hlog_summable : Summable (fun p : {p : NontrivialZetaZeroMult // p ∉ F} =>
      Complex.log (weierstrassE1 (w / p.1.1.1))) := by
    have hbase : Summable (fun p : {p : NontrivialZetaZeroMult // p ∉ F} =>
        2 * R ^ (3 / 2 : ℝ) * (‖p.1.1.1‖ ^ (3 / 2 : ℝ))⁻¹) :=
      (summable_nontrivialZetaZerosMult_inv_rpow_three_halves.comp_injective
        Subtype.val_injective).mul_left _
    exact Summable.of_norm_bounded hbase (fun p => (htail_est p).1)
  have hprod_eq : hadamardProductMult w =
      (∏ p ∈ F, weierstrassE1 (w / p.1.1)) *
        Complex.exp (∑' p : {p : NontrivialZetaZeroMult // p ∉ F},
          Complex.log (weierstrassE1 (w / p.1.1.1))) := by
    have htail_prod : HasProd
        (fun p : {p : NontrivialZetaZeroMult // p ∉ F} => weierstrassE1 (w / p.1.1.1))
        (Complex.exp (∑' p : {p : NontrivialZetaZeroMult // p ∉ F},
          Complex.log (weierstrassE1 (w / p.1.1.1)))) :=
      by
        have hfun : (Complex.exp ∘ fun p : {p : NontrivialZetaZeroMult // p ∉ F} =>
              Complex.log (weierstrassE1 (w / p.1.1.1))) =
            (fun p : {p : NontrivialZetaZeroMult // p ∉ F} => weierstrassE1 (w / p.1.1.1)) :=
          funext fun p => Complex.exp_log (htail_est p).2
        have hcexp := hlog_summable.hasSum.cexp
        rwa [hfun] at hcexp
    have hfin_prod : HasProd
        (fun p : {p : NontrivialZetaZeroMult // p ∈ (F : Set NontrivialZetaZeroMult)} =>
          weierstrassE1 (w / p.1.1.1))
        (∏ p ∈ F, weierstrassE1 (w / p.1.1)) := by
      have hft := hasProd_fintype
        (fun p : {p : NontrivialZetaZeroMult // p ∈ F} => weierstrassE1 (w / p.1.1.1))
      rw [Finset.prod_coe_sort F (fun p => weierstrassE1 (w / p.1.1))] at hft
      exact hft
    have hmul := HasProd.mul_compl (f := fun p : NontrivialZetaZeroMult => weierstrassE1 (w / p.1.1)) (s := (F : Set NontrivialZetaZeroMult)) hfin_prod htail_prod
    exact hmul.tprod_eq
  have hfin_lower : Real.exp (-((K : ℝ) * Real.log (8 * ((K : ℝ) + 1)) +
      ∑ p ∈ F, (2 * R₀ / ‖p.1.1‖))) ≤ ‖∏ p ∈ F, weierstrassE1 (w / p.1.1)‖ := by
    rw [norm_prod]
    have hterm_lo : ∀ p ∈ F,
        Real.exp (-(Real.log (8 * ((K : ℝ) + 1)) + 2 * R₀ / ‖p.1.1‖)) ≤
          ‖weierstrassE1 (w / p.1.1)‖ := by
      intro p hp
      have hp_le : ‖p.1.1‖ ≤ 4 * R₀ := (hmemF p).mp hp
      have hp_pos : 0 < ‖p.1.1‖ := norm_pos_iff.mpr (nontrivialZetaZero_ne_zero p.1)
      have h1 : (8 * ((K : ℝ) + 1))⁻¹ ≤ ‖1 - w / p.1.1‖ := by
        have hsub : 1 - w / p.1.1 = (p.1.1 - w) / p.1.1 := by
          field_simp [nontrivialZetaZero_ne_zero p.1]
        rw [hsub, norm_div]
        have hnum : L_int / 2 ≤ ‖p.1.1 - w‖ := by
          have htri : |‖w‖ - ‖p.1.1‖| ≤ ‖w - p.1.1‖ := abs_norm_sub_norm_le w p.1.1
          rw [hw_norm, norm_sub_rev] at htri
          exact le_trans (hsep p hp) htri
        calc (8 * ((K : ℝ) + 1))⁻¹
            = (L_int / 2) / (4 * R₀) := by dsimp [L_int]; field_simp [ne_of_gt hR₀_pos]; ring
          _ ≤ ‖p.1.1 - w‖ / (4 * R₀) := div_le_div_of_nonneg_right hnum (by positivity)
          _ ≤ ‖p.1.1 - w‖ / ‖p.1.1‖ :=
              div_le_div_of_nonneg_left (norm_nonneg _) hp_pos hp_le
      have h2 : Real.exp (-(2 * R₀ / ‖p.1.1‖)) ≤ ‖Complex.exp (w / p.1.1)‖ := by
        rw [Complex.norm_exp]
        apply Real.exp_le_exp.mpr
        have hre : -(‖w / p.1.1‖) ≤ (w / p.1.1).re := neg_le_of_abs_le (Complex.abs_re_le_norm _)
        have hnorm_le : ‖w / p.1.1‖ ≤ 2 * R₀ / ‖p.1.1‖ := by
          rw [norm_div, hw_norm]
          exact div_le_div_of_nonneg_right hR_le (le_of_lt hp_pos)
        linarith
      rw [weierstrassE1, norm_mul]
      have hlog_eq : Real.exp (-Real.log (8 * ((K : ℝ) + 1))) = (8 * ((K : ℝ) + 1))⁻¹ := by
        rw [Real.exp_neg, Real.exp_log (by positivity)]
      rw [neg_add, Real.exp_add, hlog_eq]
      exact mul_le_mul h1 h2 (by positivity) (norm_nonneg _)
    have hprod_aux : ∀ s : Finset NontrivialZetaZeroMult,
        (∀ p ∈ s, Real.exp (-(Real.log (8 * ((K : ℝ) + 1)) + 2 * R₀ / ‖p.1.1‖)) ≤
          ‖weierstrassE1 (w / p.1.1)‖) →
        (∏ p ∈ s, Real.exp (-(Real.log (8 * ((K : ℝ) + 1)) + 2 * R₀ / ‖p.1.1‖))) ≤
          ∏ p ∈ s, ‖weierstrassE1 (w / p.1.1)‖ := by
      intro s
      induction s using Finset.induction_on with
      | empty => intro _; simp
      | insert a s ha ih =>
        intro hmem_s
        rw [Finset.prod_insert ha, Finset.prod_insert ha]
        exact mul_le_mul (hmem_s a (Finset.mem_insert_self a s))
          (ih (fun p hp => hmem_s p (Finset.mem_insert_of_mem hp)))
          (Finset.prod_nonneg fun _ _ => le_of_lt (Real.exp_pos _))
          (norm_nonneg _)
    have hprod_le := hprod_aux F hterm_lo
    rw [← Real.exp_sum] at hprod_le
    have hsum_eq : (∑ p ∈ F, -(Real.log (8 * ((K : ℝ) + 1)) + 2 * R₀ / ‖p.1.1‖)) =
        -((K : ℝ) * Real.log (8 * ((K : ℝ) + 1)) + ∑ p ∈ F, (2 * R₀ / ‖p.1.1‖)) := by
      rw [Finset.sum_neg_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    rwa [hsum_eq] at hprod_le
  have htail_lower : Real.exp (-(2 * S32 * R ^ (3 / 2 : ℝ))) ≤
      ‖Complex.exp (∑' p : {p : NontrivialZetaZeroMult // p ∉ F},
        Complex.log (weierstrassE1 (w / p.1.1.1)))‖ := by
    rw [Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    have hre : -‖∑' p : {p : NontrivialZetaZeroMult // p ∉ F},
        Complex.log (weierstrassE1 (w / p.1.1.1))‖ ≤
        (∑' p : {p : NontrivialZetaZeroMult // p ∉ F},
          Complex.log (weierstrassE1 (w / p.1.1.1))).re :=
      neg_le_of_abs_le (Complex.abs_re_le_norm _)
    have htsum_le : ‖∑' p : {p : NontrivialZetaZeroMult // p ∉ F},
        Complex.log (weierstrassE1 (w / p.1.1.1))‖ ≤ 2 * S32 * R ^ (3 / 2 : ℝ) := by
      have h1 := norm_tsum_le_tsum_norm hlog_summable.norm
      have hbase_s : Summable (fun p : {p : NontrivialZetaZeroMult // p ∉ F} =>
          2 * R ^ (3 / 2 : ℝ) * (‖p.1.1.1‖ ^ (3 / 2 : ℝ))⁻¹) :=
        (summable_nontrivialZetaZerosMult_inv_rpow_three_halves.comp_injective
          Subtype.val_injective).mul_left _
      have h2 := Summable.tsum_le_tsum (fun p => (htail_est p).1) hlog_summable.norm hbase_s
      rw [tsum_mul_left] at h2
      have h3 : (∑' p : {p : NontrivialZetaZeroMult // p ∉ F}, (‖p.1.1.1‖ ^ (3 / 2 : ℝ))⁻¹) ≤ S32 := by
        have hsum_fin : HasSum
            (fun p : {p : NontrivialZetaZeroMult // p ∈ (F : Set NontrivialZetaZeroMult)} =>
              (‖p.1.1.1‖ ^ (3 / 2 : ℝ))⁻¹)
            (∑ p ∈ F, (‖p.1.1‖ ^ (3 / 2 : ℝ))⁻¹) := by
          have hft := hasSum_fintype
            (fun p : {p : NontrivialZetaZeroMult // p ∈ F} => (‖p.1.1.1‖ ^ (3 / 2 : ℝ))⁻¹)
          rwa [Finset.sum_coe_sort F (fun p => (‖p.1.1‖ ^ (3 / 2 : ℝ))⁻¹)] at hft
        have hsum_tail : HasSum
            (fun p : {p : NontrivialZetaZeroMult // p ∉ F} => (‖p.1.1.1‖ ^ (3 / 2 : ℝ))⁻¹)
            (∑' p : {p : NontrivialZetaZeroMult // p ∉ F}, (‖p.1.1.1‖ ^ (3 / 2 : ℝ))⁻¹) :=
          (summable_nontrivialZetaZerosMult_inv_rpow_three_halves.comp_injective
            Subtype.val_injective).hasSum
        have hadd := (HasSum.add_compl (f := fun p : NontrivialZetaZeroMult => (‖p.1.1‖ ^ (3 / 2 : ℝ))⁻¹) (s := (F : Set NontrivialZetaZeroMult)) hsum_fin hsum_tail).tsum_eq
        have hnn : 0 ≤ ∑ p ∈ F, (‖p.1.1‖ ^ (3 / 2 : ℝ))⁻¹ := Finset.sum_nonneg fun _ _ => by positivity
        dsimp [S32]; linarith
      calc _ ≤ 2 * R ^ (3 / 2 : ℝ) *
              ∑' p : {p : NontrivialZetaZeroMult // p ∉ F}, (‖p.1.1.1‖ ^ (3 / 2 : ℝ))⁻¹ :=
            le_trans h1 h2
        _ ≤ 2 * R ^ (3 / 2 : ℝ) * S32 := mul_le_mul_of_nonneg_left h3 (by positivity)
        _ = 2 * S32 * R ^ (3 / 2 : ℝ) := by ring
    linarith
  have hsum_inv_le : (∑ p ∈ F, (2 * R₀ / ‖p.1.1‖)) ≤ 4 * S32 * R₀ ^ (3 / 2 : ℝ) := by
    have hterm : ∀ p ∈ F, 2 * R₀ / ‖p.1.1‖ ≤ 4 * R₀ ^ (3 / 2 : ℝ) * (‖p.1.1‖ ^ (3 / 2 : ℝ))⁻¹ := by
      intro p hp
      have hp_le : ‖p.1.1‖ ≤ 4 * R₀ := (hmemF p).mp hp
      have hp_pos : 0 < ‖p.1.1‖ := norm_pos_iff.mpr (nontrivialZetaZero_ne_zero p.1)
      have hsqrt : ‖p.1.1‖ ^ (1 / 2 : ℝ) ≤ 2 * R₀ ^ (1 / 2 : ℝ) := by
        have h1 : ‖p.1.1‖ ^ (1 / 2 : ℝ) ≤ (4 * R₀) ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow (le_of_lt hp_pos) hp_le (by norm_num)
        rw [Real.mul_rpow (by norm_num) (le_of_lt hR₀_pos)] at h1
        have h4 : (4 : ℝ) ^ (1 / 2 : ℝ) = 2 := by
          rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
          norm_num
        linarith
      have hmul_eq : R₀ * R₀ ^ (1 / 2 : ℝ) = R₀ ^ (3 / 2 : ℝ) := by
        rw [← Real.sqrt_eq_rpow, mul_sqrt_eq_rpow_three_halves hR₀_pos]
      have hp_eq : ‖p.1.1‖ ^ (3 / 2 : ℝ) = ‖p.1.1‖ * ‖p.1.1‖ ^ (1 / 2 : ℝ) := by
        rw [← Real.sqrt_eq_rpow, mul_sqrt_eq_rpow_three_halves hp_pos]
      rw [← div_eq_mul_inv, div_le_div_iff₀ hp_pos (Real.rpow_pos_of_pos hp_pos _), hp_eq]
      calc 2 * R₀ * (‖p.1.1‖ * ‖p.1.1‖ ^ (1 / 2 : ℝ))
          ≤ 2 * R₀ * (‖p.1.1‖ * (2 * R₀ ^ (1 / 2 : ℝ))) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsqrt (le_of_lt hp_pos)) (by positivity)
        _ = 4 * (R₀ * R₀ ^ (1 / 2 : ℝ)) * ‖p.1.1‖ := by ring
        _ = 4 * R₀ ^ (3 / 2 : ℝ) * ‖p.1.1‖ := by rw [hmul_eq]
    calc (∑ p ∈ F, (2 * R₀ / ‖p.1.1‖))
        ≤ ∑ p ∈ F, 4 * R₀ ^ (3 / 2 : ℝ) * (‖p.1.1‖ ^ (3 / 2 : ℝ))⁻¹ := Finset.sum_le_sum hterm
      _ = 4 * R₀ ^ (3 / 2 : ℝ) * ∑ p ∈ F, (‖p.1.1‖ ^ (3 / 2 : ℝ))⁻¹ := (Finset.mul_sum ..).symm
      _ ≤ 4 * R₀ ^ (3 / 2 : ℝ) * S32 :=
          mul_le_mul_of_nonneg_left
            (summable_nontrivialZetaZerosMult_inv_rpow_three_halves.sum_le_tsum F (fun _ _ => by positivity))
            (by positivity)
      _ = 4 * S32 * R₀ ^ (3 / 2 : ℝ) := by ring
  have hKlog_le : (K : ℝ) * Real.log (8 * ((K : ℝ) + 1)) ≤
      5 * CK * (8 * CK) ^ (1 / 5 : ℝ) * R₀ ^ (3 / 2 : ℝ) := by
    have hR54_ge1 : (1 : ℝ) ≤ R₀ ^ (5 / 4 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
    have h4_54_ge1 : (1 : ℝ) ≤ (4 : ℝ) ^ (5 / 4 : ℝ) := Real.one_le_rpow (by norm_num) (by norm_num)
    have hK_le' : (K : ℝ) ≤ CK * R₀ ^ (5 / 4 : ℝ) := by
      have hmul := Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 4) (le_of_lt hR₀_pos) (z := (5 / 4 : ℝ))
      rw [hmul] at hK_le
      dsimp [CK]
      nlinarith [Real.rpow_pos_of_pos hR₀_pos (5 / 4 : ℝ)]
    have hK1_le : (K : ℝ) + 1 ≤ CK * R₀ ^ (5 / 4 : ℝ) := by
      have hmul := Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 4) (le_of_lt hR₀_pos) (z := (5 / 4 : ℝ))
      rw [hmul] at hK_le
      dsimp [CK]
      nlinarith [Real.rpow_pos_of_pos hR₀_pos (5 / 4 : ℝ)]
    have hlog_le : Real.log (8 * ((K : ℝ) + 1)) ≤ 5 * (8 * CK) ^ (1 / 5 : ℝ) * R₀ ^ (1 / 4 : ℝ) := by
      have h1 := real_log_le_five_rpow_fifth (by positivity : (0 : ℝ) < 8 * ((K : ℝ) + 1))
      have h2 : (8 * ((K : ℝ) + 1)) ^ (1 / 5 : ℝ) ≤ (8 * CK * R₀ ^ (5 / 4 : ℝ)) ^ (1 / 5 : ℝ) :=
        Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
      have h2' : (8 * CK * R₀ ^ (5 / 4 : ℝ)) ^ (1 / 5 : ℝ) =
          (8 * CK) ^ (1 / 5 : ℝ) * R₀ ^ (1 / 4 : ℝ) := by
        rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (le_of_lt hR₀_pos)]
        congr 1; norm_num
      linarith
    have hcomb : R₀ ^ (5 / 4 : ℝ) * R₀ ^ (1 / 4 : ℝ) = R₀ ^ (3 / 2 : ℝ) := by
      rw [← Real.rpow_add hR₀_pos]; congr 1; norm_num
    calc (K : ℝ) * Real.log (8 * ((K : ℝ) + 1))
        ≤ (CK * R₀ ^ (5 / 4 : ℝ)) * (5 * (8 * CK) ^ (1 / 5 : ℝ) * R₀ ^ (1 / 4 : ℝ)) :=
          mul_le_mul hK_le' hlog_le (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) K])) (by positivity)
      _ = 5 * CK * (8 * CK) ^ (1 / 5 : ℝ) * (R₀ ^ (5 / 4 : ℝ) * R₀ ^ (1 / 4 : ℝ)) := by ring
      _ = 5 * CK * (8 * CK) ^ (1 / 5 : ℝ) * R₀ ^ (3 / 2 : ℝ) := by rw [hcomb]
  have hR₀_rpow : R₀ ^ (3 / 2 : ℝ) ≤ R ^ (3 / 2 : ℝ) :=
    Real.rpow_le_rpow (le_of_lt hR₀_pos) hR_ge (by norm_num)
  rw [hprod_eq, norm_mul]
  calc Real.exp (-C₁ * R ^ (3 / 2 : ℝ))
      ≤ Real.exp (-((K : ℝ) * Real.log (8 * ((K : ℝ) + 1)) + ∑ p ∈ F, (2 * R₀ / ‖p.1.1‖))) *
          Real.exp (-(2 * S32 * R ^ (3 / 2 : ℝ))) := by
        rw [← Real.exp_add]
        apply Real.exp_le_exp.mpr
        dsimp [C₁]
        have hnonneg1 : 0 ≤ 5 * CK * (8 * CK) ^ (1 / 5 : ℝ) := by positivity
        nlinarith [Real.rpow_pos_of_pos hR_pos (3 / 2 : ℝ)]
    _ ≤ ‖∏ p ∈ F, weierstrassE1 (w / p.1.1)‖ *
          ‖Complex.exp (∑' p : {p : NontrivialZetaZeroMult // p ∉ F},
            Complex.log (weierstrassE1 (w / p.1.1.1)))‖ :=
        mul_le_mul hfin_lower htail_lower (le_of_lt (Real.exp_pos _)) (norm_nonneg _)

/-- **HADAMARD FACTORIZATION THEOREM FOR `riemannXi` (UNCONDITIONAL)**:
    There exist constants `A, B : ℂ` such that for EVERY `s : ℂ`,
      `riemannXi s = Complex.exp (A + B * s) * hadamardProductMult s`. -/
theorem riemannXi_hadamard_factorization :
    ∃ A B : ℂ, ∀ s : ℂ, riemannXi s = Complex.exp (A + B * s) * hadamardProductMult s := by
  rcases exists_entire_ne_zero_quotient_riemannXi with ⟨Q, hQ_diff, hQ_ne, hQ_eq⟩
  rcases hadamardProductMult_min_modulus_circle with ⟨C₁, hC₁_pos, hmin⟩
  have hQ_growth : ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, ‖Q z‖ ≤ Real.exp (C * (‖z‖ + 2) ^ (3 / 2 : ℝ)) := by
    let C : ℝ := 12 * (5 : ℝ) ^ (3 / 2 : ℝ) + C₁ * (4 : ℝ) ^ (3 / 2 : ℝ)
    refine ⟨C, by positivity, fun z => ?_⟩
    let R₀ : ℝ := ‖z‖ + 4
    have hR₀ : 4 ≤ R₀ := by dsimp [R₀]; linarith [norm_nonneg z]
    rcases hmin hR₀ with ⟨R, hR_ge, hR_le, hsphere⟩
    have hR_pos : 0 < R := by linarith
    have hz_in : z ∈ Metric.closedBall (0 : ℂ) R := by
      rw [Metric.mem_closedBall, dist_zero_right]
      dsimp [R₀] at hR_ge; linarith
    have hR_le4 : R ≤ 4 * (‖z‖ + 2) := by dsimp [R₀] at hR_le; linarith [norm_nonneg z]
    have hR2_le5 : R + 2 ≤ 5 * (‖z‖ + 2) := by linarith [norm_nonneg z]
    have hbound_sphere : ∀ w ∈ frontier (Metric.closedBall (0 : ℂ) R),
        ‖Q w‖ ≤ Real.exp (C * (‖z‖ + 2) ^ (3 / 2 : ℝ)) := by
      intro w hw
      have hw_sph : w ∈ Metric.sphere (0 : ℂ) R := by
        simpa [frontier_closedBall (0 : ℂ) (ne_of_gt hR_pos)] using hw
      have hw_norm : ‖w‖ = R := by simpa [Metric.mem_sphere, dist_eq_norm] using hw_sph
      have hxi_up : ‖riemannXi w‖ ≤ Real.exp (12 * (R + 2) ^ (3 / 2 : ℝ)) := by
        simpa [hw_norm] using riemannXi_norm_le_order_three_halves w
      have hP_lo : Real.exp (-C₁ * R ^ (3 / 2 : ℝ)) ≤ ‖hadamardProductMult w‖ := hsphere w hw_sph
      have hP_pos : 0 < ‖hadamardProductMult w‖ := lt_of_lt_of_le (Real.exp_pos _) hP_lo
      have hQw_eq : ‖Q w‖ = ‖riemannXi w‖ / ‖hadamardProductMult w‖ := by
        have h := congrArg norm (hQ_eq w)
        rw [norm_mul] at h
        exact eq_div_of_mul_eq (ne_of_gt hP_pos) h.symm
      rw [hQw_eq]
      calc ‖riemannXi w‖ / ‖hadamardProductMult w‖
          ≤ Real.exp (12 * (R + 2) ^ (3 / 2 : ℝ)) / Real.exp (-C₁ * R ^ (3 / 2 : ℝ)) :=
            div_le_div₀ (le_of_lt (Real.exp_pos _)) hxi_up (Real.exp_pos _) hP_lo
        _ = Real.exp (12 * (R + 2) ^ (3 / 2 : ℝ) + C₁ * R ^ (3 / 2 : ℝ)) := by
            rw [← Real.exp_sub]; congr 1; ring
        _ ≤ Real.exp (C * (‖z‖ + 2) ^ (3 / 2 : ℝ)) := by
            apply Real.exp_le_exp.mpr
            have h1 : (R + 2) ^ (3 / 2 : ℝ) ≤ (5 : ℝ) ^ (3 / 2 : ℝ) * (‖z‖ + 2) ^ (3 / 2 : ℝ) := by
              rw [← Real.mul_rpow (by norm_num) (by positivity)]
              exact Real.rpow_le_rpow (by linarith) hR2_le5 (by norm_num)
            have h2 : R ^ (3 / 2 : ℝ) ≤ (4 : ℝ) ^ (3 / 2 : ℝ) * (‖z‖ + 2) ^ (3 / 2 : ℝ) := by
              rw [← Real.mul_rpow (by norm_num) (by positivity)]
              exact Real.rpow_le_rpow (le_of_lt hR_pos) hR_le4 (by norm_num)
            dsimp [C]
            nlinarith
    exact Complex.norm_le_of_forall_mem_frontier_norm_le
      (isBounded_closedBall (x := (0 : ℂ)) (r := R))
      (hQ_diff.diffContOnCl)
      hbound_sphere (subset_closure hz_in)
  rcases hadamard_quotient_eq_exp_linear hQ_diff hQ_ne hQ_growth with ⟨A, B, hQ_lin, _⟩
  exact ⟨A, B, fun s => by rw [hQ_eq s, hQ_lin s]⟩

/-- **UNCONDITIONAL HADAMARD LOGARITHMIC DERIVATIVE OF `riemannXi`**:
    There exists a constant `B : ℂ` such that for every `s : ℂ` with `riemannXi s ≠ 0`,
      `deriv riemannXi s / riemannXi s = B + hadamardPartialFractionMult s`. -/
theorem riemannXi_logDeriv_hadamard_unconditional :
    ∃ B : ℂ, ∀ s : ℂ, riemannXi s ≠ 0 →
      deriv riemannXi s / riemannXi s = B + hadamardPartialFractionMult s := by
  rcases riemannXi_hadamard_factorization with ⟨A, B, hfact⟩
  refine ⟨B, fun s hxi_ne => ?_⟩
  have hs_not_zero : ∀ ρ : NontrivialZetaZero, s ≠ ρ.1 := by
    intro ρ hEq
    subst hEq
    exact hxi_ne ((riemannXi_zero_iff_riemannZeta_zero ρ.2.1 ρ.2.2.1).mpr ρ.2.2.2)
  have hP_ne : hadamardProductMult s ≠ 0 := by
    intro h0
    rcases (hadamardProductMult_eq_zero_iff s).mp h0 with ⟨ρ, hEq⟩
    exact hs_not_zero ρ hEq
  have hexp_ne : Complex.exp (A + B * s) ≠ 0 := Complex.exp_ne_zero _
  have hd_exp : HasDerivAt (fun w : ℂ => Complex.exp (A + B * w))
      (Complex.exp (A + B * s) * B) s := by
    have harg : HasDerivAt (fun w : ℂ => A + B * w) B s := by
      simpa using ((hasDerivAt_id' s).const_mul B).const_add A
    exact harg.cexp
  have hd_P : HasDerivAt hadamardProductMult (deriv hadamardProductMult s) s :=
    (differentiable_hadamardProductMult s).hasDerivAt
  have hfun_eq : riemannXi = fun w => Complex.exp (A + B * w) * hadamardProductMult w :=
    funext hfact
  have hd_xi : HasDerivAt riemannXi
      ((Complex.exp (A + B * s) * B) * hadamardProductMult s +
        Complex.exp (A + B * s) * deriv hadamardProductMult s) s := by
    rw [hfun_eq]
    exact hd_exp.mul hd_P
  rw [hd_xi.deriv, hfact s, ← hadamardProductMult_logDeriv hs_not_zero]
  field_simp [hexp_ne, hP_ne]

/-- **UNCONDITIONAL HADAMARD PARTIAL-FRACTION EXPANSION OF `-ζ'(s)/ζ(s)`**:
    There exists a constant `B : ℂ` such that for every `s : ℂ` with `0 < s.re`, `s ≠ 1`,
    and `riemannZeta s ≠ 0`:
      `-deriv riemannZeta s / riemannZeta s =
        1 / (s - 1) + 1 / s - (Real.log Real.pi : ℂ) / 2 - B +
        (1 / 2 : ℂ) * (deriv Complex.Gamma (s / 2) / Complex.Gamma (s / 2)) -
        hadamardPartialFractionMult s`. -/
theorem neg_riemannZeta_logDeriv_hadamard_unconditional :
    ∃ B : ℂ, ∀ s : ℂ, 0 < s.re → s ≠ 1 → riemannZeta s ≠ 0 →
      -deriv riemannZeta s / riemannZeta s =
        1 / (s - 1) + 1 / s - (Real.log Real.pi : ℂ) / 2 - B +
        (1 / 2 : ℂ) * (deriv Complex.Gamma (s / 2) / Complex.Gamma (s / 2)) -
        hadamardPartialFractionMult s := by
  rcases riemannXi_logDeriv_hadamard_unconditional with ⟨B, hxi_ld⟩
  refine ⟨B, fun s hre hs1 hzeta => ?_⟩
  have hxi_ne : riemannXi s ≠ 0 := by
    by_cases h1 : s.re < 1
    · exact fun h0 => hzeta ((riemannXi_zero_iff_riemannZeta_zero hre h1).mp h0)
    · push Not at h1
      exact riemannXi_ne_zero_of_one_le_re h1
  rw [neg_riemannZeta_logDeriv_eq_of_re_pos hre hs1 hzeta, hxi_ld s hxi_ne]
  ring

end ZetaZeroDensityFoundation
