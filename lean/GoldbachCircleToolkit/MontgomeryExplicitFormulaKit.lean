/-
Copyright (c) 2026 waw129420-tech. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

GoldbachCircleToolkit.MontgomeryExplicitFormulaKit: -ζ'/ζ 函数方程、Re(s)=-1 与 -1/2 竖线界、水平带界、Montgomery 核部分分式分解与左右竖线积分估计
-/
import GoldbachCircleToolkit.ZetaPerronLogCubeKit
import GoldbachCircleToolkit.MontgomeryCoreKit

/-!
# Montgomery (1973) Explicit Formula, Functional Equation & Pair Correlation Bridge

This module connects the unconditional Hadamard partial-fraction and horizontal-line
infrastructure in `ZetaFoundation` (`MultiplicityHadamard`, `HorizontalAndDyadic`,
`PerronAndLogCube`) with the L² pair-correlation engine in `MontgomeryCore`
(`MontgomeryPairCorrelation`).

## Part 1: Functional Equation, Conjugate Symmetry, & Left Half-Plane Bounds for `-ζ'/ζ`
1. `neg_riemannZeta_logDeriv_conj`:
   Conjugate symmetry `‖-ζ'(s̄)/ζ(s̄)‖ = ‖-ζ'(s)/ζ(s)‖`.
2. `riemannZeta_ne_zero_of_re_neg_not_neg_even`:
   Nonvanishing of `ζ(s)` on `Re(s) < 0` away from negative even integers.
3. `neg_riemannZeta_logDeriv_functional_eq`:
   Exact functional equation
   `-ζ'(s)/ζ(s) = ζ'(1-s)/ζ(1-s) + (1/2) ψ(s/2) + (1/2) ψ((1-s)/2) - log π`.
4. `digamma_add_one`:
   Recurrence `ψ(z + 1) = ψ(z) + z⁻¹` away from nonpositive integers.
5. `digamma_one_add_I_norm_le`:
   Sharp bound `‖ψ(1 + i v)‖ ≤ log(|v| + 2) + C` with exact leading constant `1`.
6. `neg_riemannZeta_logDeriv_re_neg_one_bound`:
   Sharp bound `‖-ζ'(-1 + i y)/ζ(-1 + i y)‖ ≤ log(|y| + 2) + C`.
7. `neg_riemannZeta_logDeriv_re_neg_half_bound`:
   Sharp bound `‖-ζ'(-1/2 + i t)/ζ(-1/2 + i t)‖ ≤ log(|t| + 2) + C`.
8. `neg_riemannZeta_logDeriv_horizontal_strip_bound`:
   Full horizontal-strip bound on `-1 ≤ σ ≤ 2` at both `+T'` and `-T'` for `T' ∈ [T, T + 1]`.
-/

open Complex MeasureTheory Finset Filter
open scoped BigOperators ComplexConjugate Topology

namespace ZetaZeroDensityFoundation

/-! ### Part 1: Functional Equation & Sharp Bounds on `Re(s) < 0` -/

/-- Conjugate symmetry of the logarithmic derivative of `riemannZeta`:
    for `s ≠ 1` with `riemannZeta s ≠ 0`,
      `‖-ζ'(s̄)/ζ(s̄)‖ = ‖-ζ'(s)/ζ(s)‖`. -/
theorem neg_riemannZeta_logDeriv_conj {s : ℂ} (hs1 : s ≠ 1) (_hζ : riemannZeta s ≠ 0) :
    ‖-deriv riemannZeta (starRingEnd ℂ s) / riemannZeta (starRingEnd ℂ s)‖ =
      ‖-deriv riemannZeta s / riemannZeta s‖ := by
  have hζ_bar : riemannZeta (starRingEnd ℂ s) = starRingEnd ℂ (riemannZeta s) :=
    riemannZeta_conj s
  have hderiv_bar : deriv riemannZeta (starRingEnd ℂ s) = starRingEnd ℂ (deriv riemannZeta s) := by
    have hdiff : HasDerivAt riemannZeta (deriv riemannZeta s) s :=
      (differentiableAt_riemannZeta hs1).hasDerivAt
    have hlim : Tendsto (fun h : ℂ => (riemannZeta (s + h) - riemannZeta s) / h)
        (𝓝[≠] 0) (𝓝 (deriv riemannZeta s)) := by
      simpa [hasDerivAt_iff_tendsto_slope_zero, smul_eq_mul, div_eq_inv_mul] using hdiff
    have hconj_lim : Tendsto (fun h : ℂ =>
        starRingEnd ℂ ((riemannZeta (s + starRingEnd ℂ h) - riemannZeta s) / starRingEnd ℂ h))
        (𝓝[≠] 0) (𝓝 (starRingEnd ℂ (deriv riemannZeta s))) := by
      have hcont_c : Continuous (starRingEnd ℂ) := Complex.continuous_conj
      have hmap : Tendsto (starRingEnd ℂ) (𝓝[≠] (0 : ℂ)) (𝓝[≠] (0 : ℂ)) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨by simpa [map_zero] using (hcont_c.tendsto (0 : ℂ)).mono_left nhdsWithin_le_nhds, ?_⟩
        filter_upwards [self_mem_nhdsWithin] with h hh
        exact (map_ne_zero_iff (starRingEnd ℂ) (RingHom.injective _)).mpr hh
      exact (hcont_c.continuousAt.tendsto.comp hlim).comp hmap
    have hfun_eq : (fun h : ℂ =>
        starRingEnd ℂ ((riemannZeta (s + starRingEnd ℂ h) - riemannZeta s) / starRingEnd ℂ h)) =
        (fun h : ℂ => (riemannZeta (starRingEnd ℂ s + h) - riemannZeta (starRingEnd ℂ s)) / h) := by
      ext h
      rw [map_div₀, map_sub, ← riemannZeta_conj, ← riemannZeta_conj, map_add, Complex.conj_conj]
    rw [hfun_eq] at hconj_lim
    have hs1_bar : starRingEnd ℂ s ≠ 1 := by
      intro h0
      apply hs1
      have := congrArg (starRingEnd ℂ) h0
      simpa using this
    have hdiff_bar : HasDerivAt riemannZeta (deriv riemannZeta (starRingEnd ℂ s)) (starRingEnd ℂ s) :=
      (differentiableAt_riemannZeta hs1_bar).hasDerivAt
    have hlim_bar : Tendsto (fun h : ℂ =>
        (riemannZeta (starRingEnd ℂ s + h) - riemannZeta (starRingEnd ℂ s)) / h)
        (𝓝[≠] 0) (𝓝 (deriv riemannZeta (starRingEnd ℂ s))) := by
      simpa [hasDerivAt_iff_tendsto_slope_zero, smul_eq_mul, div_eq_inv_mul] using hdiff_bar
    exact tendsto_nhds_unique hlim_bar hconj_lim
  rw [hζ_bar, hderiv_bar, ← map_neg, ← map_div₀, Complex.norm_conj]

/-- Nonvanishing of `riemannZeta` on `Re(s) < 0` away from negative even integers. -/
theorem riemannZeta_ne_zero_of_re_neg_not_neg_even {s : ℂ} (hre : s.re < 0)
    (hnot : ∀ n : ℕ, s / 2 ≠ -(n : ℂ)) : riemannZeta s ≠ 0 := by
  have hs0 : s ≠ 0 := by intro h; rw [h] at hre; simp at hre
  have h1s_re : 1 < (1 - s).re := by simp; linarith
  have hζ_1s : riemannZeta (1 - s) ≠ 0 := riemannZeta_ne_zero_of_one_lt_re h1s_re
  have hΛ_1s : completedRiemannZeta (1 - s) ≠ 0 := by
    have h1s_ne0 : 1 - s ≠ 0 := by intro h; rw [h] at h1s_re; norm_num at h1s_re
    rw [riemannZeta_def_of_ne_zero h1s_ne0] at hζ_1s
    intro h0; exact hζ_1s (by simp [h0])
  have hΛ_s : completedRiemannZeta s ≠ 0 := by
    rwa [← completedRiemannZeta_one_sub]
  have hG_s : Complex.Gammaℝ s ≠ 0 := by
    rw [Complex.Gammaℝ_def]
    refine mul_ne_zero ?_ (Complex.Gamma_ne_zero hnot)
    rw [Ne, Complex.cpow_eq_zero_iff]
    rintro ⟨hpi, _⟩
    exact Real.pi_ne_zero (Complex.ofReal_eq_zero.mp hpi)
  rw [riemannZeta_def_of_ne_zero hs0]
  exact div_ne_zero hΛ_s hG_s

/-- Helper: `w / 2 ∉ -ℕ` is an open condition around any `z` with `z / 2 ∉ -ℕ`. -/
private lemma eventually_div_two_ne_neg_nat {z : ℂ} (hnot : ∀ n : ℕ, z / 2 ≠ -(n : ℂ)) :
    ∀ᶠ w in 𝓝 z, ∀ n : ℕ, w / 2 ≠ -(n : ℂ) := by
  let N : ℕ := Nat.ceil (‖z‖ / 2) + 2
  have hfin : ∀ᶠ w in 𝓝 z, ∀ n ∈ Finset.range N, w / 2 ≠ -(n : ℂ) := by
    rw [Filter.eventually_all_finset]
    intro n _
    have hcont : ContinuousAt (fun w : ℂ => w / 2) z := continuousAt_id.div_const 2
    exact hcont.eventually_ne (hnot n)
  have hball : ∀ᶠ w in 𝓝 z, ‖w - z‖ < 1 :=
    Filter.mem_of_superset (Metric.ball_mem_nhds z one_pos) fun w hw => by
      simpa [Metric.mem_ball, dist_eq_norm] using hw
  filter_upwards [hfin, hball] with w hwfin hwball n
  by_cases hn : n < N
  · exact hwfin n (Finset.mem_range.mpr hn)
  · push Not at hn
    intro hEq
    have hnorm : ‖w / 2‖ = (n : ℝ) := by
      rw [hEq, norm_neg, Complex.norm_natCast]
    have hle : ‖w / 2‖ ≤ ‖z‖ / 2 + 1 / 2 := by
      rw [norm_div, Complex.norm_ofNat]
      have hw : ‖w‖ ≤ ‖z‖ + ‖w - z‖ := by
        have := norm_add_le z (w - z); simpa [add_sub_cancel] using this
      linarith
    have hNle : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hceil : ‖z‖ / 2 ≤ (Nat.ceil (‖z‖ / 2) : ℝ) := Nat.le_ceil _
    have hN_eq : (N : ℝ) = (Nat.ceil (‖z‖ / 2) : ℝ) + 2 := by simp [N]
    linarith

/-- Helper: derivative of `Complex.Gammaℝ z = π^(-z/2) * Γ(z/2)` away from poles of `Γ(z/2)`. -/
private lemma hasDerivAt_Gammaℝ {z : ℂ} (hnot : ∀ n : ℕ, z / 2 ≠ -(n : ℂ)) :
    HasDerivAt Complex.Gammaℝ
      (Complex.Gammaℝ z * (-(Real.log Real.pi : ℂ) / 2 + (1 / 2 : ℂ) * Complex.digamma (z / 2))) z := by
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hlog_pi : Complex.log (Real.pi : ℂ) = (Real.log Real.pi : ℂ) :=
    (Complex.ofReal_log (le_of_lt Real.pi_pos)).symm
  have h1 : HasDerivAt (fun w : ℂ => (Real.pi : ℂ) ^ (-w / 2))
      ((Real.pi : ℂ) ^ (-z / 2) * (-(Real.log Real.pi : ℂ) / 2)) z := by
    have hexp : HasDerivAt (fun w : ℂ => -w / 2) (-(1 / 2 : ℂ)) z := by
      simpa [neg_div] using ((hasDerivAt_id' z).neg).div_const (2 : ℂ)
    have hc := HasDerivAt.const_cpow hexp (Or.inl hpi_ne)
    rw [hlog_pi] at hc
    convert hc using 1
    ring
  have h2 : HasDerivAt (fun w : ℂ => Complex.Gamma (w / 2))
      (deriv Complex.Gamma (z / 2) * (1 / 2 : ℂ)) z := by
    have hdiv : HasDerivAt (fun w : ℂ => w / 2) (1 / 2 : ℂ) z := by
      simpa using (hasDerivAt_id' z).div_const (2 : ℂ)
    have hG : HasDerivAt Complex.Gamma (deriv Complex.Gamma (z / 2)) (z / 2) :=
      (Complex.differentiableAt_Gamma _ hnot).hasDerivAt
    exact hG.comp z hdiv
  have hprod := h1.mul h2
  have hfun : ((fun w : ℂ => (Real.pi : ℂ) ^ (-w / 2)) * fun w : ℂ => Complex.Gamma (w / 2)) = Complex.Gammaℝ := by
    ext w; exact (Complex.Gammaℝ_def w).symm
  rw [hfun] at hprod
  refine hprod.congr_deriv ?_
  have hGne : Complex.Gamma (z / 2) ≠ 0 := Complex.Gamma_ne_zero hnot
  rw [Complex.Gammaℝ_def, Complex.digamma_def, logDeriv_apply]
  field_simp [hGne]

/-- Helper: `HasDerivAt completedRiemannZeta` in terms of `Gammaℝ` and `riemannZeta`. -/
private lemma hasDerivAt_completedRiemannZeta_of_ne {z : ℂ} (hz0 : z ≠ 0) (hz1 : z ≠ 1)
    (hnot : ∀ n : ℕ, z / 2 ≠ -(n : ℂ)) :
    HasDerivAt completedRiemannZeta
      (Complex.Gammaℝ z * (-(Real.log Real.pi : ℂ) / 2 + (1 / 2 : ℂ) * Complex.digamma (z / 2)) *
        riemannZeta z + Complex.Gammaℝ z * deriv riemannZeta z) z := by
  have hprod := (hasDerivAt_Gammaℝ hnot).mul (differentiableAt_riemannZeta hz1).hasDerivAt
  refine hprod.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_ne.mem_nhds hz0, eventually_div_two_ne_neg_nat hnot] with w hw0 hwnot
  have hGw : Complex.Gammaℝ w ≠ 0 := by
    rw [Complex.Gammaℝ_def]
    refine mul_ne_zero ?_ (Complex.Gamma_ne_zero hwnot)
    rw [Ne, Complex.cpow_eq_zero_iff]
    rintro ⟨hpi, _⟩
    exact Real.pi_ne_zero (Complex.ofReal_eq_zero.mp hpi)
  show completedRiemannZeta w = Complex.Gammaℝ w * riemannZeta w
  rw [riemannZeta_def_of_ne_zero hw0, mul_div_cancel₀ _ hGw]

/-- **EXACT FUNCTIONAL EQUATION FOR `-ζ'(s)/ζ(s)` ON `Re(s) < 0`**:
    For every `s : ℂ` with `s.re < 0` and `s / 2 ∉ -ℕ`:
      `-ζ'(s)/ζ(s) = ζ'(1 - s)/ζ(1 - s) + (1/2) ψ(s/2) + (1/2) ψ((1 - s)/2) - log π`. -/
theorem neg_riemannZeta_logDeriv_functional_eq {s : ℂ} (hre : s.re < 0)
    (hnot : ∀ n : ℕ, s / 2 ≠ -(n : ℂ)) :
    -deriv riemannZeta s / riemannZeta s =
      deriv riemannZeta (1 - s) / riemannZeta (1 - s) +
      (1 / 2 : ℂ) * Complex.digamma (s / 2) +
      (1 / 2 : ℂ) * Complex.digamma ((1 - s) / 2) -
      (Real.log Real.pi : ℂ) := by
  have hs0 : s ≠ 0 := by intro h; rw [h] at hre; simp at hre
  have hs1 : s ≠ 1 := by intro h; rw [h] at hre; norm_num at hre
  have h1s_re : 1 < (1 - s).re := by simp; linarith
  have h1s_ne0 : 1 - s ≠ 0 := by intro h; rw [h] at h1s_re; norm_num at h1s_re
  have h1s_ne1 : 1 - s ≠ 1 := by intro h; exact hs0 (by linear_combination -h)
  have hnot_1s : ∀ n : ℕ, (1 - s) / 2 ≠ -(n : ℂ) := by
    intro n hEq
    have hre' : ((1 - s) / 2).re = (-(n : ℂ)).re := congrArg Complex.re hEq
    simp only [Complex.div_ofNat_re, Complex.sub_re, Complex.one_re, Complex.neg_re,
      Complex.natCast_re] at hre'
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hζ_s : riemannZeta s ≠ 0 := riemannZeta_ne_zero_of_re_neg_not_neg_even hre hnot
  have hζ_1s : riemannZeta (1 - s) ≠ 0 := riemannZeta_ne_zero_of_one_lt_re h1s_re
  have hGs_ne : Complex.Gammaℝ s ≠ 0 := by
    rw [Complex.Gammaℝ_def]
    refine mul_ne_zero ?_ (Complex.Gamma_ne_zero hnot)
    rw [Ne, Complex.cpow_eq_zero_iff]
    rintro ⟨hpi, _⟩
    exact Real.pi_ne_zero (Complex.ofReal_eq_zero.mp hpi)
  have hG1s_ne : Complex.Gammaℝ (1 - s) ≠ 0 := by
    rw [Complex.Gammaℝ_def]
    refine mul_ne_zero ?_ (Complex.Gamma_ne_zero hnot_1s)
    rw [Ne, Complex.cpow_eq_zero_iff]
    rintro ⟨hpi, _⟩
    exact Real.pi_ne_zero (Complex.ofReal_eq_zero.mp hpi)
  have hd_s := hasDerivAt_completedRiemannZeta_of_ne hs0 hs1 hnot
  have hd_1s := hasDerivAt_completedRiemannZeta_of_ne h1s_ne0 h1s_ne1 hnot_1s
  -- From `completedRiemannZeta (1 - w) = completedRiemannZeta w`, the derivatives sum to 0.
  have hcomp : HasDerivAt (fun w : ℂ => completedRiemannZeta (1 - w))
      (-(Complex.Gammaℝ (1 - s) *
        (-(Real.log Real.pi : ℂ) / 2 + (1 / 2 : ℂ) * Complex.digamma ((1 - s) / 2)) *
        riemannZeta (1 - s) + Complex.Gammaℝ (1 - s) * deriv riemannZeta (1 - s))) s := by
    have hsub : HasDerivAt (fun w : ℂ => 1 - w) (-1 : ℂ) s := by
      simpa using (hasDerivAt_id' s).const_sub (1 : ℂ)
    have hc := HasDerivAt.comp s hd_1s hsub
    simpa [Function.comp_def, mul_neg_one] using hc
  have hfun_eq : (fun w : ℂ => completedRiemannZeta (1 - w)) = completedRiemannZeta := by
    ext w; exact completedRiemannZeta_one_sub w
  rw [hfun_eq] at hcomp
  have hder_eq := hd_s.unique hcomp
  have hΛ_eq_s : completedRiemannZeta s = Complex.Gammaℝ s * riemannZeta s := by
    rw [riemannZeta_def_of_ne_zero hs0, mul_div_cancel₀ _ hGs_ne]
  have hΛ_eq_1s : completedRiemannZeta (1 - s) = Complex.Gammaℝ (1 - s) * riemannZeta (1 - s) := by
    rw [riemannZeta_def_of_ne_zero h1s_ne0, mul_div_cancel₀ _ hG1s_ne]
  have hprod_eq : Complex.Gammaℝ s * riemannZeta s = Complex.Gammaℝ (1 - s) * riemannZeta (1 - s) := by
    rw [← hΛ_eq_s, ← hΛ_eq_1s, completedRiemannZeta_one_sub]
  have hprod_ne : Complex.Gammaℝ s * riemannZeta s ≠ 0 := mul_ne_zero hGs_ne hζ_s
  have hdiv_eq :
      (Complex.Gammaℝ s * (-(Real.log Real.pi : ℂ) / 2 + (1 / 2 : ℂ) * Complex.digamma (s / 2)) *
        riemannZeta s + Complex.Gammaℝ s * deriv riemannZeta s) / (Complex.Gammaℝ s * riemannZeta s) =
      (-(Complex.Gammaℝ (1 - s) *
        (-(Real.log Real.pi : ℂ) / 2 + (1 / 2 : ℂ) * Complex.digamma ((1 - s) / 2)) *
        riemannZeta (1 - s) + Complex.Gammaℝ (1 - s) * deriv riemannZeta (1 - s))) /
        (Complex.Gammaℝ (1 - s) * riemannZeta (1 - s)) := by
    rw [← hprod_eq, hder_eq]
  have hlhs :
      (Complex.Gammaℝ s * (-(Real.log Real.pi : ℂ) / 2 + (1 / 2 : ℂ) * Complex.digamma (s / 2)) *
        riemannZeta s + Complex.Gammaℝ s * deriv riemannZeta s) / (Complex.Gammaℝ s * riemannZeta s) =
      -(Real.log Real.pi : ℂ) / 2 + (1 / 2 : ℂ) * Complex.digamma (s / 2) +
        deriv riemannZeta s / riemannZeta s := by
    field_simp [hGs_ne, hζ_s]
  have hrhs :
      (-(Complex.Gammaℝ (1 - s) *
        (-(Real.log Real.pi : ℂ) / 2 + (1 / 2 : ℂ) * Complex.digamma ((1 - s) / 2)) *
        riemannZeta (1 - s) + Complex.Gammaℝ (1 - s) * deriv riemannZeta (1 - s))) /
        (Complex.Gammaℝ (1 - s) * riemannZeta (1 - s)) =
      (Real.log Real.pi : ℂ) / 2 - (1 / 2 : ℂ) * Complex.digamma ((1 - s) / 2) -
        deriv riemannZeta (1 - s) / riemannZeta (1 - s) := by
    field_simp [hG1s_ne, hζ_1s]
    ring
  rw [hlhs, hrhs] at hdiv_eq
  linear_combination -hdiv_eq

/-- **DIGAMMA RECURRENCE**: `ψ(z + 1) = ψ(z) + z⁻¹` away from nonpositive integers. -/
theorem digamma_add_one {z : ℂ} (hz : ∀ n : ℕ, z ≠ -(n : ℂ)) :
    Complex.digamma (z + 1) = Complex.digamma z + z⁻¹ := by
  have hz0 : z ≠ 0 := by simpa using hz 0
  have hz1 : ∀ n : ℕ, z + 1 ≠ -(n : ℂ) := by
    intro n hEq
    exact hz (n + 1) (by push_cast; linear_combination hEq)
  have hGz : Complex.Gamma z ≠ 0 := Complex.Gamma_ne_zero hz
  have hGz1 : Complex.Gamma (z + 1) ≠ 0 := Complex.Gamma_ne_zero hz1
  have h1 : HasDerivAt (fun w : ℂ => Complex.Gamma (w + 1)) (deriv Complex.Gamma (z + 1)) z :=
    (Complex.differentiableAt_Gamma (z + 1) hz1).hasDerivAt.comp_add_const z (1 : ℂ)
  have h2 : HasDerivAt (fun w : ℂ => w * Complex.Gamma w)
      (1 * Complex.Gamma z + z * deriv Complex.Gamma z) z :=
    (hasDerivAt_id' z).mul (Complex.differentiableAt_Gamma z hz).hasDerivAt
  have h2' : HasDerivAt (fun w : ℂ => Complex.Gamma (w + 1))
      (1 * Complex.Gamma z + z * deriv Complex.Gamma z) z := by
    refine h2.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ne.mem_nhds hz0] with w hw
    exact Complex.Gamma_add_one w hw
  have hd_eq : deriv Complex.Gamma (z + 1) = Complex.Gamma z + z * deriv Complex.Gamma z := by
    simpa [one_mul] using h1.unique h2'
  simp only [Complex.digamma_def, logDeriv_apply, hd_eq, Complex.Gamma_add_one z hz0]
  field_simp [hz0, hGz]
  ring

/-- Helper: harmonic sum bound `∑ j ∈ range M, (j + 1 : ℝ)⁻¹ ≤ 1 + log (M + 1)`. -/
private lemma harmonic_sum_le_one_add_log (M : ℕ) :
    ∑ j ∈ Finset.range M, ((j : ℝ) + 1)⁻¹ ≤ 1 + Real.log ((M : ℝ) + 1) := by
  have hstrong : ∀ n : ℕ, 1 ≤ n →
      ∑ j ∈ Finset.range n, ((j : ℝ) + 1)⁻¹ ≤ 1 + Real.log (n : ℝ) := by
    intro n hn
    induction n with
    | zero => omega
    | succ m ih =>
      rw [Finset.sum_range_succ]
      by_cases hm : m = 0
      · subst hm; simp
      · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm
        have ihm := ih hm1
        have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
        have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
        have hstep : ((m : ℝ) + 1)⁻¹ ≤ Real.log ((m : ℝ) + 1) - Real.log (m : ℝ) := by
          have h1 := Real.log_le_sub_one_of_pos (div_pos hm_pos hm1_pos)
          rw [Real.log_div (ne_of_gt hm_pos) (ne_of_gt hm1_pos)] at h1
          have halg : 1 - (m : ℝ) / ((m : ℝ) + 1) = ((m : ℝ) + 1)⁻¹ := by
            field_simp [ne_of_gt hm1_pos]; ring
          linarith
        have hcast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
        rw [hcast]
        linarith
  cases M with
  | zero => simp
  | succ m =>
    have h1 := hstrong (m + 1) (by omega)
    have hle : Real.log ((m + 1 : ℕ) : ℝ) ≤ Real.log (((m + 1 : ℕ) : ℝ) + 1) :=
      Real.log_le_log (by positivity) (by linarith)
    linarith

/-- Helper: tail bound for `∑'_{j ≥ M} (j + 1)⁻² ≤ 2 / (M + 1)`. -/
private lemma inv_sq_tail_le (M : ℕ) :
    (∑' j : ℕ, ((((M + j : ℕ) : ℝ) + 1) ^ 2)⁻¹) ≤ 2 / ((M : ℝ) + 1) := by
  have htel : ∀ n : ℕ, ∑ j ∈ Finset.range n, ((((M + j : ℕ) : ℝ) + 1) ^ 2)⁻¹ ≤
      2 / ((M : ℝ) + 1) := by
    intro n
    have hsplit : ∀ j : ℕ, ((((M + j : ℕ) : ℝ) + 1) ^ 2)⁻¹ ≤
        if j = 0 then (((M : ℝ) + 1) ^ 2)⁻¹
        else (1 / ((M + j : ℝ))) - (1 / ((M + j : ℝ) + 1)) := by
      intro j
      split_ifs with hj
      · subst hj; rfl
      · have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hj
        have ha : (0 : ℝ) < (M : ℝ) + (j : ℝ) := by positivity
        have hb : (0 : ℝ) < (M : ℝ) + (j : ℝ) + 1 := by positivity
        rw [show ((M + j : ℕ) : ℝ) + 1 = (M : ℝ) + (j : ℝ) + 1 by push_cast; ring]
        rw [div_sub_div _ _ (ne_of_gt ha) (ne_of_gt hb)]
        have hnum : 1 * ((M : ℝ) + (j : ℝ) + 1) - ((M : ℝ) + (j : ℝ)) * 1 = 1 := by ring
        rw [hnum, inv_eq_one_div]
        refine one_div_le_one_div_of_le (mul_pos ha hb) ?_
        nlinarith
    have hle_sum : ∑ j ∈ Finset.range n, ((((M + j : ℕ) : ℝ) + 1) ^ 2)⁻¹ ≤
        ∑ j ∈ Finset.range n, (if j = 0 then (((M : ℝ) + 1) ^ 2)⁻¹
          else (1 / ((M + j : ℝ))) - (1 / ((M + j : ℝ) + 1))) :=
      Finset.sum_le_sum fun j _ => hsplit j
    cases n with
    | zero => simp; positivity
    | succ m =>
      rw [Finset.sum_range_succ', Finset.sum_range_succ'] at hle_sum
      simp only [↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false] at hle_sum
      have htele : ∑ k ∈ Finset.range m,
          (1 / ((M : ℝ) + ((k + 1 : ℕ) : ℝ)) - 1 / ((M : ℝ) + ((k + 1 : ℕ) : ℝ) + 1)) =
          1 / ((M : ℝ) + 1) - 1 / ((M : ℝ) + (m : ℝ) + 1) := by
        clear hle_sum
        induction m with
        | zero => simp
        | succ r ihr =>
          rw [Finset.sum_range_succ, ihr]
          push_cast; ring
      have h1 : (((M : ℝ) + 1) ^ 2)⁻¹ ≤ 1 / ((M : ℝ) + 1) := by
        have hM1 : (1 : ℝ) ≤ (M : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) M]
        rw [inv_eq_one_div]
        exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
      have hpos_tail : 0 ≤ 1 / ((M : ℝ) + (m : ℝ) + 1) := by positivity
      have htwo : 1 / ((M : ℝ) + 1) + 1 / ((M : ℝ) + 1) = 2 / ((M : ℝ) + 1) := by ring
      calc ∑ j ∈ Finset.range (m + 1), ((((M + j : ℕ) : ℝ) + 1) ^ 2)⁻¹
          = ∑ k ∈ Finset.range m, ((((M + (k + 1) : ℕ) : ℝ) + 1) ^ 2)⁻¹ +
              ((((M + 0 : ℕ) : ℝ) + 1) ^ 2)⁻¹ := Finset.sum_range_succ' _ _
        _ ≤ (∑ k ∈ Finset.range m,
              (1 / ((M : ℝ) + ((k + 1 : ℕ) : ℝ)) - 1 / ((M : ℝ) + ((k + 1 : ℕ) : ℝ) + 1))) +
            (((M : ℝ) + 1) ^ 2)⁻¹ := by
            simpa [Nat.cast_add] using hle_sum
        _ = (1 / ((M : ℝ) + 1) - 1 / ((M : ℝ) + (m : ℝ) + 1)) + (((M : ℝ) + 1) ^ 2)⁻¹ := by
            rw [htele]
        _ ≤ 2 / ((M : ℝ) + 1) := by linarith
  have hsumm : Summable (fun j : ℕ => ((((M + j : ℕ) : ℝ) + 1) ^ 2)⁻¹) := by
    have hbase : Summable (fun k : ℕ => ((k : ℝ) ^ 2)⁻¹) := Real.summable_nat_pow_inv.mpr (by norm_num)
    have hshift := (summable_nat_add_iff (M + 1)).mpr hbase
    refine hshift.congr fun j => ?_
    congr 2; push_cast; ring
  exact le_of_tendsto hsumm.hasSum.tendsto_sum_nat (Filter.Eventually.of_forall htel)

/-- **SHARP DIGAMMA BOUND ON `Re(z) = 1`**:
    There exists `C > 0` such that for all `v : ℝ`,
      `‖Complex.digamma (1 + i v)‖ ≤ Real.log (|v| + 2) + C`
    with exact leading constant `1`. -/
theorem digamma_one_add_I_norm_le :
    ∃ C : ℝ, 0 < C ∧ ∀ v : ℝ,
      ‖Complex.digamma ((1 : ℂ) + Complex.I * (v : ℂ))‖ ≤ Real.log (|v| + 2) + C := by
  refine ⟨‖Complex.digamma 1‖ + 5, by positivity, fun v => ?_⟩
  let z : ℂ := (1 : ℂ) + Complex.I * (v : ℂ)
  have hz_re : 0 < z.re := by simp [z]
  have htsum := digamma_sub_one_eq_tsum_of_re_pos hz_re
  let f : ℕ → ℂ := fun j => (((j : ℂ) + 1)⁻¹ - (z + (j : ℂ))⁻¹)
  have hnorm_term : ∀ j : ℕ, ‖f j‖ ≤ |v| * ((((j : ℝ) + 1) ^ 2)⁻¹) := by
    intro j
    have hj_pos : (0 : ℝ) < (j : ℝ) + 1 := by positivity
    have h1_ne : (j : ℂ) + 1 ≠ 0 := by exact_mod_cast ne_of_gt hj_pos
    have h2_ne : z + (j : ℂ) ≠ 0 := by
      intro h0
      have hre : (z + (j : ℂ)).re = 0 := by rw [h0]; simp
      simp only [z, Complex.add_re, Complex.one_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.natCast_re] at hre
      linarith [Nat.cast_nonneg (α := ℝ) j]
    have hdiff : f j = (Complex.I * (v : ℂ)) / (((j : ℂ) + 1) * (z + (j : ℂ))) := by
      have hz_eq : z + (j : ℂ) = ((j : ℂ) + 1) + Complex.I * (v : ℂ) := by dsimp [z]; ring
      dsimp only [f]
      rw [inv_sub_inv h1_ne h2_ne, hz_eq]
      ring
    rw [hdiff, norm_div, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs]
    have hnorm1 : ‖(j : ℂ) + 1‖ = (j : ℝ) + 1 := by
      rw [show (j : ℂ) + 1 = (((j : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos hj_pos]
    have hnorm2 : (j : ℝ) + 1 ≤ ‖z + (j : ℂ)‖ := by
      have hre : (z + (j : ℂ)).re = (j : ℝ) + 1 := by
        simp [z]; ring
      calc (j : ℝ) + 1 = |(z + (j : ℂ)).re| := by rw [hre, abs_of_pos hj_pos]
        _ ≤ ‖z + (j : ℂ)‖ := Complex.abs_re_le_norm _
    rw [hnorm1, ← div_eq_mul_inv, sq]
    exact div_le_div_of_nonneg_left (abs_nonneg v) (mul_pos hj_pos hj_pos)
      (mul_le_mul_of_nonneg_left hnorm2 (le_of_lt hj_pos))
  have hsumm_norm : Summable (fun j : ℕ => ‖f j‖) := by
    have hbase : Summable (fun j : ℕ => |v| * ((((j : ℝ) + 1) ^ 2)⁻¹)) := by
      have h0 : Summable (fun k : ℕ => ((k : ℝ) ^ 2)⁻¹) := Real.summable_nat_pow_inv.mpr (by norm_num)
      exact ((summable_nat_add_iff 1).mpr h0 |>.congr fun j => by
        congr 2; push_cast; ring).mul_left |v|
    exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hnorm_term hbase
  let M : ℕ := Nat.floor |v|
  have hsplit : ∑' j : ℕ, f j = (∑ j ∈ Finset.range M, f j) + ∑' j : ℕ, f (M + j) := by
    have h0 := (hsumm_norm.of_norm.sum_add_tsum_nat_add M).symm
    simpa [Nat.add_comm] using h0
  -- Head bound for `j < M`:
  have hhead : ‖∑ j ∈ Finset.range M, f j‖ ≤ 2 + Real.log (|v| + 2) := by
    have hM_le : (M : ℝ) ≤ |v| := Nat.floor_le (abs_nonneg v)
    have hsub : ∑ j ∈ Finset.range M, f j =
        (∑ j ∈ Finset.range M, ((j : ℂ) + 1)⁻¹) - ∑ j ∈ Finset.range M, (z + (j : ℂ))⁻¹ := by
      simp only [f, Finset.sum_sub_distrib]
    rw [hsub]
    have hpart1 : ‖∑ j ∈ Finset.range M, ((j : ℂ) + 1)⁻¹‖ ≤ 1 + Real.log (|v| + 2) := by
      calc ‖∑ j ∈ Finset.range M, ((j : ℂ) + 1)⁻¹‖
          ≤ ∑ j ∈ Finset.range M, ‖((j : ℂ) + 1)⁻¹‖ := norm_sum_le _ _
        _ = ∑ j ∈ Finset.range M, ((j : ℝ) + 1)⁻¹ := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [norm_inv, show (j : ℂ) + 1 = (((j : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl,
              Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
        _ ≤ 1 + Real.log ((M : ℝ) + 1) := harmonic_sum_le_one_add_log M
        _ ≤ 1 + Real.log (|v| + 2) := by
            gcongr; linarith
    have hpart2 : ‖∑ j ∈ Finset.range M, (z + (j : ℂ))⁻¹‖ ≤ 1 := by
      by_cases hM0 : M = 0
      · simp [hM0]
      · have hv_pos : 0 < |v| := lt_of_lt_of_le (by exact_mod_cast Nat.pos_of_ne_zero hM0) hM_le
        calc ‖∑ j ∈ Finset.range M, (z + (j : ℂ))⁻¹‖
            ≤ ∑ j ∈ Finset.range M, ‖(z + (j : ℂ))⁻¹‖ := norm_sum_le _ _
          _ ≤ ∑ _j ∈ Finset.range M, |v|⁻¹ := by
              refine Finset.sum_le_sum fun j _ => ?_
              rw [norm_inv]
              refine inv_anti₀ hv_pos ?_
              have him : (z + (j : ℂ)).im = v := by simp [z]
              calc |v| = |(z + (j : ℂ)).im| := by rw [him]
                _ ≤ ‖z + (j : ℂ)‖ := Complex.abs_im_le_norm _
          _ = (M : ℝ) * |v|⁻¹ := by simp
          _ ≤ |v| * |v|⁻¹ := mul_le_mul_of_nonneg_right hM_le (inv_nonneg.mpr (abs_nonneg v))
          _ = 1 := mul_inv_cancel₀ (ne_of_gt hv_pos)
    calc ‖(∑ j ∈ Finset.range M, ((j : ℂ) + 1)⁻¹) - ∑ j ∈ Finset.range M, (z + (j : ℂ))⁻¹‖
        ≤ ‖∑ j ∈ Finset.range M, ((j : ℂ) + 1)⁻¹‖ + ‖∑ j ∈ Finset.range M, (z + (j : ℂ))⁻¹‖ :=
          norm_sub_le _ _
      _ ≤ (1 + Real.log (|v| + 2)) + 1 := add_le_add hpart1 hpart2
      _ = 2 + Real.log (|v| + 2) := by ring
  -- Tail bound for `j ≥ M`:
  have htail : ‖∑' j : ℕ, f (M + j)‖ ≤ 2 := by
    have hsumm_shift : Summable (fun j : ℕ => ‖f (M + j)‖) :=
      ((summable_nat_add_iff M).mpr hsumm_norm).congr fun j => by rw [Nat.add_comm]
    have hbase_shift : Summable (fun j : ℕ => |v| * ((((M + j : ℕ) : ℝ) + 1) ^ 2)⁻¹) := by
      have h0 : Summable (fun k : ℕ => ((k : ℝ) ^ 2)⁻¹) := Real.summable_nat_pow_inv.mpr (by norm_num)
      have h1 : Summable (fun j : ℕ => ((((M + j : ℕ) : ℝ) + 1) ^ 2)⁻¹) :=
        ((summable_nat_add_iff (M + 1)).mpr h0).congr fun j => by
          congr 2; push_cast; ring
      exact h1.mul_left |v|
    have hv_lt : |v| < (M : ℝ) + 1 := Nat.lt_floor_add_one |v|
    have hstep1 : ‖∑' j : ℕ, f (M + j)‖ ≤ ∑' j : ℕ, ‖f (M + j)‖ := norm_tsum_le_tsum_norm hsumm_shift
    have hstep2 : (∑' j : ℕ, ‖f (M + j)‖) ≤ ∑' j : ℕ, |v| * ((((M + j : ℕ) : ℝ) + 1) ^ 2)⁻¹ :=
      Summable.tsum_le_tsum (fun j => hnorm_term (M + j)) hsumm_shift hbase_shift
    have hstep3 : (∑' j : ℕ, |v| * ((((M + j : ℕ) : ℝ) + 1) ^ 2)⁻¹) =
        |v| * ∑' j : ℕ, ((((M + j : ℕ) : ℝ) + 1) ^ 2)⁻¹ := tsum_mul_left
    have hstep4 : |v| * ∑' j : ℕ, ((((M + j : ℕ) : ℝ) + 1) ^ 2)⁻¹ ≤ |v| * (2 / ((M : ℝ) + 1)) :=
      mul_le_mul_of_nonneg_left (inv_sq_tail_le M) (abs_nonneg v)
    have hstep5 : |v| * (2 / ((M : ℝ) + 1)) ≤ 2 := by
      have hM1 : (0 : ℝ) < (M : ℝ) + 1 := by positivity
      calc |v| * (2 / ((M : ℝ) + 1))
          ≤ ((M : ℝ) + 1) * (2 / ((M : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_right (le_of_lt hv_lt) (by positivity)
        _ = 2 := mul_div_cancel₀ 2 (ne_of_gt hM1)
    linarith
  have heq_z : Complex.digamma z = Complex.digamma 1 + ∑' j : ℕ, f j := by
    linear_combination htsum
  calc ‖Complex.digamma z‖
      = ‖Complex.digamma 1 + ((∑ j ∈ Finset.range M, f j) + ∑' j : ℕ, f (M + j))‖ := by
        rw [heq_z, hsplit]
    _ ≤ ‖Complex.digamma 1‖ + (‖∑ j ∈ Finset.range M, f j‖ + ‖∑' j : ℕ, f (M + j)‖) := by
        linarith [norm_add_le (Complex.digamma 1) ((∑ j ∈ Finset.range M, f j) + ∑' j : ℕ, f (M + j)),
          norm_add_le (∑ j ∈ Finset.range M, f j) (∑' j : ℕ, f (M + j))]
    _ ≤ ‖Complex.digamma 1‖ + ((2 + Real.log (|v| + 2)) + 2) := by linarith
    _ ≤ Real.log (|v| + 2) + (‖Complex.digamma 1‖ + 5) := by linarith

/-- Helper: digamma bound on any fixed vertical line `u ∈ (0, 2]` for ALL `v : ℝ`
    (combining `digamma_diff_horizontal_bound` for `|v| ≥ 2` and continuity on `[-2, 2]`). -/
private lemma digamma_vertical_line_bound {u : ℝ} (hu0 : 0 < u) (hu2 : u ≤ 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ v : ℝ,
      ‖Complex.digamma ((u : ℂ) + Complex.I * (v : ℂ))‖ ≤ Real.log (|v| + 2) + C := by
  rcases digamma_one_add_I_norm_le with ⟨C₁, hC₁, h1⟩
  -- On the compact interval `[-2, 2]`, `v ↦ ‖digamma (u + i v)‖` is continuous hence bounded.
  have hcont : Continuous (fun v : ℝ => ‖Complex.digamma ((u : ℂ) + Complex.I * (v : ℂ))‖) := by
    refine Continuous.norm ?_
    have hcomp : Continuous (fun v : ℝ => (u : ℂ) + Complex.I * (v : ℂ)) :=
      continuous_const.add (continuous_const.mul Complex.continuous_ofReal)
    rw [continuous_iff_continuousAt]
    intro v
    have hre : (0 : ℝ) < ((u : ℂ) + Complex.I * (v : ℂ)).re := by simp [hu0]
    have hnot : ∀ n : ℕ, (u : ℂ) + Complex.I * (v : ℂ) ≠ -(n : ℂ) := by
      intro n hEq
      have hre' : ((u : ℂ) + Complex.I * (v : ℂ)).re = (-(n : ℂ)).re := congrArg Complex.re hEq
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_im, Complex.neg_re, Complex.natCast_re] at hre'
      linarith [Nat.cast_nonneg (α := ℝ) n]
    have hdiff_G : DifferentiableAt ℂ Complex.Gamma ((u : ℂ) + Complex.I * (v : ℂ)) :=
      Complex.differentiableAt_Gamma _ hnot
    have hopen : IsOpen {w : ℂ | 0 < w.re} := isOpen_lt continuous_const Complex.continuous_re
    have hdiffOn_G : DifferentiableOn ℂ Complex.Gamma {w : ℂ | 0 < w.re} := by
      intro w hw
      refine (Complex.differentiableAt_Gamma w ?_).differentiableWithinAt
      intro n hEq
      have hre' : w.re = -(n : ℝ) := by simpa using congrArg Complex.re hEq
      have hw_pos : 0 < w.re := hw
      linarith [Nat.cast_nonneg (α := ℝ) n]
    have hana : AnalyticAt ℂ Complex.Gamma ((u : ℂ) + Complex.I * (v : ℂ)) :=
      hdiffOn_G.analyticAt (hopen.mem_nhds hre)
    have hcont_dG : ContinuousAt (deriv Complex.Gamma) ((u : ℂ) + Complex.I * (v : ℂ)) :=
      hana.deriv.continuousAt
    have hcont_dig : ContinuousAt Complex.digamma ((u : ℂ) + Complex.I * (v : ℂ)) := by
      have heq : Complex.digamma = fun w => deriv Complex.Gamma w / Complex.Gamma w := by
        ext w; rw [Complex.digamma_def, logDeriv_apply]
      rw [heq]
      exact hcont_dG.div hdiff_G.continuousAt (Complex.Gamma_ne_zero hnot)
    exact ContinuousAt.comp (g := Complex.digamma) (f := fun v : ℝ => (u : ℂ) + Complex.I * (v : ℂ)) hcont_dig hcomp.continuousAt
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (-2 : ℝ)) (b := 2)).exists_bound_of_continuousOn hcont.continuousOn
  refine ⟨max C₁ (max M 0) + 3, by positivity, fun v => ?_⟩
  by_cases hv : 2 ≤ |v|
  · have hdiff := digamma_diff_horizontal_bound hu0 hu2 hv
    have h1v := h1 v
    calc ‖Complex.digamma ((u : ℂ) + Complex.I * (v : ℂ))‖
        = ‖(Complex.digamma ((u : ℂ) + Complex.I * (v : ℂ)) -
            Complex.digamma ((1 : ℂ) + Complex.I * (v : ℂ))) +
            Complex.digamma ((1 : ℂ) + Complex.I * (v : ℂ))‖ := by ring_nf
      _ ≤ ‖Complex.digamma ((u : ℂ) + Complex.I * (v : ℂ)) -
            Complex.digamma ((1 : ℂ) + Complex.I * (v : ℂ))‖ +
            ‖Complex.digamma ((1 : ℂ) + Complex.I * (v : ℂ))‖ := norm_add_le _ _
      _ ≤ 2 + (Real.log (|v| + 2) + C₁) := add_le_add hdiff h1v
      _ ≤ Real.log (|v| + 2) + (max C₁ (max M 0) + 3) := by
          linarith [le_max_left C₁ (max M 0)]
  · push Not at hv
    have hv_mem : v ∈ Set.Icc (-2 : ℝ) 2 := abs_le.mp (le_of_lt hv)
    have hbv : ‖Complex.digamma ((u : ℂ) + Complex.I * (v : ℂ))‖ ≤ M := by
      simpa using hM v hv_mem
    have hlog_nn : 0 ≤ Real.log (|v| + 2) := Real.log_nonneg (by linarith [abs_nonneg v])
    linarith [le_max_right C₁ (max M 0), le_max_left M 0]

/-- Helper: uniform bound on `‖ζ'(3/2 + i t) / ζ(3/2 + i t)‖` for all `t : ℝ`. -/
private lemma neg_riemannZeta_logDeriv_re_three_halves_le :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ,
      ‖deriv riemannZeta ((3 / 2 : ℂ) + Complex.I * (t : ℂ)) /
        riemannZeta ((3 / 2 : ℂ) + Complex.I * (t : ℂ))‖ ≤ C := by
  have hsum : LSeriesSummable (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) (3 / 2 : ℂ) :=
    ArithmeticFunction.LSeriesSummable_vonMangoldt (by norm_num)
  let f : ℕ → ℂ := fun n => (ArithmeticFunction.vonMangoldt n : ℂ)
  let C : ℝ := ∑' n : ℕ, ‖LSeries.term f (3 / 2 : ℂ) n‖
  refine ⟨C + 1, by
    have hnn : 0 ≤ C := tsum_nonneg fun _ => norm_nonneg _
    linarith, fun t => ?_⟩
  have hre : 1 < ((3 / 2 : ℂ) + Complex.I * (t : ℂ)).re := by
    simp; norm_num
  have hL := ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hre
  have hnorm_eq :
      ‖deriv riemannZeta ((3 / 2 : ℂ) + Complex.I * (t : ℂ)) /
        riemannZeta ((3 / 2 : ℂ) + Complex.I * (t : ℂ))‖ =
      ‖LSeries f ((3 / 2 : ℂ) + Complex.I * (t : ℂ))‖ := by
    rw [hL, neg_div, norm_neg]
  rw [hnorm_eq]
  have hterm_eq : ∀ n : ℕ,
      ‖LSeries.term f ((3 / 2 : ℂ) + Complex.I * (t : ℂ)) n‖ = ‖LSeries.term f (3 / 2 : ℂ) n‖ := by
    intro n
    by_cases hn : n = 0
    · simp [LSeries.term, hn]
    · simp only [LSeries.term, hn, ↓reduceIte, norm_div]
      have hpow : ‖(n : ℂ) ^ ((3 / 2 : ℂ) + Complex.I * (t : ℂ))‖ = ‖(n : ℂ) ^ (3 / 2 : ℂ)‖ := by
        rw [Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn),
          Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn)]
        simp
      rw [hpow]
  have hnorm_sum : Summable (fun n : ℕ => ‖LSeries.term f ((3 / 2 : ℂ) + Complex.I * (t : ℂ)) n‖) := by
    simpa only [hterm_eq] using hsum.norm
  calc ‖LSeries f ((3 / 2 : ℂ) + Complex.I * (t : ℂ))‖
      ≤ ∑' n : ℕ, ‖LSeries.term f ((3 / 2 : ℂ) + Complex.I * (t : ℂ)) n‖ :=
        norm_tsum_le_tsum_norm hnorm_sum
    _ = C := by simp only [C, hterm_eq]
    _ ≤ C + 1 := by linarith

/-- **SHARP BOUND ON `Re(s) = -1`**:
    There exists `C > 0` such that for all `y : ℝ`,
      `‖-ζ'(-1 + i y) / ζ(-1 + i y)‖ ≤ Real.log (|y| + 2) + C`. -/
theorem neg_riemannZeta_logDeriv_re_neg_one_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ y : ℝ,
      ‖-deriv riemannZeta ((-1 : ℂ) + Complex.I * (y : ℂ)) /
        riemannZeta ((-1 : ℂ) + Complex.I * (y : ℂ))‖ ≤ Real.log (|y| + 2) + C := by
  rcases neg_riemannZeta_logDeriv_re_two_le with ⟨C₂, hC₂, hre2⟩
  rcases digamma_vertical_line_bound (u := 1 / 2) (by norm_num) (by norm_num) with ⟨Cd1, hCd1, hd1⟩
  rcases digamma_vertical_line_bound (u := 1) (by norm_num) (by norm_num) with ⟨Cd2, hCd2, hd2⟩
  refine ⟨C₂ + (Cd1 + Cd2) / 2 + 1 + |Real.log Real.pi|, by positivity, fun y => ?_⟩
  let s : ℂ := (-1 : ℂ) + Complex.I * (y : ℂ)
  have hs_re : s.re < 0 := by simp [s]
  have hnot : ∀ n : ℕ, s / 2 ≠ -(n : ℂ) := by
    intro n hEq
    have hre' : (s / 2).re = (-(n : ℂ)).re := congrArg Complex.re hEq
    simp only [s, Complex.div_ofNat_re, Complex.add_re, Complex.neg_re, Complex.one_re,
      Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.natCast_re] at hre'
    have h2 : (2 : ℝ) * (n : ℝ) = 1 := by linarith
    have h2nat : 2 * n = 1 := by exact_mod_cast h2
    omega
  rw [neg_riemannZeta_logDeriv_functional_eq hs_re hnot]
  have h1s_eq : 1 - s = (2 : ℂ) + Complex.I * ((-y : ℝ) : ℂ) := by
    simp [s]; ring
  have hζ_part : ‖deriv riemannZeta (1 - s) / riemannZeta (1 - s)‖ ≤ C₂ := by
    rw [h1s_eq]
    simpa [neg_div, norm_neg] using hre2 (-y)
  have hs2_rec : Complex.digamma (s / 2) = Complex.digamma (s / 2 + 1) - (s / 2)⁻¹ := by
    have := digamma_add_one hnot
    linear_combination -this
  have hs2_plus_eq : s / 2 + 1 = ((1 / 2 : ℝ) : ℂ) + Complex.I * ((y / 2 : ℝ) : ℂ) := by
    simp [s]; ring
  have h1s2_eq : (1 - s) / 2 = ((1 : ℝ) : ℂ) + Complex.I * ((-y / 2 : ℝ) : ℂ) := by
    simp [s]; ring
  have hinv_le : ‖(s / 2)⁻¹‖ ≤ 2 := by
    rw [norm_inv]
    have hre_ge : (1 / 2 : ℝ) ≤ ‖s / 2‖ := by
      have hre_val : (s / 2).re = -(1 / 2 : ℝ) := by simp [s]; norm_num
      calc (1 / 2 : ℝ) = |(s / 2).re| := by rw [hre_val]; norm_num
        _ ≤ ‖s / 2‖ := Complex.abs_re_le_norm _
    simpa using inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2) hre_ge
  have hlog_half : Real.log (|y / 2| + 2) ≤ Real.log (|y| + 2) := by
    refine Real.log_le_log (by positivity) ?_
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith [abs_nonneg y]
  have hd_s2 : ‖Complex.digamma (s / 2)‖ ≤ Real.log (|y| + 2) + Cd1 + 2 := by
    rw [hs2_rec]
    calc ‖Complex.digamma (s / 2 + 1) - (s / 2)⁻¹‖
        ≤ ‖Complex.digamma (s / 2 + 1)‖ + ‖(s / 2)⁻¹‖ := norm_sub_le _ _
      _ ≤ (Real.log (|y / 2| + 2) + Cd1) + 2 := by
          rw [hs2_plus_eq]; exact add_le_add (hd1 (y / 2)) hinv_le
      _ ≤ Real.log (|y| + 2) + Cd1 + 2 := by linarith
  have hd_1s2 : ‖Complex.digamma ((1 - s) / 2)‖ ≤ Real.log (|y| + 2) + Cd2 := by
    rw [h1s2_eq]
    have h := hd2 (-y / 2)
    have habs : |-y / 2| = |y / 2| := by rw [neg_div, abs_neg]
    rw [habs] at h
    linarith
  have hnorm_half : ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) := by norm_num
  have hnorm_pi : ‖(Real.log Real.pi : ℂ)‖ = |Real.log Real.pi| := by
    rw [Complex.norm_real, Real.norm_eq_abs]
  calc ‖deriv riemannZeta (1 - s) / riemannZeta (1 - s) +
          (1 / 2 : ℂ) * Complex.digamma (s / 2) +
          (1 / 2 : ℂ) * Complex.digamma ((1 - s) / 2) -
          (Real.log Real.pi : ℂ)‖
      ≤ ‖deriv riemannZeta (1 - s) / riemannZeta (1 - s)‖ +
          ‖(1 / 2 : ℂ) * Complex.digamma (s / 2)‖ +
          ‖(1 / 2 : ℂ) * Complex.digamma ((1 - s) / 2)‖ +
          ‖(Real.log Real.pi : ℂ)‖ := by
        have h1 := norm_sub_le
          (deriv riemannZeta (1 - s) / riemannZeta (1 - s) +
            (1 / 2 : ℂ) * Complex.digamma (s / 2) +
            (1 / 2 : ℂ) * Complex.digamma ((1 - s) / 2))
          (Real.log Real.pi : ℂ)
        have h2 := norm_add_le
          (deriv riemannZeta (1 - s) / riemannZeta (1 - s) +
            (1 / 2 : ℂ) * Complex.digamma (s / 2))
          ((1 / 2 : ℂ) * Complex.digamma ((1 - s) / 2))
        have h3 := norm_add_le
          (deriv riemannZeta (1 - s) / riemannZeta (1 - s))
          ((1 / 2 : ℂ) * Complex.digamma (s / 2))
        linarith
    _ = ‖deriv riemannZeta (1 - s) / riemannZeta (1 - s)‖ +
          (1 / 2) * ‖Complex.digamma (s / 2)‖ +
          (1 / 2) * ‖Complex.digamma ((1 - s) / 2)‖ +
          |Real.log Real.pi| := by
        simp only [norm_mul, hnorm_half, hnorm_pi]
    _ ≤ C₂ + (1 / 2) * (Real.log (|y| + 2) + Cd1 + 2) +
          (1 / 2) * (Real.log (|y| + 2) + Cd2) + |Real.log Real.pi| := by linarith
    _ = Real.log (|y| + 2) + (C₂ + (Cd1 + Cd2) / 2 + 1 + |Real.log Real.pi|) := by ring

/-- **SHARP BOUND ON `Re(s) = -1/2`** (Controls Montgomery's `T^(-2α) log T` peak with exact constant `1`):
    There exists `C > 0` such that for all `t : ℝ`,
      `‖-ζ'(-1/2 + i t) / ζ(-1/2 + i t)‖ ≤ Real.log (|t| + 2) + C`. -/
theorem neg_riemannZeta_logDeriv_re_neg_half_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ,
      ‖-deriv riemannZeta ((-1 / 2 : ℂ) + Complex.I * (t : ℂ)) /
        riemannZeta ((-1 / 2 : ℂ) + Complex.I * (t : ℂ))‖ ≤ Real.log (|t| + 2) + C := by
  rcases neg_riemannZeta_logDeriv_re_three_halves_le with ⟨C32, hC32, hre32⟩
  rcases digamma_vertical_line_bound (u := 3 / 4) (by norm_num) (by norm_num) with ⟨Cd, hCd, hd⟩
  refine ⟨C32 + Cd + 2 + |Real.log Real.pi|, by positivity, fun t => ?_⟩
  let s : ℂ := (-1 / 2 : ℂ) + Complex.I * (t : ℂ)
  have hs_re : s.re < 0 := by simp [s]; norm_num
  have hnot : ∀ n : ℕ, s / 2 ≠ -(n : ℂ) := by
    intro n hEq
    have hre' : (s / 2).re = (-(n : ℂ)).re := congrArg Complex.re hEq
    simp only [s, Complex.div_ofNat_re, Complex.add_re, Complex.neg_re, Complex.one_re,
      Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.natCast_re] at hre'
    have h4 : (4 : ℝ) * (n : ℝ) = 1 := by linarith
    have h4nat : 4 * n = 1 := by exact_mod_cast h4
    omega
  rw [neg_riemannZeta_logDeriv_functional_eq hs_re hnot]
  have h1s_eq : 1 - s = (3 / 2 : ℂ) + Complex.I * ((-t : ℝ) : ℂ) := by
    simp [s]; ring
  have hζ_part : ‖deriv riemannZeta (1 - s) / riemannZeta (1 - s)‖ ≤ C32 := by
    rw [h1s_eq]; exact hre32 (-t)
  have hs2_rec : Complex.digamma (s / 2) = Complex.digamma (s / 2 + 1) - (s / 2)⁻¹ := by
    have := digamma_add_one hnot
    linear_combination -this
  have hs2_plus_eq : s / 2 + 1 = ((3 / 4 : ℝ) : ℂ) + Complex.I * ((t / 2 : ℝ) : ℂ) := by
    simp [s]; ring
  have h1s2_eq : (1 - s) / 2 = ((3 / 4 : ℝ) : ℂ) + Complex.I * ((-t / 2 : ℝ) : ℂ) := by
    simp [s]; ring
  have hinv_le : ‖(s / 2)⁻¹‖ ≤ 4 := by
    rw [norm_inv]
    have hre_ge : (1 / 4 : ℝ) ≤ ‖s / 2‖ := by
      have hre_val : (s / 2).re = -(1 / 4 : ℝ) := by simp [s]; norm_num
      calc (1 / 4 : ℝ) = |(s / 2).re| := by rw [hre_val]; norm_num
        _ ≤ ‖s / 2‖ := Complex.abs_re_le_norm _
    simpa using inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 4) hre_ge
  have hlog_half : Real.log (|t / 2| + 2) ≤ Real.log (|t| + 2) := by
    refine Real.log_le_log (by positivity) ?_
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith [abs_nonneg t]
  have hd_s2 : ‖Complex.digamma (s / 2)‖ ≤ Real.log (|t| + 2) + Cd + 4 := by
    rw [hs2_rec]
    calc ‖Complex.digamma (s / 2 + 1) - (s / 2)⁻¹‖
        ≤ ‖Complex.digamma (s / 2 + 1)‖ + ‖(s / 2)⁻¹‖ := norm_sub_le _ _
      _ ≤ (Real.log (|t / 2| + 2) + Cd) + 4 := by
          rw [hs2_plus_eq]; exact add_le_add (hd (t / 2)) hinv_le
      _ ≤ Real.log (|t| + 2) + Cd + 4 := by linarith
  have hd_1s2 : ‖Complex.digamma ((1 - s) / 2)‖ ≤ Real.log (|t| + 2) + Cd := by
    rw [h1s2_eq]
    have h := hd (-t / 2)
    have habs : |-t / 2| = |t / 2| := by rw [neg_div, abs_neg]
    rw [habs] at h
    linarith
  have hnorm_half : ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) := by norm_num
  have hnorm_pi : ‖(Real.log Real.pi : ℂ)‖ = |Real.log Real.pi| := by
    rw [Complex.norm_real, Real.norm_eq_abs]
  calc ‖deriv riemannZeta (1 - s) / riemannZeta (1 - s) +
          (1 / 2 : ℂ) * Complex.digamma (s / 2) +
          (1 / 2 : ℂ) * Complex.digamma ((1 - s) / 2) -
          (Real.log Real.pi : ℂ)‖
      ≤ ‖deriv riemannZeta (1 - s) / riemannZeta (1 - s)‖ +
          ‖(1 / 2 : ℂ) * Complex.digamma (s / 2)‖ +
          ‖(1 / 2 : ℂ) * Complex.digamma ((1 - s) / 2)‖ +
          ‖(Real.log Real.pi : ℂ)‖ := by
        have h1 := norm_sub_le
          (deriv riemannZeta (1 - s) / riemannZeta (1 - s) +
            (1 / 2 : ℂ) * Complex.digamma (s / 2) +
            (1 / 2 : ℂ) * Complex.digamma ((1 - s) / 2))
          (Real.log Real.pi : ℂ)
        have h2 := norm_add_le
          (deriv riemannZeta (1 - s) / riemannZeta (1 - s) +
            (1 / 2 : ℂ) * Complex.digamma (s / 2))
          ((1 / 2 : ℂ) * Complex.digamma ((1 - s) / 2))
        have h3 := norm_add_le
          (deriv riemannZeta (1 - s) / riemannZeta (1 - s))
          ((1 / 2 : ℂ) * Complex.digamma (s / 2))
        linarith
    _ = ‖deriv riemannZeta (1 - s) / riemannZeta (1 - s)‖ +
          (1 / 2) * ‖Complex.digamma (s / 2)‖ +
          (1 / 2) * ‖Complex.digamma ((1 - s) / 2)‖ +
          |Real.log Real.pi| := by
        simp only [norm_mul, hnorm_half, hnorm_pi]
    _ ≤ C32 + (1 / 2) * (Real.log (|t| + 2) + Cd + 4) +
          (1 / 2) * (Real.log (|t| + 2) + Cd) + |Real.log Real.pi| := by linarith
    _ = Real.log (|t| + 2) + (C32 + Cd + 2 + |Real.log Real.pi|) := by ring

/-- **FULL HORIZONTAL-STRIP BOUND FOR `-ζ'(s)/ζ(s)` ON `-1 ≤ σ ≤ 2` AT `±T'`**:
    Extends `neg_riemannZeta_logDeriv_horizontal_line_bound` to the full Montgomery strip
    `-1 ≤ σ ≤ 2` and both upper/lower horizontal lines `Im(s) = ±T'` (with `T' ∈ [T, T + 1]`). -/
theorem neg_riemannZeta_logDeriv_horizontal_strip_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ {T : ℝ}, 4 ≤ T →
      ∃ T' : ℝ, T ≤ T' ∧ T' ≤ T + 1 ∧ ∀ {σ : ℝ}, -1 ≤ σ → σ ≤ 2 →
        (riemannZeta ((σ : ℂ) + Complex.I * (T' : ℂ)) ≠ 0 →
          ‖-deriv riemannZeta ((σ : ℂ) + Complex.I * (T' : ℂ)) /
            riemannZeta ((σ : ℂ) + Complex.I * (T' : ℂ))‖ ≤
            C * (Real.log (132 * (T + 1))) ^ 2) ∧
        (riemannZeta ((σ : ℂ) + Complex.I * ((-T' : ℝ) : ℂ)) ≠ 0 →
          ‖-deriv riemannZeta ((σ : ℂ) + Complex.I * ((-T' : ℝ) : ℂ)) /
            riemannZeta ((σ : ℂ) + Complex.I * ((-T' : ℝ) : ℂ))‖ ≤
            C * (Real.log (132 * (T + 1))) ^ 2) := by
  rcases neg_riemannZeta_logDeriv_horizontal_line_bound with ⟨Ch, hCh, hhoriz⟩
  rcases digamma_one_add_I_norm_le with ⟨Cd, hCd, hd1⟩
  refine ⟨Ch + Cd + 6 + |Real.log Real.pi|, by positivity, fun {T} hT => ?_⟩
  rcases hhoriz hT with ⟨T', hTlo, hThi, hpos_strip⟩
  have hT'_ge : 4 ≤ T' := by linarith
  have hlog_ge_one : 1 ≤ Real.log (132 * (T + 1)) := by
    have h1 : Real.exp 1 ≤ 132 * (T + 1) := by
      have hexp : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
      linarith
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (132 * (T + 1)) := Real.log_le_log (Real.exp_pos 1) h1
  have hlog_sq_ge : Real.log (132 * (T + 1)) ≤ (Real.log (132 * (T + 1))) ^ 2 := by
    nlinarith
  -- First prove the upper horizontal line bound for `-1 ≤ σ ≤ 2`:
  have hupper : ∀ {σ : ℝ}, -1 ≤ σ → σ ≤ 2 →
      riemannZeta ((σ : ℂ) + Complex.I * (T' : ℂ)) ≠ 0 →
      ‖-deriv riemannZeta ((σ : ℂ) + Complex.I * (T' : ℂ)) /
        riemannZeta ((σ : ℂ) + Complex.I * (T' : ℂ))‖ ≤
        (Ch + Cd + 6 + |Real.log Real.pi|) * (Real.log (132 * (T + 1))) ^ 2 := by
    intro σ hσ_lo hσ_hi hζ_ne
    by_cases hσ_pos : 0 < σ
    · have h0 := hpos_strip hσ_pos hσ_hi hζ_ne
      nlinarith [sq_nonneg (Real.log (132 * (T + 1))), abs_nonneg (Real.log Real.pi)]
    · push Not at hσ_pos
      -- Handle `σ = 0` by continuity of `-ζ'/ζ` or handle `σ < 0` directly;
      -- actually `σ ≤ 0` gives `1 - σ ∈ [1, 2]`, so if `σ < 0` use functional eq, and if `σ = 0` use continuity!
      have hneg_bound : ∀ {σ' : ℝ}, -1 ≤ σ' → σ' < 0 →
          ‖-deriv riemannZeta ((σ' : ℂ) + Complex.I * (T' : ℂ)) /
            riemannZeta ((σ' : ℂ) + Complex.I * (T' : ℂ))‖ ≤
            (Ch + Cd + 6 + |Real.log Real.pi|) * (Real.log (132 * (T + 1))) ^ 2 := by
        intro σ' hlo' hlt'
        let s : ℂ := (σ' : ℂ) + Complex.I * (T' : ℂ)
        have hs_re : s.re < 0 := by simp [s, hlt']
        have hnot : ∀ n : ℕ, s / 2 ≠ -(n : ℂ) := by
          intro n hEq
          have him : (s / 2).im = (-(n : ℂ)).im := congrArg Complex.im hEq
          simp [s] at him
          linarith
        rw [neg_riemannZeta_logDeriv_functional_eq hs_re hnot]
        -- `1 - s = (1 - σ') - i T'` has real part `1 - σ' ∈ (1, 2]`, use conjugate symmetry + `hpos_strip`.
        have h1s_bar : starRingEnd ℂ (1 - s) = ((1 - σ' : ℝ) : ℂ) + Complex.I * (T' : ℂ) := by
          simp [s, Complex.conj_ofReal]; ring
        have h1s_ne1 : ((1 - σ' : ℝ) : ℂ) + Complex.I * (T' : ℂ) ≠ 1 := by
          intro h0
          have him : (((1 - σ' : ℝ) : ℂ) + Complex.I * (T' : ℂ)).im = (1 : ℂ).im :=
            congrArg Complex.im h0
          simp at him; linarith
        have h1s_ζ : riemannZeta (((1 - σ' : ℝ) : ℂ) + Complex.I * (T' : ℂ)) ≠ 0 :=
          riemannZeta_ne_zero_of_one_lt_re (by simp; linarith)
        have hζ_part : ‖deriv riemannZeta (1 - s) / riemannZeta (1 - s)‖ ≤
            Ch * (Real.log (132 * (T + 1))) ^ 2 := by
          have hconj := neg_riemannZeta_logDeriv_conj h1s_ne1 h1s_ζ
          have hbar2 : starRingEnd ℂ (((1 - σ' : ℝ) : ℂ) + Complex.I * (T' : ℂ)) = 1 - s := by
            rw [← h1s_bar, Complex.conj_conj]
          rw [hbar2, neg_div, norm_neg] at hconj
          rw [hconj]
          exact hpos_strip (by linarith) (by linarith) h1s_ζ
        -- Bound the two digamma terms using `digamma_add_one` + `digamma_diff_horizontal_bound` + `hd1`.
        have hv_ge : 2 ≤ |T' / 2| := by
          rw [abs_of_pos (by linarith : 0 < T' / 2)]; linarith
        have hs2_rec : Complex.digamma (s / 2) = Complex.digamma (s / 2 + 1) - (s / 2)⁻¹ := by
          have := digamma_add_one hnot; linear_combination -this
        have hs2_plus : s / 2 + 1 = (((σ' / 2 + 1 : ℝ) : ℂ)) + Complex.I * ((T' / 2 : ℝ) : ℂ) := by
          simp [s]; ring
        have h1s2_eq : (1 - s) / 2 = (((1 - σ') / 2 : ℝ) : ℂ) + Complex.I * ((-T' / 2 : ℝ) : ℂ) := by
          simp [s]; ring
        have hinv_le : ‖(s / 2)⁻¹‖ ≤ 1 := by
          rw [norm_inv]
          have him_ge : 1 ≤ ‖s / 2‖ := by
            have him : (s / 2).im = T' / 2 := by simp [s]
            calc (1 : ℝ) ≤ |T' / 2| := by linarith
              _ = |(s / 2).im| := by rw [him]
              _ ≤ ‖s / 2‖ := Complex.abs_im_le_norm _
          simpa using inv_anti₀ one_pos him_ge
        have hlog_cmp : Real.log (|T' / 2| + 2) ≤ Real.log (132 * (T + 1)) := by
          refine Real.log_le_log (by positivity) ?_
          rw [abs_of_pos (by linarith : 0 < T' / 2)]
          linarith
        have hd_s2 : ‖Complex.digamma (s / 2)‖ ≤ Real.log (132 * (T + 1)) + Cd + 3 := by
          rw [hs2_rec, hs2_plus]
          have hdiff := digamma_diff_horizontal_bound (u := σ' / 2 + 1) (v := T' / 2)
            (by linarith) (by linarith) hv_ge
          have h1v := hd1 (T' / 2)
          have htri : ‖Complex.digamma (((σ' / 2 + 1 : ℝ) : ℂ) + Complex.I * ((T' / 2 : ℝ) : ℂ))‖ ≤
              2 + (Real.log (|T' / 2| + 2) + Cd) := by
            calc ‖Complex.digamma (((σ' / 2 + 1 : ℝ) : ℂ) + Complex.I * ((T' / 2 : ℝ) : ℂ))‖
                ≤ ‖Complex.digamma (((σ' / 2 + 1 : ℝ) : ℂ) + Complex.I * ((T' / 2 : ℝ) : ℂ)) -
                    Complex.digamma ((1 : ℂ) + Complex.I * ((T' / 2 : ℝ) : ℂ))‖ +
                  ‖Complex.digamma ((1 : ℂ) + Complex.I * ((T' / 2 : ℝ) : ℂ))‖ := by
                    simpa using norm_add_le
                      (Complex.digamma (((σ' / 2 + 1 : ℝ) : ℂ) + Complex.I * ((T' / 2 : ℝ) : ℂ)) -
                        Complex.digamma ((1 : ℂ) + Complex.I * ((T' / 2 : ℝ) : ℂ)))
                      (Complex.digamma ((1 : ℂ) + Complex.I * ((T' / 2 : ℝ) : ℂ)))
              _ ≤ 2 + (Real.log (|T' / 2| + 2) + Cd) := add_le_add hdiff h1v
          calc ‖Complex.digamma (((σ' / 2 + 1 : ℝ) : ℂ) + Complex.I * ((T' / 2 : ℝ) : ℂ)) - (s / 2)⁻¹‖
              ≤ ‖Complex.digamma (((σ' / 2 + 1 : ℝ) : ℂ) + Complex.I * ((T' / 2 : ℝ) : ℂ))‖ + ‖(s / 2)⁻¹‖ :=
                norm_sub_le _ _
            _ ≤ (2 + (Real.log (|T' / 2| + 2) + Cd)) + 1 := add_le_add htri hinv_le
            _ ≤ Real.log (132 * (T + 1)) + Cd + 3 := by linarith
        have hd_1s2 : ‖Complex.digamma ((1 - s) / 2)‖ ≤ Real.log (132 * (T + 1)) + Cd + 2 := by
          rw [h1s2_eq]
          have hv_neg : 2 ≤ |-T' / 2| := by rw [neg_div, abs_neg]; exact hv_ge
          have hdiff := digamma_diff_horizontal_bound (u := (1 - σ') / 2) (v := -T' / 2)
            (by linarith) (by linarith) hv_neg
          have h1v : ‖Complex.digamma ((1 : ℂ) + Complex.I * ((-T' / 2 : ℝ) : ℂ))‖ ≤
              Real.log (|T' / 2| + 2) + Cd := by
            have h0 := hd1 (-T' / 2)
            rwa [show |-T' / 2| = |T' / 2| by rw [neg_div, abs_neg]] at h0
          calc ‖Complex.digamma (((1 - σ') / 2 : ℝ) + Complex.I * ((-T' / 2 : ℝ) : ℂ))‖
              ≤ ‖Complex.digamma (((1 - σ') / 2 : ℝ) + Complex.I * ((-T' / 2 : ℝ) : ℂ)) -
                  Complex.digamma ((1 : ℂ) + Complex.I * ((-T' / 2 : ℝ) : ℂ))‖ +
                ‖Complex.digamma ((1 : ℂ) + Complex.I * ((-T' / 2 : ℝ) : ℂ))‖ := by
                  simpa using norm_add_le
                    (Complex.digamma (((1 - σ') / 2 : ℝ) + Complex.I * ((-T' / 2 : ℝ) : ℂ)) -
                      Complex.digamma ((1 : ℂ) + Complex.I * ((-T' / 2 : ℝ) : ℂ)))
                    (Complex.digamma ((1 : ℂ) + Complex.I * ((-T' / 2 : ℝ) : ℂ)))
            _ ≤ 2 + (Real.log (|T' / 2| + 2) + Cd) := add_le_add hdiff h1v
            _ ≤ Real.log (132 * (T + 1)) + Cd + 2 := by linarith
        have hnorm_half : ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) := by norm_num
        have hnorm_pi : ‖(Real.log Real.pi : ℂ)‖ = |Real.log Real.pi| := by
          rw [Complex.norm_real, Real.norm_eq_abs]
        have hsum_le :
            ‖deriv riemannZeta (1 - s) / riemannZeta (1 - s) +
              (1 / 2 : ℂ) * Complex.digamma (s / 2) +
              (1 / 2 : ℂ) * Complex.digamma ((1 - s) / 2) -
              (Real.log Real.pi : ℂ)‖ ≤
            Ch * (Real.log (132 * (T + 1))) ^ 2 + Real.log (132 * (T + 1)) + Cd + 3 + |Real.log Real.pi| := by
          have htri :
              ‖deriv riemannZeta (1 - s) / riemannZeta (1 - s) +
                (1 / 2 : ℂ) * Complex.digamma (s / 2) +
                (1 / 2 : ℂ) * Complex.digamma ((1 - s) / 2) -
                (Real.log Real.pi : ℂ)‖ ≤
              ‖deriv riemannZeta (1 - s) / riemannZeta (1 - s)‖ +
                (1 / 2) * ‖Complex.digamma (s / 2)‖ +
                (1 / 2) * ‖Complex.digamma ((1 - s) / 2)‖ +
                |Real.log Real.pi| := by
            have h1 := norm_sub_le
              (deriv riemannZeta (1 - s) / riemannZeta (1 - s) +
                (1 / 2 : ℂ) * Complex.digamma (s / 2) +
                (1 / 2 : ℂ) * Complex.digamma ((1 - s) / 2))
              (Real.log Real.pi : ℂ)
            have h2 := norm_add_le
              (deriv riemannZeta (1 - s) / riemannZeta (1 - s) +
                (1 / 2 : ℂ) * Complex.digamma (s / 2))
              ((1 / 2 : ℂ) * Complex.digamma ((1 - s) / 2))
            have h3 := norm_add_le
              (deriv riemannZeta (1 - s) / riemannZeta (1 - s))
              ((1 / 2 : ℂ) * Complex.digamma (s / 2))
            simp only [norm_mul, hnorm_half, hnorm_pi] at h1 h2 h3
            linarith
          linarith
        have hsq_ge_one : 1 ≤ (Real.log (132 * (T + 1))) ^ 2 := by nlinarith
        nlinarith [abs_nonneg (Real.log Real.pi)]
      by_cases hσ_lt : σ < 0
      · exact hneg_bound hσ_lo hσ_lt
      · have hσ0 : σ = 0 := le_antisymm hσ_pos (not_lt.mp hσ_lt)
        subst hσ0
        -- Continuity at `s = i T'` from the left `σ' = -1/(n+2) → 0`:
        let s₀ : ℂ := ((0 : ℝ) : ℂ) + Complex.I * (T' : ℂ)
        have hs₀_ne1 : s₀ ≠ 1 := by
          intro h0; have him := congrArg Complex.im h0; simp [s₀] at him; linarith
        have hdiffOn : DifferentiableOn ℂ riemannZeta {z : ℂ | z ≠ 1} :=
          fun z hz => (differentiableAt_riemannZeta hz).differentiableWithinAt
        have hana : AnalyticAt ℂ riemannZeta s₀ :=
          hdiffOn.analyticAt (isOpen_ne.mem_nhds hs₀_ne1)
        have hcont : ContinuousAt (fun x : ℝ =>
            ‖-deriv riemannZeta ((x : ℂ) + Complex.I * (T' : ℂ)) /
              riemannZeta ((x : ℂ) + Complex.I * (T' : ℂ))‖) 0 := by
          have hpath : ContinuousAt (fun x : ℝ => (x : ℂ) + Complex.I * (T' : ℂ)) 0 :=
            (Complex.continuous_ofReal.add continuous_const).continuousAt
          have hnum : ContinuousAt (fun z : ℂ => -deriv riemannZeta z) s₀ :=
            hana.deriv.continuousAt.neg
          have hden : ContinuousAt riemannZeta s₀ := hana.continuousAt
          exact ContinuousAt.comp (g := fun z : ℂ => ‖-deriv riemannZeta z / riemannZeta z‖) (f := fun x : ℝ => (x : ℂ) + Complex.I * (T' : ℂ)) (hnum.div hden hζ_ne).norm hpath
        have hseq : Tendsto (fun n : ℕ => -(1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 (0 : ℝ)) := by
          have h1 : Tendsto (fun n : ℕ => ((n : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
            tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
          simpa [neg_div, one_div] using h1.neg
        refine le_of_tendsto (hcont.tendsto.comp hseq) (Filter.Eventually.of_forall fun n => ?_)
        have hlo' : -1 ≤ -(1 : ℝ) / ((n : ℝ) + 2) := by
          have hn2 : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
          have h1 : (1 : ℝ) / ((n : ℝ) + 2) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
          rw [neg_div]; linarith
        have hlt' : -(1 : ℝ) / ((n : ℝ) + 2) < 0 := by
          exact div_neg_of_neg_of_pos (by norm_num) (by positivity)
        exact hneg_bound hlo' hlt'
  refine ⟨T', hTlo, hThi, fun {σ} hσ_lo hσ_hi => ⟨fun hζ => hupper hσ_lo hσ_hi hζ, fun hζ_neg => ?_⟩⟩
  have hbar : starRingEnd ℂ ((σ : ℂ) + Complex.I * (T' : ℂ)) =
      (σ : ℂ) + Complex.I * ((-T' : ℝ) : ℂ) := by
    simp [Complex.conj_ofReal]
  have hζ_pos : riemannZeta ((σ : ℂ) + Complex.I * (T' : ℂ)) ≠ 0 := by
    intro h0
    apply hζ_neg
    rw [← hbar, riemannZeta_conj, h0, map_zero]
  have hs_ne1 : (σ : ℂ) + Complex.I * (T' : ℂ) ≠ 1 := by
    intro h0; have him := congrArg Complex.im h0; simp at him; linarith
  have hbar' : (σ : ℂ) + Complex.I * ((-T' : ℝ) : ℂ) = starRingEnd ℂ ((σ : ℂ) + Complex.I * (T' : ℂ)) := hbar.symm
  rw [hbar', neg_riemannZeta_logDeriv_conj hs_ne1 hζ_pos]
  exact hupper hσ_lo hσ_hi hζ_pos

end ZetaZeroDensityFoundation
