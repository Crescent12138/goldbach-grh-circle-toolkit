/-
Copyright (c) 2026 waw129420-tech. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

GoldbachCircleToolkit.MontgomeryContourKit: Montgomery 零点求和可加性、无条件与 RH 下的 Montgomery 显式公式（montgomery_explicit_formula_unconditional / montgomery_explicit_formula_rh）
-/
import GoldbachCircleToolkit.MontgomeryFormulaProofKit
import Mathlib.Analysis.Complex.RemovableSingularity

/-!
# Montgomery (1973) Contour Shift & Explicit Formula

This module closes the contour-integration proof of Montgomery's (1973) explicit formula
by shifting the vertical integral of
  `F_{x,t}(s) = (-ζ'(s)/ζ(s)) * x^(s - 1/2) * montgomeryKernel t s`
from `Re(s) = 2` to `Re(s) = -1` along zero-free horizontal lines `Im(s) = ±R_k`,
collecting all residues strictly inside `-1 < Re(s) < 2`:
- `s = 3/2 + i t` (cancels with `Re(s) = 2` via `montgomery_right_integral_sub_residue_eq`),
- `s = 1` (pole of `-ζ'/ζ`, residue `+1`),
- `s = -1/2 + i t` (pole of `montgomeryKernel`, residue `+1`),
- `s = ρ` for all nontrivial zeros `ρ` of `riemannZeta` (residue `-m_ρ`).

Main exported theorems:
- `riemannZeta_ne_zero_of_re_eq_zero`
- `neg_logDeriv_riemannZeta_sub_zero_pole_tendsto`
- `neg_riemannZeta_logDeriv_horizontal_strip_zero_free`
- `montgomery_explicit_formula_unconditional`
- `montgomery_explicit_formula_rh`
-/

open Complex Real Filter Topology MeasureTheory Set

namespace ZetaZeroDensityFoundation

/-! ### Part 1: Zero-Free Boundary `Re(s) = 0` and Simple Pole of `-ζ'/ζ` at Nontrivial Zeros -/

/-- `riemannZeta` has no zeros on the line `Re(s) = 0`. -/
theorem riemannZeta_ne_zero_of_re_eq_zero {s : ℂ} (hs : s.re = 0) : riemannZeta s ≠ 0 := by
  by_cases hs0 : s = 0
  · subst hs0
    rw [riemannZeta_zero]
    norm_num
  · have h1s : 1 ≤ (1 - s).re := by simp [hs]
    have hζ1 : riemannZeta (1 - s) ≠ 0 := riemannZeta_ne_zero_of_one_le_re h1s
    have hns : ∀ n : ℕ, s ≠ -↑n := by
      intro n h
      have hre : s.re = -(n : ℝ) := by rw [h]; simp
      rw [hs] at hre
      have hn0 : n = 0 := by exact_mod_cast (show (n : ℝ) = 0 by linarith)
      subst hn0; exact hs0 (by simpa using h)
    have hns1 : s ≠ 1 := by
      intro h; have hre : s.re = 1 := by rw [h]; simp
      linarith
    have hfe := riemannZeta_one_sub hns hns1
    intro hζ0
    rw [hζ0, mul_zero] at hfe
    exact hζ1 hfe

/-- In the vertical strip `-1 ≤ Re(s) ≤ 2`, the only zeros of `riemannZeta` are nontrivial
    zeros in `0 < Re(s) < 1`. -/
theorem riemannZeta_zero_in_strip_iff {s : ℂ} (hlo : -1 ≤ s.re) (_hhi : s.re ≤ 2) :
    riemannZeta s = 0 ↔ 0 < s.re ∧ s.re < 1 ∧ riemannZeta s = 0 := by
  constructor
  · intro h0
    refine ⟨?_, ?_, h0⟩
    · by_contra hle
      push Not at hle
      rcases eq_or_lt_of_le hle with heq | hlt
      · exact riemannZeta_ne_zero_of_re_eq_zero heq h0
      · refine riemannZeta_ne_zero_of_re_neg_not_neg_even hlt ?_ h0
        intro n hn
        have hre : s.re / 2 = -(n : ℝ) := by
          have := congrArg Complex.re hn
          simpa using this
        have : (n : ℝ) ≥ 0 := Nat.cast_nonneg n
        have hn0 : n = 0 := by
          by_contra hne
          have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hne
          linarith
        subst hn0
        linarith
    · by_contra hge
      push Not at hge
      exact riemannZeta_ne_zero_of_one_le_re hge h0
  · exact fun h => h.2.2

/-- **Simple Pole of `-ζ'(s)/ζ(s)` at Every Nontrivial Zero `ρ` with Exact Residue `-m_ρ`**:
    Near any `ρ : NontrivialZetaZero`, `(-ζ'(s)/ζ(s)) - (-m_ρ) / (s - ρ)` has a finite limit
    as `s → ρ` (`s ≠ ρ`), where `m_ρ = riemannXiZeroMult ρ ≥ 1`. -/
theorem neg_logDeriv_riemannZeta_sub_zero_pole_tendsto (ρ : NontrivialZetaZero) :
    ∃ c : ℂ, Tendsto (fun s : ℂ =>
        (-deriv riemannZeta s / riemannZeta s) - (-(riemannXiZeroMult ρ : ℂ)) / (s - ρ.1))
      (𝓝[≠] ρ.1) (𝓝 c) := by
  have hre0 : 0 < ρ.1.re := ρ.2.1
  have hre1 : ρ.1.re < 1 := ρ.2.2.1
  have hne1 : ρ.1 ≠ 1 := by
    intro h; have : ρ.1.re = 1 := by rw [h]; simp
    linarith
  have hζ_an : AnalyticAt ℂ riemannZeta ρ.1 := by
    have hdiff : DifferentiableOn ℂ riemannZeta {z : ℂ | z ≠ 1} := fun z hz =>
      (differentiableAt_riemannZeta hz).differentiableWithinAt
    exact hdiff.analyticAt (isOpen_ne.mem_nhds hne1)
  have hord_eq : analyticOrderAt riemannZeta ρ.1 = (riemannXiZeroMult ρ : ℕ∞) := by
    rw [← analyticOrderAt_riemannXi_eq_riemannZeta hre0 hre1]
    have hne_top : analyticOrderAt riemannXi ρ.1 ≠ ⊤ := by
      intro htop
      have h0 : riemannXi =ᶠ[𝓝 ρ.1] 0 := analyticOrderAt_eq_top.mp htop
      have hne0 : riemannXi (1 / 2 : ℂ) ≠ 0 ∨ riemannXi (2 : ℂ) ≠ 0 := by
        right
        have h2 : riemannZeta 2 ≠ 0 := riemannZeta_ne_zero_of_one_le_re (by norm_num)
        intro hxi2
        have hdef : riemannXi (2 : ℂ) = ((2 : ℂ) * ((2 : ℂ) - 1)) * completedRiemannZeta 2 := by unfold riemannXi; rw [completedRiemannZeta_eq]; ring
        have hcz := riemannZeta_def_of_ne_zero (s := (2 : ℂ)) (by norm_num)
        rw [hcz] at h2
        have hc0 : completedRiemannZeta 2 ≠ 0 := fun hc => h2 (by rw [hc, zero_div])
        have hmul : ((2 : ℂ) * ((2 : ℂ) - 1)) * completedRiemannZeta 2 ≠ 0 :=
          mul_ne_zero (by norm_num) hc0
        exact hmul (by rw [← hdef]; exact hxi2)
      have hall : ∀ z : ℂ, riemannXi z = 0 := fun z =>
        (differentiable_riemannXi.differentiableOn.analyticOnNhd isOpen_univ).eqOn_zero_of_preconnected_of_eventuallyEq_zero
          isPreconnected_univ (Set.mem_univ ρ.1) h0 (Set.mem_univ z)
      rcases hne0 with h | h <;> exact h (hall _)
    exact (ENat.natCast_toNat hne_top).symm
  obtain ⟨g, hg_an, hg_ne, hg_eq⟩ := (hζ_an.analyticOrderAt_eq_natCast (n := riemannXiZeroMult ρ)).mp hord_eq
  set m : ℕ := riemannXiZeroMult ρ
  refine ⟨-deriv g ρ.1 / g ρ.1, ?_⟩
  have hg_cont : ContinuousAt g ρ.1 := hg_an.continuousAt
  have hdg_cont : ContinuousAt (deriv g) ρ.1 := hg_an.deriv.continuousAt
  have hlim : Tendsto (fun s : ℂ => -deriv g s / g s) (𝓝[≠] ρ.1) (𝓝 (-deriv g ρ.1 / g ρ.1)) :=
    ((hdg_cont.neg.div hg_cont hg_ne).tendsto).mono_left nhdsWithin_le_nhds
  refine hlim.congr' ?_
  have hev_g_ne : ∀ᶠ s in 𝓝[≠] ρ.1, g s ≠ 0 :=
    (hg_cont.eventually_ne hg_ne).filter_mono nhdsWithin_le_nhds
  have hev_eq : ∀ᶠ s in 𝓝[≠] ρ.1, riemannZeta s = (s - ρ.1) ^ m * g s := by
    filter_upwards [hg_eq.filter_mono nhdsWithin_le_nhds] with s hs
    simpa [smul_eq_mul] using hs
  have hev_deriv : ∀ᶠ s in 𝓝[≠] ρ.1,
      deriv riemannZeta s = (m : ℂ) * (s - ρ.1) ^ (m - 1) * g s + (s - ρ.1) ^ m * deriv g s := by
    have hopen : ∀ᶠ s in 𝓝 ρ.1, riemannZeta =ᶠ[𝓝 s] fun z => (z - ρ.1) ^ m * g z := by
      filter_upwards [hg_eq.eventually_nhds] with s hs
      filter_upwards [hs] with z hz
      simpa [smul_eq_mul] using hz
    have hgd : ∀ᶠ s in 𝓝 ρ.1, DifferentiableAt ℂ g s :=
      hg_an.eventually_analyticAt.mono fun _ h => h.differentiableAt
    filter_upwards [hopen.filter_mono nhdsWithin_le_nhds, hgd.filter_mono nhdsWithin_le_nhds] with s hs hgs
    rw [hs.deriv_eq]
    have hpow : HasDerivAt (fun z : ℂ => (z - ρ.1) ^ m) ((m : ℂ) * (s - ρ.1) ^ (m - 1)) s := by
      have h1 : HasDerivAt (fun z : ℂ => z - ρ.1) 1 s := (hasDerivAt_id' s).sub_const ρ.1
      have hcomp := (hasDerivAt_pow m (s - ρ.1)).comp s h1
      simpa only [Function.comp_def, mul_one] using hcomp
    have hprod := hpow.mul hgs.hasDerivAt
    exact hprod.deriv
  filter_upwards [self_mem_nhdsWithin, hev_g_ne, hev_eq, hev_deriv] with s hs_ne hgs_ne hζs hdζs
  have hsub_ne : s - ρ.1 ≠ 0 := sub_ne_zero.mpr hs_ne
  have hm_pos : 1 ≤ m := riemannXiZeroMult_pos ρ
  have hpow_split : (s - ρ.1) ^ m = (s - ρ.1) * (s - ρ.1) ^ (m - 1) := by
    conv_lhs => rw [show m = (m - 1) + 1 by omega]
    rw [pow_succ, mul_comm]
  have hpow_ne : (s - ρ.1) ^ (m - 1) ≠ 0 := pow_ne_zero _ hsub_ne
  rw [hdζs, hζs, hpow_split]
  field_simp [hsub_ne, hpow_ne, hgs_ne]
  ring

/-! ### Part 2: Zero-Free Horizontal Lines `Im(s) = ±T'` -/

/-- **Zero-Free Horizontal Strip Bound on `-1 ≤ Re(s) ≤ 2`**:
    Upgrades `neg_riemannZeta_logDeriv_horizontal_strip_bound` so that `T' ∈ [T, T + 1]`
    avoids all zeros of `riemannZeta` on both `Im(s) = +T'` and `Im(s) = -T'`, with
    unconditional uniform bound `‖-ζ'(σ ± i T')/ζ(σ ± i T')‖ ≤ C * (log (132 * (T + 1)))^2`. -/
theorem neg_riemannZeta_logDeriv_horizontal_strip_zero_free :
    ∃ C : ℝ, 0 < C ∧ ∀ {T : ℝ}, 4 ≤ T →
      ∃ T' : ℝ, T ≤ T' ∧ T' ≤ T + 1 ∧ ∀ {σ : ℝ}, -1 ≤ σ → σ ≤ 2 →
        riemannZeta ((σ : ℂ) + Complex.I * (T' : ℂ)) ≠ 0 ∧
        riemannZeta ((σ : ℂ) + Complex.I * ((-T' : ℝ) : ℂ)) ≠ 0 ∧
        ‖-deriv riemannZeta ((σ : ℂ) + Complex.I * (T' : ℂ)) /
            riemannZeta ((σ : ℂ) + Complex.I * (T' : ℂ))‖ ≤
          C * (Real.log (132 * (T + 1))) ^ 2 ∧
        ‖-deriv riemannZeta ((σ : ℂ) + Complex.I * ((-T' : ℝ) : ℂ)) /
            riemannZeta ((σ : ℂ) + Complex.I * ((-T' : ℝ) : ℂ))‖ ≤
          C * (Real.log (132 * (T + 1))) ^ 2 := by
  rcases neg_riemannZeta_logDeriv_horizontal_strip_bound with ⟨C, hC, hstrip⟩
  refine ⟨C, hC, fun {T} hT => ?_⟩
  rcases hstrip hT with ⟨T', hTlo, hThi, hbd⟩
  set B : ℝ := C * (Real.log (132 * (T + 1))) ^ 2
  have hno_zero : ∀ (y : ℝ), (∀ {σ : ℝ}, -1 ≤ σ → σ ≤ 2 →
      riemannZeta ((σ : ℂ) + Complex.I * (y : ℂ)) ≠ 0 →
      ‖-deriv riemannZeta ((σ : ℂ) + Complex.I * (y : ℂ)) /
        riemannZeta ((σ : ℂ) + Complex.I * (y : ℂ))‖ ≤ B) →
      ∀ {σ : ℝ}, -1 ≤ σ → σ ≤ 2 → riemannZeta ((σ : ℂ) + Complex.I * (y : ℂ)) ≠ 0 := by
    intro y hy σ hlo hhi hzero
    set s₀ : ℂ := (σ : ℂ) + Complex.I * (y : ℂ)
    have hs₀_re : s₀.re = σ := by simp [s₀]
    have hnt := (riemannZeta_zero_in_strip_iff (by rwa [hs₀_re]) (by rwa [hs₀_re])).mp hzero
    let ρ : NontrivialZetaZero := ⟨s₀, hnt.1, hnt.2.1, hzero⟩
    rcases neg_logDeriv_riemannZeta_sub_zero_pole_tendsto ρ with ⟨c, hc⟩
    have hm1 : (1 : ℝ) ≤ (riemannXiZeroMult ρ : ℝ) := by exact_mod_cast riemannXiZeroMult_pos ρ
    -- Near `s₀`, `riemannZeta` has no other zeros and `‖-ζ'/ζ - (-m)/(s - s₀)‖ < ‖c‖ + 1`
    have hre_lt1 : σ < 1 := by simpa [hs₀_re] using hnt.2.1
    have hre_gt0 : 0 < σ := by simpa [hs₀_re] using hnt.1
    have hne1 : s₀ ≠ 1 := by
      intro h; have : s₀.re = 1 := by rw [h]; simp
      linarith
    have hζ_an : AnalyticAt ℂ riemannZeta s₀ := by
      have hdiff : DifferentiableOn ℂ riemannZeta {z : ℂ | z ≠ 1} := fun z hz =>
        (differentiableAt_riemannZeta hz).differentiableWithinAt
      exact hdiff.analyticAt (isOpen_ne.mem_nhds hne1)
    have hisol : ∀ᶠ s in 𝓝[≠] s₀, riemannZeta s ≠ 0 := by
      rcases hζ_an.eventually_eq_zero_or_eventually_ne_zero with h0 | hne
      · exfalso
        have htop : analyticOrderAt riemannZeta s₀ = ⊤ := analyticOrderAt_eq_top.mpr h0
        rw [← analyticOrderAt_riemannXi_eq_riemannZeta hnt.1 hnt.2.1] at htop
        have hxi0 : riemannXi =ᶠ[𝓝 s₀] 0 := analyticOrderAt_eq_top.mp htop
        have hall : ∀ z : ℂ, riemannXi z = 0 := fun z =>
          (differentiable_riemannXi.differentiableOn.analyticOnNhd isOpen_univ).eqOn_zero_of_preconnected_of_eventuallyEq_zero
            isPreconnected_univ (Set.mem_univ s₀) hxi0 (Set.mem_univ z)
        have h2 : riemannZeta 2 ≠ 0 := riemannZeta_ne_zero_of_one_le_re (by norm_num)
        have hdef : riemannXi (2 : ℂ) = ((2 : ℂ) * ((2 : ℂ) - 1)) * completedRiemannZeta 2 := by unfold riemannXi; rw [completedRiemannZeta_eq]; ring
        have hcz := riemannZeta_def_of_ne_zero (s := (2 : ℂ)) (by norm_num)
        rw [hcz] at h2
        have hc0 : completedRiemannZeta 2 ≠ 0 := fun hc => h2 (by rw [hc, zero_div])
        exact mul_ne_zero (by norm_num : ((2 : ℂ) * ((2 : ℂ) - 1)) ≠ 0) hc0 (by rw [← hdef]; exact hall 2)
      · exact hne
    have hball_close : ∀ᶠ s in 𝓝[≠] s₀,
        ‖(-deriv riemannZeta s / riemannZeta s) - (-(riemannXiZeroMult ρ : ℂ)) / (s - s₀)‖ < ‖c‖ + 1 := by
      have h1 : Tendsto (fun s => ‖(-deriv riemannZeta s / riemannZeta s) -
          (-(riemannXiZeroMult ρ : ℂ)) / (s - s₀)‖) (𝓝[≠] s₀) (𝓝 ‖c‖) := hc.norm
      exact h1.eventually (gt_mem_nhds (by linarith))
    have hboth := hisol.and hball_close
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hboth
    rcases hboth with ⟨r, hr_pos, hr_prop⟩
    set δ : ℝ := min (r / 2) (min (1 - σ) (1 / (|B| + ‖c‖ + 2)))
    have hδ_pos : 0 < δ := by
      refine lt_min (by positivity) (lt_min (by linarith) ?_)
      have : 0 < |B| + ‖c‖ + 2 := by positivity
      positivity
    have hδ_lt_r : δ < r := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have hδ_le_1 : δ ≤ 1 - σ := le_trans (min_le_right _ _) (min_le_left _ _)
    have hδ_le_inv : δ ≤ 1 / (|B| + ‖c‖ + 2) := le_trans (min_le_right _ _) (min_le_right _ _)
    set s : ℂ := ((σ + δ : ℝ) : ℂ) + Complex.I * (y : ℂ)
    have hs_sub : s - s₀ = (δ : ℂ) := by simp [s, s₀]
    have hs_dist : dist s s₀ < r := by
      rw [Complex.dist_eq, hs_sub, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδ_pos]
      exact hδ_lt_r
    have hs_ne : s ≠ s₀ := by
      intro h; rw [h, sub_self] at hs_sub
      exact (ne_of_gt hδ_pos) (Complex.ofReal_eq_zero.mp hs_sub.symm)
    rcases hr_prop hs_dist hs_ne with ⟨hζs_ne, hclose⟩
    have hbd_s : ‖-deriv riemannZeta s / riemannZeta s‖ ≤ B :=
      hy (by linarith) (by linarith) hζs_ne
    have hpole_norm : ‖(-(riemannXiZeroMult ρ : ℂ)) / (s - s₀)‖ = (riemannXiZeroMult ρ : ℝ) / δ := by
      rw [hs_sub, norm_div, norm_neg, Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hδ_pos]
    have hrev : ‖(-(riemannXiZeroMult ρ : ℂ)) / (s - s₀)‖ - ‖-deriv riemannZeta s / riemannZeta s‖ ≤
        ‖(-deriv riemannZeta s / riemannZeta s) - (-(riemannXiZeroMult ρ : ℂ)) / (s - s₀)‖ := by
      have := norm_sub_norm_le ((-(riemannXiZeroMult ρ : ℂ)) / (s - s₀)) (-deriv riemannZeta s / riemannZeta s)
      rwa [norm_sub_rev] at this
    have hinv_ge : |B| + ‖c‖ + 2 ≤ 1 / δ := by
      rw [le_div_iff₀ hδ_pos]
      have hpos_den : 0 < |B| + ‖c‖ + 2 := by positivity
      have := mul_le_mul_of_nonneg_left hδ_le_inv (le_of_lt hpos_den)
      rwa [mul_one_div_cancel (ne_of_gt hpos_den)] at this
    have hm_ge : 1 / δ ≤ (riemannXiZeroMult ρ : ℝ) / δ :=
      div_le_div_of_nonneg_right hm1 (le_of_lt hδ_pos)
    have hBle : B ≤ |B| := le_abs_self B
    linarith
  refine ⟨T', hTlo, hThi, fun {σ} hlo hhi => ?_⟩
  have hp : riemannZeta ((σ : ℂ) + Complex.I * (T' : ℂ)) ≠ 0 :=
    hno_zero T' (fun {u} hu1 hu2 hne => (hbd hu1 hu2).1 hne) hlo hhi
  have hm : riemannZeta ((σ : ℂ) + Complex.I * ((-T' : ℝ) : ℂ)) ≠ 0 :=
    hno_zero (-T') (fun {u} hu1 hu2 hne => (hbd hu1 hu2).2 hne) hlo hhi
  exact ⟨hp, hm, (hbd hlo hhi).1 hp, (hbd hlo hhi).2 hm⟩

/-! ### Part 3: Rectangle Cauchy Residue Theorem & Montgomery Explicit Formula -/

/-- **Rectangle Cauchy Residue Theorem for a Finite Set of Simple Poles**:
    If `P : Finset ℂ` lies strictly inside the open rectangle `(σ₁, σ₂) × (-R, R)` and
    `f s - ∑ s₀ ∈ P, r s₀ / (s - s₀)` is `DifferentiableOn` the closed rectangle
    `[σ₁, σ₂] × [-R, R]`, then the counterclockwise boundary integral of `f` equals
    `2 * π * I * ∑ s₀ ∈ P, r s₀`. -/
theorem meromorphic_rect_integral_eq_two_pi_I_sum_res
    {f : ℂ → ℂ} {σ₁ σ₂ R : ℝ} (_hσ : σ₁ < σ₂) (_hR : 0 < R)
    (P : Finset ℂ) (r : ℂ → ℂ)
    (hP : ∀ s₀ ∈ P, σ₁ < s₀.re ∧ s₀.re < σ₂ ∧ -R < s₀.im ∧ s₀.im < R)
    (hdiff : DifferentiableOn ℂ (fun s => f s - ∑ s₀ ∈ P, r s₀ / (s - s₀))
      (Set.uIcc σ₁ σ₂ ×ℂ Set.uIcc (-R) R)) :
    (∫ x in σ₁..σ₂, f ((x : ℂ) + ((-R : ℝ) : ℂ) * Complex.I)) -
      (∫ x in σ₁..σ₂, f ((x : ℂ) + (R : ℂ) * Complex.I)) +
      Complex.I * (∫ y in (-R)..R, f ((σ₂ : ℂ) + (y : ℂ) * Complex.I)) -
      Complex.I * (∫ y in (-R)..R, f ((σ₁ : ℂ) + (y : ℂ) * Complex.I)) =
      (2 * Real.pi * Complex.I : ℂ) * ∑ s₀ ∈ P, r s₀ := by
  let g : ℂ → ℂ := fun s => f s - ∑ s₀ ∈ P, r s₀ / (s - s₀)
  set z : ℂ := (σ₁ : ℂ) + ((-R : ℝ) : ℂ) * Complex.I
  set w : ℂ := (σ₂ : ℂ) + (R : ℂ) * Complex.I
  have hz_re : z.re = σ₁ := by simp [z]
  have hz_im : z.im = -R := by simp [z]
  have hw_re : w.re = σ₂ := by simp [w]
  have hw_im : w.im = R := by simp [w]
  have hrect_g :
      (∫ x in σ₁..σ₂, g ((x : ℂ) + ((-R : ℝ) : ℂ) * Complex.I)) -
      (∫ x in σ₁..σ₂, g ((x : ℂ) + (R : ℂ) * Complex.I)) +
      Complex.I * (∫ y in (-R)..R, g ((σ₂ : ℂ) + (y : ℂ) * Complex.I)) -
      Complex.I * (∫ y in (-R)..R, g ((σ₁ : ℂ) + (y : ℂ) * Complex.I)) = 0 := by
    have hc := Complex.integral_boundary_rect_eq_zero_of_differentiableOn g z w
      (by simpa only [hz_re, hz_im, hw_re, hw_im] using hdiff)
    simpa only [hz_re, hz_im, hw_re, hw_im, smul_eq_mul] using hc
  -- Continuity of `g` and each `r s₀ / (s - s₀)` on the boundary gives interval integrability:
  have hg_cont : ContinuousOn g (Set.uIcc σ₁ σ₂ ×ℂ Set.uIcc (-R) R) := hdiff.continuousOn
  have hmem_bot : ∀ x ∈ Set.uIcc σ₁ σ₂, ((x : ℂ) + ((-R : ℝ) : ℂ) * Complex.I) ∈
      Set.uIcc σ₁ σ₂ ×ℂ Set.uIcc (-R) R := fun x hx => ⟨by simpa using hx, by simp [Set.left_mem_uIcc]⟩
  have hmem_top : ∀ x ∈ Set.uIcc σ₁ σ₂, ((x : ℂ) + (R : ℂ) * Complex.I) ∈
      Set.uIcc σ₁ σ₂ ×ℂ Set.uIcc (-R) R := fun x hx => ⟨by simpa using hx, by simp [Set.right_mem_uIcc]⟩
  have hmem_right : ∀ y ∈ Set.uIcc (-R) R, ((σ₂ : ℂ) + (y : ℂ) * Complex.I) ∈
      Set.uIcc σ₁ σ₂ ×ℂ Set.uIcc (-R) R := fun y hy => ⟨by simp [Set.right_mem_uIcc], by simpa using hy⟩
  have hmem_left : ∀ y ∈ Set.uIcc (-R) R, ((σ₁ : ℂ) + (y : ℂ) * Complex.I) ∈
      Set.uIcc σ₁ σ₂ ×ℂ Set.uIcc (-R) R := fun y hy => ⟨by simp [Set.left_mem_uIcc], by simpa using hy⟩
  have hg_bot : IntervalIntegrable (fun x : ℝ => g ((x : ℂ) + ((-R : ℝ) : ℂ) * Complex.I)) volume σ₁ σ₂ :=
    (hg_cont.comp (Complex.continuous_ofReal.add continuous_const).continuousOn hmem_bot).intervalIntegrable
  have hg_top : IntervalIntegrable (fun x : ℝ => g ((x : ℂ) + (R : ℂ) * Complex.I)) volume σ₁ σ₂ :=
    (hg_cont.comp (Complex.continuous_ofReal.add continuous_const).continuousOn hmem_top).intervalIntegrable
  have hg_right : IntervalIntegrable (fun y : ℝ => g ((σ₂ : ℂ) + (y : ℂ) * Complex.I)) volume (-R) R :=
    (hg_cont.comp (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousOn
      hmem_right).intervalIntegrable
  have hg_left : IntervalIntegrable (fun y : ℝ => g ((σ₁ : ℂ) + (y : ℂ) * Complex.I)) volume (-R) R :=
    (hg_cont.comp (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousOn
      hmem_left).intervalIntegrable
  -- Interval integrability of each pole term `r s₀ / (s - s₀)` on the 4 boundary segments:
  have hpole_bot : ∀ s₀ ∈ P, IntervalIntegrable
      (fun x : ℝ => r s₀ / (((x : ℂ) + ((-R : ℝ) : ℂ) * Complex.I) - s₀)) volume σ₁ σ₂ := by
    intro s₀ hs₀
    refine (Continuous.div continuous_const
      ((Complex.continuous_ofReal.add continuous_const).sub continuous_const) fun x h0 => ?_).intervalIntegrable _ _
    dsimp only [Pi.sub_apply, Pi.add_apply, Pi.mul_apply] at h0
    have him : (((x : ℂ) + ((-R : ℝ) : ℂ) * Complex.I) - s₀).im = -R - s₀.im := by simp
    rw [h0] at him; simp at him; linarith [(hP s₀ hs₀).2.2.1]
  have hpole_top : ∀ s₀ ∈ P, IntervalIntegrable
      (fun x : ℝ => r s₀ / (((x : ℂ) + (R : ℂ) * Complex.I) - s₀)) volume σ₁ σ₂ := by
    intro s₀ hs₀
    refine (Continuous.div continuous_const
      ((Complex.continuous_ofReal.add continuous_const).sub continuous_const) fun x h0 => ?_).intervalIntegrable _ _
    dsimp only [Pi.sub_apply, Pi.add_apply, Pi.mul_apply] at h0
    have him : (((x : ℂ) + (R : ℂ) * Complex.I) - s₀).im = R - s₀.im := by simp
    rw [h0] at him; simp at him; linarith [(hP s₀ hs₀).2.2.2]
  have hpole_right : ∀ s₀ ∈ P, IntervalIntegrable
      (fun y : ℝ => r s₀ / (((σ₂ : ℂ) + (y : ℂ) * Complex.I) - s₀)) volume (-R) R := by
    intro s₀ hs₀
    refine (Continuous.div continuous_const
      ((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).sub continuous_const) fun y h0 => ?_).intervalIntegrable _ _
    dsimp only [Pi.sub_apply, Pi.add_apply, Pi.mul_apply] at h0
    have hre : (((σ₂ : ℂ) + (y : ℂ) * Complex.I) - s₀).re = σ₂ - s₀.re := by simp
    rw [h0] at hre; simp at hre; linarith [(hP s₀ hs₀).2.1]
  have hpole_left : ∀ s₀ ∈ P, IntervalIntegrable
      (fun y : ℝ => r s₀ / (((σ₁ : ℂ) + (y : ℂ) * Complex.I) - s₀)) volume (-R) R := by
    intro s₀ hs₀
    refine (Continuous.div continuous_const
      ((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).sub continuous_const) fun y h0 => ?_).intervalIntegrable _ _
    dsimp only [Pi.sub_apply, Pi.add_apply, Pi.mul_apply] at h0
    have hre : (((σ₁ : ℂ) + (y : ℂ) * Complex.I) - s₀).re = σ₁ - s₀.re := by simp
    rw [h0] at hre; simp at hre; linarith [(hP s₀ hs₀).1]
  -- Write `f = g + ∑ s₀ ∈ P, r s₀ / (s - s₀)` on each side and use `integral_boundary_rect_inv_sub_eq_two_pi_I`:
  have hf_eq : ∀ s : ℂ, f s = g s + ∑ s₀ ∈ P, r s₀ / (s - s₀) := fun s => by simp [g]
  have hsplit : ∀ (a b : ℝ) (γ : ℝ → ℂ),
      IntervalIntegrable (fun t => g (γ t)) volume a b →
      (∀ s₀ ∈ P, IntervalIntegrable (fun t => r s₀ / (γ t - s₀)) volume a b) →
      (∫ t in a..b, f (γ t)) =
        (∫ t in a..b, g (γ t)) + ∑ s₀ ∈ P, r s₀ * ∫ t in a..b, (γ t - s₀)⁻¹ := by
    intro a b γ hgi hpi
    have hsum_both : ∀ Q : Finset ℂ,
        (∀ s₀ ∈ Q, IntervalIntegrable (fun t => r s₀ / (γ t - s₀)) volume a b) →
        IntervalIntegrable (fun t => ∑ s₀ ∈ Q, r s₀ / (γ t - s₀)) volume a b ∧
        (∫ t in a..b, ∑ s₀ ∈ Q, r s₀ / (γ t - s₀)) = ∑ s₀ ∈ Q, ∫ t in a..b, r s₀ / (γ t - s₀) := by
      intro Q
      induction Q using Finset.induction_on with
      | empty => intro _; simp [intervalIntegrable_const]
      | insert q Q' hq ih =>
        intro hQ
        have hq_i := hQ q (Finset.mem_insert_self q Q')
        have hQ'_i := ih fun s₀ hs₀ => hQ s₀ (Finset.mem_insert_of_mem hs₀)
        simp_rw [Finset.sum_insert hq]
        exact ⟨hq_i.add hQ'_i.1, by rw [intervalIntegral.integral_add hq_i hQ'_i.1, hQ'_i.2]⟩
    have hf_fun : (fun t => f (γ t)) = fun t => g (γ t) + ∑ s₀ ∈ P, r s₀ / (γ t - s₀) := by
      ext t; exact hf_eq (γ t)
    rw [hf_fun, intervalIntegral.integral_add hgi (hsum_both P hpi).1, (hsum_both P hpi).2]
    congr 1; refine Finset.sum_congr rfl fun s₀ _ => ?_
    simp_rw [div_eq_mul_inv]; exact intervalIntegral.integral_const_mul _ _
  have hbot_eq := hsplit σ₁ σ₂ (fun x => (x : ℂ) + ((-R : ℝ) : ℂ) * Complex.I) hg_bot hpole_bot
  have htop_eq := hsplit σ₁ σ₂ (fun x => (x : ℂ) + (R : ℂ) * Complex.I) hg_top hpole_top
  have hright_eq := hsplit (-R) R (fun y => (σ₂ : ℂ) + (y : ℂ) * Complex.I) hg_right hpole_right
  have hleft_eq := hsplit (-R) R (fun y => (σ₁ : ℂ) + (y : ℂ) * Complex.I) hg_left hpole_left
  rw [hbot_eq, htop_eq, hright_eq, hleft_eq]
  have hpole_sum : ∀ s₀ ∈ P,
      r s₀ * (∫ x in σ₁..σ₂, (((x : ℂ) + ((-R : ℝ) : ℂ) * Complex.I) - s₀)⁻¹) -
      r s₀ * (∫ x in σ₁..σ₂, (((x : ℂ) + (R : ℂ) * Complex.I) - s₀)⁻¹) +
      Complex.I * (r s₀ * (∫ y in (-R)..R, (((σ₂ : ℂ) + (y : ℂ) * Complex.I) - s₀)⁻¹)) -
      Complex.I * (r s₀ * (∫ y in (-R)..R, (((σ₁ : ℂ) + (y : ℂ) * Complex.I) - s₀)⁻¹)) =
      (2 * Real.pi * Complex.I : ℂ) * r s₀ := by
    intro s₀ hs₀
    rcases hP s₀ hs₀ with ⟨hx0, hx1, hy0, hy1⟩
    have hinv := integral_boundary_rect_inv_sub_eq_two_pi_I hx0 hx1 hy0 hy1
    have hrew : (∫ x in σ₁..σ₂, (((x : ℂ) + ((-R : ℝ) : ℂ) * Complex.I) - s₀)⁻¹) -
        (∫ x in σ₁..σ₂, (((x : ℂ) + (R : ℂ) * Complex.I) - s₀)⁻¹) +
        Complex.I * (∫ y in (-R)..R, (((σ₂ : ℂ) + (y : ℂ) * Complex.I) - s₀)⁻¹) -
        Complex.I * (∫ y in (-R)..R, (((σ₁ : ℂ) + (y : ℂ) * Complex.I) - s₀)⁻¹) =
        2 * Real.pi * Complex.I := by
      simpa only [one_div, smul_eq_mul] using hinv
    calc _ = r s₀ * ((∫ x in σ₁..σ₂, (((x : ℂ) + ((-R : ℝ) : ℂ) * Complex.I) - s₀)⁻¹) -
              (∫ x in σ₁..σ₂, (((x : ℂ) + (R : ℂ) * Complex.I) - s₀)⁻¹) +
              Complex.I * (∫ y in (-R)..R, (((σ₂ : ℂ) + (y : ℂ) * Complex.I) - s₀)⁻¹) -
              Complex.I * (∫ y in (-R)..R, (((σ₁ : ℂ) + (y : ℂ) * Complex.I) - s₀)⁻¹)) := by ring
      _ = r s₀ * (2 * Real.pi * Complex.I) := by rw [hrew]
      _ = (2 * Real.pi * Complex.I : ℂ) * r s₀ := by ring
  have hcomb :
      (∑ s₀ ∈ P, r s₀ * ∫ x in σ₁..σ₂, (((x : ℂ) + ((-R : ℝ) : ℂ) * Complex.I) - s₀)⁻¹) -
      (∑ s₀ ∈ P, r s₀ * ∫ x in σ₁..σ₂, (((x : ℂ) + (R : ℂ) * Complex.I) - s₀)⁻¹) +
      Complex.I * (∑ s₀ ∈ P, r s₀ * ∫ y in (-R)..R, (((σ₂ : ℂ) + (y : ℂ) * Complex.I) - s₀)⁻¹) -
      Complex.I * (∑ s₀ ∈ P, r s₀ * ∫ y in (-R)..R, (((σ₁ : ℂ) + (y : ℂ) * Complex.I) - s₀)⁻¹) =
      (2 * Real.pi * Complex.I : ℂ) * ∑ s₀ ∈ P, r s₀ := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl hpole_sum
  calc _ = ((∫ x in σ₁..σ₂, g ((x : ℂ) + ((-R : ℝ) : ℂ) * Complex.I)) -
            (∫ x in σ₁..σ₂, g ((x : ℂ) + (R : ℂ) * Complex.I)) +
            Complex.I * (∫ y in (-R)..R, g ((σ₂ : ℂ) + (y : ℂ) * Complex.I)) -
            Complex.I * (∫ y in (-R)..R, g ((σ₁ : ℂ) + (y : ℂ) * Complex.I))) +
           ((∑ s₀ ∈ P, r s₀ * ∫ x in σ₁..σ₂, (((x : ℂ) + ((-R : ℝ) : ℂ) * Complex.I) - s₀)⁻¹) -
            (∑ s₀ ∈ P, r s₀ * ∫ x in σ₁..σ₂, (((x : ℂ) + (R : ℂ) * Complex.I) - s₀)⁻¹) +
            Complex.I * (∑ s₀ ∈ P, r s₀ * ∫ y in (-R)..R, (((σ₂ : ℂ) + (y : ℂ) * Complex.I) - s₀)⁻¹) -
            Complex.I * (∑ s₀ ∈ P, r s₀ * ∫ y in (-R)..R, (((σ₁ : ℂ) + (y : ℂ) * Complex.I) - s₀)⁻¹)) := by ring
    _ = 0 + (2 * Real.pi * Complex.I : ℂ) * ∑ s₀ ∈ P, r s₀ := by rw [hrect_g, hcomb]
    _ = (2 * Real.pi * Complex.I : ℂ) * ∑ s₀ ∈ P, r s₀ := zero_add _

/-- **Summability of Montgomery's Zero Sum**:
    For every `x ≥ 1` and `t : ℝ`, the infinite series over all nontrivial zeros `ρ` of `riemannZeta`
    weighted by multiplicity `riemannXiZeroMult ρ` converges absolutely. -/
theorem montgomery_zero_sum_summable {x : ℝ} (hx : 1 ≤ x) (t : ℝ) :
    Summable (fun ρ : NontrivialZetaZero =>
      (riemannXiZeroMult ρ : ℂ) * ((x : ℂ) ^ (ρ.1 - (1 / 2 : ℂ))) * montgomeryKernel t ρ.1) := by
  have hx_pos : 0 < x := by linarith
  -- Compare with `summable_nontrivialZetaZerosMult_inv_norm_sq` via finite exceptional set `‖ρ‖ ≤ 2|t| + 4`:
  have hsum_mult : Summable (fun ρ : NontrivialZetaZero => (riemannXiZeroMult ρ : ℝ) / ‖ρ.1‖ ^ 2) := by
    have hbase := summable_nontrivialZetaZerosMult_inv_norm_sq
    refine summable_of_sum_le (fun _ => by positivity) (c := ∑' p : NontrivialZetaZeroMult, (‖p.1.1‖ ^ 2)⁻¹) fun s => ?_
    classical
    have hrew : ∑ ρ ∈ s, (riemannXiZeroMult ρ : ℝ) / ‖ρ.1‖ ^ 2 =
        ∑ p ∈ s.sigma (fun ρ => (Finset.univ : Finset (Fin (riemannXiZeroMult ρ)))), (‖p.1.1‖ ^ 2)⁻¹ := by
      rw [Finset.sum_sigma]
      refine Finset.sum_congr rfl fun ρ _ => ?_
      simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, div_eq_mul_inv]
    rw [hrew]
    exact hbase.sum_le_tsum _ (fun _ _ => by positivity)
  -- Pointwise bound for `‖ρ.1‖ > 2 * |t| + 4`:
  set B : ℝ := 4 * |t| + 4
  have hfin : {ρ : NontrivialZetaZero | ‖ρ.1‖ ≤ B}.Finite := by
    have hfm := finite_nontrivialZetaZerosMult_norm_le B
    have himg : {ρ : NontrivialZetaZero | ‖ρ.1‖ ≤ B} ⊆ Sigma.fst '' {p : NontrivialZetaZeroMult | ‖p.1.1‖ ≤ B} := by
      intro ρ hρ
      exact ⟨⟨ρ, ⟨0, riemannXiZeroMult_pos ρ⟩⟩, hρ, rfl⟩
    exact (hfm.image Sigma.fst).subset himg
  have hdom : Summable (fun ρ : NontrivialZetaZero =>
      (32 * Real.sqrt x) * ((riemannXiZeroMult ρ : ℝ) / ‖ρ.1‖ ^ 2)) :=
    hsum_mult.mul_left _
  refine hdom.of_norm_bounded_eventually ?_
  rw [Filter.eventually_cofinite]
  refine hfin.subset fun ρ hρ => ?_
  by_contra hgt
  have hgt : B < ‖ρ.1‖ := lt_of_not_ge hgt
  apply hρ
  rw [norm_mul, norm_mul, Complex.norm_natCast]
  have hx_le : ‖(x : ℂ) ^ (ρ.1 - (1 / 2 : ℂ))‖ ≤ Real.sqrt x := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hx_pos, Real.sqrt_eq_rpow]
    have hre_le : (ρ.1 - (1 / 2 : ℂ)).re ≤ (1 / 2 : ℝ) := by
      simp only [Complex.sub_re, Complex.div_ofNat_re, Complex.one_re]; norm_num
      linarith [ρ.2.2.1]
    exact Real.rpow_le_rpow_of_exponent_le hx hre_le
  have hker_le : ‖montgomeryKernel t ρ.1‖ ≤ 32 / ‖ρ.1‖ ^ 2 := by
    unfold montgomeryKernel
    rw [norm_div, norm_mul, Complex.norm_ofNat]
    have hre_abs : |ρ.1.re| ≤ 1 := by
      rw [abs_of_pos ρ.2.1]; exact le_of_lt ρ.2.2.1
    have him_ge : |ρ.1.im| ≥ ‖ρ.1‖ / 2 := by
      have hsq : ‖ρ.1‖ ^ 2 = ρ.1.re ^ 2 + ρ.1.im ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; ring
      have hB4 : 4 ≤ ‖ρ.1‖ := by linarith [abs_nonneg t]
      have hre_sq : ρ.1.re ^ 2 ≤ 1 := by nlinarith [sq_abs ρ.1.re, abs_nonneg ρ.1.re]
      nlinarith [sq_abs ρ.1.im, abs_nonneg ρ.1.im]
    have hdiff_ge : |ρ.1.im - t| ≥ ‖ρ.1‖ / 4 := by
      have h1 : |ρ.1.im| - |t| ≤ |ρ.1.im - t| := by
        have := abs_sub_abs_le_abs_sub ρ.1.im t; linarith
      have h2 : |t| ≤ ‖ρ.1‖ / 4 := by linarith
      linarith
    have hd1 : ‖(3 / 2 : ℂ) + Complex.I * (t : ℂ) - ρ.1‖ ≥ ‖ρ.1‖ / 4 := by
      have him : ((3 / 2 : ℂ) + Complex.I * (t : ℂ) - ρ.1).im = t - ρ.1.im := by simp
      calc ‖ρ.1‖ / 4 ≤ |ρ.1.im - t| := hdiff_ge
        _ = |t - ρ.1.im| := abs_sub_comm _ _
        _ = |((3 / 2 : ℂ) + Complex.I * (t : ℂ) - ρ.1).im| := by rw [him]
        _ ≤ ‖(3 / 2 : ℂ) + Complex.I * (t : ℂ) - ρ.1‖ := Complex.abs_im_le_norm _
    have hd2 : ‖ρ.1 + (1 / 2 : ℂ) - Complex.I * (t : ℂ)‖ ≥ ‖ρ.1‖ / 4 := by
      have him : (ρ.1 + (1 / 2 : ℂ) - Complex.I * (t : ℂ)).im = ρ.1.im - t := by simp
      calc ‖ρ.1‖ / 4 ≤ |ρ.1.im - t| := hdiff_ge
        _ = |(ρ.1 + (1 / 2 : ℂ) - Complex.I * (t : ℂ)).im| := by rw [him]
        _ ≤ ‖ρ.1 + (1 / 2 : ℂ) - Complex.I * (t : ℂ)‖ := Complex.abs_im_le_norm _
    have hρ_pos : 0 < ‖ρ.1‖ := by linarith [abs_nonneg t]
    have hprod_ge : ‖ρ.1‖ ^ 2 / 16 ≤
        ‖(3 / 2 : ℂ) + Complex.I * (t : ℂ) - ρ.1‖ * ‖ρ.1 + (1 / 2 : ℂ) - Complex.I * (t : ℂ)‖ := by
      have := mul_le_mul hd1 hd2 (by positivity) (le_trans (by positivity) hd1)
      linarith
    have hdiv := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 2) (by positivity) hprod_ge
    calc 2 / (‖(3 / 2 : ℂ) + Complex.I * (t : ℂ) - ρ.1‖ * ‖ρ.1 + (1 / 2 : ℂ) - Complex.I * (t : ℂ)‖)
        ≤ 2 / (‖ρ.1‖ ^ 2 / 16) := hdiv
      _ = 32 / ‖ρ.1‖ ^ 2 := by ring
  have h1 := mul_le_mul_of_nonneg_left hx_le (Nat.cast_nonneg (riemannXiZeroMult ρ))
  have h2 := mul_le_mul h1 hker_le (norm_nonneg _) (by positivity)
  calc _ ≤ (riemannXiZeroMult ρ : ℝ) * Real.sqrt x * (32 / ‖ρ.1‖ ^ 2) := h2
    _ = 32 * Real.sqrt x * ((riemannXiZeroMult ρ : ℝ) / ‖ρ.1‖ ^ 2) := by ring

/-- Helper: Removable-singularity differentiability at a single simple pole `s₀`.
    If `f` is differentiable on a punctured neighborhood of `s₀` and `f(s) - r/(s - s₀)` has a
    finite limit `c` as `s → s₀` (`s ≠ s₀`), then updating `f s - r/(s - s₀)` at `s₀` to `c`
    yields a function differentiable at `s₀`. -/
private lemma differentiableAt_sub_pole_update {f : ℂ → ℂ} {s₀ r c : ℂ}
    (hf_diff : ∀ᶠ s in 𝓝[≠] s₀, DifferentiableAt ℂ f s)
    (htend : Tendsto (fun s => f s - r / (s - s₀)) (𝓝[≠] s₀) (𝓝 c)) :
    DifferentiableAt ℂ (Function.update (fun s => f s - r / (s - s₀)) s₀ c) s₀ := by
  have hdiff_punct : ∀ᶠ s in 𝓝[≠] s₀,
      DifferentiableAt ℂ (fun z => f z - r / (z - s₀)) s := by
    filter_upwards [hf_diff, self_mem_nhdsWithin] with s hfs hs_ne
    exact hfs.sub (differentiableAt_const r |>.div ((differentiableAt_id).sub_const s₀) (sub_ne_zero.mpr hs_ne))
  have hdiff_upd : ∀ᶠ s in 𝓝[≠] s₀,
      DifferentiableAt ℂ (Function.update (fun z => f z - r / (z - s₀)) s₀ c) s := by
    filter_upwards [hdiff_punct, self_mem_nhdsWithin] with s hs hs_ne
    have hev : Function.update (fun z => f z - r / (z - s₀)) s₀ c =ᶠ[𝓝 s] fun z => f z - r / (z - s₀) := by
      filter_upwards [isOpen_ne.mem_nhds hs_ne] with z hz
      exact Function.update_of_ne hz _ _
    exact hs.congr_of_eventuallyEq hev
  have hcont : ContinuousAt (Function.update (fun z => f z - r / (z - s₀)) s₀ c) s₀ :=
    continuousAt_update_same.mpr htend
  rw [eventually_nhdsWithin_iff] at hdiff_upd
  rcases eventually_nhds_iff.mp hdiff_upd with ⟨U, hU_sub, hU_open, hs₀U⟩
  have hdiff_compl : DifferentiableOn ℂ (Function.update (fun z => f z - r / (z - s₀)) s₀ c) (U \ {s₀}) :=
    fun s hs => (hU_sub s hs.1 hs.2).differentiableWithinAt
  have hdiff_U : DifferentiableOn ℂ (Function.update (fun z => f z - r / (z - s₀)) s₀ c) U :=
    (Complex.differentiableOn_compl_singleton_and_continuousAt_iff (hU_open.mem_nhds hs₀U)).mp
      ⟨hdiff_compl, hcont⟩
  exact hdiff_U.differentiableAt (hU_open.mem_nhds hs₀U)

/-! ### Part 4: Montgomery's Unconditional & RH Explicit Formula -/

/-- Helper: If `f(s) - r/(s - s₀) → c` as `s → s₀` (`s ≠ s₀`) and `h` is differentiable at `s₀`,
    then `f(s) * h(s) - (r * h(s₀)) / (s - s₀) → c * h(s₀) + r * deriv h s₀`. -/
private lemma tendsto_mul_sub_pole {f h : ℂ → ℂ} {s₀ r c : ℂ}
    (hf : Tendsto (fun s => f s - r / (s - s₀)) (𝓝[≠] s₀) (𝓝 c))
    (hh : DifferentiableAt ℂ h s₀) :
    Tendsto (fun s => f s * h s - (r * h s₀) / (s - s₀)) (𝓝[≠] s₀)
      (𝓝 (c * h s₀ + r * deriv h s₀)) := by
  have hh_cont : Tendsto h (𝓝[≠] s₀) (𝓝 (h s₀)) :=
    hh.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hh_slope : Tendsto (fun s => (h s - h s₀) / (s - s₀)) (𝓝[≠] s₀) (𝓝 (deriv h s₀)) := by
    have hd := (hasDerivAt_iff_tendsto_slope.mp hh.hasDerivAt)
    exact hd.congr fun s => by simp [slope_def_field, div_eq_inv_mul]
  have hcomb : Tendsto (fun s => (f s - r / (s - s₀)) * h s + r * ((h s - h s₀) / (s - s₀)))
      (𝓝[≠] s₀) (𝓝 (c * h s₀ + r * deriv h s₀)) :=
    (hf.mul hh_cont).add (hh_slope.const_mul r)
  refine hcomb.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hsub : s - s₀ ≠ 0 := sub_ne_zero.mpr hs
  field_simp [hsub]
  ring

/-- Helper: If `g` is differentiable at every point of `K \ P` and at each `s₀ ∈ P` has a finite
    punctured limit `c s₀`, then the updated function `g'` agreeing with `g` outside `P` and
    taking value `c s₀` at `s₀ ∈ P` is `DifferentiableOn` `K`. -/
private lemma exists_differentiableOn_update_finset {f : ℂ → ℂ} {K : Set ℂ}
    (P : Finset ℂ) (r : ℂ → ℂ)
    (hf_diff : ∀ s ∈ K, s ∉ P → DifferentiableAt ℂ f s)
    (hP_lim : ∀ s₀ ∈ P, ∃ c : ℂ, Tendsto (fun s => f s - r s₀ / (s - s₀)) (𝓝[≠] s₀) (𝓝 c))
    (hP_punct : ∀ s₀ ∈ P, ∀ᶠ s in 𝓝[≠] s₀, DifferentiableAt ℂ f s) :
    ∃ g : ℂ → ℂ, (∀ s, s ∉ P → g s = f s - ∑ s₀ ∈ P, r s₀ / (s - s₀)) ∧
      DifferentiableOn ℂ g K := by
  classical
  choose c hc using hP_lim
  let g : ℂ → ℂ := fun s =>
    if h : s ∈ P then
      c s h - ∑ s₁ ∈ P.erase s, r s₁ / (s - s₁)
    else
      f s - ∑ s₁ ∈ P, r s₁ / (s - s₁)
  refine ⟨g, fun s hs => by simp [g, hs], fun s hs => ?_⟩
  by_cases hsP : s ∈ P
  · -- At `s ∈ P`, `g` equals the removable-singularity update of `(f z - r s / (z - s)) - ∑_{s₁ ∈ P.erase s} r s₁ / (z - s₁)`:
    let tail : ℂ → ℂ := fun z => ∑ s₁ ∈ P.erase s, r s₁ / (z - s₁)
    have htail_diff : DifferentiableAt ℂ tail s := by
      have hterm : ∀ s₁ ∈ P.erase s, DifferentiableAt ℂ (fun z : ℂ => r s₁ / (z - s₁)) s := by
        intro s₁ hs₁
        have hne : s - s₁ ≠ 0 := sub_ne_zero.mpr (Finset.ne_of_mem_erase hs₁).symm
        exact (differentiableAt_const (r s₁)).div ((differentiableAt_id).sub_const s₁) hne
      have : ∀ Q : Finset ℂ, (∀ s₁ ∈ Q, DifferentiableAt ℂ (fun z : ℂ => r s₁ / (z - s₁)) s) →
          DifferentiableAt ℂ (fun z : ℂ => ∑ s₁ ∈ Q, r s₁ / (z - s₁)) s := by
        intro Q
        induction Q using Finset.induction_on with
        | empty => intro _; simp
        | insert q Q' hq ih =>
          intro hQ
          have hq_d := hQ q (Finset.mem_insert_self q Q')
          have hQ'_d := ih fun s₁ hs₁ => hQ s₁ (Finset.mem_insert_of_mem hs₁)
          have heq : (fun z : ℂ => ∑ s₁ ∈ insert q Q', r s₁ / (z - s₁)) =
              fun z : ℂ => r q / (z - q) + ∑ s₁ ∈ Q', r s₁ / (z - s₁) := by ext z; exact Finset.sum_insert hq
          rw [heq]; exact hq_d.add hQ'_d
      exact this (P.erase s) hterm
    have hupd_diff : DifferentiableAt ℂ
        (Function.update (fun z => f z - r s / (z - s)) s (c s hsP)) s :=
      differentiableAt_sub_pole_update (hP_punct s hsP) (hc s hsP)
    have hcomb_diff : DifferentiableAt ℂ
        (fun z => Function.update (fun w => f w - r s / (w - s)) s (c s hsP) z - tail z) s :=
      hupd_diff.sub htail_diff
    -- `g` agrees with this differentiable function on a neighborhood of `s` avoiding `P.erase s`:
    have hev : g =ᶠ[𝓝 s] fun z => Function.update (fun w => f w - r s / (w - s)) s (c s hsP) z - tail z := by
      have hopen : IsOpen ((P.erase s : Set ℂ)ᶜ) := (Finset.finite_toSet _).isClosed.isOpen_compl
      have hmem : s ∈ ((P.erase s : Set ℂ)ᶜ) := by simp
      filter_upwards [hopen.mem_nhds hmem] with z hz
      by_cases hzs : z = s
      · subst hzs; simp [g, hsP, tail]
      · have hzP : z ∉ P := by
          intro hzp
          exact hz (Finset.mem_erase.mpr ⟨hzs, hzp⟩)
        simp only [g, hzP, ↓reduceDIte, Function.update_of_ne hzs, tail]
        have hsum_split : ∑ s₁ ∈ P, r s₁ / (z - s₁) =
            r s / (z - s) + ∑ s₁ ∈ P.erase s, r s₁ / (z - s₁) :=
          (Finset.add_sum_erase P (fun s₁ => r s₁ / (z - s₁)) hsP).symm
        rw [hsum_split]; ring
    exact (hcomb_diff.congr_of_eventuallyEq hev).differentiableWithinAt
  · -- Outside `P`, `g` agrees with `f z - ∑ s₁ ∈ P, r s₁ / (z - s₁)` on a neighborhood of `s`:
    have hopen : IsOpen ((P : Set ℂ)ᶜ) := (Finset.finite_toSet _).isClosed.isOpen_compl
    have hev : g =ᶠ[𝓝 s] fun z => f z - ∑ s₁ ∈ P, r s₁ / (z - s₁) := by
      filter_upwards [hopen.mem_nhds (show s ∈ (P : Set ℂ)ᶜ from hsP)] with z hz
      have hz' : z ∉ P := hz
      simp [g, hz']
    have hsum_diff : DifferentiableAt ℂ (fun z : ℂ => ∑ s₁ ∈ P, r s₁ / (z - s₁)) s := by
      have hterm : ∀ s₁ ∈ P, DifferentiableAt ℂ (fun z : ℂ => r s₁ / (z - s₁)) s := by
        intro s₁ hs₁
        have hne : s - s₁ ≠ 0 := sub_ne_zero.mpr (fun h => hsP (h ▸ hs₁))
        exact (differentiableAt_const (r s₁)).div ((differentiableAt_id).sub_const s₁) hne
      have : ∀ Q : Finset ℂ, (∀ s₁ ∈ Q, DifferentiableAt ℂ (fun z : ℂ => r s₁ / (z - s₁)) s) →
          DifferentiableAt ℂ (fun z : ℂ => ∑ s₁ ∈ Q, r s₁ / (z - s₁)) s := by
        intro Q
        induction Q using Finset.induction_on with
        | empty => intro _; simp
        | insert q Q' hq ih =>
          intro hQ
          have hq_d := hQ q (Finset.mem_insert_self q Q')
          have hQ'_d := ih fun s₁ hs₁ => hQ s₁ (Finset.mem_insert_of_mem hs₁)
          have heq : (fun z : ℂ => ∑ s₁ ∈ insert q Q', r s₁ / (z - s₁)) =
              fun z : ℂ => r q / (z - q) + ∑ s₁ ∈ Q', r s₁ / (z - s₁) := by ext z; exact Finset.sum_insert hq
          rw [heq]; exact hq_d.add hQ'_d
      exact this P hterm
    exact (((hf_diff s hs hsP).sub hsum_diff).congr_of_eventuallyEq hev).differentiableWithinAt

/-- Helper: `(Real.log (132 * ((k : ℝ) + 1))) ^ 2 / ((k : ℝ) - |t| - 1) ^ 2 → 0` as `k → ∞`. -/
private lemma tendsto_log_sq_div_sq_zero (t : ℝ) :
    Tendsto (fun k : ℕ => (Real.log (132 * ((k : ℝ) + 1))) ^ 2 / (((k : ℝ) - |t|) ^ 2 - 1))
      atTop (𝓝 0) := by
  have h1 : Tendsto (fun k : ℕ => (Real.log (132 * ((k : ℝ) + 1))) / ((k : ℝ) + 1) ^ (1 / 4 : ℝ))
      atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun k : ℕ => 16 * (132 : ℝ) ^ (1 / 8 : ℝ) / ((k : ℝ) + 1) ^ (1 / 8 : ℝ)) ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop 1] with k _hk
      have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      have hu : (1 : ℝ) ≤ 132 * ((k : ℝ) + 1) := by linarith
      have hlog_nn : 0 ≤ Real.log (132 * ((k : ℝ) + 1)) := Real.log_nonneg hu
      rw [Real.norm_of_nonneg (div_nonneg hlog_nn (by positivity))]
      have hle : Real.log (132 * ((k : ℝ) + 1)) ≤ 8 * (132 * ((k : ℝ) + 1)) ^ (1 / 8 : ℝ) := by
        have hpos : (0 : ℝ) < (132 * ((k : ℝ) + 1)) ^ (1 / 8 : ℝ) := by positivity
        have h1' : Real.log ((132 * ((k : ℝ) + 1)) ^ (1 / 8 : ℝ)) =
            (1 / 8 : ℝ) * Real.log (132 * ((k : ℝ) + 1)) :=
          Real.log_rpow (by positivity) (1 / 8 : ℝ)
        have h2' := Real.log_le_sub_one_of_pos hpos
        linarith
      rw [Real.mul_rpow (by norm_num) (by positivity)] at hle
      have hdiv := div_le_div_of_nonneg_right hle (by positivity : (0 : ℝ) ≤ ((k : ℝ) + 1) ^ (1 / 4 : ℝ))
      refine le_trans hdiv ?_
      have hsplit : ((k : ℝ) + 1) ^ (1 / 4 : ℝ) = ((k : ℝ) + 1) ^ (1 / 8 : ℝ) * ((k : ℝ) + 1) ^ (1 / 8 : ℝ) := by
        rw [← Real.rpow_add (by positivity)]; norm_num
      rw [hsplit]
      have hp : (0 : ℝ) < ((k : ℝ) + 1) ^ (1 / 8 : ℝ) := by positivity
      have hsimp : 8 * ((132 : ℝ) ^ (1 / 8 : ℝ) * ((k : ℝ) + 1) ^ (1 / 8 : ℝ)) /
          (((k : ℝ) + 1) ^ (1 / 8 : ℝ) * ((k : ℝ) + 1) ^ (1 / 8 : ℝ)) =
          8 * (132 : ℝ) ^ (1 / 8 : ℝ) / ((k : ℝ) + 1) ^ (1 / 8 : ℝ) := by
        field_simp [ne_of_gt hp]
      rw [hsimp]
      exact div_le_div_of_nonneg_right (by linarith [Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 132) (1 / 8 : ℝ)]) (le_of_lt hp)
    · have hpow : Tendsto (fun k : ℕ => ((k : ℝ) + 1) ^ (1 / 8 : ℝ)) atTop atTop :=
        (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 8)).comp
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa using tendsto_const_nhds.div_atTop hpow
  -- Now compare `((k - |t|)^2 - 1)` with `(k + 1)^(1/2)` for large `k`:
  refine squeeze_zero_norm'
    (a := fun k : ℕ => 2 * ((Real.log (132 * ((k : ℝ) + 1))) / ((k : ℝ) + 1) ^ (1 / 4 : ℝ)) ^ 2) ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop (Nat.ceil (2 * |t| + 10))] with k hk
    have hk_ge : 2 * |t| + 10 ≤ (k : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast hk)
    have hden_ge : ((k : ℝ) + 1) / 2 ≤ ((k : ℝ) - |t|) ^ 2 - 1 := by
      have h1' : (k : ℝ) / 2 ≤ (k : ℝ) - |t| := by linarith
      nlinarith [abs_nonneg t]
    have hden_pos : 0 < ((k : ℝ) - |t|) ^ 2 - 1 := by linarith [abs_nonneg t]
    have hsq_rpow : (((k : ℝ) + 1) ^ (1 / 4 : ℝ)) ^ 2 = ((k : ℝ) + 1) ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith [abs_nonneg t])]; norm_num
    have hrpow_le : ((k : ℝ) + 1) ^ (1 / 2 : ℝ) ≤ (k : ℝ) + 1 := by
      conv_rhs => rw [← Real.rpow_one ((k : ℝ) + 1)]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg t]) (by norm_num)
    have hden_ge' : ((k : ℝ) + 1) ^ (1 / 2 : ℝ) / 2 ≤ ((k : ℝ) - |t|) ^ 2 - 1 := by linarith
    rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg _) (le_of_lt hden_pos)), div_pow, hsq_rpow]
    calc (Real.log (132 * ((k : ℝ) + 1))) ^ 2 / (((k : ℝ) - |t|) ^ 2 - 1)
        ≤ (Real.log (132 * ((k : ℝ) + 1))) ^ 2 / (((k : ℝ) + 1) ^ (1 / 2 : ℝ) / 2) :=
          div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hden_ge'
      _ = 2 * ((Real.log (132 * ((k : ℝ) + 1))) ^ 2 / ((k : ℝ) + 1) ^ (1 / 2 : ℝ)) := by ring
  · have hsq := (h1.pow 2).const_mul 2
    simpa using hsq

/-- Helper: Continuity and integrability of Montgomery's integrand along `Re(s) = 2`. -/
private lemma integrable_montgomery_vertical_right {x : ℝ} (hx : 1 ≤ x) (t : ℝ) :
    Integrable (fun y : ℝ =>
      (-deriv riemannZeta ((2 : ℂ) + (y : ℂ) * Complex.I) /
        riemannZeta ((2 : ℂ) + (y : ℂ) * Complex.I)) *
      ((x : ℂ) ^ (((2 : ℂ) + (y : ℂ) * Complex.I) - (1 / 2 : ℂ))) *
      montgomeryKernel t ((2 : ℂ) + (y : ℂ) * Complex.I)) volume := by
  have hx_pos : 0 < x := by linarith
  have hx_ne : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hx_pos)
  rcases neg_riemannZeta_logDeriv_re_two_le with ⟨C₂, _hC₂, hre2⟩
  have hker_int := (integrable_two_div_quarter_add_sq t).1
  have hdom : Integrable (fun y : ℝ => C₂ * x ^ (3 / 2 : ℝ) * (2 / (1 / 4 + (y - t) ^ 2))) volume :=
    hker_int.const_mul _
  have hcont : Continuous (fun y : ℝ =>
      (-deriv riemannZeta ((2 : ℂ) + (y : ℂ) * Complex.I) /
        riemannZeta ((2 : ℂ) + (y : ℂ) * Complex.I)) *
      ((x : ℂ) ^ (((2 : ℂ) + (y : ℂ) * Complex.I) - (1 / 2 : ℂ))) *
      montgomeryKernel t ((2 : ℂ) + (y : ℂ) * Complex.I)) := by
    have hline : Continuous (fun y : ℝ => (2 : ℂ) + (y : ℂ) * Complex.I) :=
      continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
    have hne1 : ∀ y : ℝ, (2 : ℂ) + (y : ℂ) * Complex.I ≠ 1 := fun y h => by
      have := congrArg Complex.re h; simp at this
    have h1 : Continuous (fun y : ℝ => -deriv riemannZeta ((2 : ℂ) + (y : ℂ) * Complex.I) /
        riemannZeta ((2 : ℂ) + (y : ℂ) * Complex.I)) := by
      refine Continuous.div ?_ ?_ (fun y => riemannZeta_ne_zero_of_one_le_re (by simp))
      · have hdiff : DifferentiableOn ℂ (fun s => -deriv riemannZeta s) {s : ℂ | s ≠ 1} := fun s hs => by
          have hdo : DifferentiableOn ℂ riemannZeta {z : ℂ | z ≠ 1} := fun z hz =>
            (differentiableAt_riemannZeta hz).differentiableWithinAt
          exact (hdo.analyticAt (isOpen_ne.mem_nhds hs)).deriv.differentiableAt.neg.differentiableWithinAt
        exact hdiff.continuousOn.comp_continuous hline hne1
      · have hdiff : DifferentiableOn ℂ riemannZeta {s : ℂ | s ≠ 1} := fun s hs =>
          (differentiableAt_riemannZeta hs).differentiableWithinAt
        exact hdiff.continuousOn.comp_continuous hline hne1
    have h2 : Continuous (fun y : ℝ => (x : ℂ) ^ (((2 : ℂ) + (y : ℂ) * Complex.I) - (1 / 2 : ℂ))) := by
      have heq : (fun y : ℝ => (x : ℂ) ^ (((2 : ℂ) + (y : ℂ) * Complex.I) - (1 / 2 : ℂ))) =
          fun y : ℝ => Complex.exp (Complex.log (x : ℂ) * (((2 : ℂ) + (y : ℂ) * Complex.I) - (1 / 2 : ℂ))) := by
        ext y; exact Complex.cpow_def_of_ne_zero hx_ne _
      rw [heq]
      exact Complex.continuous_exp.comp (continuous_const.mul (hline.sub continuous_const))
    have h3 : Continuous (fun y : ℝ => montgomeryKernel t ((2 : ℂ) + (y : ℂ) * Complex.I)) := by
      unfold montgomeryKernel
      have hd1 : Continuous (fun y : ℝ => (3 / 2 : ℂ) + Complex.I * (t : ℂ) - ((2 : ℂ) + (y : ℂ) * Complex.I)) :=
        continuous_const.sub hline
      have hd2 : Continuous (fun y : ℝ => ((2 : ℂ) + (y : ℂ) * Complex.I) + (1 / 2 : ℂ) - Complex.I * (t : ℂ)) :=
        (hline.add continuous_const).sub continuous_const
      refine Continuous.div (f := fun _ : ℝ => (2 : ℂ)) continuous_const (hd1.mul hd2) (fun y => ?_)
      refine mul_ne_zero ?_ ?_
      · intro h; have := congrArg Complex.re h; simp at this; norm_num at this
      · intro h; have := congrArg Complex.re h; simp at this; norm_num at this
    exact (h1.mul h2).mul h3
  refine hdom.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun y => ?_)
  have harg : (2 : ℂ) + (y : ℂ) * Complex.I = (2 : ℂ) + Complex.I * (y : ℂ) := by ring
  rw [harg, norm_mul, norm_mul]
  have h1 := hre2 y
  have h2 : ‖(x : ℂ) ^ (((2 : ℂ) + Complex.I * (y : ℂ)) - (1 / 2 : ℂ))‖ = x ^ (3 / 2 : ℝ) := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hx_pos]; simp; norm_num
  have h3 := montgomeryKernel_re_two_norm_le t y
  rw [h2]
  exact mul_le_mul (mul_le_mul_of_nonneg_right h1 (by positivity)) h3 (norm_nonneg _) (by positivity)

/-- Helper: Continuity and integrability of Montgomery's integrand along `Re(s) = -1`. -/
private lemma integrable_montgomery_vertical_left {x : ℝ} (hx : 1 ≤ x) (t : ℝ) :
    Integrable (fun y : ℝ =>
      (-deriv riemannZeta ((-1 : ℂ) + (y : ℂ) * Complex.I) /
        riemannZeta ((-1 : ℂ) + (y : ℂ) * Complex.I)) *
      ((x : ℂ) ^ (((-1 : ℂ) + (y : ℂ) * Complex.I) - (1 / 2 : ℂ))) *
      montgomeryKernel t ((-1 : ℂ) + (y : ℂ) * Complex.I)) volume := by
  have hx_pos : 0 < x := by linarith
  have hx_ne : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hx_pos)
  rcases neg_riemannZeta_logDeriv_re_neg_one_bound with ⟨C₁, _hC₁, hneg1⟩
  have hdom_log : Integrable (fun y : ℝ => Real.log (|y - t| + 2) / (1 / 4 + (y - t) ^ 2)) volume :=
    integrable_log_div_quarter_add_sq.comp_sub_right t
  have hdom_base := (integrable_two_div_quarter_add_sq t).1
  have hdom : Integrable (fun y : ℝ => x ^ (-(3 / 2 : ℝ)) *
      (2 * (Real.log (|y - t| + 2) / (1 / 4 + (y - t) ^ 2)) +
        (Real.log (|t| + 2) + C₁) * (2 / (1 / 4 + (y - t) ^ 2)))) volume :=
    ((hdom_log.const_mul 2).add (hdom_base.const_mul (Real.log (|t| + 2) + C₁))).const_mul _
  have hcont : Continuous (fun y : ℝ =>
      (-deriv riemannZeta ((-1 : ℂ) + (y : ℂ) * Complex.I) /
        riemannZeta ((-1 : ℂ) + (y : ℂ) * Complex.I)) *
      ((x : ℂ) ^ (((-1 : ℂ) + (y : ℂ) * Complex.I) - (1 / 2 : ℂ))) *
      montgomeryKernel t ((-1 : ℂ) + (y : ℂ) * Complex.I)) := by
    have hline : Continuous (fun y : ℝ => (-1 : ℂ) + (y : ℂ) * Complex.I) :=
      continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
    have hne1 : ∀ y : ℝ, (-1 : ℂ) + (y : ℂ) * Complex.I ≠ 1 := fun y h => by
      have := congrArg Complex.re h; simp at this; norm_num at this
    have hζ_ne : ∀ y : ℝ, riemannZeta ((-1 : ℂ) + (y : ℂ) * Complex.I) ≠ 0 := by
      intro y
      refine riemannZeta_ne_zero_of_re_neg_not_neg_even (by simp) ?_
      intro n hn
      have hre : ((-1 : ℂ) + (y : ℂ) * Complex.I).re / 2 = -(n : ℝ) := by
        have := congrArg Complex.re hn; simpa using this
      simp only [Complex.add_re, Complex.neg_re, Complex.one_re, Complex.mul_re,
        Complex.ofReal_re, Complex.I_re, Complex.ofReal_im, Complex.I_im] at hre
      have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      have hn0 : n = 0 := by
        by_contra hne
        have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hne
        linarith
      subst hn0; norm_num at hre
    have h1 : Continuous (fun y : ℝ => -deriv riemannZeta ((-1 : ℂ) + (y : ℂ) * Complex.I) /
        riemannZeta ((-1 : ℂ) + (y : ℂ) * Complex.I)) := by
      refine Continuous.div ?_ ?_ hζ_ne
      · have hdiff : DifferentiableOn ℂ (fun s => -deriv riemannZeta s) {s : ℂ | s ≠ 1} := fun s hs => by
          have hdo : DifferentiableOn ℂ riemannZeta {z : ℂ | z ≠ 1} := fun z hz =>
            (differentiableAt_riemannZeta hz).differentiableWithinAt
          exact (hdo.analyticAt (isOpen_ne.mem_nhds hs)).deriv.differentiableAt.neg.differentiableWithinAt
        exact hdiff.continuousOn.comp_continuous hline hne1
      · have hdiff : DifferentiableOn ℂ riemannZeta {s : ℂ | s ≠ 1} := fun s hs =>
          (differentiableAt_riemannZeta hs).differentiableWithinAt
        exact hdiff.continuousOn.comp_continuous hline hne1
    have h2 : Continuous (fun y : ℝ => (x : ℂ) ^ (((-1 : ℂ) + (y : ℂ) * Complex.I) - (1 / 2 : ℂ))) := by
      have heq : (fun y : ℝ => (x : ℂ) ^ (((-1 : ℂ) + (y : ℂ) * Complex.I) - (1 / 2 : ℂ))) =
          fun y : ℝ => Complex.exp (Complex.log (x : ℂ) * (((-1 : ℂ) + (y : ℂ) * Complex.I) - (1 / 2 : ℂ))) := by
        ext y; exact Complex.cpow_def_of_ne_zero hx_ne _
      rw [heq]
      exact Complex.continuous_exp.comp (continuous_const.mul (hline.sub continuous_const))
    have h3 : Continuous (fun y : ℝ => montgomeryKernel t ((-1 : ℂ) + (y : ℂ) * Complex.I)) := by
      unfold montgomeryKernel
      have hd1 : Continuous (fun y : ℝ => (3 / 2 : ℂ) + Complex.I * (t : ℂ) - ((-1 : ℂ) + (y : ℂ) * Complex.I)) :=
        continuous_const.sub hline
      have hd2 : Continuous (fun y : ℝ => ((-1 : ℂ) + (y : ℂ) * Complex.I) + (1 / 2 : ℂ) - Complex.I * (t : ℂ)) :=
        (hline.add continuous_const).sub continuous_const
      refine Continuous.div (f := fun _ : ℝ => (2 : ℂ)) continuous_const (hd1.mul hd2) (fun y => ?_)
      refine mul_ne_zero ?_ ?_
      · intro h; have := congrArg Complex.re h; simp at this; norm_num at this
      · intro h; have := congrArg Complex.re h; simp at this; norm_num at this
    exact (h1.mul h2).mul h3
  refine hdom.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun y => ?_)
  have harg : (-1 : ℂ) + (y : ℂ) * Complex.I = (-1 : ℂ) + Complex.I * (y : ℂ) := by ring
  rw [harg, norm_mul, norm_mul]
  have hx_norm : ‖(x : ℂ) ^ (((-1 : ℂ) + Complex.I * (y : ℂ)) - (1 / 2 : ℂ))‖ = x ^ (-(3 / 2 : ℝ)) := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hx_pos]; simp; norm_num
  rw [hx_norm]
  have hlog_sub : Real.log (|y| + 2) ≤ Real.log (|y - t| + 2) + Real.log (|t| + 2) := by
    rw [← Real.log_mul (by linarith [abs_nonneg (y - t)]) (by linarith [abs_nonneg t])]
    refine Real.log_le_log (by linarith [abs_nonneg y]) ?_
    have htri : |y| ≤ |y - t| + |t| := by have := abs_add_le (y - t) t; simpa [sub_add_cancel] using this
    nlinarith [abs_nonneg (y - t), abs_nonneg t]
  have h1 := le_trans (hneg1 y) (by linarith : Real.log (|y| + 2) + C₁ ≤
    Real.log (|y - t| + 2) + (Real.log (|t| + 2) + C₁))
  have h2 := montgomeryKernel_re_neg_one_norm_le t y
  have hx_nn : 0 ≤ x ^ (-(3 / 2 : ℝ)) := Real.rpow_nonneg (le_of_lt hx_pos) (-(3 / 2 : ℝ))
  have hmul := mul_le_mul (mul_le_mul_of_nonneg_right h1 hx_nn) h2 (norm_nonneg _)
    (mul_nonneg (by linarith [Real.log_nonneg (show (1 : ℝ) ≤ |y - t| + 2 by linarith [abs_nonneg (y - t)]),
      Real.log_nonneg (show (1 : ℝ) ≤ |t| + 2 by linarith [abs_nonneg t])]) hx_nn)
  calc _ ≤ (Real.log (|y - t| + 2) + (Real.log (|t| + 2) + C₁)) * x ^ (-(3 / 2 : ℝ)) *
          (2 / (1 / 4 + (y - t) ^ 2)) := hmul
    _ = x ^ (-(3 / 2 : ℝ)) * (2 * (Real.log (|y - t| + 2) / (1 / 4 + (y - t) ^ 2)) +
          (Real.log (|t| + 2) + C₁) * (2 / (1 / 4 + (y - t) ^ 2))) := by ring

set_option maxHeartbeats 800000 in
/-- **MONTGOMERY (1973) UNCONDITIONAL EXPLICIT FORMULA**:
    For every `x ≥ 1` and `t : ℝ`, the multiplicity-weighted sum over all nontrivial zeros `ρ`
    of `riemannZeta` satisfies the exact identity
      `∑'_ρ m_ρ * x^(ρ - 1/2) * montgomeryKernel t ρ`
        `= -x^(i t) * (dirichletPoly ⌊x⌋₊ (vonMangoldtCoeff x) t + tailSum(x, t))`
        `  + x^(1/2) * montgomeryKernel t 1`
        `  + (-ζ'(-1/2 + i t)/ζ(-1/2 + i t)) * x^(-1 + i t)`
        `  + montgomeryLeftIntegral x t`. -/
theorem montgomery_explicit_formula_unconditional {x : ℝ} (hx : 1 ≤ x) (t : ℝ) :
    (∑' ρ : NontrivialZetaZero,
      (riemannXiZeroMult ρ : ℂ) * ((x : ℂ) ^ (ρ.1 - (1 / 2 : ℂ))) * montgomeryKernel t ρ.1) =
    -(x : ℂ) ^ (Complex.I * (t : ℂ)) *
      (MontgomeryPairCorrelation.dirichletPoly (Nat.floor x)
          (MontgomeryPairCorrelation.vonMangoldtCoeff x) t +
       ∑' n : ℕ, if Nat.floor x < n then
         (ArithmeticFunction.vonMangoldt n : ℂ) * ((x / ((n : ℝ) * Real.sqrt (n : ℝ)) : ℝ) : ℂ) *
           Complex.exp (-(Complex.I * (Real.log (n : ℝ) : ℂ) * (t : ℂ)))
       else 0) +
    ((x : ℂ) ^ (1 / 2 : ℂ) * montgomeryKernel t 1) +
    ((-deriv riemannZeta (-(1 / 2 : ℂ) + Complex.I * (t : ℂ)) /
        riemannZeta (-(1 / 2 : ℂ) + Complex.I * (t : ℂ))) *
      ((x : ℂ) ^ ((-1 : ℂ) + Complex.I * (t : ℂ)))) +
    montgomeryLeftIntegral x t := by
  classical
  have hx_pos : 0 < x := by linarith
  have hx_ne : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hx_pos)
  let F : ℂ → ℂ := fun s =>
    (-deriv riemannZeta s / riemannZeta s) * ((x : ℂ) ^ (s - (1 / 2 : ℂ))) * montgomeryKernel t s
  -- Entire function `s ↦ (x : ℂ) ^ (s - 1/2)`:
  have hxpow_diff : Differentiable ℂ (fun s : ℂ => (x : ℂ) ^ (s - (1 / 2 : ℂ))) := by
    have heq : (fun s : ℂ => (x : ℂ) ^ (s - (1 / 2 : ℂ))) =
        fun s : ℂ => Complex.exp (Complex.log (x : ℂ) * (s - (1 / 2 : ℂ))) := by
      ext s; exact Complex.cpow_def_of_ne_zero hx_ne _
    rw [heq]
    exact Complex.differentiable_exp.comp
      ((differentiable_const _).mul (differentiable_id.sub (differentiable_const _)))
  -- Poles of `montgomeryKernel t`:
  set p_r : ℂ := (3 / 2 : ℂ) + Complex.I * (t : ℂ)
  set p_l : ℂ := -(1 / 2 : ℂ) + Complex.I * (t : ℂ)
  have hker_diff : ∀ s : ℂ, s ≠ p_r → s ≠ p_l → DifferentiableAt ℂ (montgomeryKernel t) s := by
    intro s hsr hsl
    unfold montgomeryKernel
    have hd1 : (3 / 2 : ℂ) + Complex.I * (t : ℂ) - s ≠ 0 := sub_ne_zero.mpr hsr.symm
    have hd2 : s + (1 / 2 : ℂ) - Complex.I * (t : ℂ) ≠ 0 := by
      intro h0; apply hsl; linear_combination h0
    exact (differentiableAt_const (2 : ℂ)).div
      (((differentiableAt_const _).sub differentiableAt_id).mul
        ((differentiableAt_id.add (differentiableAt_const _)).sub (differentiableAt_const _)))
      (mul_ne_zero hd1 hd2)
  -- Differentiability of `-ζ'/ζ` away from `1` and zeros:
  have hlogd_diff : ∀ s : ℂ, s ≠ 1 → riemannZeta s ≠ 0 →
      DifferentiableAt ℂ (fun z => -deriv riemannZeta z / riemannZeta z) s := by
    intro s hs1 hζs
    have hζ_an : AnalyticAt ℂ riemannZeta s := by
      have hdo : DifferentiableOn ℂ riemannZeta {z : ℂ | z ≠ 1} := fun z hz =>
        (differentiableAt_riemannZeta hz).differentiableWithinAt
      exact hdo.analyticAt (isOpen_ne.mem_nhds hs1)
    exact (hζ_an.deriv.differentiableAt.neg).div (differentiableAt_riemannZeta hs1) hζs
  -- Residue values:
  set r₁ : ℂ := (x : ℂ) ^ (1 / 2 : ℂ) * montgomeryKernel t 1
  set r_r : ℂ := (deriv riemannZeta p_r / riemannZeta p_r) * ((x : ℂ) ^ ((1 : ℂ) + Complex.I * (t : ℂ)))
  set r_l : ℂ := (-deriv riemannZeta p_l / riemannZeta p_l) * ((x : ℂ) ^ ((-1 : ℂ) + Complex.I * (t : ℂ)))
  let r_zero : NontrivialZetaZero → ℂ := fun ρ =>
    -(riemannXiZeroMult ρ : ℂ) * ((x : ℂ) ^ (ρ.1 - (1 / 2 : ℂ))) * montgomeryKernel t ρ.1
  -- Residue limit at `s = 1`:
  have hlim_1 : ∃ c : ℂ, Tendsto (fun s => F s - r₁ / (s - 1)) (𝓝[≠] 1) (𝓝 c) := by
    rcases MontgomeryPairCorrelation.neg_logDeriv_riemannZeta_sub_pole_tendsto with ⟨c₁, hc₁⟩
    have h1_ne_pr : (1 : ℂ) ≠ p_r := by intro h; have := congrArg Complex.re h; simp [p_r] at this; norm_num at this
    have h1_ne_pl : (1 : ℂ) ≠ p_l := by intro h; have := congrArg Complex.re h; simp [p_l] at this; norm_num at this
    have hh_diff : DifferentiableAt ℂ (fun s => (x : ℂ) ^ (s - (1 / 2 : ℂ)) * montgomeryKernel t s) 1 :=
      (hxpow_diff 1).mul (hker_diff 1 h1_ne_pr h1_ne_pl)
    have hlim := tendsto_mul_sub_pole hc₁ hh_diff
    refine ⟨_, hlim.congr' (Filter.Eventually.of_forall fun s => ?_)⟩
    have hval : (1 : ℂ) - (1 / 2 : ℂ) = 1 / 2 := by norm_num
    simp only [F, r₁, hval, one_mul, mul_assoc]
  -- Residue limit at `s = p_r = 3/2 + I * t`:
  have hlim_pr : ∃ c : ℂ, Tendsto (fun s => F s - r_r / (s - p_r)) (𝓝[≠] p_r) (𝓝 c) := by
    have hpr_ne1 : p_r ≠ 1 := by intro h; have := congrArg Complex.re h; simp [p_r] at this; norm_num at this
    have hpr_ζ : riemannZeta p_r ≠ 0 := riemannZeta_ne_zero_of_one_le_re (by simp [p_r]; norm_num)
    have hh_diff : DifferentiableAt ℂ (fun s => (-deriv riemannZeta s / riemannZeta s) * (x : ℂ) ^ (s - (1 / 2 : ℂ))) p_r :=
      (hlogd_diff p_r hpr_ne1 hpr_ζ).mul (hxpow_diff p_r)
    have hker_lim : Tendsto (fun s => montgomeryKernel t s - (-1 : ℂ) / (s - p_r)) (𝓝[≠] p_r)
        (𝓝 (1 / (p_r - p_l))) := by
      have hne : p_r - p_l ≠ 0 := by intro h; have := congrArg Complex.re h; simp [p_r, p_l] at this; norm_num at this
      have hc : ContinuousAt (fun s : ℂ => (1 : ℂ) / (s - p_l)) p_r :=
        ((differentiableAt_const (1 : ℂ)).div (differentiableAt_id.sub_const p_l) hne).continuousAt
      refine (hc.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
      have hne_pl : ∀ᶠ s in 𝓝[≠] p_r, s ≠ p_l :=
        nhdsWithin_le_nhds (isOpen_ne.mem_nhds (sub_ne_zero.mp hne))
      filter_upwards [self_mem_nhdsWithin, hne_pl] with s hs hs_pl
      have hsub1 : (3 / 2 : ℂ) + Complex.I * (t : ℂ) - s = -(s - p_r) := by simp [p_r]
      have hsub2 : s + (1 / 2 : ℂ) - Complex.I * (t : ℂ) = s - p_l := by simp [p_l]; ring
      rw [montgomeryKernel_partial_fraction (t := t) (s := s) (by rw [hsub1]; exact neg_ne_zero.mpr (sub_ne_zero.mpr hs))
        (by rw [hsub2]; exact sub_ne_zero.mpr hs_pl), hsub1, hsub2]
      have hne1 : s - p_r ≠ 0 := sub_ne_zero.mpr hs
      field_simp [hne1]
      ring
    have hlim := tendsto_mul_sub_pole hker_lim hh_diff
    refine ⟨_, hlim.congr' (Filter.Eventually.of_forall fun s => ?_)⟩
    have hpow_eq : p_r - (1 / 2 : ℂ) = (1 : ℂ) + Complex.I * (t : ℂ) := by simp [p_r]; ring
    have hr_eq : (-1 : ℂ) * ((-deriv riemannZeta p_r / riemannZeta p_r) * (x : ℂ) ^ (p_r - (1 / 2 : ℂ))) = r_r := by
      rw [hpow_eq]; simp only [r_r]; ring
    rw [hr_eq]; simp only [F]; ring
  -- Residue limit at `s = p_l = -1/2 + I * t`:
  have hlim_pl : ∃ c : ℂ, Tendsto (fun s => F s - r_l / (s - p_l)) (𝓝[≠] p_l) (𝓝 c) := by
    have hpl_ne1 : p_l ≠ 1 := by intro h; have := congrArg Complex.re h; simp [p_l] at this; norm_num at this
    have hpl_ζ : riemannZeta p_l ≠ 0 := by
      refine riemannZeta_ne_zero_of_re_neg_not_neg_even (by simp [p_l]) ?_
      intro n hn
      have hre : p_l.re / 2 = -(n : ℝ) := by have := congrArg Complex.re hn; simpa using this
      simp only [p_l, Complex.add_re, Complex.neg_re, Complex.div_ofNat_re, Complex.one_re,
        Complex.mul_re, Complex.I_re, Complex.ofReal_re, Complex.I_im, Complex.ofReal_im] at hre
      have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      have hn0 : n = 0 := by
        by_contra hne
        have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hne
        linarith
      subst hn0; norm_num at hre
    have hh_diff : DifferentiableAt ℂ (fun s => (-deriv riemannZeta s / riemannZeta s) * (x : ℂ) ^ (s - (1 / 2 : ℂ))) p_l :=
      (hlogd_diff p_l hpl_ne1 hpl_ζ).mul (hxpow_diff p_l)
    have hker_lim : Tendsto (fun s => montgomeryKernel t s - (1 : ℂ) / (s - p_l)) (𝓝[≠] p_l)
        (𝓝 (1 / (p_r - p_l))) := by
      have hne : p_r - p_l ≠ 0 := by intro h; have := congrArg Complex.re h; simp [p_r, p_l] at this; norm_num at this
      have hc : ContinuousAt (fun s : ℂ => (1 : ℂ) / (p_r - s)) p_l :=
        ((differentiableAt_const (1 : ℂ)).div ((differentiableAt_const p_r).sub differentiableAt_id) hne).continuousAt
      refine (hc.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
      have hne_pr : ∀ᶠ s in 𝓝[≠] p_l, s ≠ p_r :=
        nhdsWithin_le_nhds (isOpen_ne.mem_nhds (sub_ne_zero.mp hne).symm)
      filter_upwards [self_mem_nhdsWithin, hne_pr] with s hs hs_pr
      have hsub1 : (3 / 2 : ℂ) + Complex.I * (t : ℂ) - s = p_r - s := by simp [p_r]
      have hsub2 : s + (1 / 2 : ℂ) - Complex.I * (t : ℂ) = s - p_l := by simp [p_l]; ring
      rw [montgomeryKernel_partial_fraction (t := t) (s := s) (by rw [hsub1]; exact sub_ne_zero.mpr hs_pr.symm)
        (by rw [hsub2]; exact sub_ne_zero.mpr hs), hsub1, hsub2]; ring
    have hlim := tendsto_mul_sub_pole hker_lim hh_diff
    refine ⟨_, hlim.congr' (Filter.Eventually.of_forall fun s => ?_)⟩
    have hpow_eq : p_l - (1 / 2 : ℂ) = (-1 : ℂ) + Complex.I * (t : ℂ) := by simp [p_l]; ring
    have hr_eq : (1 : ℂ) * ((-deriv riemannZeta p_l / riemannZeta p_l) * (x : ℂ) ^ (p_l - (1 / 2 : ℂ))) = r_l := by
      rw [hpow_eq, one_mul]
    rw [hr_eq]; simp only [F]; ring
  -- Residue limit at each nontrivial zero `ρ`:
  have hlim_zero : ∀ ρ : NontrivialZetaZero,
      ∃ c : ℂ, Tendsto (fun s => F s - r_zero ρ / (s - ρ.1)) (𝓝[≠] ρ.1) (𝓝 c) := by
    intro ρ
    rcases neg_logDeriv_riemannZeta_sub_zero_pole_tendsto ρ with ⟨cρ, hcρ⟩
    have hρ_ne_pr : ρ.1 ≠ p_r := by intro h; have := congrArg Complex.re h; simp [p_r] at this; linarith [ρ.2.2.1]
    have hρ_ne_pl : ρ.1 ≠ p_l := by intro h; have := congrArg Complex.re h; simp [p_l] at this; linarith [ρ.2.1]
    have hh_diff : DifferentiableAt ℂ (fun s => (x : ℂ) ^ (s - (1 / 2 : ℂ)) * montgomeryKernel t s) ρ.1 :=
      (hxpow_diff ρ.1).mul (hker_diff ρ.1 hρ_ne_pr hρ_ne_pl)
    have hlim := tendsto_mul_sub_pole hcρ hh_diff
    refine ⟨_, hlim.congr' (Filter.Eventually.of_forall fun s => ?_)⟩
    simp only [F, r_zero, mul_assoc]
  -- Choose sequence of zero-free horizontal heights `R_k ∈ [k, k + 1]` for `k ≥ k₀`:
  rcases neg_riemannZeta_logDeriv_horizontal_strip_zero_free with ⟨Ch, hCh, hstrip⟩
  set k₀ : ℕ := max 5 (Nat.ceil (|t| + 4))
  have hk_choice : ∀ k : ℕ, ∃ R : ℝ,
      ((k + k₀ : ℕ) : ℝ) ≤ R ∧ R ≤ ((k + k₀ : ℕ) : ℝ) + 1 ∧
      ∀ {σ : ℝ}, -1 ≤ σ → σ ≤ 2 →
        riemannZeta ((σ : ℂ) + Complex.I * (R : ℂ)) ≠ 0 ∧
        riemannZeta ((σ : ℂ) + Complex.I * ((-R : ℝ) : ℂ)) ≠ 0 ∧
        ‖-deriv riemannZeta ((σ : ℂ) + Complex.I * (R : ℂ)) /
            riemannZeta ((σ : ℂ) + Complex.I * (R : ℂ))‖ ≤
          Ch * (Real.log (132 * (((k + k₀ : ℕ) : ℝ) + 1))) ^ 2 ∧
        ‖-deriv riemannZeta ((σ : ℂ) + Complex.I * ((-R : ℝ) : ℂ)) /
            riemannZeta ((σ : ℂ) + Complex.I * ((-R : ℝ) : ℂ))‖ ≤
          Ch * (Real.log (132 * (((k + k₀ : ℕ) : ℝ) + 1))) ^ 2 := by
    intro k
    have hge4 : (4 : ℝ) ≤ ((k + k₀ : ℕ) : ℝ) := by
      have : 5 ≤ k + k₀ := le_trans (le_max_left _ _) (Nat.le_add_left k₀ k)
      exact_mod_cast (by omega : 4 ≤ k + k₀)
    exact hstrip hge4
  choose R hR_lo hR_hi hR_bd using hk_choice
  -- For each `k`, build the finite set of zeros `Z_k` with `|ρ.1.im| < R k`:
  have hZ_fin : ∀ k : ℕ, {ρ : NontrivialZetaZero | |ρ.1.im| < R k}.Finite := by
    intro k
    have hfm := finite_nontrivialZetaZerosMult_norm_le (1 + R k)
    have hsub : {ρ : NontrivialZetaZero | |ρ.1.im| < R k} ⊆
        Sigma.fst '' {p : NontrivialZetaZeroMult | ‖p.1.1‖ ≤ 1 + R k} := by
      intro ρ hρ
      refine ⟨⟨ρ, ⟨0, riemannXiZeroMult_pos ρ⟩⟩, ?_, rfl⟩
      have hre : |ρ.1.re| ≤ 1 := by rw [abs_of_pos ρ.2.1]; exact le_of_lt ρ.2.2.1
      have hnorm : ‖ρ.1‖ ≤ |ρ.1.re| + |ρ.1.im| := by
        have := Complex.norm_le_abs_re_add_abs_im ρ.1
        simpa using this
      have hρ' : |ρ.1.im| < R k := hρ
      show ‖ρ.1‖ ≤ 1 + R k
      linarith
    exact (hfm.image Sigma.fst).subset hsub
  let Z : ℕ → Finset NontrivialZetaZero := fun k => (hZ_fin k).toFinset
  -- Main identity on the rectangle `[-1, 2] × [-R k, R k]` for each `k : ℕ`:
  have hrect_k : ∀ k : ℕ,
      (1 / (2 * Real.pi * Complex.I) : ℂ) *
        ((∫ σ in (-1 : ℝ)..2, F ((σ : ℂ) + ((-R k : ℝ) : ℂ) * Complex.I)) -
         (∫ σ in (-1 : ℝ)..2, F ((σ : ℂ) + (R k : ℂ) * Complex.I))) +
      ((1 / (2 * Real.pi) : ℝ) : ℂ) * (∫ y in (-R k)..(R k), F ((2 : ℂ) + (y : ℂ) * Complex.I)) -
      ((1 / (2 * Real.pi) : ℝ) : ℂ) * (∫ y in (-R k)..(R k), F ((-1 : ℂ) + (y : ℂ) * Complex.I)) =
      r₁ + r_r + r_l + ∑ ρ ∈ Z k, r_zero ρ := by
    intro k
    have hRk_gt_t : |t| + 4 ≤ R k := by
      have h1 : |t| + 4 ≤ (k₀ : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast le_max_right 5 _)
      have h2 : (k₀ : ℝ) ≤ ((k + k₀ : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left k₀ k
      linarith [hR_lo k]
    have hRk_pos : 0 < R k := by linarith [abs_nonneg t]
    -- Pole finset `P_k = {1, p_r, p_l} ∪ (Z k).image Subtype.val`:
    let P_z : Finset ℂ := (Z k).image Subtype.val
    let P : Finset ℂ := insert 1 (insert p_r (insert p_l P_z))
    let r_fn : ℂ → ℂ := fun s₀ =>
      if s₀ = 1 then r₁
      else if s₀ = p_r then r_r
      else if s₀ = p_l then r_l
      else if h : 0 < s₀.re ∧ s₀.re < 1 ∧ riemannZeta s₀ = 0 then r_zero ⟨s₀, h⟩
      else 0
    have hP_in : ∀ s₀ ∈ P, (-1 : ℝ) < s₀.re ∧ s₀.re < 2 ∧ -(R k) < s₀.im ∧ s₀.im < R k := by
      intro s₀ hs₀
      simp only [P, Finset.mem_insert, P_z, Finset.mem_image] at hs₀
      rcases hs₀ with rfl | rfl | rfl | ⟨ρ, hρ, rfl⟩
      · refine ⟨by norm_num, by norm_num, ?_, ?_⟩ <;> simp <;> linarith
      · refine ⟨by simp [p_r]; norm_num, by simp [p_r]; norm_num, ?_, ?_⟩ <;>
          simp [p_r] <;> linarith [le_abs_self t, neg_le_abs t]
      · refine ⟨by simp [p_l]; norm_num, by simp [p_l]; norm_num, ?_, ?_⟩ <;>
          simp [p_l] <;> linarith [le_abs_self t, neg_le_abs t]
      · have hρ_im : |ρ.1.im| < R k := by simpa [Z] using hρ
        exact ⟨by linarith [ρ.2.1], by linarith [ρ.2.2.1],
          by linarith [(abs_lt.mp hρ_im).1], (abs_lt.mp hρ_im).2⟩
    -- Differentiability of `F` on `[-1, 2] × [-R k, R k] \ P`:
    have hF_diff_rect : ∀ s ∈ Set.uIcc (-1 : ℝ) 2 ×ℂ Set.uIcc (-(R k)) (R k), s ∉ P →
        DifferentiableAt ℂ F s := by
      intro s hs hsP
      have hre : -1 ≤ s.re ∧ s.re ≤ 2 := by
        have := hs.1; rwa [Set.uIcc_of_le (by norm_num)] at this
      have him : -(R k) ≤ s.im ∧ s.im ≤ R k := by
        have := hs.2; rwa [Set.uIcc_of_le (by linarith)] at this
      have hs1 : s ≠ 1 := fun h => hsP (by simp [P, h])
      have hspr : s ≠ p_r := fun h => hsP (by simp [P, h])
      have hspl : s ≠ p_l := fun h => hsP (by simp [P, h])
      have hζ_ne : riemannZeta s ≠ 0 := by
        intro hζ0
        have hnt := (riemannZeta_zero_in_strip_iff hre.1 hre.2).mp hζ0
        -- Cannot have `|s.im| = R k` by `hR_bd`:
        have him_lt : |s.im| < R k := by
          have him_le : |s.im| ≤ R k := abs_le.mpr him
          rcases lt_or_eq_of_le him_le with hlt | heq
          · exact hlt
          · exfalso
            have hs_eq : s = (s.re : ℂ) + Complex.I * (s.im : ℂ) := by
              apply Complex.ext <;> simp
            rcases eq_or_eq_neg_of_abs_eq heq with hp | hm
            · rw [hs_eq, hp] at hζ0
              exact (hR_bd k hre.1 hre.2).1 hζ0
            · rw [hs_eq, hm] at hζ0
              exact (hR_bd k hre.1 hre.2).2.1 hζ0
        let ρ : NontrivialZetaZero := ⟨s, hnt⟩
        have hρZ : ρ ∈ Z k := by simpa [Z] using him_lt
        exact hsP (by simp only [P, P_z, Finset.mem_insert, Finset.mem_image]; exact Or.inr (Or.inr (Or.inr ⟨ρ, hρZ, rfl⟩)))
      exact ((hlogd_diff s hs1 hζ_ne).mul (hxpow_diff s)).mul (hker_diff s hspr hspl)
    -- Punctured differentiability and residue limits at each `s₀ ∈ P`:
    have hP_lim : ∀ s₀ ∈ P, ∃ c : ℂ, Tendsto (fun s => F s - r_fn s₀ / (s - s₀)) (𝓝[≠] s₀) (𝓝 c) := by
      intro s₀ hs₀
      simp only [P, Finset.mem_insert, P_z, Finset.mem_image] at hs₀
      rcases hs₀ with rfl | rfl | rfl | ⟨ρ, _, rfl⟩
      · simpa [r_fn] using hlim_1
      · have hne1 : p_r ≠ 1 := by intro h; have := congrArg Complex.re h; simp [p_r] at this; norm_num at this
        simpa [r_fn, hne1] using hlim_pr
      · have hne1 : p_l ≠ 1 := by intro h; have := congrArg Complex.re h; simp [p_l] at this; norm_num at this
        have hner : p_l ≠ p_r := by intro h; have := congrArg Complex.re h; simp [p_l, p_r] at this; norm_num at this
        simpa [r_fn, hne1, hner] using hlim_pl
      · have hne1 : ρ.1 ≠ 1 := by intro h; have := congrArg Complex.re h; simp at this; linarith [ρ.2.2.1]
        have hner : ρ.1 ≠ p_r := by intro h; have := congrArg Complex.re h; simp [p_r] at this; linarith [ρ.2.2.1]
        have hnel : ρ.1 ≠ p_l := by intro h; have := congrArg Complex.re h; simp [p_l] at this; linarith [ρ.2.1]
        have hrf : r_fn ρ.1 = r_zero ρ := by simp [r_fn, hne1, hner, hnel, ρ.2.1, ρ.2.2.1, ρ.2.2.2]
        rw [hrf]; exact hlim_zero ρ
    have hP_punct : ∀ s₀ ∈ P, ∀ᶠ s in 𝓝[≠] s₀, DifferentiableAt ℂ F s := by
      intro s₀ hs₀
      -- Since `s₀` is strictly inside `(-1, 2) × (-R k, R k)` and `P` is finite, a small punctured ball around `s₀` lies inside `rect \ P`!
      rcases hP_in s₀ hs₀ with ⟨hx0, hx1, hy0, hy1⟩
      have hopen_rect : IsOpen {s : ℂ | -1 < s.re ∧ s.re < 2 ∧ -(R k) < s.im ∧ s.im < R k} :=
        (isOpen_lt (f := fun _ : ℂ => (-1 : ℝ)) continuous_const Complex.continuous_re).inter
          ((isOpen_lt Complex.continuous_re (g := fun _ : ℂ => (2 : ℝ)) continuous_const).inter
            ((isOpen_lt (f := fun _ : ℂ => -(R k)) continuous_const Complex.continuous_im).inter
              (isOpen_lt Complex.continuous_im (g := fun _ : ℂ => R k) continuous_const)))
      have hopen_P : IsOpen ((P.erase s₀ : Set ℂ)ᶜ) := (Finset.finite_toSet _).isClosed.isOpen_compl
      have hmem : s₀ ∈ {s : ℂ | -1 < s.re ∧ s.re < 2 ∧ -(R k) < s.im ∧ s.im < R k} ∩ ((P.erase s₀ : Set ℂ)ᶜ) :=
        ⟨⟨hx0, hx1, hy0, hy1⟩, by simp⟩
      have hnhds : ∀ᶠ s in 𝓝[≠] s₀,
          s ∈ {s : ℂ | -1 < s.re ∧ s.re < 2 ∧ -(R k) < s.im ∧ s.im < R k} ∩ ((P.erase s₀ : Set ℂ)ᶜ) :=
        nhdsWithin_le_nhds ((hopen_rect.inter hopen_P).mem_nhds hmem)
      filter_upwards [hnhds, self_mem_nhdsWithin] with s ⟨hs_int, hs_er⟩ hs_ne
      have hs_rect : s ∈ Set.uIcc (-1 : ℝ) 2 ×ℂ Set.uIcc (-(R k)) (R k) := by
        refine ⟨?_, ?_⟩
        · rw [Set.uIcc_of_le (by norm_num)]; exact ⟨le_of_lt hs_int.1, le_of_lt hs_int.2.1⟩
        · rw [Set.uIcc_of_le (by linarith)]; exact ⟨le_of_lt hs_int.2.2.1, le_of_lt hs_int.2.2.2⟩
      have hs_notP : s ∉ P := fun h => hs_er (Finset.mem_erase.mpr ⟨hs_ne, h⟩)
      exact hF_diff_rect s hs_rect hs_notP
    -- Build the holomorphic difference `g` on the closed rectangle and apply `meromorphic_rect_integral_eq_two_pi_I_sum_res`:
    rcases exists_differentiableOn_update_finset P r_fn hF_diff_rect hP_lim hP_punct with ⟨g, hg_eq, hg_diff⟩
    let f_mod : ℂ → ℂ := fun s => g s + ∑ s₀ ∈ P, r_fn s₀ / (s - s₀)
    have hf_mod_diff : DifferentiableOn ℂ (fun s => f_mod s - ∑ s₀ ∈ P, r_fn s₀ / (s - s₀))
        (Set.uIcc (-1 : ℝ) 2 ×ℂ Set.uIcc (-(R k)) (R k)) := by
      simpa only [f_mod, add_sub_cancel_right] using hg_diff
    have hf_mod_eq : ∀ s : ℂ, s ∉ P → f_mod s = F s := fun s hs => by
      simp [f_mod, hg_eq s hs]
    have hrect := meromorphic_rect_integral_eq_two_pi_I_sum_res (f := f_mod)
      (by norm_num : (-1 : ℝ) < 2) hRk_pos P r_fn hP_in hf_mod_diff
    -- On the 4 boundary segments, `s ∉ P`, so `f_mod = F`:
    have hbot_congr : (∫ σ in (-1 : ℝ)..2, f_mod ((σ : ℂ) + ((-R k : ℝ) : ℂ) * Complex.I)) =
        ∫ σ in (-1 : ℝ)..2, F ((σ : ℂ) + ((-R k : ℝ) : ℂ) * Complex.I) := by
      refine intervalIntegral.integral_congr fun σ _ => hf_mod_eq _ fun h => ?_
      have := (hP_in _ h).2.2.1; simp at this
    have htop_congr : (∫ σ in (-1 : ℝ)..2, f_mod ((σ : ℂ) + (R k : ℂ) * Complex.I)) =
        ∫ σ in (-1 : ℝ)..2, F ((σ : ℂ) + (R k : ℂ) * Complex.I) := by
      refine intervalIntegral.integral_congr fun σ _ => hf_mod_eq _ fun h => ?_
      have := (hP_in _ h).2.2.2; simp at this
    have hright_congr : (∫ y in (-R k)..(R k), f_mod ((2 : ℂ) + (y : ℂ) * Complex.I)) =
        ∫ y in (-R k)..(R k), F ((2 : ℂ) + (y : ℂ) * Complex.I) := by
      refine intervalIntegral.integral_congr fun y _ => hf_mod_eq _ fun h => ?_
      have := (hP_in _ h).2.1; simp at this
    have hleft_congr : (∫ y in (-R k)..(R k), f_mod ((-1 : ℂ) + (y : ℂ) * Complex.I)) =
        ∫ y in (-R k)..(R k), F ((-1 : ℂ) + (y : ℂ) * Complex.I) := by
      refine intervalIntegral.integral_congr fun y _ => hf_mod_eq _ fun h => ?_
      have := (hP_in _ h).1; simp at this
    rw [hbot_congr, htop_congr] at hrect
    rw [show ((2 : ℝ) : ℂ) = (2 : ℂ) by norm_num, show ((-1 : ℝ) : ℂ) = (-1 : ℂ) by norm_num] at hrect
    rw [hright_congr, hleft_congr] at hrect
    -- Evaluate `∑ s₀ ∈ P, r_fn s₀ = r₁ + r_r + r_l + ∑ ρ ∈ Z k, r_zero ρ`:
    have hsum_P : ∑ s₀ ∈ P, r_fn s₀ = r₁ + r_r + r_l + ∑ ρ ∈ Z k, r_zero ρ := by
      have h1_not : (1 : ℂ) ∉ insert p_r (insert p_l P_z) := by
        simp only [Finset.mem_insert, P_z, Finset.mem_image, not_or, not_exists, not_and]
        refine ⟨?_, ?_, fun ρ _ h => ?_⟩
        · intro h; have := congrArg Complex.re h; simp [p_r] at this; norm_num at this
        · intro h; have := congrArg Complex.re h; simp [p_l] at this; norm_num at this
        · have := congrArg Complex.re h; simp at this; linarith [ρ.2.2.1]
      have hpr_not : p_r ∉ insert p_l P_z := by
        simp only [Finset.mem_insert, P_z, Finset.mem_image, not_or, not_exists, not_and]
        refine ⟨?_, fun ρ _ h => ?_⟩
        · intro h; have := congrArg Complex.re h; simp [p_r, p_l] at this; norm_num at this
        · have := congrArg Complex.re h; simp [p_r] at this; linarith [ρ.2.2.1]
      have hpl_not : p_l ∉ P_z := by
        simp only [P_z, Finset.mem_image, not_exists, not_and]
        intro ρ _ h; have := congrArg Complex.re h; simp [p_l] at this; linarith [ρ.2.1]
      rw [show P = insert 1 (insert p_r (insert p_l P_z)) from rfl,
        Finset.sum_insert h1_not, Finset.sum_insert hpr_not, Finset.sum_insert hpl_not]
      have hr1 : r_fn 1 = r₁ := by simp [r_fn]
      have hrr : r_fn p_r = r_r := by
        have hne : p_r ≠ 1 := by intro h; have := congrArg Complex.re h; simp [p_r] at this; norm_num at this
        simp [r_fn, hne]
      have hrl : r_fn p_l = r_l := by
        have hne1 : p_l ≠ 1 := by intro h; have := congrArg Complex.re h; simp [p_l] at this; norm_num at this
        have hner : p_l ≠ p_r := by intro h; have := congrArg Complex.re h; simp [p_l, p_r] at this; norm_num at this
        simp [r_fn, hne1, hner]
      have hPz_sum : ∑ s₀ ∈ P_z, r_fn s₀ = ∑ ρ ∈ Z k, r_zero ρ := by
        rw [Finset.sum_image (fun a _ b _ h => Subtype.ext h)]
        refine Finset.sum_congr rfl fun ρ _ => ?_
        have hne1 : ρ.1 ≠ 1 := by intro h; have := congrArg Complex.re h; simp at this; linarith [ρ.2.2.1]
        have hner : ρ.1 ≠ p_r := by intro h; have := congrArg Complex.re h; simp [p_r] at this; linarith [ρ.2.2.1]
        have hnel : ρ.1 ≠ p_l := by intro h; have := congrArg Complex.re h; simp [p_l] at this; linarith [ρ.2.1]
        simp [r_fn, hne1, hner, hnel, ρ.2.1, ρ.2.2.1, ρ.2.2.2]
      rw [hr1, hrr, hrl, hPz_sum]; ring
    -- Divide `hrect` by `2 * π * I`:
    have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
    have hdiv := congrArg (fun z : ℂ => (1 / (2 * Real.pi * Complex.I : ℂ)) * z) hrect
    rw [hsum_P] at hdiv
    have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hsimp_lhs :
        (1 / (2 * Real.pi * Complex.I : ℂ)) *
          ((∫ σ in (-1 : ℝ)..2, F ((σ : ℂ) + ((-R k : ℝ) : ℂ) * Complex.I)) -
           (∫ σ in (-1 : ℝ)..2, F ((σ : ℂ) + (R k : ℂ) * Complex.I)) +
           Complex.I * (∫ y in (-R k)..(R k), F ((2 : ℂ) + (y : ℂ) * Complex.I)) -
           Complex.I * (∫ y in (-R k)..(R k), F ((-1 : ℂ) + (y : ℂ) * Complex.I))) =
        (1 / (2 * Real.pi * Complex.I) : ℂ) *
          ((∫ σ in (-1 : ℝ)..2, F ((σ : ℂ) + ((-R k : ℝ) : ℂ) * Complex.I)) -
           (∫ σ in (-1 : ℝ)..2, F ((σ : ℂ) + (R k : ℂ) * Complex.I))) +
        ((1 / (2 * Real.pi) : ℝ) : ℂ) * (∫ y in (-R k)..(R k), F ((2 : ℂ) + (y : ℂ) * Complex.I)) -
        ((1 / (2 * Real.pi) : ℝ) : ℂ) * (∫ y in (-R k)..(R k), F ((-1 : ℂ) + (y : ℂ) * Complex.I)) := by
      push_cast; field_simp [hpi_ne, Complex.I_ne_zero]
    have hsimp_rhs :
        (1 / (2 * Real.pi * Complex.I : ℂ)) * ((2 * Real.pi * Complex.I : ℂ) * (r₁ + r_r + r_l + ∑ ρ ∈ Z k, r_zero ρ)) =
        r₁ + r_r + r_l + ∑ ρ ∈ Z k, r_zero ρ := by
      field_simp [h2piI]
    rw [hsimp_lhs, hsimp_rhs] at hdiv
    exact hdiv
  -- Now pass to the limit `k → ∞` on both sides of `hrect_k`:
  -- (1) Horizontal integrals vanish:
  have hhoriz_zero : Tendsto (fun k : ℕ =>
      (1 / (2 * Real.pi * Complex.I) : ℂ) *
        ((∫ σ in (-1 : ℝ)..2, F ((σ : ℂ) + ((-R k : ℝ) : ℂ) * Complex.I)) -
         (∫ σ in (-1 : ℝ)..2, F ((σ : ℂ) + (R k : ℂ) * Complex.I))))
      atTop (𝓝 0) := by
    have hbound_side : ∀ (sgn : ℝ), |sgn| = 1 →
        Tendsto (fun k : ℕ => ∫ σ in (-1 : ℝ)..2, F ((σ : ℂ) + ((sgn * R k : ℝ) : ℂ) * Complex.I))
          atTop (𝓝 0) := by
      intro sgn hsgn
      have hlim_aux := (tendsto_log_sq_div_sq_zero t).comp (tendsto_add_atTop_nat k₀)
      have hlim_scaled := hlim_aux.const_mul (6 * Ch * x ^ (3 / 2 : ℝ))
      simp only [mul_zero] at hlim_scaled
      refine squeeze_zero_norm (a := fun k : ℕ =>
          6 * Ch * x ^ (3 / 2 : ℝ) *
            ((Real.log (132 * (((k + k₀ : ℕ) : ℝ) + 1))) ^ 2 /
              ((((k + k₀ : ℕ) : ℝ) - |t|) ^ 2 - 1))) (fun k => ?_) hlim_scaled
      have hRk_ge : ((k + k₀ : ℕ) : ℝ) ≤ R k := hR_lo k
      have hk_ge_t : |t| + 4 ≤ ((k + k₀ : ℕ) : ℝ) := by
        have h1 : |t| + 4 ≤ (k₀ : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast le_max_right 5 _)
        have h2 : (k₀ : ℝ) ≤ ((k + k₀ : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left k₀ k
        linarith

      have hpt : ∀ σ ∈ Set.uIoc (-1 : ℝ) 2,
          ‖F ((σ : ℂ) + ((sgn * R k : ℝ) : ℂ) * Complex.I)‖ ≤
          Ch * (Real.log (132 * (((k + k₀ : ℕ) : ℝ) + 1))) ^ 2 * x ^ (3 / 2 : ℝ) *
            (2 / ((((k + k₀ : ℕ) : ℝ) - |t|) ^ 2 - 1)) := by
        intro σ hσ
        rw [Set.uIoc_of_le (by norm_num)] at hσ
        have hσlo : -1 ≤ σ := le_of_lt hσ.1
        have hσhi : σ ≤ 2 := hσ.2
        have harg : (σ : ℂ) + ((sgn * R k : ℝ) : ℂ) * Complex.I =
            (σ : ℂ) + Complex.I * ((sgn * R k : ℝ) : ℂ) := by ring
        dsimp only [F]
        rw [harg, norm_mul, norm_mul]
        have h1 : ‖-deriv riemannZeta ((σ : ℂ) + Complex.I * ((sgn * R k : ℝ) : ℂ)) /
            riemannZeta ((σ : ℂ) + Complex.I * ((sgn * R k : ℝ) : ℂ))‖ ≤
            Ch * (Real.log (132 * (((k + k₀ : ℕ) : ℝ) + 1))) ^ 2 := by
          rcases eq_or_eq_neg_of_abs_eq hsgn with rfl | rfl
          · simpa using (hR_bd k hσlo hσhi).2.2.1
          · simpa using (hR_bd k hσlo hσhi).2.2.2
        have h2 : ‖(x : ℂ) ^ (((σ : ℂ) + Complex.I * ((sgn * R k : ℝ) : ℂ)) - (1 / 2 : ℂ))‖ ≤
            x ^ (3 / 2 : ℝ) := by
          rw [Complex.norm_cpow_eq_rpow_re_of_pos hx_pos]
          refine Real.rpow_le_rpow_of_exponent_le hx ?_
          simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
            Complex.I_re, Complex.I_im, Complex.ofReal_im, Complex.div_ofNat_re, Complex.one_re]
          linarith
        have h3 : ‖montgomeryKernel t ((σ : ℂ) + Complex.I * ((sgn * R k : ℝ) : ℂ))‖ ≤
            2 / ((((k + k₀ : ℕ) : ℝ) - |t|) ^ 2 - 1) := by
          have hker_pair := montgomeryKernel_horizontal_norm_le t σ (R k) (by linarith)
          have hker : ‖montgomeryKernel t ((σ : ℂ) + Complex.I * ((sgn * R k : ℝ) : ℂ))‖ ≤
              2 / (R k - |t|) ^ 2 := by
            rcases eq_or_eq_neg_of_abs_eq hsgn with rfl | rfl
            · simpa using hker_pair.1
            · simpa using hker_pair.2
          refine le_trans hker ?_
          refine div_le_div_of_nonneg_left (by norm_num) (by nlinarith [abs_nonneg t]) ?_
          nlinarith [abs_nonneg t]
        have hm1 := mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
        exact mul_le_mul hm1 h3 (norm_nonneg _) (by positivity)
      have hnorm_int := intervalIntegral.norm_integral_le_of_norm_le_const hpt
      have hlen : |2 - (-1 : ℝ)| = 3 := by norm_num
      rw [hlen] at hnorm_int
      calc ‖∫ σ in (-1 : ℝ)..2, F ((σ : ℂ) + ((sgn * R k : ℝ) : ℂ) * Complex.I)‖
          ≤ Ch * (Real.log (132 * (((k + k₀ : ℕ) : ℝ) + 1))) ^ 2 * x ^ (3 / 2 : ℝ) *
              (2 / ((((k + k₀ : ℕ) : ℝ) - |t|) ^ 2 - 1)) * 3 := hnorm_int
        _ = 6 * Ch * x ^ (3 / 2 : ℝ) *
              ((Real.log (132 * (((k + k₀ : ℕ) : ℝ) + 1))) ^ 2 /
                ((((k + k₀ : ℕ) : ℝ) - |t|) ^ 2 - 1)) := by ring
    have hbot := hbound_side (-1) (by norm_num)
    have htop := hbound_side 1 (by norm_num)
    have hbot' : Tendsto (fun k : ℕ => ∫ σ in (-1 : ℝ)..2, F ((σ : ℂ) + ((-R k : ℝ) : ℂ) * Complex.I))
        atTop (𝓝 0) := by simpa using hbot
    have htop' : Tendsto (fun k : ℕ => ∫ σ in (-1 : ℝ)..2, F ((σ : ℂ) + (R k : ℂ) * Complex.I))
        atTop (𝓝 0) := by simpa using htop
    simpa using (hbot'.sub htop').const_mul (1 / (2 * Real.pi * Complex.I) : ℂ)
  -- (2) Right vertical integral converges to `(1/(2π)) * ∫_ℝ F(2 + i y) dy`:
  have hR_atTop : Tendsto R atTop atTop :=
    tendsto_atTop_mono hR_lo (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat k₀))
  have hR_neg_atBot : Tendsto (fun k => -R k) atTop atBot :=
    tendsto_neg_atTop_atBot.comp hR_atTop
  have hint_right : Integrable (fun y : ℝ => F ((2 : ℂ) + (y : ℂ) * Complex.I)) volume :=
    integrable_montgomery_vertical_right hx t
  have hright_lim : Tendsto (fun k : ℕ =>
      ((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ y in (-R k)..(R k), F ((2 : ℂ) + (y : ℂ) * Complex.I))
      atTop (𝓝 (((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ y : ℝ, F ((2 : ℂ) + (y : ℂ) * Complex.I))) :=
    (intervalIntegral_tendsto_integral hint_right hR_neg_atBot hR_atTop).const_mul _
  -- (3) Left vertical integral converges to `montgomeryLeftIntegral x t`:
  have hint_left : Integrable (fun y : ℝ => F ((-1 : ℂ) + (y : ℂ) * Complex.I)) volume :=
    integrable_montgomery_vertical_left hx t
  have hleft_lim : Tendsto (fun k : ℕ =>
      ((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ y in (-R k)..(R k), F ((-1 : ℂ) + (y : ℂ) * Complex.I))
      atTop (𝓝 (montgomeryLeftIntegral x t)) := by
    have hlim := (intervalIntegral_tendsto_integral hint_left hR_neg_atBot hR_atTop).const_mul
      ((1 / (2 * Real.pi) : ℝ) : ℂ)
    have heq_left : ((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ y : ℝ, F ((-1 : ℂ) + (y : ℂ) * Complex.I) =
        montgomeryLeftIntegral x t := by
      unfold montgomeryLeftIntegral
      refine congrArg (fun z : ℂ => ((1 / (2 * Real.pi) : ℝ) : ℂ) * z) ?_
      refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
      have harg : (-1 : ℂ) + (y : ℂ) * Complex.I = (-1 : ℂ) + Complex.I * (y : ℂ) := by ring
      have hexp : ((-1 : ℂ) + Complex.I * (y : ℂ)) - (1 / 2 : ℂ) = -(3 / 2 : ℂ) + Complex.I * (y : ℂ) := by ring
      dsimp only [F]; rw [harg, hexp]
    rwa [heq_left] at hlim
  -- (4) Zero sum `∑ ρ ∈ Z k, r_zero ρ` converges to `∑' ρ, r_zero ρ`:
  have hsumm_rzero : Summable r_zero := by
    have hs := (montgomery_zero_sum_summable hx t).neg
    refine hs.congr fun ρ => ?_
    simp only [r_zero]; ring
  have hzero_lim : Tendsto (fun k : ℕ => ∑ ρ ∈ Z k, r_zero ρ) atTop (𝓝 (∑' ρ : NontrivialZetaZero, r_zero ρ)) := by
    have hhas : HasSum r_zero (∑' ρ : NontrivialZetaZero, r_zero ρ) := hsumm_rzero.hasSum
    refine hhas.comp ?_
    change Tendsto Z atTop atTop
    rw [Filter.tendsto_atTop_atTop]
    intro s
    have hbdd : ∃ M : ℝ, ∀ ρ ∈ s, |ρ.1.im| < M :=
      ⟨(∑ ρ ∈ s, ‖ρ.1‖) + 1, fun ρ hρ => by
        have h1 : |ρ.1.im| ≤ ‖ρ.1‖ := Complex.abs_im_le_norm ρ.1
        have h2 : ‖ρ.1‖ ≤ ∑ ρ' ∈ s, ‖ρ'.1‖ :=
          Finset.single_le_sum (f := fun ρ' : NontrivialZetaZero => ‖ρ'.1‖) (fun _ _ => norm_nonneg _) hρ
        linarith⟩
    rcases hbdd with ⟨M, hM⟩
    refine ⟨Nat.ceil (max M 0), fun k hk ρ hρ => ?_⟩
    have hM_le : M ≤ R k := by
      have h1 : M ≤ max M 0 := le_max_left _ _
      have h2 : max M 0 ≤ (Nat.ceil (max M 0) : ℝ) := Nat.le_ceil _
      have h3 : (Nat.ceil (max M 0) : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      have h4 : (k : ℝ) ≤ ((k + k₀ : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right k k₀
      linarith [hR_lo k]
    exact (Set.Finite.mem_toFinset _).mpr (lt_of_lt_of_le (hM ρ hρ) hM_le)
  -- Combine limits via `tendsto_nhds_unique`:
  have hlhs_lim := (hhoriz_zero.add hright_lim).sub hleft_lim
  have hrhs_lim := (tendsto_const_nhds (x := r₁ + r_r + r_l)).add hzero_lim
  have heq_lim : (0 + ((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ y : ℝ, F ((2 : ℂ) + (y : ℂ) * Complex.I)) -
      montgomeryLeftIntegral x t =
      r₁ + r_r + r_l + ∑' ρ : NontrivialZetaZero, r_zero ρ :=
    tendsto_nhds_unique hlhs_lim (hrhs_lim.congr fun k => (hrect_k k).symm)
  -- Rewrite the right vertical integral via `montgomery_right_integral_sub_residue_eq`:
  have hI2_eq : ((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ y : ℝ, F ((2 : ℂ) + (y : ℂ) * Complex.I) =
      ((1 / (2 * Real.pi) : ℝ) : ℂ) *
        (∫ y : ℝ, (-deriv riemannZeta ((2 : ℂ) + Complex.I * (y : ℂ)) /
            riemannZeta ((2 : ℂ) + Complex.I * (y : ℂ))) *
          ((x : ℂ) ^ ((3 / 2 : ℂ) + Complex.I * (y : ℂ))) *
          montgomeryKernel t ((2 : ℂ) + Complex.I * (y : ℂ))) := by
    refine congrArg (fun z : ℂ => ((1 / (2 * Real.pi) : ℝ) : ℂ) * z) ?_
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    have harg : (2 : ℂ) + (y : ℂ) * Complex.I = (2 : ℂ) + Complex.I * (y : ℂ) := by ring
    have hexp : ((2 : ℂ) + Complex.I * (y : ℂ)) - (1 / 2 : ℂ) = (3 / 2 : ℂ) + Complex.I * (y : ℂ) := by ring
    dsimp only [F]; rw [harg, hexp]
  have htsum_neg : ∑' ρ : NontrivialZetaZero, r_zero ρ =
      -(∑' ρ : NontrivialZetaZero,
        (riemannXiZeroMult ρ : ℂ) * ((x : ℂ) ^ (ρ.1 - (1 / 2 : ℂ))) * montgomeryKernel t ρ.1) := by
    rw [← tsum_neg]
    refine tsum_congr fun ρ => ?_
    simp only [r_zero]; ring
  rw [zero_add, hI2_eq, htsum_neg] at heq_lim
  have hright_sub := montgomery_right_integral_sub_residue_eq hx t
  -- Solve for the zero sum:
  have hfinal :
      (∑' ρ : NontrivialZetaZero,
        (riemannXiZeroMult ρ : ℂ) * ((x : ℂ) ^ (ρ.1 - (1 / 2 : ℂ))) * montgomeryKernel t ρ.1) =
      -(((1 / (2 * Real.pi) : ℝ) : ℂ) *
          (∫ y : ℝ, (-deriv riemannZeta ((2 : ℂ) + Complex.I * (y : ℂ)) /
              riemannZeta ((2 : ℂ) + Complex.I * (y : ℂ))) *
            ((x : ℂ) ^ ((3 / 2 : ℂ) + Complex.I * (y : ℂ))) *
            montgomeryKernel t ((2 : ℂ) + Complex.I * (y : ℂ))) - r_r) +
      r₁ + r_l + montgomeryLeftIntegral x t := by
    linear_combination heq_lim
  rw [hfinal]
  dsimp only [r_r, p_r, r₁, r_l, p_l]
  rw [hright_sub]
  ring

/-- **MONTGOMERY (1973) EXPLICIT FORMULA UNDER THE RIEMANN HYPOTHESIS**:
    Assuming `RiemannHypothesis`, every nontrivial zero has `ρ = 1/2 + i γ`, so the zero side
    becomes the exact Cauchy-weighted sum
      `∑'_ρ m_ρ * 2 * x^(i γ) / (1 + (t - γ)^2)`. -/
theorem montgomery_explicit_formula_rh (hRH : RiemannHypothesis) {x : ℝ} (hx : 1 ≤ x) (t : ℝ) :
    (∑' ρ : NontrivialZetaZero,
      (riemannXiZeroMult ρ : ℂ) * (2 : ℂ) * Complex.exp (Complex.I * ((ρ.1.im * Real.log x : ℝ) : ℂ)) /
        ((1 + (t - ρ.1.im) ^ 2 : ℝ) : ℂ)) =
    -(x : ℂ) ^ (Complex.I * (t : ℂ)) *
      (MontgomeryPairCorrelation.dirichletPoly (Nat.floor x)
          (MontgomeryPairCorrelation.vonMangoldtCoeff x) t +
       ∑' n : ℕ, if Nat.floor x < n then
         (ArithmeticFunction.vonMangoldt n : ℂ) * ((x / ((n : ℝ) * Real.sqrt (n : ℝ)) : ℝ) : ℂ) *
           Complex.exp (-(Complex.I * (Real.log (n : ℝ) : ℂ) * (t : ℂ)))
       else 0) +
    ((x : ℂ) ^ (1 / 2 : ℂ) * montgomeryKernel t 1) +
    ((-deriv riemannZeta (-(1 / 2 : ℂ) + Complex.I * (t : ℂ)) /
        riemannZeta (-(1 / 2 : ℂ) + Complex.I * (t : ℂ))) *
      ((x : ℂ) ^ ((-1 : ℂ) + Complex.I * (t : ℂ)))) +
    montgomeryLeftIntegral x t := by
  have hx_pos : 0 < x := by linarith
  have hx_ne : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hx_pos)
  rw [← montgomery_explicit_formula_unconditional hx t]
  refine tsum_congr fun ρ => ?_
  have hnot_triv : ¬ ∃ n : ℕ, ρ.1 = -2 * (↑n + 1) := by
    rintro ⟨n, hn⟩
    have hre : ρ.1.re = -2 * ((n : ℝ) + 1) := by rw [hn]; simp
    have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith [ρ.2.1]
  have hne1 : ρ.1 ≠ 1 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith [ρ.2.2.1]
  have hre_half : ρ.1.re = 1 / 2 := hRH ρ.1 ρ.2.2.2 hnot_triv hne1
  have hρ_eq : ρ.1 = (1 / 2 : ℂ) + Complex.I * (ρ.1.im : ℂ) := by
    apply Complex.ext <;> simp [hre_half]
  have hpow : (x : ℂ) ^ (ρ.1 - (1 / 2 : ℂ)) =
      Complex.exp (Complex.I * ((ρ.1.im * Real.log x : ℝ) : ℂ)) := by
    conv_lhs => rw [hρ_eq]
    rw [add_sub_cancel_left, Complex.cpow_def_of_ne_zero hx_ne,
      ← Complex.ofReal_log (le_of_lt hx_pos)]
    congr 1; push_cast; ring
  have hker : montgomeryKernel t ρ.1 = (2 : ℂ) / ((1 + (t - ρ.1.im) ^ 2 : ℝ) : ℂ) := by
    conv_lhs => rw [hρ_eq]
    exact montgomeryKernel_critical_line t ρ.1.im
  rw [hpow, hker]
  ring

end ZetaZeroDensityFoundation
