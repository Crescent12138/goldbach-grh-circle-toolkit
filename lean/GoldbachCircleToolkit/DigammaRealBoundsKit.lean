/-
Copyright (c) 2026 waw129420-tech. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

L2 General Pure-Mathlib Special Functions & Analytic Number Theory Toolkit:
Real-Axis Digamma (`Complex.digamma`) Convexity Bounds, Mittag-Leffler Series on
`Re(w) > 1/2`, Compact-Interval Norm Bound, and Odd Trivial-Zero Series Identity.

Provides:
1. `digamma_ofReal_eq`: `Complex.digamma (x : ℂ) = ((deriv Real.Gamma x / Real.Gamma x : ℝ) : ℂ)`
   for `x > 0`.
2. `digamma_real_bounds`: `Real.log (x - 1) ≤ (Complex.digamma (x : ℂ)).re ≤ Real.log x`
   for `x > 1` (via `Real.convexOn_log_Gamma`).
3. `digamma_re_le_log_add_one_sub_inv` and `digamma_re_le_log`:
   `(Complex.digamma (x : ℂ)).re ≤ Real.log (x + 1) - 1 / x ≤ Real.log x` for all `x > 0`.
4. `hasSum_digamma`: Mittag-Leffler series
   `∑' k : ℕ, (1 / (k + 1) - 1 / (k + w)) = Complex.digamma w - Complex.digamma 1`
   for `1 / 2 < w.re`.
5. `norm_digamma_real_le_three`: `‖Complex.digamma (x : ℂ)‖ ≤ 3` for `1 ≤ x ≤ 2`.
6. `oddTrivZeroConst`, `oddTrivZeroConst_bounds` (`0 ≤ c ≤ 2`), and `hasSum_trivZeroOdd`:
   odd-character trivial-zero Mittag-Leffler identity
   `∑' k : ℕ, (1 / (s + (2k + 1)) - 1 / (2k + 1)) = -(1/2 * digamma((s+1)/2) + γ/2 + c)`
   for `0 < s.re`.

Pure Mathlib, zero external axioms.
-/
import Mathlib

open Complex Filter Set Topology
open scoped BigOperators

namespace GoldbachCircleToolkit.DigammaRealBounds

/-! ### Section 1: Real-Axis Digamma Formula & Log-Gamma Convexity Bounds -/

private lemma re_ne_neg_nat {w : ℂ} (hw : 0 < w.re) (m : ℕ) : w ≠ -(m : ℂ) := by
  rintro rfl
  simp at hw
  linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]

private lemma real_ne_neg_nat {x : ℝ} (hx : 0 < x) (m : ℕ) : x ≠ -(m : ℝ) := by
  intro h
  have := (Nat.cast_nonneg m : (0 : ℝ) ≤ m)
  linarith

private lemma deriv_Gamma_ofReal {x : ℝ} (hx : 0 < x) :
    deriv Complex.Gamma (x : ℂ) = ((deriv Real.Gamma x : ℝ) : ℂ) := by
  have hf : DifferentiableAt ℂ Complex.Gamma (x : ℂ) :=
    Complex.differentiableAt_Gamma _ (re_ne_neg_nat (by simpa using hx))
  have hg : HasDerivAt Real.Gamma (deriv Real.Gamma x) x :=
    (Real.differentiableAt_Gamma (real_ne_neg_nat hx)).hasDerivAt
  have h1 := hf.hasDerivAt.comp_ofReal
  have h2 := hg.ofReal_comp
  have h3 : (fun y : ℝ => Complex.Gamma (y : ℂ)) = fun y : ℝ => ((Real.Gamma y : ℝ) : ℂ) :=
    funext Complex.Gamma_ofReal
  rw [h3] at h1
  exact h1.unique h2

/-- Real-axis specialization of `Complex.digamma`:
`Complex.digamma (x : ℂ) = ((deriv Real.Gamma x / Real.Gamma x : ℝ) : ℂ)` for `0 < x`. -/
theorem digamma_ofReal_eq {x : ℝ} (hx : 0 < x) :
    Complex.digamma (x : ℂ) = ((deriv Real.Gamma x / Real.Gamma x : ℝ) : ℂ) := by
  rw [Complex.digamma_def, logDeriv_apply, deriv_Gamma_ofReal hx, Complex.Gamma_ofReal,
    Complex.ofReal_div]

private lemma real_logDeriv_Gamma_bounds {x : ℝ} (hx : 1 < x) :
    Real.log (x - 1) ≤ deriv Real.Gamma x / Real.Gamma x ∧
      deriv Real.Gamma x / Real.Gamma x ≤ Real.log x := by
  have hx0 : 0 < x := by linarith
  have hc := Real.convexOn_log_Gamma
  have hd : HasDerivAt (Real.log ∘ Real.Gamma) (deriv Real.Gamma x / Real.Gamma x) x :=
    ((Real.differentiableAt_Gamma (real_ne_neg_nat hx0)).hasDerivAt).log
      (Real.Gamma_pos_of_pos hx0).ne'
  have hrec : ∀ y : ℝ, 0 < y →
      (Real.log ∘ Real.Gamma) (y + 1) = (Real.log ∘ Real.Gamma) y + Real.log y := by
    intro y hy
    simp only [Function.comp_apply, Real.Gamma_add_one hy.ne',
      Real.log_mul hy.ne' (Real.Gamma_pos_of_pos hy).ne']
    ring
  constructor
  · have h := hc.slope_le_of_hasDerivAt (x := x - 1) (y := x) (mem_Ioi.mpr (by linarith))
      (mem_Ioi.mpr hx0) (by linarith) hd
    rw [slope_def_field] at h
    have h2 := hrec (x - 1) (by linarith)
    rw [sub_add_cancel] at h2
    rw [h2, show x - (x - 1) = (1 : ℝ) by ring, div_one] at h
    linarith
  · have h := hc.le_slope_of_hasDerivAt (x := x) (y := x + 1) (mem_Ioi.mpr hx0)
      (mem_Ioi.mpr (by linarith)) (by linarith) hd
    rw [slope_def_field, hrec x hx0, show x + 1 - x = (1 : ℝ) by ring, div_one] at h
    linarith

/-- Two-sided real-axis digamma bounds for `1 < x` from log-convexity of `Real.Gamma`:
`Real.log (x - 1) ≤ (Complex.digamma (x : ℂ)).re ≤ Real.log x`. -/
theorem digamma_real_bounds {x : ℝ} (hx : 1 < x) :
    Real.log (x - 1) ≤ (Complex.digamma (x : ℂ)).re ∧
      (Complex.digamma (x : ℂ)).re ≤ Real.log x := by
  rw [digamma_ofReal_eq (by linarith), Complex.ofReal_re]
  exact real_logDeriv_Gamma_bounds hx

/-- Refined real-axis upper bound on `Complex.digamma (x : ℂ)` for all `0 < x`:
`(Complex.digamma (x : ℂ)).re ≤ Real.log (x + 1) - 1 / x`. -/
theorem digamma_re_le_log_add_one_sub_inv {x : ℝ} (hx : 0 < x) :
    (Complex.digamma (x : ℂ)).re ≤ Real.log (x + 1) - 1 / x := by
  have hx1 : 1 < x + 1 := by linarith
  have hne : ∀ m : ℕ, (x : ℂ) ≠ -(m : ℂ) := re_ne_neg_nat (by simpa using hx)
  have hrec := Complex.digamma_apply_add_one (x : ℂ) hne
  have hbd := (digamma_real_bounds hx1).2
  have h1 : (Complex.digamma (x : ℂ)).re = (Complex.digamma ((x + 1 : ℝ) : ℂ)).re - 1 / x := by
    have hre := congrArg Complex.re hrec
    have hx1c : (x : ℂ) + 1 = ((x + 1 : ℝ) : ℂ) := by push_cast; rfl
    have hinv : ((x : ℂ)⁻¹).re = 1 / x := by
      rw [← Complex.ofReal_inv, Complex.ofReal_re, one_div]
    rw [hx1c, Complex.add_re, hinv] at hre
    linarith
  linarith

/-- Universal real-axis upper bound `(Complex.digamma (x : ℂ)).re ≤ Real.log x` for all `0 < x`. -/
theorem digamma_re_le_log {x : ℝ} (hx : 0 < x) :
    (Complex.digamma (x : ℂ)).re ≤ Real.log x := by
  have h1 := digamma_re_le_log_add_one_sub_inv hx
  have hlog : Real.log (x + 1) - Real.log x ≤ 1 / x := by
    rw [← Real.log_div (by linarith) hx.ne']
    have h2 := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < (x + 1) / x)
    have h3 : (x + 1) / x - 1 = 1 / x := by field_simp [hx.ne']; ring
    linarith
  linarith

/-! ### Section 2: Mittag-Leffler Series on `Re(w) > 1/2` & Compact Norm Bound -/

private lemma add_ne_zero_of_re_pos (k : ℕ) {w : ℂ} (hw : 0 < w.re) : (k : ℂ) + w ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  simp at this
  linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]

private lemma digamma_term_eq (k : ℕ) {w : ℂ} (hw : 0 < w.re) :
    1 / ((k : ℂ) + 1) - 1 / ((k : ℂ) + w) = (w - 1) / (((k : ℂ) + 1) * ((k : ℂ) + w)) := by
  have h1 : (k : ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero k
  have h2 := add_ne_zero_of_re_pos k hw
  field_simp [h1, h2]
  ring

private lemma summable_inv_add_one_sq : Summable (fun k : ℕ => 1 / ((k : ℝ) + 1) ^ 2) := by
  have h := (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)
  simpa [Nat.cast_add, Nat.cast_one] using h

private lemma digamma_term_norm_le {R : ℝ} {w : ℂ} (hw : 1 / 2 < w.re) (hR : ‖w‖ ≤ R) (k : ℕ) :
    ‖1 / ((k : ℂ) + 1) - 1 / ((k : ℂ) + w)‖ ≤ 2 * (R + 1) * (1 / ((k : ℝ) + 1) ^ 2) := by
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  rw [digamma_term_eq k (by linarith), norm_div, norm_mul]
  have e1 : ‖(k : ℂ) + 1‖ = (k : ℝ) + 1 := by
    rw [show (k : ℂ) + 1 = ((k + 1 : ℕ) : ℂ) by push_cast; ring, Complex.norm_natCast]
    push_cast; ring
  have e2 : (k : ℝ) + 1 / 2 ≤ ‖(k : ℂ) + w‖ := by
    have := Complex.re_le_norm ((k : ℂ) + w)
    simp at this
    linarith
  have e3 : ‖w - 1‖ ≤ R + 1 := by
    calc ‖w - 1‖ ≤ ‖w‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ ≤ R + 1 := by simp; linarith
  have hR1 : 0 ≤ R + 1 := by linarith [norm_nonneg w]
  rw [e1]
  calc ‖w - 1‖ / (((k : ℝ) + 1) * ‖(k : ℂ) + w‖)
        ≤ (R + 1) / (((k : ℝ) + 1) * ((k : ℝ) + 1 / 2)) := by
        apply div_le_div₀ hR1 e3 (by positivity)
        exact mul_le_mul_of_nonneg_left e2 (by positivity)
    _ ≤ 2 * (R + 1) * (1 / ((k : ℝ) + 1) ^ 2) := by
        rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [mul_nonneg (mul_nonneg hR1 hk) (by positivity : (0 : ℝ) ≤ k + 1)]

private lemma summable_digamma_term {w : ℂ} (hw : 1 / 2 < w.re) :
    Summable (fun k : ℕ => 1 / ((k : ℂ) + 1) - 1 / ((k : ℂ) + w)) :=
  Summable.of_norm_bounded (summable_inv_add_one_sq.mul_left _)
    (fun k => digamma_term_norm_le hw le_rfl k)

private lemma digamma_partial_sum (w : ℂ) (hw : 0 < w.re) (N : ℕ) :
    ∑ k ∈ Finset.range N, (1 / ((k : ℂ) + 1) - 1 / ((k : ℂ) + w)) =
      (Complex.digamma w - Complex.digamma 1) +
        (Complex.digamma (1 + N) - Complex.digamma (w + N)) := by
  have e1 : ∀ k : ℕ, 1 / ((k : ℂ) + 1) = (1 + (k : ℂ))⁻¹ := by
    intro k; rw [one_div, add_comm]
  have e2 : ∀ k : ℕ, 1 / ((k : ℂ) + w) = (w + (k : ℂ))⁻¹ := by
    intro k; rw [one_div, add_comm]
  simp_rw [e1, e2]
  rw [Finset.sum_sub_distrib, Complex.digamma_apply_add_nat (re_ne_neg_nat (by simp)) N,
    Complex.digamma_apply_add_nat (re_ne_neg_nat hw) N]
  ring

private lemma real_digamma_diff_tendsto_zero {x : ℝ} (hx : 0 < x) :
    Tendsto (fun N : ℕ => deriv Real.Gamma (1 + N) / Real.Gamma (1 + N) -
      deriv Real.Gamma (x + N) / Real.Gamma (x + N)) atTop (𝓝 0) := by
  have hN : Tendsto (fun N : ℕ => (N : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hl : Tendsto (fun N : ℕ => -(Real.log ((N : ℝ) + x) - Real.log N)) atTop (𝓝 0) := by
    have := ((Real.tendsto_log_comp_add_sub_log x).comp hN).neg
    rw [neg_zero] at this
    exact this
  have hu : Tendsto (fun N : ℕ => (Real.log ((N : ℝ) + 1) - Real.log N) -
      (Real.log ((N : ℝ) + (x - 1)) - Real.log N)) atTop (𝓝 0) := by
    have := ((Real.tendsto_log_comp_add_sub_log 1).comp hN).sub
      ((Real.tendsto_log_comp_add_sub_log (x - 1)).comp hN)
    rw [sub_zero] at this
    exact this
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu
  · filter_upwards [eventually_ge_atTop 1] with N hN1
    have hN1' : (1 : ℝ) ≤ N := by exact_mod_cast hN1
    have b1 := (real_logDeriv_Gamma_bounds (x := 1 + N) (by linarith)).1
    have b2 := (real_logDeriv_Gamma_bounds (x := x + N) (by linarith)).2
    rw [show (1 : ℝ) + N - 1 = N by ring] at b1
    have e : Real.log ((N : ℝ) + x) = Real.log (x + N) := by rw [add_comm]
    linarith
  · filter_upwards [eventually_ge_atTop 1] with N hN1
    have hN1' : (1 : ℝ) ≤ N := by exact_mod_cast hN1
    have b1 := (real_logDeriv_Gamma_bounds (x := 1 + N) (by linarith)).2
    have b2 := (real_logDeriv_Gamma_bounds (x := x + N) (by linarith)).1
    have e1 : Real.log ((N : ℝ) + 1) = Real.log (1 + N) := by rw [add_comm]
    have e2 : Real.log ((N : ℝ) + (x - 1)) = Real.log (x + N - 1) := by ring_nf
    linarith

private lemma hasSum_digamma_real {x : ℝ} (hx : 1 / 2 < x) :
    HasSum (fun k : ℕ => 1 / ((k : ℂ) + 1) - 1 / ((k : ℂ) + x))
      (Complex.digamma x - Complex.digamma 1) := by
  have hx0 : 0 < x := by linarith
  have hs := summable_digamma_term (w := (x : ℂ)) (by simpa using hx)
  have key : Tendsto (fun N : ℕ => Complex.digamma (1 + N) - Complex.digamma ((x : ℂ) + N))
      atTop (𝓝 0) := by
    have h := (Complex.continuous_ofReal.tendsto 0).comp (real_digamma_diff_tendsto_zero hx0)
    rw [Complex.ofReal_zero] at h
    refine h.congr' (Eventually.of_forall fun N => ?_)
    simp only [Function.comp_apply, Complex.ofReal_sub]
    rw [← digamma_ofReal_eq (x := 1 + N) (by positivity),
      ← digamma_ofReal_eq (x := x + N) (by positivity)]
    push_cast
    rfl
  have hlim := (tendsto_const_nhds (x := Complex.digamma x - Complex.digamma 1)).add key
  rw [add_zero] at hlim
  have hlim' : Tendsto (fun N : ℕ => ∑ k ∈ Finset.range N,
      (1 / ((k : ℂ) + 1) - 1 / ((k : ℂ) + x))) atTop
      (𝓝 (Complex.digamma x - Complex.digamma 1)) := by
    simp_rw [digamma_partial_sum (x : ℂ) (by simpa using hx0)]
    exact hlim
  have := tendsto_nhds_unique hs.hasSum.tendsto_sum_nat hlim'
  rw [← this]
  exact hs.hasSum

/-- Mittag-Leffler partial-fraction series for `Complex.digamma` on `Re(w) > 1 / 2`:
`HasSum (fun k : ℕ => 1 / (k + 1) - 1 / (k + w)) (Complex.digamma w - Complex.digamma 1)`. -/
theorem hasSum_digamma {w : ℂ} (hw : 1 / 2 < w.re) :
    HasSum (fun k : ℕ => 1 / ((k : ℂ) + 1) - 1 / ((k : ℂ) + w))
      (Complex.digamma w - Complex.digamma 1) := by
  have isOpen_U : IsOpen {z : ℂ | 1 / 2 < z.re} :=
    isOpen_lt continuous_const Complex.continuous_re
  have hU : IsPreconnected {z : ℂ | 1 / 2 < z.re} :=
    (convex_halfSpace_re_gt (1 / 2)).isPreconnected
  have hdiffS : DifferentiableOn ℂ (fun z : ℂ => ∑' k : ℕ, (1 / ((k : ℂ) + 1) - 1 / ((k : ℂ) + z)))
      {z : ℂ | 1 / 2 < z.re} := by
    intro z hz
    set R := ‖z‖ + 1
    have hV : IsOpen ({z : ℂ | 1 / 2 < z.re} ∩ Metric.ball 0 R) :=
      isOpen_U.inter Metric.isOpen_ball
    have hD := Complex.differentiableOn_tsum_of_summable_norm
      (U := {z : ℂ | 1 / 2 < z.re} ∩ Metric.ball 0 R)
      (F := fun (k : ℕ) (z : ℂ) => 1 / ((k : ℂ) + 1) - 1 / ((k : ℂ) + z))
      (summable_inv_add_one_sq.mul_left (2 * (R + 1))) ?_ hV ?_
    · have hzV : z ∈ {z : ℂ | 1 / 2 < z.re} ∩ Metric.ball 0 R := ⟨hz, by simp [R]⟩
      exact (hD.differentiableAt (hV.mem_nhds hzV)).differentiableWithinAt
    · intro k z' hz'
      have hre : (1 : ℝ) / 2 < z'.re := hz'.1
      have hne := add_ne_zero_of_re_pos k (w := z') (by linarith)
      apply DifferentiableAt.differentiableWithinAt
      fun_prop (disch := exact hne)
    · intro k z' hz'
      have hre : (1 : ℝ) / 2 < z'.re := hz'.1
      have hb : ‖z'‖ < R := by simpa using hz'.2
      exact digamma_term_norm_le hre hb.le k
  have hS := hdiffS.analyticOnNhd isOpen_U
  have hP : AnalyticOnNhd ℂ (fun z => Complex.digamma z - Complex.digamma 1)
      {z : ℂ | 1 / 2 < z.re} := by
    have hG : DifferentiableOn ℂ Complex.Gamma {z : ℂ | 1 / 2 < z.re} := fun z hz =>
      (Complex.differentiableAt_Gamma z
        (re_ne_neg_nat (by have h : (1 : ℝ) / 2 < z.re := hz; linarith))).differentiableWithinAt
    have hGa : AnalyticOnNhd ℂ Complex.Gamma {z : ℂ | 1 / 2 < z.re} := hG.analyticOnNhd isOpen_U
    have hdig : AnalyticOnNhd ℂ Complex.digamma {z : ℂ | 1 / 2 < z.re} := by
      have : Complex.digamma = fun z => deriv Complex.Gamma z / Complex.Gamma z := by
        funext z; rw [Complex.digamma_def, logDeriv_apply]
      rw [this]
      exact hGa.deriv.div hGa fun z hz =>
        Complex.Gamma_ne_zero_of_re_pos (by have h : (1 : ℝ) / 2 < z.re := hz; linarith)
    exact hdig.sub analyticOnNhd_const
  have h1U : (1 : ℂ) ∈ {z : ℂ | 1 / 2 < z.re} := by
    show (1 : ℝ) / 2 < (1 : ℂ).re
    norm_num
  have hfreq : ∃ᶠ z in 𝓝[≠] (1 : ℂ),
      (∑' k : ℕ, (1 / ((k : ℂ) + 1) - 1 / ((k : ℂ) + z))) =
        Complex.digamma z - Complex.digamma 1 := by
    let f : ℕ → ℂ := fun n => ((1 + 1 / ((n : ℝ) + 1) : ℝ) : ℂ)
    have hf : Tendsto f atTop (𝓝[≠] (1 : ℂ)) := by
      rw [tendsto_nhdsWithin_iff]
      constructor
      · have h0 : Tendsto (fun n : ℕ => (1 + 1 / ((n : ℝ) + 1) : ℝ)) atTop (𝓝 (1 + 0)) :=
          tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
        rw [add_zero] at h0
        have h1 := (Complex.continuous_ofReal.tendsto 1).comp h0
        rw [Complex.ofReal_one] at h1
        exact h1
      · refine Eventually.of_forall fun n => ?_
        simp only [f, Set.mem_compl_iff, Set.mem_singleton_iff]
        rw [← Complex.ofReal_one, Complex.ofReal_inj]
        have : 0 < 1 / ((n : ℝ) + 1) := by positivity
        intro h
        linarith
    refine hf.frequently (Eventually.frequently (Eventually.of_forall fun n => ?_))
    have : 0 < 1 / ((n : ℝ) + 1) := by positivity
    exact (hasSum_digamma_real (x := 1 + 1 / ((n : ℝ) + 1)) (by linarith)).tsum_eq
  have hEq := hS.eqOn_of_preconnected_of_frequently_eq hP hU h1U hfreq
  have e : (∑' k : ℕ, (1 / ((k : ℂ) + 1) - 1 / ((k : ℂ) + w))) =
      Complex.digamma w - Complex.digamma 1 := hEq hw
  rw [← e]
  exact (summable_digamma_term hw).hasSum

/-- Explicit norm bound on `[1, 2]`: `‖Complex.digamma (x : ℂ)‖ ≤ 3`. -/
theorem norm_digamma_real_le_three {x : ℝ} (hx1 : 1 ≤ x) (hx2 : x ≤ 2) :
    ‖Complex.digamma (x : ℂ)‖ ≤ 3 := by
  have hw : 1 / 2 < ((x : ℂ)).re := by simp; linarith
  have hs := hasSum_digamma hw
  have hdom : Summable (fun k : ℕ => 1 / ((k : ℝ) + 1) ^ 2) := summable_inv_add_one_sq
  have hterm : ∀ k : ℕ, ‖1 / ((k : ℂ) + 1) - 1 / ((k : ℂ) + (x : ℂ))‖ ≤ 1 / ((k : ℝ) + 1) ^ 2 := by
    intro k
    have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
    have hkx : (k : ℝ) + x ≠ 0 := by positivity
    have hk1c : (k : ℂ) + 1 ≠ 0 := by exact_mod_cast hk1
    have hkxc : (k : ℂ) + (x : ℂ) ≠ 0 := by exact_mod_cast hkx
    have hreal : (1 / ((k : ℂ) + 1) - 1 / ((k : ℂ) + (x : ℂ))) =
        (((x - 1) / (((k : ℝ) + 1) * ((k : ℝ) + x)) : ℝ) : ℂ) := by
      push_cast; field_simp [hk1c, hkxc]; ring
    rw [hreal, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hnum : x - 1 ≤ 1 := by linarith
    have hden : ((k : ℝ) + 1) ^ 2 ≤ ((k : ℝ) + 1) * ((k : ℝ) + x) := by nlinarith
    exact div_le_div₀ zero_le_one hnum (by positivity) hden
  have hns := hdom.of_nonneg_of_le (fun _ => norm_nonneg _) hterm
  have hdiff : ‖Complex.digamma (x : ℂ) - Complex.digamma 1‖ ≤ 2 := by
    rw [← hs.tsum_eq]
    refine ((norm_tsum_le_tsum_norm hns).trans (hns.tsum_le_tsum hterm hdom)).trans ?_
    have hpi : ∑' k : ℕ, 1 / ((k : ℝ) + 1) ^ 2 = Real.pi ^ 2 / 6 := by
      have hs0 : Summable (fun n : ℕ => 1 / (n : ℝ) ^ 2) := hasSum_zeta_two.summable
      have hshift : ∑' n : ℕ, 1 / (n : ℝ) ^ 2 = ∑' k : ℕ, 1 / ((k : ℝ) + 1) ^ 2 := by
        rw [hs0.tsum_eq_zero_add]; simp [Nat.cast_add, Nat.cast_one]
      rw [← hshift]; exact hasSum_zeta_two.tsum_eq
    rw [hpi]
    have hpi_lt : Real.pi < 3.15 := Real.pi_lt_d2
    have hpi_pos : 0 < Real.pi := Real.pi_pos
    nlinarith
  have hd1 : ‖Complex.digamma 1‖ ≤ 1 := by
    rw [Complex.digamma_one, norm_neg, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by linarith [Real.one_half_lt_eulerMascheroniConstant] :
        (0 : ℝ) ≤ Real.eulerMascheroniConstant)]
    linarith [Real.eulerMascheroniConstant_lt_two_thirds]
  calc ‖Complex.digamma (x : ℂ)‖ = ‖(Complex.digamma (x : ℂ) - Complex.digamma 1) + Complex.digamma 1‖ := by
        ring_nf
    _ ≤ ‖Complex.digamma (x : ℂ) - Complex.digamma 1‖ + ‖Complex.digamma 1‖ := norm_add_le _ _
    _ ≤ 2 + 1 := add_le_add hdiff hd1
    _ = 3 := by norm_num

/-! ### Section 3: Odd-Character Trivial-Zero Mittag-Leffler Series -/

/-- Convergence constant `∑' k : ℕ, (1 / (2k + 1) - 1 / (2k + 2))` (= `log 2`) appearing in
the Mittag-Leffler series over odd trivial zeros `-(2k + 1)`. -/
noncomputable def oddTrivZeroConst : ℝ :=
  ∑' k : ℕ, (1 / (2 * (k : ℝ) + 1) - 1 / (2 * (k : ℝ) + 2))

private lemma summable_oddTrivZeroConst :
    Summable (fun k : ℕ => 1 / (2 * (k : ℝ) + 1) - 1 / (2 * (k : ℝ) + 2)) := by
  have hdom : Summable (fun k : ℕ => ((k : ℝ) + 1) ^ (-(2 : ℝ))) := by
    have := (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow.mpr (by norm_num : -(2 : ℝ) < -1))
    simpa [Nat.cast_add, Nat.cast_one] using this
  refine hdom.of_nonneg_of_le (fun k => ?_) (fun k => ?_)
  · have h1 : (0 : ℝ) < 2 * (k : ℝ) + 1 := by positivity
    have h2 : 2 * (k : ℝ) + 1 ≤ 2 * (k : ℝ) + 2 := by linarith
    exact sub_nonneg.mpr (one_div_le_one_div_of_le h1 h2)
  · have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have h1 : 1 / (2 * (k : ℝ) + 1) - 1 / (2 * (k : ℝ) + 2) =
        1 / ((2 * (k : ℝ) + 1) * (2 * (k : ℝ) + 2)) := by
      field_simp; ring
    rw [h1, Real.rpow_neg hk1.le, Real.rpow_two, ← one_div]
    apply one_div_le_one_div_of_le (by positivity)
    nlinarith

/-- Elementary bounds `0 ≤ oddTrivZeroConst ∧ oddTrivZeroConst ≤ 2`. -/
theorem oddTrivZeroConst_bounds : 0 ≤ oddTrivZeroConst ∧ oddTrivZeroConst ≤ 2 := by
  constructor
  · refine tsum_nonneg fun k => ?_
    exact sub_nonneg.mpr (one_div_le_one_div_of_le (by positivity) (by linarith))
  · have hdom : Summable (fun k : ℕ => 1 / ((k : ℝ) + 1) ^ 2) := summable_inv_add_one_sq
    have hle : oddTrivZeroConst ≤ ∑' k : ℕ, 1 / ((k : ℝ) + 1) ^ 2 := by
      refine summable_oddTrivZeroConst.tsum_le_tsum (fun k => ?_) hdom
      have h1 : 1 / (2 * (k : ℝ) + 1) - 1 / (2 * (k : ℝ) + 2) =
          1 / ((2 * (k : ℝ) + 1) * (2 * (k : ℝ) + 2)) := by
        field_simp; ring
      rw [h1]
      apply one_div_le_one_div_of_le (by positivity)
      nlinarith
    have hpi : ∑' k : ℕ, 1 / ((k : ℝ) + 1) ^ 2 = Real.pi ^ 2 / 6 := by
      have hs0 : Summable (fun n : ℕ => 1 / (n : ℝ) ^ 2) := hasSum_zeta_two.summable
      have hshift : ∑' n : ℕ, 1 / (n : ℝ) ^ 2 = ∑' k : ℕ, 1 / ((k : ℝ) + 1) ^ 2 := by
        rw [hs0.tsum_eq_zero_add]
        simp [Nat.cast_add, Nat.cast_one]
      rw [← hshift]
      exact hasSum_zeta_two.tsum_eq
    rw [hpi] at hle
    have hpi_lt : Real.pi < 3.15 := Real.pi_lt_d2
    have hpi_pos : 0 < Real.pi := Real.pi_pos
    nlinarith

/-- Odd-character trivial-zero Mittag-Leffler series on `0 < s.re`:
`∑' k : ℕ, (1 / (s - (-(2k + 1))) + 1 / (-(2k + 1))) = -(1/2 * digamma((s+1)/2) + γ/2 + oddTrivZeroConst)`. -/
theorem hasSum_trivZeroOdd {s : ℂ} (hs : 0 < s.re) :
    HasSum (fun k : ℕ => 1 / (s - (-(2 * (k : ℂ) + 1))) + 1 / (-(2 * (k : ℂ) + 1)))
      (-(1 / 2 * Complex.digamma ((s + 1) / 2) +
        (Real.eulerMascheroniConstant : ℂ) / 2 + (oddTrivZeroConst : ℂ))) := by
  have hw : 1 / 2 < ((s + 1) / 2).re := by simp; linarith
  have h1 := (hasSum_digamma hw).mul_left (-(1 / 2 : ℂ))
  rw [Complex.digamma_one] at h1
  have h2 : HasSum (fun k : ℕ => ((1 / (2 * (k : ℝ) + 1) - 1 / (2 * (k : ℝ) + 2) : ℝ) : ℂ))
      (oddTrivZeroConst : ℂ) :=
    Complex.ofRealCLM.hasSum summable_oddTrivZeroConst.hasSum
  have h3 := h1.sub h2
  have hrhs : -(1 / 2 : ℂ) * (Complex.digamma ((s + 1) / 2) - -(Real.eulerMascheroniConstant : ℂ)) -
      (oddTrivZeroConst : ℂ) =
      -(1 / 2 * Complex.digamma ((s + 1) / 2) +
        (Real.eulerMascheroniConstant : ℂ) / 2 + (oddTrivZeroConst : ℂ)) := by ring
  rw [hrhs] at h3
  refine h3.congr_fun fun k => ?_
  have hk1 : (2 * (k : ℂ) + 1) ≠ 0 := fun h => by
    have := congrArg Complex.re h; simp at this; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  have hk2 : (k : ℂ) + 1 ≠ 0 := fun h => by
    have := congrArg Complex.re h; simp at this; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  have hk2' : (2 * (k : ℂ) + 2) ≠ 0 := fun h => by
    have := congrArg Complex.re h; simp at this; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  have hsk : s + (2 * (k : ℂ) + 1) ≠ 0 := fun h => by
    have := congrArg Complex.re h; simp at this; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  have hks_eq : (k : ℂ) + (s + 1) / 2 = (s + (2 * (k : ℂ) + 1)) / 2 := by ring
  rw [sub_neg_eq_add, hks_eq]
  push_cast
  field_simp [hk1, hk2, hk2', hsk]
  ring

end GoldbachCircleToolkit.DigammaRealBounds
