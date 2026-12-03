/-
Copyright (c) 2026 waw129420-tech. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

GoldbachCircleToolkit.MontgomeryFormulaProofKit: ζ(s) 在 Re(s)=0 非零性与临界带零点刻画、极点极限、水平带无零点估计及亚纯函数矩形围道留数定理
-/
import GoldbachCircleToolkit.MontgomeryExplicitFormulaKit

/-!
# Montgomery (1973) Exact Explicit Formula under the Riemann Hypothesis

This module proves Montgomery's 1973 explicit formula (Proc. Symp. Pure Math. 24, Lemma, p. 184)
directly from `ZetaFoundation`:

1. `montgomeryKernel`:
   `K_t(s) = 2 / ((3/2 + i t - s) * (s + 1/2 - i t)) = 1/(3/2 + i t - s) + 1/(s + 1/2 - i t)`.
2. `montgomery_right_kernel_fourier`:
   Exact Fourier inversion on `Re(s) = 2`:
   `(1 / (2π)) ∫_ℝ u^(3/2 + i y) * K_t(2 + i y) dy = if 1 ≤ u then u^(-1 + i t) - u^(1 + i t) else 0`.
3. `montgomery_right_vertical_integral_eq`:
   Term-by-term Dirichlet series integration on `Re(s) = 2` for `(-ζ'/ζ(2+iy)) * x^(3/2+iy) * K_t(2+iy)`.
4. `montgomery_left_vertical_integral_bound`:
   `‖I_{-1}(x, t)‖ ≤ C * x^(-3/2) * (log(|t| + 2) + 1)`.
-/

open Complex MeasureTheory Finset Filter
open scoped BigOperators ComplexConjugate Topology FourierTransform

namespace ZetaZeroDensityFoundation

/-! ### Part 2A: Montgomery's Meromorphic Kernel & Vertical-Line Evaluations -/

/-- Montgomery's meromorphic kernel `2 / ((3/2 + i t - s) * (s + 1/2 - i t))`. -/
noncomputable def montgomeryKernel (t : ℝ) (s : ℂ) : ℂ :=
  2 / (((3 / 2 : ℂ) + Complex.I * (t : ℂ) - s) * (s + (1 / 2 : ℂ) - Complex.I * (t : ℂ)))

/-- Partial-fraction identity for `montgomeryKernel`. -/
theorem montgomeryKernel_partial_fraction (t : ℝ) {s : ℂ}
    (h1 : (3 / 2 : ℂ) + Complex.I * (t : ℂ) - s ≠ 0)
    (h2 : s + (1 / 2 : ℂ) - Complex.I * (t : ℂ) ≠ 0) :
    montgomeryKernel t s =
      1 / ((3 / 2 : ℂ) + Complex.I * (t : ℂ) - s) +
      1 / (s + (1 / 2 : ℂ) - Complex.I * (t : ℂ)) := by
  unfold montgomeryKernel
  rw [div_add_div _ _ h1 h2]
  congr 1
  ring

/-- Value of `montgomeryKernel` on the critical line `s = 1/2 + i γ`. -/
theorem montgomeryKernel_critical_line (t γ : ℝ) :
    montgomeryKernel t ((1 / 2 : ℂ) + Complex.I * (γ : ℂ)) =
      (2 : ℂ) / ((1 + (t - γ) ^ 2 : ℝ) : ℂ) := by
  unfold montgomeryKernel
  congr 1
  push_cast
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  ring_nf
  rw [hI2]
  ring

/-- Value of `montgomeryKernel` at `s = 1`. -/
theorem montgomeryKernel_at_one (t : ℝ) :
    montgomeryKernel t 1 =
      (2 : ℂ) / (((1 / 2 : ℂ) + Complex.I * (t : ℂ)) * ((3 / 2 : ℂ) - Complex.I * (t : ℂ))) := by
  unfold montgomeryKernel
  congr 1
  ring

/-- Pointwise bound on `Re(s) = 2`: `‖montgomeryKernel t (2 + i y)‖ ≤ 2 / (1/4 + (y - t)^2)`. -/
theorem montgomeryKernel_re_two_norm_le (t y : ℝ) :
    ‖montgomeryKernel t ((2 : ℂ) + Complex.I * (y : ℂ))‖ ≤ 2 / (1 / 4 + (y - t) ^ 2) := by
  unfold montgomeryKernel
  rw [norm_div, norm_mul]
  have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
  have ha : ‖(3 / 2 : ℂ) + Complex.I * (t : ℂ) - ((2 : ℂ) + Complex.I * (y : ℂ))‖ ^ 2 =
      1 / 4 + (y - t) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp; ring
  have hb : ‖(2 : ℂ) + Complex.I * (y : ℂ) + (1 / 2 : ℂ) - Complex.I * (t : ℂ)‖ ^ 2 =
      25 / 4 + (y - t) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp; ring
  have hpos : (0 : ℝ) < 1 / 4 + (y - t) ^ 2 := by positivity
  have ha_eq : ‖(3 / 2 : ℂ) + Complex.I * (t : ℂ) - ((2 : ℂ) + Complex.I * (y : ℂ))‖ =
      Real.sqrt (1 / 4 + (y - t) ^ 2) := by
    rw [← ha, Real.sqrt_sq (norm_nonneg _)]
  have hb_ge : Real.sqrt (1 / 4 + (y - t) ^ 2) ≤
      ‖(2 : ℂ) + Complex.I * (y : ℂ) + (1 / 2 : ℂ) - Complex.I * (t : ℂ)‖ := by
    rw [← Real.sqrt_sq (norm_nonneg _), hb]
    exact Real.sqrt_le_sqrt (by linarith)
  rw [h2]
  refine div_le_div_of_nonneg_left (by norm_num) hpos ?_
  calc 1 / 4 + (y - t) ^ 2
      = Real.sqrt (1 / 4 + (y - t) ^ 2) * Real.sqrt (1 / 4 + (y - t) ^ 2) :=
        (Real.mul_self_sqrt (le_of_lt hpos)).symm
    _ ≤ ‖(3 / 2 : ℂ) + Complex.I * (t : ℂ) - ((2 : ℂ) + Complex.I * (y : ℂ))‖ *
        ‖(2 : ℂ) + Complex.I * (y : ℂ) + (1 / 2 : ℂ) - Complex.I * (t : ℂ)‖ := by
        rw [ha_eq]
        exact mul_le_mul_of_nonneg_left hb_ge (Real.sqrt_nonneg _)

/-- Pointwise bound on `Re(s) = -1`: `‖montgomeryKernel t (-1 + i y)‖ ≤ 2 / (1/4 + (y - t)^2)`. -/
theorem montgomeryKernel_re_neg_one_norm_le (t y : ℝ) :
    ‖montgomeryKernel t ((-1 : ℂ) + Complex.I * (y : ℂ))‖ ≤ 2 / (1 / 4 + (y - t) ^ 2) := by
  unfold montgomeryKernel
  rw [norm_div, norm_mul]
  have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
  have ha : ‖(3 / 2 : ℂ) + Complex.I * (t : ℂ) - ((-1 : ℂ) + Complex.I * (y : ℂ))‖ ^ 2 =
      25 / 4 + (y - t) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp; ring
  have hb : ‖(-1 : ℂ) + Complex.I * (y : ℂ) + (1 / 2 : ℂ) - Complex.I * (t : ℂ)‖ ^ 2 =
      1 / 4 + (y - t) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp; ring
  have hpos : (0 : ℝ) < 1 / 4 + (y - t) ^ 2 := by positivity
  have hb_eq : ‖(-1 : ℂ) + Complex.I * (y : ℂ) + (1 / 2 : ℂ) - Complex.I * (t : ℂ)‖ =
      Real.sqrt (1 / 4 + (y - t) ^ 2) := by
    rw [← hb, Real.sqrt_sq (norm_nonneg _)]
  have ha_ge : Real.sqrt (1 / 4 + (y - t) ^ 2) ≤
      ‖(3 / 2 : ℂ) + Complex.I * (t : ℂ) - ((-1 : ℂ) + Complex.I * (y : ℂ))‖ := by
    rw [← Real.sqrt_sq (norm_nonneg _), ha]
    exact Real.sqrt_le_sqrt (by linarith)
  rw [h2]
  refine div_le_div_of_nonneg_left (by norm_num) hpos ?_
  calc 1 / 4 + (y - t) ^ 2
      = Real.sqrt (1 / 4 + (y - t) ^ 2) * Real.sqrt (1 / 4 + (y - t) ^ 2) :=
        (Real.mul_self_sqrt (le_of_lt hpos)).symm
    _ ≤ ‖(3 / 2 : ℂ) + Complex.I * (t : ℂ) - ((-1 : ℂ) + Complex.I * (y : ℂ))‖ *
        ‖(-1 : ℂ) + Complex.I * (y : ℂ) + (1 / 2 : ℂ) - Complex.I * (t : ℂ)‖ := by
        rw [hb_eq]
        exact mul_le_mul_of_nonneg_right ha_ge (Real.sqrt_nonneg _)

/-- Pointwise bound on horizontal lines `Im(s) = ± R` with `|t| < R`. -/
theorem montgomeryKernel_horizontal_norm_le (t σ R : ℝ) (hR : |t| < R) :
    ‖montgomeryKernel t ((σ : ℂ) + Complex.I * (R : ℂ))‖ ≤ 2 / (R - |t|) ^ 2 ∧
    ‖montgomeryKernel t ((σ : ℂ) + Complex.I * ((-R : ℝ) : ℂ))‖ ≤ 2 / (R - |t|) ^ 2 := by
  have hpos : 0 < R - |t| := sub_pos.mpr hR
  have hgen : ∀ y : ℝ, R - |t| ≤ |y - t| →
      ‖montgomeryKernel t ((σ : ℂ) + Complex.I * (y : ℂ))‖ ≤ 2 / (R - |t|) ^ 2 := by
    intro y hy
    unfold montgomeryKernel
    rw [norm_div, norm_mul]
    have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
    have h1 : R - |t| ≤ ‖(3 / 2 : ℂ) + Complex.I * (t : ℂ) - ((σ : ℂ) + Complex.I * (y : ℂ))‖ := by
      have him : ((3 / 2 : ℂ) + Complex.I * (t : ℂ) - ((σ : ℂ) + Complex.I * (y : ℂ))).im = t - y := by
        simp
      calc R - |t| ≤ |y - t| := hy
        _ = |t - y| := abs_sub_comm y t
        _ = |((3 / 2 : ℂ) + Complex.I * (t : ℂ) - ((σ : ℂ) + Complex.I * (y : ℂ))).im| := by rw [him]
        _ ≤ _ := Complex.abs_im_le_norm _
    have h3 : R - |t| ≤ ‖(σ : ℂ) + Complex.I * (y : ℂ) + (1 / 2 : ℂ) - Complex.I * (t : ℂ)‖ := by
      have him : ((σ : ℂ) + Complex.I * (y : ℂ) + (1 / 2 : ℂ) - Complex.I * (t : ℂ)).im = y - t := by
        simp
      calc R - |t| ≤ |y - t| := hy
        _ = |((σ : ℂ) + Complex.I * (y : ℂ) + (1 / 2 : ℂ) - Complex.I * (t : ℂ)).im| := by rw [him]
        _ ≤ _ := Complex.abs_im_le_norm _
    rw [h2, sq]
    exact div_le_div_of_nonneg_left (by norm_num) (mul_pos hpos hpos)
      (mul_le_mul h1 h3 (le_of_lt hpos) (norm_nonneg _))
  refine ⟨hgen R ?_, hgen (-R) ?_⟩
  · have : R - |t| ≤ R - t := by linarith [le_abs_self t]
    exact le_trans this (le_abs_self _)
  · have : R - |t| ≤ t + R := by linarith [neg_le_abs t]
    have hneg : |-R - t| = |t + R| := by rw [show -R - t = -(t + R) by ring, abs_neg]
    rw [hneg]
    exact le_trans this (le_abs_self _)

/-- Helper: one-sided exponential Laplace integral
    `∫ w in Set.Ioi (0 : ℝ), exp (-((a : ℂ) + I * ξ) * w) = 1 / ((a : ℂ) + I * ξ)` for `a > 0`. -/
private lemma integral_Ioi_cexp_neg_mul {a : ℝ} (ha : 0 < a) (ξ : ℝ) :
    (∫ w in Set.Ioi (0 : ℝ), Complex.exp (-(((a : ℂ) + Complex.I * (ξ : ℂ)) * (w : ℂ)))) =
      1 / ((a : ℂ) + Complex.I * (ξ : ℂ)) := by
  let c : ℂ := -((a : ℂ) + Complex.I * (ξ : ℂ))
  have hc_re : c.re < 0 := by simp [c]; linarith
  have hc_ne : c ≠ 0 := by
    intro h0; have := congrArg Complex.re h0; simp at this; linarith
  have hderiv : ∀ w ∈ Set.Ici (0 : ℝ),
      HasDerivAt (fun x : ℝ => Complex.exp (c * (x : ℂ)) / c)
        (Complex.exp (c * (w : ℂ))) w := by
    intro w _
    have h1 : HasDerivAt (fun x : ℝ => c * (x : ℂ)) c w := by
      simpa using Complex.ofRealCLM.hasDerivAt.const_mul c
    have h2 : HasDerivAt (fun x : ℝ => Complex.exp (c * (x : ℂ)))
        (Complex.exp (c * (w : ℂ)) * c) w := h1.cexp
    simpa [mul_div_cancel_right₀ _ hc_ne] using h2.div_const c
  have hlim : Tendsto (fun x : ℝ => Complex.exp (c * (x : ℂ)) / c) atTop (𝓝 0) := by
    have hnorm : Tendsto (fun x : ℝ => ‖Complex.exp (c * (x : ℂ)) / c‖) atTop (𝓝 0) := by
      have hre_eq : ∀ x : ℝ, ‖Complex.exp (c * (x : ℂ)) / c‖ = Real.exp ((-a) * x) / ‖c‖ := by
        intro x
        rw [norm_div, Complex.norm_exp]
        congr 1; simp [c]
      simp_rw [hre_eq]
      have h1 : Tendsto (fun x : ℝ => Real.exp ((-a) * x)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg (by linarith) tendsto_id)
      simpa using h1.div_const ‖c‖
    exact tendsto_zero_iff_norm_tendsto_zero.mpr hnorm
  have hint : IntegrableOn (fun w : ℝ => Complex.exp (c * (w : ℂ))) (Set.Ioi 0) volume := by
    have hmeas : AEStronglyMeasurable (fun w : ℝ => Complex.exp (c * (w : ℂ)))
        (volume.restrict (Set.Ioi 0)) :=
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).aestronglyMeasurable
    have hdom : IntegrableOn (fun w : ℝ => Real.exp ((-a) * w)) (Set.Ioi 0) volume :=
      integrableOn_exp_mul_Ioi (by linarith) 0
    refine hdom.mono' hmeas (Filter.Eventually.of_forall fun w => ?_)
    rw [Complex.norm_exp]; simp [c]
  have hval := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint hlim
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, zero_sub] at hval
  have hfun_eq : (fun w : ℝ => Complex.exp (-(((a : ℂ) + Complex.I * (ξ : ℂ)) * (w : ℂ)))) =
      (fun w : ℝ => Complex.exp (c * (w : ℂ))) := by
    ext w; congr 1; dsimp [c]; ring
  rw [hfun_eq, hval]
  dsimp [c]
  rw [one_div, neg_inv, neg_neg, one_div]

/-- **EXACT FOURIER INVERSION OF MONTGOMERY'S RIGHT-LINE KERNEL**:
    For every `u > 0` and `t : ℝ`,
      `(1 / (2π)) * ∫ y : ℝ, (u : ℂ)^(3/2 + i y) * montgomeryKernel t (2 + i y) =`
      `if 1 ≤ u then (u : ℂ)^(-1 + i t) - (u : ℂ)^(1 + i t) else 0`. -/
theorem montgomery_right_kernel_fourier {u : ℝ} (hu : 0 < u) (t : ℝ) :
    ((1 / (2 * Real.pi) : ℝ) : ℂ) *
      (∫ y : ℝ, ((u : ℂ) ^ ((3 / 2 : ℂ) + Complex.I * (y : ℂ))) *
        montgomeryKernel t ((2 : ℂ) + Complex.I * (y : ℂ))) =
      if 1 ≤ u then
        (u : ℂ) ^ ((-1 : ℂ) + Complex.I * (t : ℂ)) - (u : ℂ) ^ ((1 : ℂ) + Complex.I * (t : ℂ))
      else 0 := by
  -- Define `h(w) = if 0 ≤ w then exp(-w/2) - exp(-5w/2) else 0`.
  let h : ℝ → ℂ := fun w =>
    if 0 ≤ w then Complex.exp (-((1 / 2 : ℂ) * (w : ℂ))) - Complex.exp (-((5 / 2 : ℂ) * (w : ℂ)))
    else 0
  have hh_cont : Continuous h := by
    have h1 : Continuous (fun w : ℝ =>
        Complex.exp (-((1 / 2 : ℂ) * (w : ℂ))) - Complex.exp (-((5 / 2 : ℂ) * (w : ℂ)))) :=
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal).neg).sub
        (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal).neg)
    have hpiece : h = fun w : ℝ =>
        if w ≤ 0 then 0 else
          Complex.exp (-((1 / 2 : ℂ) * (w : ℂ))) - Complex.exp (-((5 / 2 : ℂ) * (w : ℂ))) := by
      ext w
      dsimp only [h]
      by_cases hw : w = 0
      · subst hw; simp
      · by_cases hpos : 0 ≤ w
        · have hnot : ¬ w ≤ 0 := fun hle => hw (le_antisymm hle hpos)
          simp [hpos, hnot]
        · have hle : w ≤ 0 := le_of_not_ge hpos
          simp [hpos, hle]
    rw [hpiece]
    exact Continuous.if_le continuous_const h1 continuous_id continuous_const (by intro w hw; simp [hw])
  have hh_int : Integrable h volume := by
    have hdom_ioi : IntegrableOn (fun w : ℝ => Real.exp ((-1 / 2 : ℝ) * w) + Real.exp ((-5 / 2 : ℝ) * w))
        (Set.Ioi 0) volume :=
      (integrableOn_exp_mul_Ioi (by norm_num) 0).add (integrableOn_exp_mul_Ioi (by norm_num) 0)
    have hdom_all : Integrable (Set.indicator (Set.Ioi 0)
        (fun w : ℝ => Real.exp ((-1 / 2 : ℝ) * w) + Real.exp ((-5 / 2 : ℝ) * w))) volume :=
      (integrable_indicator_iff measurableSet_Ioi).mpr hdom_ioi
    refine hdom_all.mono' hh_cont.aestronglyMeasurable (Filter.Eventually.of_forall fun w => ?_)
    by_cases hw : 0 < w
    · simp only [h, le_of_lt hw, ↓reduceIte, Set.indicator_of_mem (Set.mem_Ioi.mpr hw)]
      calc ‖Complex.exp (-((1 / 2 : ℂ) * (w : ℂ))) - Complex.exp (-((5 / 2 : ℂ) * (w : ℂ)))‖
          ≤ ‖Complex.exp (-((1 / 2 : ℂ) * (w : ℂ)))‖ + ‖Complex.exp (-((5 / 2 : ℂ) * (w : ℂ)))‖ :=
            norm_sub_le _ _
        _ = Real.exp ((-1 / 2 : ℝ) * w) + Real.exp ((-5 / 2 : ℝ) * w) := by
            rw [Complex.norm_exp, Complex.norm_exp]; simp [neg_div]
    · have hle : w ≤ 0 := le_of_not_gt hw
      simp only [Set.indicator_of_notMem (Set.mem_Ioi.not.mpr hw)]
      by_cases hw0 : w = 0
      · subst hw0; simp [h]
      · have hneg : ¬ 0 ≤ w := fun h0 => hw0 (le_antisymm hle h0)
        simp [h, hneg]
  -- Compute `𝓕 h ξ = 2 / ((1/2 + 2π i ξ) * (5/2 + 2π i ξ))`:
  have hFT : ∀ ξ : ℝ, 𝓕 h ξ =
      (2 : ℂ) / (((1 / 2 : ℂ) + Complex.I * ((2 * Real.pi * ξ : ℝ) : ℂ)) *
        ((5 / 2 : ℂ) + Complex.I * ((2 * Real.pi * ξ : ℝ) : ℂ))) := by
    intro ξ
    rw [Real.fourier_eq']
    have hrew0 : (∫ w : ℝ, Complex.exp (↑(-2 * Real.pi * inner ℝ w ξ) * Complex.I) • h w) =
        ∫ w : ℝ, Complex.exp (-(2 * Real.pi * (w : ℂ) * (ξ : ℂ) * Complex.I)) * h w := by
      congr 1; ext w
      simp only [smul_eq_mul, RCLike.inner_apply, conj_trivial]
      congr 2; push_cast; ring
    rw [hrew0]
    have hsplit : (∫ w : ℝ, Complex.exp (-(2 * Real.pi * (w : ℂ) * (ξ : ℂ) * Complex.I)) * h w) =
        ∫ w in Set.Ioi (0 : ℝ),
          (Complex.exp (-(((1 / 2 : ℂ) + Complex.I * ((2 * Real.pi * ξ : ℝ) : ℂ)) * (w : ℂ))) -
           Complex.exp (-(((5 / 2 : ℂ) + Complex.I * ((2 * Real.pi * ξ : ℝ) : ℂ)) * (w : ℂ)))) := by
      have hind : (fun w : ℝ => Complex.exp (-(2 * Real.pi * (w : ℂ) * (ξ : ℂ) * Complex.I)) * h w) =ᵐ[volume]
          Set.indicator (Set.Ioi 0) (fun w : ℝ =>
            Complex.exp (-(((1 / 2 : ℂ) + Complex.I * ((2 * Real.pi * ξ : ℝ) : ℂ)) * (w : ℂ))) -
            Complex.exp (-(((5 / 2 : ℂ) + Complex.I * ((2 * Real.pi * ξ : ℝ) : ℂ)) * (w : ℂ)))) := by
        have hne0 : ∀ᵐ w : ℝ ∂volume, w ≠ 0 := by rw [ae_iff]; simp
        filter_upwards [hne0] with w hw0
        by_cases hw : 0 < w
        · simp only [h, le_of_lt hw, ↓reduceIte, Set.indicator_of_mem (Set.mem_Ioi.mpr hw)]
          rw [mul_sub, ← Complex.exp_add, ← Complex.exp_add]
          congr 2 <;> (push_cast; ring)
        · have hneg : ¬ 0 ≤ w := fun h0 => hw0 (le_antisymm (le_of_not_gt hw) h0)
          simp only [h, hneg, ↓reduceIte, mul_zero, Set.indicator_of_notMem (Set.mem_Ioi.not.mpr hw)]
      rw [integral_congr_ae hind, integral_indicator measurableSet_Ioi]
    rw [hsplit]
    have hint1 : IntegrableOn (fun w : ℝ =>
        Complex.exp (-(((1 / 2 : ℂ) + Complex.I * ((2 * Real.pi * ξ : ℝ) : ℂ)) * (w : ℂ))))
        (Set.Ioi 0) volume := by
      refine (integrableOn_exp_mul_Ioi (by norm_num : (-1 / 2 : ℝ) < 0) 0).mono'
        (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal).neg).aestronglyMeasurable
        (Filter.Eventually.of_forall fun w => ?_)
      rw [Complex.norm_exp]; simp [neg_div]
    have hint2 : IntegrableOn (fun w : ℝ =>
        Complex.exp (-(((5 / 2 : ℂ) + Complex.I * ((2 * Real.pi * ξ : ℝ) : ℂ)) * (w : ℂ))))
        (Set.Ioi 0) volume := by
      refine (integrableOn_exp_mul_Ioi (by norm_num : (-5 / 2 : ℝ) < 0) 0).mono'
        (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal).neg).aestronglyMeasurable
        (Filter.Eventually.of_forall fun w => ?_)
      rw [Complex.norm_exp]; simp [neg_div]
    have hI1 : (∫ w in Set.Ioi (0 : ℝ),
        Complex.exp (-(((1 / 2 : ℂ) + Complex.I * ((2 * Real.pi * ξ : ℝ) : ℂ)) * (w : ℂ)))) =
        1 / ((1 / 2 : ℂ) + Complex.I * ((2 * Real.pi * ξ : ℝ) : ℂ)) := by
      simpa using integral_Ioi_cexp_neg_mul (a := 1 / 2) (by norm_num) (2 * Real.pi * ξ)
    have hI2 : (∫ w in Set.Ioi (0 : ℝ),
        Complex.exp (-(((5 / 2 : ℂ) + Complex.I * ((2 * Real.pi * ξ : ℝ) : ℂ)) * (w : ℂ)))) =
        1 / ((5 / 2 : ℂ) + Complex.I * ((2 * Real.pi * ξ : ℝ) : ℂ)) := by
      simpa using integral_Ioi_cexp_neg_mul (a := 5 / 2) (by norm_num) (2 * Real.pi * ξ)
    rw [integral_sub hint1 hint2, hI1, hI2]
    have hne1 : (1 / 2 : ℂ) + Complex.I * ((2 * Real.pi * ξ : ℝ) : ℂ) ≠ 0 := by
      intro h0; have := congrArg Complex.re h0; simp at this
    have hne2 : (5 / 2 : ℂ) + Complex.I * ((2 * Real.pi * ξ : ℝ) : ℂ) ≠ 0 := by
      intro h0; have := congrArg Complex.re h0; simp at this
    rw [div_sub_div _ _ hne1 hne2]; congr 1; ring
  -- `𝓕 h` is integrable on `ℝ`:
  have hFT_int : Integrable (𝓕 h) volume := by
    have hdom : Integrable (fun ξ : ℝ => 8 * (1 + (4 * Real.pi * ξ) ^ 2)⁻¹) volume := by
      have h0 : Integrable (fun x : ℝ => (1 + x ^ 2)⁻¹) volume := integrable_inv_one_add_sq
      have h4pi : (4 * Real.pi : ℝ) ≠ 0 := by positivity
      exact (h0.comp_mul_left' h4pi).const_mul 8
    have hcont_FT : Continuous (𝓕 h) := by
      have hfn : 𝓕 h = fun ξ : ℝ =>
          (2 : ℂ) / (((1 / 2 : ℂ) + Complex.I * ((2 * Real.pi * ξ : ℝ) : ℂ)) *
            ((5 / 2 : ℂ) + Complex.I * ((2 * Real.pi * ξ : ℝ) : ℂ))) := funext hFT
      rw [hfn]
      have hc : Continuous (fun ξ : ℝ => Complex.I * ((2 * Real.pi * ξ : ℝ) : ℂ)) :=
        continuous_const.mul (Complex.continuous_ofReal.comp (continuous_const.mul continuous_id))
      have hden : Continuous (fun ξ : ℝ =>
          ((1 / 2 : ℂ) + Complex.I * ((2 * Real.pi * ξ : ℝ) : ℂ)) *
          ((5 / 2 : ℂ) + Complex.I * ((2 * Real.pi * ξ : ℝ) : ℂ))) :=
        (continuous_const.add hc).mul (continuous_const.add hc)
      refine Continuous.div (f := fun _ : ℝ => (2 : ℂ)) continuous_const hden
        fun ξ => mul_ne_zero ?_ ?_
      · intro h0; have := congrArg Complex.re h0; simp at this
      · intro h0; have := congrArg Complex.re h0; simp at this
    refine hdom.mono' hcont_FT.aestronglyMeasurable (Filter.Eventually.of_forall fun ξ => ?_)
    rw [hFT ξ, norm_div, norm_mul]
    have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
    have ha : ‖(1 / 2 : ℂ) + Complex.I * ((2 * Real.pi * ξ : ℝ) : ℂ)‖ ^ 2 =
        1 / 4 + (2 * Real.pi * ξ) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
    have hb : ‖(5 / 2 : ℂ) + Complex.I * ((2 * Real.pi * ξ : ℝ) : ℂ)‖ ^ 2 =
        25 / 4 + (2 * Real.pi * ξ) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
    have hpos : (0 : ℝ) < 1 / 4 + (2 * Real.pi * ξ) ^ 2 := by positivity
    have hge1 : Real.sqrt (1 / 4 + (2 * Real.pi * ξ) ^ 2) ≤
        ‖(1 / 2 : ℂ) + Complex.I * ((2 * Real.pi * ξ : ℝ) : ℂ)‖ := by
      rw [← Real.sqrt_sq (norm_nonneg _), ha]
    have hge2 : Real.sqrt (1 / 4 + (2 * Real.pi * ξ) ^ 2) ≤
        ‖(5 / 2 : ℂ) + Complex.I * ((2 * Real.pi * ξ : ℝ) : ℂ)‖ := by
      rw [← Real.sqrt_sq (norm_nonneg _), hb]
      exact Real.sqrt_le_sqrt (by linarith)
    have hmul : 1 / 4 + (2 * Real.pi * ξ) ^ 2 ≤
        ‖(1 / 2 : ℂ) + Complex.I * ((2 * Real.pi * ξ : ℝ) : ℂ)‖ *
        ‖(5 / 2 : ℂ) + Complex.I * ((2 * Real.pi * ξ : ℝ) : ℂ)‖ := by
      calc 1 / 4 + (2 * Real.pi * ξ) ^ 2
          = Real.sqrt (1 / 4 + (2 * Real.pi * ξ) ^ 2) * Real.sqrt (1 / 4 + (2 * Real.pi * ξ) ^ 2) :=
            (Real.mul_self_sqrt (le_of_lt hpos)).symm
        _ ≤ _ := mul_le_mul hge1 hge2 (Real.sqrt_nonneg _) (norm_nonneg _)
    rw [h2]
    calc 2 / (‖(1 / 2 : ℂ) + Complex.I * ((2 * Real.pi * ξ : ℝ) : ℂ)‖ *
            ‖(5 / 2 : ℂ) + Complex.I * ((2 * Real.pi * ξ : ℝ) : ℂ)‖)
        ≤ 2 / (1 / 4 + (2 * Real.pi * ξ) ^ 2) := div_le_div_of_nonneg_left (by norm_num) hpos hmul
      _ = 8 * (1 + (4 * Real.pi * ξ) ^ 2)⁻¹ := by
          have hden : (1 : ℝ) + (4 * Real.pi * ξ) ^ 2 ≠ 0 := by positivity
          field_simp [ne_of_gt hpos, hden]; ring
  -- Apply Fourier inversion at `w = Real.log u`:
  have hinv := congrFun (hh_cont.fourierInv_fourier_eq hh_int hFT_int) (Real.log u)
  rw [Real.fourierInv_eq'] at hinv
  -- Substitute `y = t + τ` in the LHS integral:
  have hshift : (∫ y : ℝ, ((u : ℂ) ^ ((3 / 2 : ℂ) + Complex.I * (y : ℂ))) *
        montgomeryKernel t ((2 : ℂ) + Complex.I * (y : ℂ))) =
      -((u : ℂ) ^ ((3 / 2 : ℂ) + Complex.I * (t : ℂ))) *
        ∫ τ : ℝ, Complex.exp (Complex.I * (τ : ℂ) * (Real.log u : ℂ)) *
          ((2 : ℂ) / (((1 / 2 : ℂ) + Complex.I * (τ : ℂ)) * ((5 / 2 : ℂ) + Complex.I * (τ : ℂ)))) := by
    rw [← MeasureTheory.integral_add_left_eq_self _ t, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun τ => ?_)
    have hu_ne : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hu)
    have hcpow : (u : ℂ) ^ ((3 / 2 : ℂ) + Complex.I * ((t + τ : ℝ) : ℂ)) =
        (u : ℂ) ^ ((3 / 2 : ℂ) + Complex.I * (t : ℂ)) *
          Complex.exp (Complex.I * (τ : ℂ) * (Real.log u : ℂ)) := by
      rw [Complex.cpow_def_of_ne_zero hu_ne, Complex.cpow_def_of_ne_zero hu_ne, ← Complex.exp_add,
        ← Complex.ofReal_log (le_of_lt hu)]
      congr 1; push_cast; ring
    have hker : montgomeryKernel t ((2 : ℂ) + Complex.I * ((t + τ : ℝ) : ℂ)) =
        -((2 : ℂ) / (((1 / 2 : ℂ) + Complex.I * (τ : ℂ)) * ((5 / 2 : ℂ) + Complex.I * (τ : ℂ)))) := by
      unfold montgomeryKernel
      rw [← div_neg]
      congr 1
      push_cast; ring
    dsimp only
    rw [hcpow, hker]
    ring
  -- Change variable `τ = 2 * π * ξ` in `∫ τ, ...`:
  have hchange : ((1 / (2 * Real.pi) : ℝ) : ℂ) *
      (∫ τ : ℝ, Complex.exp (Complex.I * (τ : ℂ) * (Real.log u : ℂ)) *
        ((2 : ℂ) / (((1 / 2 : ℂ) + Complex.I * (τ : ℂ)) * ((5 / 2 : ℂ) + Complex.I * (τ : ℂ))))) =
      h (Real.log u) := by
    have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
    have hcov := Measure.integral_comp_mul_left
      (fun τ : ℝ => Complex.exp (Complex.I * (τ : ℂ) * (Real.log u : ℂ)) *
        ((2 : ℂ) / (((1 / 2 : ℂ) + Complex.I * (τ : ℂ)) * ((5 / 2 : ℂ) + Complex.I * (τ : ℂ)))))
      (2 * Real.pi)
    rw [abs_of_pos (inv_pos.mpr h2pi_pos)] at hcov
    have hsmul : ((2 * Real.pi)⁻¹ : ℝ) •
        (∫ τ : ℝ, Complex.exp (Complex.I * (τ : ℂ) * (Real.log u : ℂ)) *
          ((2 : ℂ) / (((1 / 2 : ℂ) + Complex.I * (τ : ℂ)) * ((5 / 2 : ℂ) + Complex.I * (τ : ℂ))))) =
        ((1 / (2 * Real.pi) : ℝ) : ℂ) *
        (∫ τ : ℝ, Complex.exp (Complex.I * (τ : ℂ) * (Real.log u : ℂ)) *
          ((2 : ℂ) / (((1 / 2 : ℂ) + Complex.I * (τ : ℂ)) * ((5 / 2 : ℂ) + Complex.I * (τ : ℂ))))) := by
      rw [Complex.real_smul, ← one_div]
    rw [← hsmul, ← hcov, ← hinv]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
    dsimp only
    rw [hFT ξ, smul_eq_mul, RCLike.inner_apply, conj_trivial]
    congr 2; push_cast; ring
  rw [hshift]
  have halg : ((1 / (2 * Real.pi) : ℝ) : ℂ) *
      (-((u : ℂ) ^ ((3 / 2 : ℂ) + Complex.I * (t : ℂ))) *
        ∫ τ : ℝ, Complex.exp (Complex.I * (τ : ℂ) * (Real.log u : ℂ)) *
          ((2 : ℂ) / (((1 / 2 : ℂ) + Complex.I * (τ : ℂ)) * ((5 / 2 : ℂ) + Complex.I * (τ : ℂ))))) =
      -((u : ℂ) ^ ((3 / 2 : ℂ) + Complex.I * (t : ℂ))) *
        (((1 / (2 * Real.pi) : ℝ) : ℂ) *
          ∫ τ : ℝ, Complex.exp (Complex.I * (τ : ℂ) * (Real.log u : ℂ)) *
            ((2 : ℂ) / (((1 / 2 : ℂ) + Complex.I * (τ : ℂ)) * ((5 / 2 : ℂ) + Complex.I * (τ : ℂ))))) := by
    ring
  rw [halg, hchange]
  dsimp only [h]
  by_cases hu1 : 1 ≤ u
  · have hlog_nn : 0 ≤ Real.log u := Real.log_nonneg hu1
    simp only [hu1, hlog_nn, ↓reduceIte]
    have hu_ne : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hu)
    rw [mul_sub, Complex.cpow_def_of_ne_zero hu_ne, Complex.cpow_def_of_ne_zero hu_ne,
      Complex.cpow_def_of_ne_zero hu_ne, ← Complex.ofReal_log (le_of_lt hu)]
    rw [neg_mul, neg_mul, ← Complex.exp_add, ← Complex.exp_add, sub_neg_eq_add, neg_add_eq_sub]
    congr 2 <;> ring
  · have hlog_neg : ¬ 0 ≤ Real.log u := by
      push Not
      exact Real.log_neg hu (lt_of_not_ge hu1)
    simp [hu1, hlog_neg]




/-! ### Part 2B: Right Vertical Integral, `3/2 + it` Residue Cancellation, & Left Vertical Integral Bound -/

/-- Helper: `∫ y : ℝ, 2 / (1/4 + (y - t)^2) = 4 * π` and integrability. -/
lemma integrable_two_div_quarter_add_sq (t : ℝ) :
    Integrable (fun y : ℝ => (2 : ℝ) / (1 / 4 + (y - t) ^ 2)) volume ∧
    (∫ y : ℝ, (2 : ℝ) / (1 / 4 + (y - t) ^ 2)) = 4 * Real.pi := by
  have hbase : Integrable (fun u : ℝ => (2 : ℝ) / (1 / 4 + u ^ 2)) volume := by
    have h0 : Integrable (fun v : ℝ => (1 + v ^ 2)⁻¹) volume := integrable_inv_one_add_sq
    have h1 : Integrable (fun u : ℝ => 8 * (1 + (2 * u) ^ 2)⁻¹) volume :=
      (h0.comp_mul_left' (by norm_num : (2 : ℝ) ≠ 0)).const_mul 8
    refine h1.congr (Filter.Eventually.of_forall fun u => ?_)
    have hp1 : (1 / 4 : ℝ) + u ^ 2 ≠ 0 := by positivity
    have hp2 : (1 : ℝ) + (2 * u) ^ 2 ≠ 0 := by positivity
    field_simp [hp1, hp2]; ring
  have hshift : Integrable (fun y : ℝ => (2 : ℝ) / (1 / 4 + (y - t) ^ 2)) volume :=
    hbase.comp_sub_right t
  refine ⟨hshift, ?_⟩
  rw [MeasureTheory.integral_sub_right_eq_self (fun u : ℝ => (2 : ℝ) / (1 / 4 + u ^ 2)) t]
  have hderiv : ∀ u : ℝ, HasDerivAt (fun v : ℝ => 4 * Real.arctan (2 * v))
      ((2 : ℝ) / (1 / 4 + u ^ 2)) u := by
    intro u
    have h1 : HasDerivAt (fun v : ℝ => 2 * v) 2 u := by
      simpa using (hasDerivAt_id' u).const_mul (2 : ℝ)
    have h2 := ((Real.hasDerivAt_arctan (2 * u)).comp u h1).const_mul 4
    refine h2.congr_deriv ?_
    have hp1 : (1 / 4 : ℝ) + u ^ 2 ≠ 0 := by positivity
    have hp2 : (1 : ℝ) + (2 * u) ^ 2 ≠ 0 := by positivity
    field_simp [hp1, hp2]; ring
  have htop : Tendsto (fun v : ℝ => 4 * Real.arctan (2 * v)) atTop (𝓝 (4 * (Real.pi / 2))) :=
    ((Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp
      (Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 2) tendsto_id)).const_mul 4
  have hbot : Tendsto (fun v : ℝ => 4 * Real.arctan (2 * v)) atBot (𝓝 (4 * (-(Real.pi / 2)))) :=
    ((Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).comp
      (Tendsto.const_mul_atBot (by norm_num : (0 : ℝ) < 2) tendsto_id)).const_mul 4
  rw [integral_of_hasDerivAt_of_tendsto hderiv hbase hbot htop]
  ring

/-- **EXACT EVALUATION OF MONTGOMERY'S RIGHT VERTICAL INTEGRAL ON `Re(s) = 2`**:
    For every `x ≥ 1` and `t : ℝ`,
      `(1 / (2π)) * ∫ y, (-ζ'(2+iy)/ζ(2+iy)) * x^(3/2+iy) * montgomeryKernel t (2+iy)`
      `= ∑ n ∈ Icc 1 ⌊x⌋₊, Λ(n) * n^(-1/2) * ((x/n)^(-1+it) - (x/n)^(1+it))`. -/
theorem montgomery_right_vertical_integral_eq {x : ℝ} (hx : 1 ≤ x) (t : ℝ) :
    ((1 / (2 * Real.pi) : ℝ) : ℂ) *
      (∫ y : ℝ, (-deriv riemannZeta ((2 : ℂ) + Complex.I * (y : ℂ)) /
          riemannZeta ((2 : ℂ) + Complex.I * (y : ℂ))) *
        ((x : ℂ) ^ ((3 / 2 : ℂ) + Complex.I * (y : ℂ))) *
        montgomeryKernel t ((2 : ℂ) + Complex.I * (y : ℂ))) =
      ∑ n ∈ Finset.Icc 1 (Nat.floor x),
        (ArithmeticFunction.vonMangoldt n : ℂ) * ((n : ℂ) ^ (-(1 / 2 : ℂ))) *
        (((x / (n : ℝ) : ℝ) : ℂ) ^ ((-1 : ℂ) + Complex.I * (t : ℂ)) -
         ((x / (n : ℝ) : ℝ) : ℂ) ^ ((1 : ℂ) + Complex.I * (t : ℂ))) := by
  have hx_pos : 0 < x := by linarith
  have hx_ne : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hx_pos)
  let f : ℕ → ℂ := fun n => (ArithmeticFunction.vonMangoldt n : ℂ)
  let g : ℕ → ℝ → ℂ := fun n y =>
    LSeries.term f ((2 : ℂ) + Complex.I * (y : ℂ)) n *
      ((x : ℂ) ^ ((3 / 2 : ℂ) + Complex.I * (y : ℂ))) *
      montgomeryKernel t ((2 : ℂ) + Complex.I * (y : ℂ))
  have hsum2 : LSeriesSummable f (2 : ℂ) :=
    ArithmeticFunction.LSeriesSummable_vonMangoldt (by norm_num)
  have hker_int := (integrable_two_div_quarter_add_sq t).1
  have hker_val := (integrable_two_div_quarter_add_sq t).2
  -- Rewrite integrand as `∑' n, g n y`:
  have hint_eq : ∀ y : ℝ,
      (-deriv riemannZeta ((2 : ℂ) + Complex.I * (y : ℂ)) /
          riemannZeta ((2 : ℂ) + Complex.I * (y : ℂ))) *
        ((x : ℂ) ^ ((3 / 2 : ℂ) + Complex.I * (y : ℂ))) *
        montgomeryKernel t ((2 : ℂ) + Complex.I * (y : ℂ)) =
      ∑' n : ℕ, g n y := by
    intro y
    have hL := ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div
      (s := (2 : ℂ) + Complex.I * (y : ℂ)) (by simp)
    rw [← hL]
    dsimp only [LSeries, g]
    rw [← tsum_mul_right, ← tsum_mul_right]
  simp_rw [hint_eq]
  -- Norm bound on `g n y`:
  have hg_norm : ∀ n : ℕ, ∀ y : ℝ,
      ‖g n y‖ ≤ ‖LSeries.term f (2 : ℂ) n‖ * (x ^ (3 / 2 : ℝ)) * (2 / (1 / 4 + (y - t) ^ 2)) := by
    intro n y
    dsimp only [g]
    rw [norm_mul, norm_mul]
    have ht_eq : ‖LSeries.term f ((2 : ℂ) + Complex.I * (y : ℂ)) n‖ = ‖LSeries.term f (2 : ℂ) n‖ := by
      by_cases hn : n = 0
      · simp [LSeries.term, hn]
      · simp only [LSeries.term, hn, ↓reduceIte, norm_div]
        rw [Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn),
          Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn)]
        simp
    have hx_norm : ‖(x : ℂ) ^ ((3 / 2 : ℂ) + Complex.I * (y : ℂ))‖ = x ^ (3 / 2 : ℝ) := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hx_pos]
      simp
    rw [ht_eq, hx_norm]
    exact mul_le_mul_of_nonneg_left (montgomeryKernel_re_two_norm_le t y) (by positivity)
  have hg_meas : ∀ n : ℕ, AEStronglyMeasurable (g n) volume := by
    intro n
    have hc_ker : Continuous (fun y : ℝ => montgomeryKernel t ((2 : ℂ) + Complex.I * (y : ℂ))) := by
      unfold montgomeryKernel
      have hc1 : Continuous (fun y : ℝ => (3 / 2 : ℂ) + Complex.I * (t : ℂ) - ((2 : ℂ) + Complex.I * (y : ℂ))) :=
        continuous_const.sub (continuous_const.add (continuous_const.mul Complex.continuous_ofReal))
      have hc2 : Continuous (fun y : ℝ => (2 : ℂ) + Complex.I * (y : ℂ) + (1 / 2 : ℂ) - Complex.I * (t : ℂ)) :=
        ((continuous_const.add (continuous_const.mul Complex.continuous_ofReal)).add continuous_const).sub continuous_const
      refine Continuous.div (f := fun _ : ℝ => (2 : ℂ)) continuous_const (hc1.mul hc2)
        fun y => mul_ne_zero ?_ ?_
      · intro h0; have := congrArg Complex.re h0; simp at this; norm_num at this
      · intro h0; have := congrArg Complex.re h0; simp at this; norm_num at this
    have hc_x : Continuous (fun y : ℝ => (x : ℂ) ^ ((3 / 2 : ℂ) + Complex.I * (y : ℂ))) := by
      have hfn : (fun y : ℝ => (x : ℂ) ^ ((3 / 2 : ℂ) + Complex.I * (y : ℂ))) =
          fun y : ℝ => Complex.exp (Complex.log (x : ℂ) * ((3 / 2 : ℂ) + Complex.I * (y : ℂ))) := by
        ext y; exact Complex.cpow_def_of_ne_zero hx_ne _
      rw [hfn]
      exact Complex.continuous_exp.comp
        (continuous_const.mul (continuous_const.add (continuous_const.mul Complex.continuous_ofReal)))
    have hc_term : Continuous (fun y : ℝ => LSeries.term f ((2 : ℂ) + Complex.I * (y : ℂ)) n) := by
      by_cases hn : n = 0
      · simp [LSeries.term, hn]; exact continuous_const
      · simp only [LSeries.term, hn, ↓reduceIte]
        have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
        have hpow : Continuous (fun y : ℝ => (n : ℂ) ^ ((2 : ℂ) + Complex.I * (y : ℂ))) := by
          have hfn : (fun y : ℝ => (n : ℂ) ^ ((2 : ℂ) + Complex.I * (y : ℂ))) =
              fun y : ℝ => Complex.exp (Complex.log (n : ℂ) * ((2 : ℂ) + Complex.I * (y : ℂ))) := by
            ext y; exact Complex.cpow_def_of_ne_zero hn_ne _
          rw [hfn]
          exact Complex.continuous_exp.comp
            (continuous_const.mul (continuous_const.add (continuous_const.mul Complex.continuous_ofReal)))
        exact Continuous.div (f := fun _ : ℝ => f n) continuous_const hpow
          fun y => by rw [Complex.cpow_def_of_ne_zero hn_ne]; exact Complex.exp_ne_zero _
    exact ((hc_term.mul hc_x).mul hc_ker).aestronglyMeasurable
  have hg_lintegral : ∑' n : ℕ, ∫⁻ y : ℝ, ‖g n y‖ₑ ∂volume ≠ ⊤ := by
    have hle : ∀ n : ℕ, ∫⁻ y : ℝ, ‖g n y‖ₑ ∂volume ≤
        ENNReal.ofReal (‖LSeries.term f (2 : ℂ) n‖ * x ^ (3 / 2 : ℝ) * (4 * Real.pi)) := by
      intro n
      have hdom : Integrable (fun y : ℝ => ‖LSeries.term f (2 : ℂ) n‖ * x ^ (3 / 2 : ℝ) *
          ((2 : ℝ) / (1 / 4 + (y - t) ^ 2))) volume := hker_int.const_mul _
      have hint_g : Integrable (fun y : ℝ => ‖g n y‖) volume :=
        hdom.mono' (hg_meas n).norm (Filter.Eventually.of_forall fun y => by
          simpa [Real.norm_of_nonneg (norm_nonneg _)] using hg_norm n y)
      rw [← ofReal_integral_norm_eq_lintegral_eNorm (hdom.mono' (hg_meas n) (Filter.Eventually.of_forall (hg_norm n)))]
      refine ENNReal.ofReal_le_ofReal ?_
      calc ∫ y : ℝ, ‖g n y‖
          ≤ ∫ y : ℝ, ‖LSeries.term f (2 : ℂ) n‖ * x ^ (3 / 2 : ℝ) * ((2 : ℝ) / (1 / 4 + (y - t) ^ 2)) :=
            integral_mono hint_g hdom (hg_norm n)
        _ = ‖LSeries.term f (2 : ℂ) n‖ * x ^ (3 / 2 : ℝ) * (4 * Real.pi) := by
            rw [integral_const_mul, hker_val]
    have hsumm_real : Summable (fun n : ℕ => ‖LSeries.term f (2 : ℂ) n‖ * x ^ (3 / 2 : ℝ) * (4 * Real.pi)) :=
      (hsum2.norm.mul_right (x ^ (3 / 2 : ℝ))).mul_right (4 * Real.pi)
    refine ne_top_of_le_ne_top ?_ (tsum_le_tsum hle)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hsumm_real]
    exact ENNReal.ofReal_ne_top
  rw [MeasureTheory.integral_tsum hg_meas hg_lintegral, ← tsum_mul_left]
  -- Evaluate each `n`-th term via `montgomery_right_kernel_fourier`:
  have hterm_eval : ∀ n : ℕ,
      ((1 / (2 * Real.pi) : ℝ) : ℂ) * (∫ y : ℝ, g n y) =
      if n ∈ Finset.Icc 1 (Nat.floor x) then
        (ArithmeticFunction.vonMangoldt n : ℂ) * ((n : ℂ) ^ (-(1 / 2 : ℂ))) *
        (((x / (n : ℝ) : ℝ) : ℂ) ^ ((-1 : ℂ) + Complex.I * (t : ℂ)) -
         ((x / (n : ℝ) : ℝ) : ℂ) ^ ((1 : ℂ) + Complex.I * (t : ℂ)))
      else 0 := by
    intro n
    by_cases hn0 : n = 0
    · subst hn0
      simp [g, LSeries.term]
    · have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn0
      have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn0
      have hratio_pos : 0 < x / (n : ℝ) := div_pos hx_pos hn_pos
      have hfactor : ∀ y : ℝ, g n y =
          (ArithmeticFunction.vonMangoldt n : ℂ) * ((n : ℂ) ^ (-(1 / 2 : ℂ))) *
            ((((x / (n : ℝ) : ℝ) : ℂ) ^ ((3 / 2 : ℂ) + Complex.I * (y : ℂ))) *
              montgomeryKernel t ((2 : ℂ) + Complex.I * (y : ℂ))) := by
        intro y
        dsimp only [g, LSeries.term, f]
        simp only [hn0, ↓reduceIte]
        have hcpow_ratio :
            ((x / (n : ℝ) : ℝ) : ℂ) ^ ((3 / 2 : ℂ) + Complex.I * (y : ℂ)) =
            (x : ℂ) ^ ((3 / 2 : ℂ) + Complex.I * (y : ℂ)) /
              (n : ℂ) ^ ((3 / 2 : ℂ) + Complex.I * (y : ℂ)) := by
          have hdiv_ne : ((x / (n : ℝ) : ℝ) : ℂ) ≠ 0 :=
            Complex.ofReal_ne_zero.mpr (ne_of_gt hratio_pos)
          rw [Complex.cpow_def_of_ne_zero hdiv_ne, Complex.cpow_def_of_ne_zero hx_ne,
            Complex.cpow_def_of_ne_zero hn_ne, ← Complex.exp_sub,
            ← Complex.ofReal_log (le_of_lt hratio_pos),
            Real.log_div (ne_of_gt hx_pos) (ne_of_gt hn_pos),
            Complex.ofReal_sub, Complex.ofReal_log (le_of_lt hx_pos),
            Complex.ofReal_log (le_of_lt hn_pos), Complex.ofReal_natCast]
          congr 1; ring
        have hnpow : (n : ℂ) ^ (-(1 / 2 : ℂ)) / (n : ℂ) ^ ((3 / 2 : ℂ) + Complex.I * (y : ℂ)) =
            1 / (n : ℂ) ^ ((2 : ℂ) + Complex.I * (y : ℂ)) := by
          rw [Complex.cpow_def_of_ne_zero hn_ne, Complex.cpow_def_of_ne_zero hn_ne,
            Complex.cpow_def_of_ne_zero hn_ne, ← Complex.exp_sub, one_div (Complex.exp _), ← Complex.exp_neg]
          congr 1; ring
        rw [hcpow_ratio]
        have halg : (ArithmeticFunction.vonMangoldt n : ℂ) * (n : ℂ) ^ (-(1 / 2 : ℂ)) *
            ((x : ℂ) ^ ((3 / 2 : ℂ) + Complex.I * (y : ℂ)) /
              (n : ℂ) ^ ((3 / 2 : ℂ) + Complex.I * (y : ℂ)) *
              montgomeryKernel t ((2 : ℂ) + Complex.I * (y : ℂ))) =
            (ArithmeticFunction.vonMangoldt n : ℂ) *
              ((n : ℂ) ^ (-(1 / 2 : ℂ)) / (n : ℂ) ^ ((3 / 2 : ℂ) + Complex.I * (y : ℂ))) *
              (x : ℂ) ^ ((3 / 2 : ℂ) + Complex.I * (y : ℂ)) *
              montgomeryKernel t ((2 : ℂ) + Complex.I * (y : ℂ)) := by ring
        rw [halg, hnpow]
        ring
      simp_rw [hfactor]
      rw [integral_const_mul]
      have hcomm : ((1 / (2 * Real.pi) : ℝ) : ℂ) *
          ((ArithmeticFunction.vonMangoldt n : ℂ) * (n : ℂ) ^ (-(1 / 2 : ℂ)) *
            ∫ y : ℝ, ((x / (n : ℝ) : ℝ) : ℂ) ^ ((3 / 2 : ℂ) + Complex.I * (y : ℂ)) *
              montgomeryKernel t ((2 : ℂ) + Complex.I * (y : ℂ))) =
          (ArithmeticFunction.vonMangoldt n : ℂ) * (n : ℂ) ^ (-(1 / 2 : ℂ)) *
            (((1 / (2 * Real.pi) : ℝ) : ℂ) *
              ∫ y : ℝ, ((x / (n : ℝ) : ℝ) : ℂ) ^ ((3 / 2 : ℂ) + Complex.I * (y : ℂ)) *
                montgomeryKernel t ((2 : ℂ) + Complex.I * (y : ℂ))) := by ring
      rw [hcomm, montgomery_right_kernel_fourier hratio_pos t]
      have hiff : (1 ≤ x / (n : ℝ)) ↔ n ∈ Finset.Icc 1 (Nat.floor x) := by
        rw [Finset.mem_Icc, one_le_div hn_pos, Nat.le_floor_iff (le_of_lt hx_pos)]
        exact ⟨fun h => ⟨Nat.pos_of_ne_zero hn0, h⟩, fun h => h.2⟩
      by_cases hmem : n ∈ Finset.Icc 1 (Nat.floor x)
      · have h1 : 1 ≤ x / (n : ℝ) := hiff.mpr hmem
        simp [hmem, h1]
      · have h1 : ¬ 1 ≤ x / (n : ℝ) := fun h => hmem (hiff.mp h)
        simp [hmem, h1]
  simp_rw [hterm_eval]
  rw [tsum_eq_sum (s := Finset.Icc 1 (Nat.floor x)) (fun n hn => by simp [hn])]
  refine Finset.sum_congr rfl fun n hn => by simp [hn]

/-- **EXACT CANCELLATION OF THE RIGHT VERTICAL INTEGRAL AND `s = 3/2 + i t` RESIDUE**:
    Subtracting the `s = 3/2 + i t` residue `(ζ'(3/2+it)/ζ(3/2+it)) * x^(1+it)` from the
    `Re(s) = 2` vertical integral cancels all `n ≤ ⌊x⌋₊` terms of `x^(1+it) n^(-3/2-it)` and
    produces Montgomery's exact prime sum `x^(it) * (∑_{n ≤ x} Λ(n) √n / x * n^(-it) + ∑_{n > x} Λ(n) x / n^(3/2) * n^(-it))`. -/
theorem montgomery_right_integral_sub_residue_eq {x : ℝ} (hx : 1 ≤ x) (t : ℝ) :
    ((1 / (2 * Real.pi) : ℝ) : ℂ) *
      (∫ y : ℝ, (-deriv riemannZeta ((2 : ℂ) + Complex.I * (y : ℂ)) /
          riemannZeta ((2 : ℂ) + Complex.I * (y : ℂ))) *
        ((x : ℂ) ^ ((3 / 2 : ℂ) + Complex.I * (y : ℂ))) *
        montgomeryKernel t ((2 : ℂ) + Complex.I * (y : ℂ))) -
      (deriv riemannZeta ((3 / 2 : ℂ) + Complex.I * (t : ℂ)) /
        riemannZeta ((3 / 2 : ℂ) + Complex.I * (t : ℂ))) *
        ((x : ℂ) ^ ((1 : ℂ) + Complex.I * (t : ℂ))) =
    (x : ℂ) ^ (Complex.I * (t : ℂ)) *
      (MontgomeryPairCorrelation.dirichletPoly (Nat.floor x)
          (MontgomeryPairCorrelation.vonMangoldtCoeff x) t +
       ∑' n : ℕ, if Nat.floor x < n then
         (ArithmeticFunction.vonMangoldt n : ℂ) * ((x / ((n : ℝ) * Real.sqrt (n : ℝ)) : ℝ) : ℂ) *
           Complex.exp (-(Complex.I * (Real.log (n : ℝ) : ℂ) * (t : ℂ)))
       else 0) := by
  have hx_pos : 0 < x := by linarith
  have hx_ne : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hx_pos)
  rw [montgomery_right_vertical_integral_eq hx t]
  -- Expand `-(ζ'(3/2+it)/ζ(3/2+it)) = LSeries Λ (3/2+it)`:
  have hre32 : 1 < ((3 / 2 : ℂ) + Complex.I * (t : ℂ)).re := by simp; norm_num
  have hL32 := ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hre32
  have hneg32 : -(deriv riemannZeta ((3 / 2 : ℂ) + Complex.I * (t : ℂ)) /
      riemannZeta ((3 / 2 : ℂ) + Complex.I * (t : ℂ))) =
      LSeries (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) ((3 / 2 : ℂ) + Complex.I * (t : ℂ)) := by
    rw [hL32, neg_div]
  have hsub_eq :
      (∑ n ∈ Finset.Icc 1 (Nat.floor x),
          (ArithmeticFunction.vonMangoldt n : ℂ) * ((n : ℂ) ^ (-(1 / 2 : ℂ))) *
          (((x / (n : ℝ) : ℝ) : ℂ) ^ ((-1 : ℂ) + Complex.I * (t : ℂ)) -
           ((x / (n : ℝ) : ℝ) : ℂ) ^ ((1 : ℂ) + Complex.I * (t : ℂ)))) -
        (deriv riemannZeta ((3 / 2 : ℂ) + Complex.I * (t : ℂ)) /
          riemannZeta ((3 / 2 : ℂ) + Complex.I * (t : ℂ))) *
          ((x : ℂ) ^ ((1 : ℂ) + Complex.I * (t : ℂ))) =
      (∑ n ∈ Finset.Icc 1 (Nat.floor x),
          (ArithmeticFunction.vonMangoldt n : ℂ) * ((n : ℂ) ^ (-(1 / 2 : ℂ))) *
          (((x / (n : ℝ) : ℝ) : ℂ) ^ ((-1 : ℂ) + Complex.I * (t : ℂ)) -
           ((x / (n : ℝ) : ℝ) : ℂ) ^ ((1 : ℂ) + Complex.I * (t : ℂ)))) +
        LSeries (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) ((3 / 2 : ℂ) + Complex.I * (t : ℂ)) *
          ((x : ℂ) ^ ((1 : ℂ) + Complex.I * (t : ℂ))) := by
    rw [← hneg32]; ring
  rw [hsub_eq]
  -- Split `LSeries Λ (3/2+it) * x^(1+it)` at `n ≤ ⌊x⌋₊` vs `n > ⌊x⌋₊`:
  let g : ℕ → ℂ := fun n =>
    LSeries.term (fun k => (ArithmeticFunction.vonMangoldt k : ℂ)) ((3 / 2 : ℂ) + Complex.I * (t : ℂ)) n *
      ((x : ℂ) ^ ((1 : ℂ) + Complex.I * (t : ℂ)))
  have hsumm_g : Summable g :=
    (ArithmeticFunction.LSeriesSummable_vonMangoldt hre32).mul_right _
  have hL_mul : LSeries (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) ((3 / 2 : ℂ) + Complex.I * (t : ℂ)) *
      ((x : ℂ) ^ ((1 : ℂ) + Complex.I * (t : ℂ))) = ∑' n : ℕ, g n := by
    dsimp only [LSeries, g]; rw [← tsum_mul_right]
  rw [hL_mul]
  -- Split `∑' n, g n` into `Finset.Icc 1 ⌊x⌋₊` and `{n | ⌊x⌋₊ < n}` (since `g 0 = 0`):
  have hsplit_g : ∑' n : ℕ, g n =
      (∑ n ∈ Finset.Icc 1 (Nat.floor x), g n) +
      ∑' n : ℕ, if Nat.floor x < n then g n else 0 := by
    have h1 := (hsumm_g.sum_add_tsum_nat_add (Nat.floor x + 1)).symm
    have hrange : ∑ n ∈ Finset.range (Nat.floor x + 1), g n = ∑ n ∈ Finset.Icc 1 (Nat.floor x), g n := by
      rw [Finset.sum_range_succ']
      have hg0 : g 0 = 0 := by simp [g, LSeries.term]
      rw [hg0, add_zero]
      refine Finset.sum_bij (fun k _ => k + 1) ?_ ?_ ?_ ?_
      · intro k hk; rw [Finset.mem_range] at hk; rw [Finset.mem_Icc]; omega
      · intro a _ b _ h; omega
      · intro b hb; rw [Finset.mem_Icc] at hb; exact ⟨b - 1, Finset.mem_range.mpr (by omega), by omega⟩
      · intro k _; rfl
    have htail : ∑' i : ℕ, g (i + (Nat.floor x + 1)) = ∑' n : ℕ, if Nat.floor x < n then g n else 0 := by
      have hsumm_ite : Summable (fun n : ℕ => if Nat.floor x < n then g n else 0) :=
        hsumm_g.norm.of_norm_bounded fun n => by split_ifs <;> simp
      have h2 := (hsumm_ite.sum_add_tsum_nat_add (Nat.floor x + 1)).symm
      have hzero : ∑ n ∈ Finset.range (Nat.floor x + 1), (if Nat.floor x < n then g n else 0) = 0 := by
        refine Finset.sum_eq_zero fun n hn => ?_
        rw [Finset.mem_range] at hn
        simp [show ¬ Nat.floor x < n by omega]
      rw [hzero, zero_add] at h2
      rw [h2]
      refine tsum_congr fun i => ?_
      simp [show Nat.floor x < i + (Nat.floor x + 1) by omega]
    rw [h1, hrange, htail]
  rw [hsplit_g, ← add_assoc, ← Finset.sum_add_distrib]
  -- Simplify each term in `Finset.Icc 1 ⌊x⌋₊` and in the tail `n > ⌊x⌋₊`:
  have hterm_le : ∀ n ∈ Finset.Icc 1 (Nat.floor x),
      (ArithmeticFunction.vonMangoldt n : ℂ) * ((n : ℂ) ^ (-(1 / 2 : ℂ))) *
        (((x / (n : ℝ) : ℝ) : ℂ) ^ ((-1 : ℂ) + Complex.I * (t : ℂ)) -
         ((x / (n : ℝ) : ℝ) : ℂ) ^ ((1 : ℂ) + Complex.I * (t : ℂ))) + g n =
      (x : ℂ) ^ (Complex.I * (t : ℂ)) *
        (MontgomeryPairCorrelation.vonMangoldtCoeff x n *
          Complex.exp (-Complex.I * (Real.log (n : ℝ) : ℂ) * (t : ℂ))) := by
    intro n hn
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hn0 : n ≠ 0 := by omega
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn0
    have hratio_pos : 0 < x / (n : ℝ) := div_pos hx_pos hn_pos
    have hratio_ne : ((x / (n : ℝ) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hratio_pos)
    have hg_eq : g n = (ArithmeticFunction.vonMangoldt n : ℂ) * ((n : ℂ) ^ (-(1 / 2 : ℂ))) *
        (((x / (n : ℝ) : ℝ) : ℂ) ^ ((1 : ℂ) + Complex.I * (t : ℂ))) := by
      dsimp only [g, LSeries.term]
      simp only [hn0, ↓reduceIte]
      rw [Complex.cpow_def_of_ne_zero hn_ne, Complex.cpow_def_of_ne_zero hn_ne,
        Complex.cpow_def_of_ne_zero hx_ne, Complex.cpow_def_of_ne_zero hratio_ne,
        ← Complex.ofReal_log (le_of_lt hratio_pos),
        Real.log_div (ne_of_gt hx_pos) (ne_of_gt hn_pos),
        Complex.ofReal_sub, Complex.ofReal_log (le_of_lt hx_pos),
        Complex.ofReal_log (le_of_lt hn_pos), Complex.ofReal_natCast]
      rw [div_mul_eq_mul_div, mul_assoc, div_eq_mul_inv, ← Complex.exp_neg,
        mul_assoc (ArithmeticFunction.vonMangoldt n : ℂ), ← Complex.exp_add, ← Complex.exp_add]
      congr 2; ring
    rw [hg_eq]
    have hcancel :
        (ArithmeticFunction.vonMangoldt n : ℂ) * (n : ℂ) ^ (-(1 / 2 : ℂ)) *
          (((x / (n : ℝ) : ℝ) : ℂ) ^ ((-1 : ℂ) + Complex.I * (t : ℂ)) -
           ((x / (n : ℝ) : ℝ) : ℂ) ^ ((1 : ℂ) + Complex.I * (t : ℂ))) +
        (ArithmeticFunction.vonMangoldt n : ℂ) * (n : ℂ) ^ (-(1 / 2 : ℂ)) *
          ((x / (n : ℝ) : ℝ) : ℂ) ^ ((1 : ℂ) + Complex.I * (t : ℂ)) =
        (ArithmeticFunction.vonMangoldt n : ℂ) * (n : ℂ) ^ (-(1 / 2 : ℂ)) *
          ((x / (n : ℝ) : ℝ) : ℂ) ^ ((-1 : ℂ) + Complex.I * (t : ℂ)) := by ring
    rw [hcancel]
    dsimp only [MontgomeryPairCorrelation.vonMangoldtCoeff]
    have hsqrt_eq : ((Real.sqrt (n : ℝ) : ℝ) : ℂ) = Complex.exp (Complex.log (n : ℂ) * (1 / 2 : ℂ)) := by
      have h1 : Real.sqrt (n : ℝ) = Real.exp (Real.log (n : ℝ) * (1 / 2 : ℝ)) := by
        rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hn_pos]
      rw [h1, Complex.ofReal_exp, Complex.ofReal_mul, Complex.ofReal_log (le_of_lt hn_pos),
        Complex.ofReal_natCast]
      congr 2; norm_num
    have hx_inv : ((x⁻¹ : ℝ) : ℂ) = Complex.exp (Complex.log (x : ℂ) * (-1 : ℂ)) := by
      have h1 : x⁻¹ = Real.exp (Real.log x * (-1 : ℝ)) := by
        rw [← Real.rpow_neg_one, Real.rpow_def_of_pos hx_pos]
      rw [h1, Complex.ofReal_exp, Complex.ofReal_mul, Complex.ofReal_log (le_of_lt hx_pos)]
      push_cast; rfl
    have hpow_eq : (n : ℂ) ^ (-(1 / 2 : ℂ)) * ((x / (n : ℝ) : ℝ) : ℂ) ^ ((-1 : ℂ) + Complex.I * (t : ℂ)) =
        (x : ℂ) ^ (Complex.I * (t : ℂ)) *
          (((Real.sqrt (n : ℝ) / x : ℝ) : ℂ) * Complex.exp (-Complex.I * (Real.log (n : ℝ) : ℂ) * (t : ℂ))) := by
      have hdiv_cast : ((Real.sqrt (n : ℝ) / x : ℝ) : ℂ) =
          ((Real.sqrt (n : ℝ) : ℝ) : ℂ) * ((x⁻¹ : ℝ) : ℂ) := by
        rw [div_eq_mul_inv, Complex.ofReal_mul]
      rw [hdiv_cast, hsqrt_eq, hx_inv,
        Complex.cpow_def_of_ne_zero hn_ne, Complex.cpow_def_of_ne_zero hratio_ne,
        Complex.cpow_def_of_ne_zero hx_ne,
        ← Complex.ofReal_log (le_of_lt hratio_pos),
        Real.log_div (ne_of_gt hx_pos) (ne_of_gt hn_pos),
        Complex.ofReal_sub, Complex.ofReal_log (le_of_lt hx_pos),
        Complex.ofReal_log (le_of_lt hn_pos), Complex.ofReal_natCast]
      rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
      congr 1; ring
    rw [mul_assoc, hpow_eq]
    push_cast; ring
  have htail_eq : ∀ n : ℕ,
      (if Nat.floor x < n then g n else 0) =
      (x : ℂ) ^ (Complex.I * (t : ℂ)) *
        (if Nat.floor x < n then
          (ArithmeticFunction.vonMangoldt n : ℂ) * ((x / ((n : ℝ) * Real.sqrt (n : ℝ)) : ℝ) : ℂ) *
            Complex.exp (-(Complex.I * (Real.log (n : ℝ) : ℂ) * (t : ℂ)))
        else 0) := by
    intro n
    split_ifs with hgt
    · have hn0 : n ≠ 0 := by omega
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn0
      dsimp only [g, LSeries.term]
      simp only [hn0, ↓reduceIte]
      have hn32 : (((n : ℝ) * Real.sqrt (n : ℝ) : ℝ) : ℂ) =
          Complex.exp (Complex.log (n : ℂ) * (3 / 2 : ℂ)) := by
        have h1 : (n : ℝ) * Real.sqrt (n : ℝ) = Real.exp (Real.log (n : ℝ) * (3 / 2 : ℝ)) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' (le_of_lt hn_pos) (by norm_num),
            Real.rpow_def_of_pos hn_pos]
          norm_num
        rw [h1, Complex.ofReal_exp, Complex.ofReal_mul, Complex.ofReal_log (le_of_lt hn_pos),
          Complex.ofReal_natCast]
        congr 2; norm_num
      have hx1 : (x : ℂ) = Complex.exp (Complex.log (x : ℂ) * (1 : ℂ)) := by
        rw [mul_one, Complex.exp_log hx_ne]
      have hlogn : (Real.log (n : ℝ) : ℂ) = Complex.log (n : ℂ) := by
        rw [Complex.ofReal_log (le_of_lt hn_pos), Complex.ofReal_natCast]
      rw [Complex.ofReal_div, hn32, hlogn, Complex.cpow_def_of_ne_zero hn_ne,
        Complex.cpow_def_of_ne_zero hx_ne, Complex.cpow_def_of_ne_zero hx_ne]
      conv_lhs => rw [div_mul_eq_mul_div, div_eq_mul_inv, ← Complex.exp_neg]
      conv_rhs =>
        arg 2; arg 1; arg 2
        rw [hx1, div_eq_mul_inv, ← Complex.exp_neg]
      have halg : (ArithmeticFunction.vonMangoldt n : ℂ) *
          Complex.exp (Complex.log (x : ℂ) * ((1 : ℂ) + Complex.I * (t : ℂ))) *
          Complex.exp (-(Complex.log (n : ℂ) * ((3 / 2 : ℂ) + Complex.I * (t : ℂ)))) =
          Complex.exp (Complex.log (x : ℂ) * (Complex.I * (t : ℂ))) *
            ((ArithmeticFunction.vonMangoldt n : ℂ) *
              (Complex.exp (Complex.log (x : ℂ) * (1 : ℂ)) * Complex.exp (-(Complex.log (n : ℂ) * (3 / 2 : ℂ)))) *
              Complex.exp (-(Complex.I * Complex.log (n : ℂ) * (t : ℂ)))) := by
        have hl : (ArithmeticFunction.vonMangoldt n : ℂ) *
            Complex.exp (Complex.log (x : ℂ) * ((1 : ℂ) + Complex.I * (t : ℂ))) *
            Complex.exp (-(Complex.log (n : ℂ) * ((3 / 2 : ℂ) + Complex.I * (t : ℂ)))) =
            (ArithmeticFunction.vonMangoldt n : ℂ) *
            Complex.exp (Complex.log (x : ℂ) * ((1 : ℂ) + Complex.I * (t : ℂ)) +
              -(Complex.log (n : ℂ) * ((3 / 2 : ℂ) + Complex.I * (t : ℂ)))) := by
          rw [mul_assoc, ← Complex.exp_add]
        have hr : Complex.exp (Complex.log (x : ℂ) * (Complex.I * (t : ℂ))) *
            ((ArithmeticFunction.vonMangoldt n : ℂ) *
              (Complex.exp (Complex.log (x : ℂ) * (1 : ℂ)) * Complex.exp (-(Complex.log (n : ℂ) * (3 / 2 : ℂ)))) *
              Complex.exp (-(Complex.I * Complex.log (n : ℂ) * (t : ℂ)))) =
            (ArithmeticFunction.vonMangoldt n : ℂ) *
            Complex.exp (Complex.log (x : ℂ) * (Complex.I * (t : ℂ)) +
              (Complex.log (x : ℂ) * (1 : ℂ) + -(Complex.log (n : ℂ) * (3 / 2 : ℂ)) +
                -(Complex.I * Complex.log (n : ℂ) * (t : ℂ)))) := by
          rw [← Complex.exp_add, mul_assoc (ArithmeticFunction.vonMangoldt n : ℂ), ← Complex.exp_add,
            ← mul_assoc, mul_comm (Complex.exp (Complex.log (x : ℂ) * (Complex.I * (t : ℂ)))),
            mul_assoc, ← Complex.exp_add]
        rw [hl, hr]; congr 2; ring
      exact halg
    · simp
  rw [Finset.sum_congr rfl hterm_le, ← Finset.mul_sum]
  simp_rw [htail_eq]
  rw [tsum_mul_left, ← mul_add]
  unfold MontgomeryPairCorrelation.dirichletPoly
  rfl

/-- Helper: `∫ u : ℝ, Real.log (|u| + 2) / (1/4 + u^2)` is finite. -/
lemma integrable_log_div_quarter_add_sq :
    Integrable (fun u : ℝ => Real.log (|u| + 2) / (1 / 4 + u ^ 2)) volume := by
  have hdom : Integrable (fun u : ℝ => 16 * (1 + u ^ 2) ^ (-(3 / 4 : ℝ))) volume := by
    have hioi : IntegrableOn (fun u : ℝ => 16 * (u ^ 2) ^ (-(3 / 4 : ℝ))) (Set.Ioi 1) volume := by
      have h1 : IntegrableOn (fun u : ℝ => u ^ (-(3 / 2 : ℝ))) (Set.Ioi (1 : ℝ)) volume :=
        integrableOn_Ioi_rpow_of_lt (by norm_num) (by norm_num)
      have h1' : IntegrableOn (fun u : ℝ => 16 * u ^ (-(3 / 2 : ℝ))) (Set.Ioi (1 : ℝ)) volume :=
        h1.const_mul 16
      refine h1'.congr_fun (fun u hu => ?_) measurableSet_Ioi
      have hu0 : 0 < u := lt_trans zero_lt_one hu
      dsimp only; congr 1
      rw [← Real.rpow_natCast u 2, ← Real.rpow_mul (le_of_lt hu0)]
      norm_num
    have hcont : Continuous (fun u : ℝ => 16 * (1 + u ^ 2) ^ (-(3 / 4 : ℝ))) :=
      continuous_const.mul (Continuous.rpow (continuous_const.add (continuous_id.pow 2))
        continuous_const fun u => Or.inl (by positivity))
    have hmid : IntegrableOn (fun u : ℝ => 16 * (1 + u ^ 2) ^ (-(3 / 4 : ℝ))) (Set.Icc (-1) 1) volume :=
      hcont.continuousOn.integrableOn_Icc
    have hright : IntegrableOn (fun u : ℝ => 16 * (1 + u ^ 2) ^ (-(3 / 4 : ℝ))) (Set.Ioi 1) volume := by
      refine hioi.mono' hcont.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      have hu0 : 0 < u := lt_trans zero_lt_one hu
      rw [Real.norm_of_nonneg (by positivity)]
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by norm_num)
    have hleft : IntegrableOn (fun u : ℝ => 16 * (1 + u ^ 2) ^ (-(3 / 4 : ℝ))) (Set.Iio (-1)) volume := by
      have hneg : IntegrableOn (fun u : ℝ => 16 * (1 + (-u) ^ 2) ^ (-(3 / 4 : ℝ)))
          ((fun u : ℝ => -u) ⁻¹' Set.Ioi (1 : ℝ)) volume := hright.comp_neg
      have hset : (fun u : ℝ => -u) ⁻¹' Set.Ioi (1 : ℝ) = Set.Iio (-1 : ℝ) := by
        ext u; simp [Set.mem_Iio]
      rw [hset] at hneg
      exact hneg.congr_fun (fun u _ => by simp) measurableSet_Iio
    have hunion : Set.Iio (-1 : ℝ) ∪ Set.Icc (-1) 1 ∪ Set.Ioi 1 = Set.univ := by
      ext u; simp only [Set.mem_union, Set.mem_Iio, Set.mem_Icc, Set.mem_Ioi, Set.mem_univ, iff_true]
      by_cases h1 : u < -1
      · exact Or.inl (Or.inl h1)
      · by_cases h2 : u ≤ 1
        · exact Or.inl (Or.inr ⟨by linarith, h2⟩)
        · exact Or.inr (by linarith)
    rw [← integrableOn_univ, ← hunion]
    exact (hleft.union hmid).union hright
  have hcont_f : Continuous (fun u : ℝ => Real.log (|u| + 2) / (1 / 4 + u ^ 2)) :=
    Continuous.div (Continuous.log (continuous_abs.add continuous_const) fun u => ne_of_gt (by linarith [abs_nonneg u]))
      (continuous_const.add (continuous_id.pow 2)) (fun u => ne_of_gt (by have := sq_nonneg u; change (0 : ℝ) < 1 / 4 + u ^ 2; linarith))
  refine hdom.mono' hcont_f.aestronglyMeasurable (Filter.Eventually.of_forall fun u => ?_)
  have hlog_nn : 0 ≤ Real.log (|u| + 2) := Real.log_nonneg (by linarith [abs_nonneg u])
  rw [Real.norm_of_nonneg (div_nonneg hlog_nn (by positivity))]
  have hpos_y : (0 : ℝ) < |u| + 2 := by linarith [abs_nonneg u]
  have hlog_le : Real.log (|u| + 2) ≤ 4 * (1 + u ^ 2) ^ (1 / 4 : ℝ) := by
    have h1 : Real.log (|u| + 2) = 2 * Real.log (Real.sqrt (|u| + 2)) := by
      rw [Real.log_sqrt (le_of_lt hpos_y)]; ring
    have h2 : Real.log (Real.sqrt (|u| + 2)) ≤ Real.sqrt (|u| + 2) := by
      linarith [Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hpos_y)]
    have h3 : |u| + 2 ≤ 4 * Real.sqrt (1 + u ^ 2) := by
      have hsq : (|u| + 2) ^ 2 ≤ (4 * Real.sqrt (1 + u ^ 2)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 1 + u ^ 2)]
        have habs : |u| ^ 2 = u ^ 2 := sq_abs u
        nlinarith [sq_nonneg (|u| - 2)]
      nlinarith [Real.sqrt_nonneg (1 + u ^ 2)]
    have h4 : Real.sqrt (|u| + 2) ≤ 2 * (1 + u ^ 2) ^ (1 / 4 : ℝ) := by
      calc Real.sqrt (|u| + 2)
          ≤ Real.sqrt (4 * Real.sqrt (1 + u ^ 2)) := Real.sqrt_le_sqrt h3
        _ = 2 * Real.sqrt (Real.sqrt (1 + u ^ 2)) := by
            rw [Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by norm_num]
        _ = 2 * (1 + u ^ 2) ^ (1 / 4 : ℝ) := by
            rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]
            norm_num
    linarith
  have hden_ge : (1 / 4 : ℝ) * (1 + u ^ 2) ≤ 1 / 4 + u ^ 2 := by nlinarith
  have hpos1 : (0 : ℝ) < 1 + u ^ 2 := by positivity
  calc Real.log (|u| + 2) / (1 / 4 + u ^ 2)
      ≤ (4 * (1 + u ^ 2) ^ (1 / 4 : ℝ)) / ((1 / 4) * (1 + u ^ 2)) :=
        div_le_div₀ (by positivity) hlog_le (by positivity) hden_ge
    _ = 16 * ((1 + u ^ 2) ^ (1 / 4 : ℝ) / (1 + u ^ 2)) := by field_simp [ne_of_gt hpos1]; ring
    _ = 16 * (1 + u ^ 2) ^ (-(3 / 4 : ℝ)) := by
        congr 1
        conv_lhs => rhs; rw [← Real.rpow_one (1 + u ^ 2)]
        rw [← Real.rpow_sub hpos1]
        norm_num

/-- **MONTGOMERY LEFT VERTICAL INTEGRAL DEFINITION** on `Re(s) = -1`. -/
noncomputable def montgomeryLeftIntegral (x t : ℝ) : ℂ :=
  ((1 / (2 * Real.pi) : ℝ) : ℂ) *
    (∫ y : ℝ, (-deriv riemannZeta ((-1 : ℂ) + Complex.I * (y : ℂ)) /
        riemannZeta ((-1 : ℂ) + Complex.I * (y : ℂ))) *
      ((x : ℂ) ^ (-(3 / 2 : ℂ) + Complex.I * (y : ℂ))) *
      montgomeryKernel t ((-1 : ℂ) + Complex.I * (y : ℂ)))

/-- **UNIFORM BOUND FOR MONTGOMERY'S LEFT VERTICAL INTEGRAL ON `Re(s) = -1`**:
    There exists `C > 0` such that for all `x ≥ 1` and `t : ℝ`,
      `‖montgomeryLeftIntegral x t‖ ≤ C * x ^ (-(3/2)) * (log(|t| + 2) + 1)`. -/
theorem montgomery_left_vertical_integral_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ {x : ℝ}, 1 ≤ x → ∀ t : ℝ,
      ‖montgomeryLeftIntegral x t‖ ≤ C * x ^ (-(3 / 2 : ℝ)) * (Real.log (|t| + 2) + 1) := by
  rcases neg_riemannZeta_logDeriv_re_neg_one_bound with ⟨C₁, hC₁, hneg1⟩
  let I₀ : ℝ := ∫ u : ℝ, Real.log (|u| + 2) / (1 / 4 + u ^ 2)
  have hI₀_nn : 0 ≤ I₀ := integral_nonneg fun u =>
    div_nonneg (Real.log_nonneg (by linarith [abs_nonneg u])) (by positivity)
  refine ⟨(I₀ + 2 * Real.pi * (1 + C₁)) / Real.pi + 1, by positivity, fun {x} hx t => ?_⟩
  have hx_pos : 0 < x := by linarith
  have hdom_log : Integrable (fun y : ℝ => Real.log (|y - t| + 2) / (1 / 4 + (y - t) ^ 2)) volume :=
    integrable_log_div_quarter_add_sq.comp_sub_right t
  have hdom_base := (integrable_two_div_quarter_add_sq t).1
  have hdom_base_val := (integrable_two_div_quarter_add_sq t).2
  have hpt : ∀ y : ℝ,
      ‖(-deriv riemannZeta ((-1 : ℂ) + Complex.I * (y : ℂ)) /
          riemannZeta ((-1 : ℂ) + Complex.I * (y : ℂ))) *
        ((x : ℂ) ^ (-(3 / 2 : ℂ) + Complex.I * (y : ℂ))) *
        montgomeryKernel t ((-1 : ℂ) + Complex.I * (y : ℂ))‖ ≤
      x ^ (-(3 / 2 : ℝ)) * (2 * (Real.log (|y - t| + 2) / (1 / 4 + (y - t) ^ 2)) +
        (Real.log (|t| + 2) + C₁) * (2 / (1 / 4 + (y - t) ^ 2))) := by
    intro y
    rw [norm_mul, norm_mul]
    have hx_norm : ‖(x : ℂ) ^ (-(3 / 2 : ℂ) + Complex.I * (y : ℂ))‖ = x ^ (-(3 / 2 : ℝ)) := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hx_pos]; simp
    rw [hx_norm]
    have hlog_sub : Real.log (|y| + 2) ≤ Real.log (|y - t| + 2) + Real.log (|t| + 2) := by
      rw [← Real.log_mul (by positivity) (by positivity)]
      refine Real.log_le_log (by positivity) ?_
      have htri : |y| ≤ |y - t| + |t| := by
        have := abs_add_le (y - t) t; simpa [sub_add_cancel] using this
      nlinarith [abs_nonneg (y - t), abs_nonneg t]
    have h1 := le_trans (hneg1 y) (by linarith : Real.log (|y| + 2) + C₁ ≤
      Real.log (|y - t| + 2) + (Real.log (|t| + 2) + C₁))
    have h2 := montgomeryKernel_re_neg_one_norm_le t y
    have hx_rpow_nn : 0 ≤ x ^ (-(3 / 2 : ℝ)) := Real.rpow_nonneg (le_of_lt hx_pos) _
    have hmul := mul_le_mul (mul_le_mul_of_nonneg_right h1 hx_rpow_nn) h2 (norm_nonneg _)
      (mul_nonneg (by linarith [Real.log_nonneg (show (1 : ℝ) ≤ |y - t| + 2 by linarith [abs_nonneg (y - t)]),
        Real.log_nonneg (show (1 : ℝ) ≤ |t| + 2 by linarith [abs_nonneg t])]) (by positivity))
    calc _ ≤ (Real.log (|y - t| + 2) + (Real.log (|t| + 2) + C₁)) * x ^ (-(3 / 2 : ℝ)) *
            (2 / (1 / 4 + (y - t) ^ 2)) := hmul
      _ = x ^ (-(3 / 2 : ℝ)) * (2 * (Real.log (|y - t| + 2) / (1 / 4 + (y - t) ^ 2)) +
            (Real.log (|t| + 2) + C₁) * (2 / (1 / 4 + (y - t) ^ 2))) := by ring
  have hdom_all : Integrable (fun y : ℝ =>
      x ^ (-(3 / 2 : ℝ)) * (2 * (Real.log (|y - t| + 2) / (1 / 4 + (y - t) ^ 2)) +
        (Real.log (|t| + 2) + C₁) * (2 / (1 / 4 + (y - t) ^ 2)))) volume :=
    ((hdom_log.const_mul 2).add (hdom_base.const_mul (Real.log (|t| + 2) + C₁))).const_mul _
  -- Integrand is continuous hence `AEStronglyMeasurable`:
  have hint_norm : ‖∫ y : ℝ, (-deriv riemannZeta ((-1 : ℂ) + Complex.I * (y : ℂ)) /
        riemannZeta ((-1 : ℂ) + Complex.I * (y : ℂ))) *
      ((x : ℂ) ^ (-(3 / 2 : ℂ) + Complex.I * (y : ℂ))) *
      montgomeryKernel t ((-1 : ℂ) + Complex.I * (y : ℂ))‖ ≤
      ∫ y : ℝ, x ^ (-(3 / 2 : ℝ)) * (2 * (Real.log (|y - t| + 2) / (1 / 4 + (y - t) ^ 2)) +
        (Real.log (|t| + 2) + C₁) * (2 / (1 / 4 + (y - t) ^ 2))) :=
    norm_integral_le_of_norm_le hdom_all (Filter.Eventually.of_forall hpt)
  have heval_dom : (∫ y : ℝ, x ^ (-(3 / 2 : ℝ)) * (2 * (Real.log (|y - t| + 2) / (1 / 4 + (y - t) ^ 2)) +
        (Real.log (|t| + 2) + C₁) * (2 / (1 / 4 + (y - t) ^ 2)))) =
      x ^ (-(3 / 2 : ℝ)) * (2 * I₀ + (Real.log (|t| + 2) + C₁) * (4 * Real.pi)) := by
    rw [integral_const_mul, integral_add (hdom_log.const_mul 2) (hdom_base.const_mul _),
      integral_const_mul, integral_const_mul, hdom_base_val,
      MeasureTheory.integral_sub_right_eq_self (fun u : ℝ => Real.log (|u| + 2) / (1 / 4 + u ^ 2)) t]
  rw [heval_dom] at hint_norm
  unfold montgomeryLeftIntegral
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 1 / (2 * Real.pi))]
  have hlog_nn : 0 ≤ Real.log (|t| + 2) := Real.log_nonneg (by linarith [abs_nonneg t])
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hstep : (1 / (2 * Real.pi)) * (x ^ (-(3 / 2 : ℝ)) * (2 * I₀ + (Real.log (|t| + 2) + C₁) * (4 * Real.pi))) ≤
      ((I₀ + 2 * Real.pi * (1 + C₁)) / Real.pi + 1) * x ^ (-(3 / 2 : ℝ)) * (Real.log (|t| + 2) + 1) := by
    have hinner : (1 / (2 * Real.pi)) * (2 * I₀ + (Real.log (|t| + 2) + C₁) * (4 * Real.pi)) ≤
        ((I₀ + 2 * Real.pi * (1 + C₁)) / Real.pi + 1) * (Real.log (|t| + 2) + 1) := by
      have hlhs_eq : (1 / (2 * Real.pi)) * (2 * I₀ + (Real.log (|t| + 2) + C₁) * (4 * Real.pi)) =
          I₀ / Real.pi + 2 * Real.log (|t| + 2) + 2 * C₁ := by
        field_simp [ne_of_gt hpi_pos]; ring
      have hrhs_eq : ((I₀ + 2 * Real.pi * (1 + C₁)) / Real.pi + 1) =
          I₀ / Real.pi + 2 + 2 * C₁ + 1 := by
        field_simp [ne_of_gt hpi_pos]; ring
      rw [hlhs_eq, hrhs_eq]
      nlinarith [div_nonneg hI₀_nn (le_of_lt hpi_pos)]
    have hmul_x := mul_le_mul_of_nonneg_left hinner (Real.rpow_nonneg (le_of_lt hx_pos) (-(3 / 2 : ℝ)))
    linarith
  exact le_trans (mul_le_mul_of_nonneg_left hint_norm (by positivity)) hstep

end ZetaZeroDensityFoundation
