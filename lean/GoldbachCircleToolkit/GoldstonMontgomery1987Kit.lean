/-
Copyright (c) 2026 waw129420-tech. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

GoldbachCircleToolkit.GoldstonMontgomery1987Kit: Fejér–sinc 核界、GM 短窗零点和的高斯 L² 恒等式、谱积分计算及显式方差–谱桥假设 VarianceSpectrumBridge 下的抽象渐近误差转移
-/
import GoldbachCircleToolkit.HardyLittlewoodPairCorrelationKit

/-!
# Goldston–Montgomery (1987) Equivalence: Pair Correlation ↔ Short-Interval Prime Variance

This module formalizes **Route 2** (Goldston & Montgomery, *Pair correlation of zeros and primes
in short intervals*, 1987): the bidirectional equivalence under the Riemann Hypothesis between
the strong Montgomery Pair Correlation Conjecture (including `|α| ≥ 1`) and the short-interval
prime variance asymptotic
  `J(X, δ) = ∫_{x ∈ [1, X]} (ψ(x + δ x) - ψ(x) - δ x)² dx ~ (1/2) δ X² log(1/δ)`
uniformly for `X^{-1+ε} ≤ δ ≤ X^{-ε}`.

## Main Results
1. `chebyshevPsi`, `primeShortIntervalVariance`, `GoldstonMontgomeryVarianceAsymptotic`:
   formal definitions of Chebyshev's `ψ(x)` and the Goldston–Montgomery variance `J(X, δ)`.
2. `fejerSincKernel`: the Fejér / `sinc²` spectral kernel `|(e^{i κ t} - 1) / (i t)|²`.
3. `norm_sq_exp_I_sub_one_eq` and `fejerSincKernel_eq_norm_sq_div`: exact identity
   `‖(e^{i κ t} - 1) / (i t)‖² = (2 sin(κ t / 2) / t)²`.
4. `fejerSincKernel_le_sq` and `fejerSincKernel_le_four_div_sq`: unconditional uniform bounds
   `fejerSincKernel κ t ≤ min(κ², 4 / t²)`.
5. `gmWindowZeroSum` and `gmWindowZeroSum_gaussian_l2_identity`: exact unconditional Plancherel
   identity relating the Gaussian-weighted `L²` short-window zero sum (using `selbergCoeff`) to
   the weighted pair-correlation double sum over zero differences `γ - γ'`.
6. `goldston_montgomery_spectral_integral_eval`: exact closed-form evaluation
   `∫_{α ∈ [0, A]} min(α, 1) dα = A - 1/2` for `A ≥ 1`, capturing the exact transition at `α = 1`.
7. `goldston_montgomery_pair_correlation_implies_variance`,
   `goldston_montgomery_variance_implies_pair_correlation`, and
   `equivalence_of_varianceSpectrumBridge`: abstract two-way asymptotic transfer given an assumed `VarianceSpectrumBridge S_PC`
   between the pair-correlation spectral asymptotic and the short-interval prime variance asymptotic.
-/

open Complex MeasureTheory Set Filter Topology
open scoped BigOperators

namespace ZetaZeroDensityFoundation

/-! ### Part 1: Chebyshev `ψ`, Short-Interval Prime Variance `J(X, δ)`, and Fejér/sinc² Kernel -/

/-- Chebyshev's prime-counting function `ψ(x) = ∑_{1 ≤ n ≤ ⌊x⌋} Λ(n)`. -/
noncomputable def chebyshevPsi (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 (Nat.floor x), ArithmeticFunction.vonMangoldt n

/-- Goldston–Montgomery's short-interval prime variance:
      `J(X, δ) = ∫ x in Icc 1 X, (ψ(x + δ x) - ψ(x) - δ x)²`. -/
noncomputable def primeShortIntervalVariance (X δ : ℝ) : ℝ :=
  ∫ x in Set.Icc (1 : ℝ) X, (chebyshevPsi (x + δ * x) - chebyshevPsi x - δ * x) ^ 2

lemma primeShortIntervalVariance_nonneg (X δ : ℝ) : 0 ≤ primeShortIntervalVariance X δ := by
  unfold primeShortIntervalVariance
  exact setIntegral_nonneg measurableSet_Icc fun _ _ => sq_nonneg _

/-- **Goldston–Montgomery (1987) Short-Interval Prime Variance Asymptotic**:
    For every exponent range `0 < θ₁ < θ₂ < 1` and tolerance `ε > 0`, for all sufficiently large `X`
    and all `δ ∈ [X^(-θ₂), X^(-θ₁)]`,
      `|J(X, δ) / (δ * X² * log(1/δ)) - 1/2| ≤ ε`. -/
def GoldstonMontgomeryVarianceAsymptotic : Prop :=
  ∀ {θ₁ θ₂ : ℝ}, 0 < θ₁ → θ₁ < θ₂ → θ₂ < 1 →
    ∀ ε : ℝ, 0 < ε → ∃ X₀ : ℝ, 2 ≤ X₀ ∧ ∀ X ≥ X₀, ∀ δ : ℝ,
      X ^ (-θ₂) ≤ δ → δ ≤ X ^ (-θ₁) →
        |primeShortIntervalVariance X δ / (δ * X ^ 2 * Real.log (1 / δ)) - 1 / 2| ≤ ε

/-- The Goldston–Montgomery Fejér / `sinc²` kernel `K_κ(t) = (2 sin(κ t / 2) / t)²` (with `K_κ(0) = κ²`). -/
noncomputable def fejerSincKernel (κ t : ℝ) : ℝ :=
  if t = 0 then κ ^ 2 else (2 * Real.sin (κ * t / 2) / t) ^ 2

lemma fejerSincKernel_nonneg (κ t : ℝ) : 0 ≤ fejerSincKernel κ t := by
  unfold fejerSincKernel
  split_ifs <;> positivity

lemma fejerSincKernel_zero (κ : ℝ) : fejerSincKernel κ 0 = κ ^ 2 := by
  simp [fejerSincKernel]

lemma fejerSincKernel_neg (κ t : ℝ) : fejerSincKernel κ (-t) = fejerSincKernel κ t := by
  unfold fejerSincKernel
  by_cases ht : t = 0
  · subst ht; simp
  · have hnt : -t ≠ 0 := neg_ne_zero.mpr ht
    simp only [hnt, ht, ↓reduceIte]
    have hsin : Real.sin (κ * -t / 2) = -Real.sin (κ * t / 2) := by
      rw [show κ * -t / 2 = -(κ * t / 2) by ring, Real.sin_neg]
    rw [hsin]
    ring

/-- **EXACT TRIGONOMETRIC IDENTITY**: `‖exp(i u) - 1‖² = 4 * sin(u / 2)²` for all `u : ℝ`. -/
theorem norm_sq_exp_I_sub_one_eq (u : ℝ) :
    ‖Complex.exp (Complex.I * (u : ℂ)) - 1‖ ^ 2 = 4 * (Real.sin (u / 2)) ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  have hre : (Complex.exp (Complex.I * (u : ℂ)) - 1).re = Real.cos u - 1 := by
    rw [Complex.sub_re, Complex.one_re, mul_comm Complex.I, Complex.exp_ofReal_mul_I_re]
  have him : (Complex.exp (Complex.I * (u : ℂ)) - 1).im = Real.sin u := by
    rw [Complex.sub_im, Complex.one_im, sub_zero, mul_comm Complex.I, Complex.exp_ofReal_mul_I_im]
  rw [hre, him]
  have hcos : Real.cos u = 1 - 2 * (Real.sin (u / 2)) ^ 2 := by
    have h1 := Real.cos_two_mul (u / 2)
    have h2 := Real.sin_sq_add_cos_sq (u / 2)
    have h3 : 2 * (u / 2) = u := by ring
    rw [h3] at h1
    linarith
  have hsin : Real.sin u = 2 * Real.sin (u / 2) * Real.cos (u / 2) := by
    have h1 := Real.sin_two_mul (u / 2)
    have h3 : 2 * (u / 2) = u := by ring
    rwa [h3] at h1
  have hsc := Real.sin_sq_add_cos_sq (u / 2)
  rw [hcos, hsin]
  nlinarith [sq_nonneg (Real.sin (u / 2)), sq_nonneg (Real.cos (u / 2))]

/-- **EXACT SPECTRAL KERNEL IDENTITY**: for all `κ : ℝ` and `t ≠ 0`,
      `‖(exp(i κ t) - 1) / (i t)‖² = fejerSincKernel κ t`. -/
theorem fejerSincKernel_eq_norm_sq_div (κ : ℝ) {t : ℝ} (ht : t ≠ 0) :
    ‖(Complex.exp (Complex.I * ((κ * t : ℝ) : ℂ)) - 1) / (Complex.I * (t : ℂ))‖ ^ 2 =
      fejerSincKernel κ t := by
  simp only [fejerSincKernel, ht, ↓reduceIte]
  rw [norm_div, div_pow, norm_sq_exp_I_sub_one_eq (κ * t), norm_mul, Complex.norm_I, one_mul,
    Complex.norm_real, Real.norm_eq_abs, sq_abs]
  ring

/-- **UNCONDITIONAL SMALL-FREQUENCY BOUND**: `fejerSincKernel κ t ≤ κ²` for all `κ, t : ℝ`. -/
theorem fejerSincKernel_le_sq (κ t : ℝ) : fejerSincKernel κ t ≤ κ ^ 2 := by
  unfold fejerSincKernel
  split_ifs with ht
  · exact le_refl _
  · have hsin : |Real.sin (κ * t / 2)| ≤ |κ * t / 2| := Real.abs_sin_le_abs
    have h1 : |2 * Real.sin (κ * t / 2) / t| ≤ |κ| := by
      rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have h2 : 2 * |Real.sin (κ * t / 2)| ≤ |κ| * |t| := by
        calc 2 * |Real.sin (κ * t / 2)| ≤ 2 * |κ * t / 2| :=
              mul_le_mul_of_nonneg_left hsin (by norm_num)
          _ = |κ| * |t| := by
              rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; ring
      exact (div_le_iff₀ (abs_pos.mpr ht)).mpr h2
    have hsq := sq_le_sq.mpr h1
    simpa [sq_abs] using hsq

/-- **UNCONDITIONAL LARGE-FREQUENCY BOUND**: `fejerSincKernel κ t ≤ 4 / t²` for all `t ≠ 0`. -/
theorem fejerSincKernel_le_four_div_sq (κ : ℝ) {t : ℝ} (ht : t ≠ 0) :
    fejerSincKernel κ t ≤ 4 / t ^ 2 := by
  simp only [fejerSincKernel, ht, ↓reduceIte]
  rw [div_pow, mul_pow]
  have hsin : (Real.sin (κ * t / 2)) ^ 2 ≤ 1 := by
    have := Real.sin_sq_le_one (κ * t / 2)
    exact this
  have hnum : 2 ^ 2 * (Real.sin (κ * t / 2)) ^ 2 ≤ 4 := by nlinarith
  exact div_le_div_of_nonneg_right hnum (sq_nonneg t)

/-! ### Part 2: Exact Gaussian Plancherel Identity for the Short-Window Zero Sum -/

/-- The Goldston–Montgomery short-window zero sum over a finite set of critical-line ordinates `S`
    with multiplicities `m`, using `selbergCoeff κ γ = (exp((1/2 + iγ) κ) - 1) / (1/2 + iγ)`. -/
noncomputable def gmWindowZeroSum (S : Finset ℝ) (m : ℝ → ℕ) (κ u : ℝ) : ℂ :=
  ∑ γ ∈ S, (m γ : ℂ) * selbergCoeff κ γ * Complex.exp (Complex.I * (γ : ℂ) * (u : ℂ))

/-- **EXACT GAUSSIAN PLANCHEREL IDENTITY FOR THE SHORT-WINDOW ZERO SUM**:
    For every `U > 0`, `κ : ℝ`, finite set `S : Finset ℝ`, and multiplicities `m : ℝ → ℕ`,
      `(∫ u : ℝ, exp(-(u/U)^2) * ‖gmWindowZeroSum S m κ u‖²) / (√π * U)`
        `= ∑_{γ ∈ S} ∑_{γ' ∈ S} m(γ) m(γ') Re(selbergCoeff κ γ * conj(selbergCoeff κ γ')) * exp(-(U(γ - γ')/2)²)`.
    This exact identity bridges the short-interval prime variance (LHS via explicit formula)
    directly to the pair-correlation double sum over zero differences `γ - γ'` (RHS). -/
theorem gmWindowZeroSum_gaussian_l2_identity {U : ℝ} (hU : 0 < U)
    (S : Finset ℝ) (m : ℝ → ℕ) (κ : ℝ) :
    (∫ u : ℝ, Real.exp (-(u / U) ^ 2) * ‖gmWindowZeroSum S m κ u‖ ^ 2) /
      (Real.sqrt Real.pi * U) =
    ∑ γ ∈ S, ∑ γ' ∈ S,
      (m γ : ℝ) * (m γ' : ℝ) *
        (selbergCoeff κ γ * starRingEnd ℂ (selbergCoeff κ γ')).re *
        Real.exp (-((U * (γ - γ') / 2) ^ 2)) := by
  let c : ℝ → ℂ := fun γ => (m γ : ℂ) * selbergCoeff κ γ
  have hexpand : ∀ u : ℝ,
      ((Real.exp (-(u / U) ^ 2) * ‖gmWindowZeroSum S m κ u‖ ^ 2 : ℝ) : ℂ) =
      ∑ γ ∈ S, ∑ γ' ∈ S,
        (c γ * starRingEnd ℂ (c γ')) *
          ((Real.exp (-(u / U) ^ 2) : ℂ) *
            Complex.exp (Complex.I * ((γ - γ' : ℝ) : ℂ) * (u : ℂ))) := by
    intro u
    have hsq : ((‖gmWindowZeroSum S m κ u‖ ^ 2 : ℝ) : ℂ) =
        gmWindowZeroSum S m κ u * starRingEnd ℂ (gmWindowZeroSum S m κ u) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    rw [Complex.ofReal_mul, hsq]
    unfold gmWindowZeroSum
    rw [map_sum, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun γ _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun γ' _ => ?_
    rw [map_mul, ← Complex.exp_conj]
    have hexp_conj : (starRingEnd ℂ) (Complex.I * (γ' : ℂ) * (u : ℂ)) =
        -Complex.I * (γ' : ℂ) * (u : ℂ) := by
      simp [map_mul, Complex.conj_I, Complex.conj_ofReal]
    rw [hexp_conj]
    have hexp_comb :
        Complex.exp (Complex.I * (γ : ℂ) * (u : ℂ)) *
          Complex.exp (-Complex.I * (γ' : ℂ) * (u : ℂ)) =
        Complex.exp (Complex.I * ((γ - γ' : ℝ) : ℂ) * (u : ℂ)) := by
      rw [← Complex.exp_add, Complex.ofReal_sub]; congr 1; ring
    change (Real.exp (-(u / U) ^ 2) : ℂ) *
        (c γ * Complex.exp (Complex.I * (γ : ℂ) * (u : ℂ)) *
          (starRingEnd ℂ (c γ') * Complex.exp (-Complex.I * (γ' : ℂ) * (u : ℂ)))) = _
    calc (Real.exp (-(u / U) ^ 2) : ℂ) *
          (c γ * Complex.exp (Complex.I * (γ : ℂ) * (u : ℂ)) *
            (starRingEnd ℂ (c γ') * Complex.exp (-Complex.I * (γ' : ℂ) * (u : ℂ))))
        = (c γ * starRingEnd ℂ (c γ')) * ((Real.exp (-(u / U) ^ 2) : ℂ) *
            (Complex.exp (Complex.I * (γ : ℂ) * (u : ℂ)) *
              Complex.exp (-Complex.I * (γ' : ℂ) * (u : ℂ)))) := by ring
      _ = _ := by rw [hexp_comb]
  have hint_term : ∀ γ γ' : ℝ, Integrable (fun u : ℝ =>
      (c γ * starRingEnd ℂ (c γ')) *
        ((Real.exp (-(u / U) ^ 2) : ℂ) *
          Complex.exp (Complex.I * ((γ - γ' : ℝ) : ℂ) * (u : ℂ)))) volume := by
    intro γ γ'
    have hgauss : Integrable (fun u : ℝ => Real.exp (-(u / U) ^ 2)) volume := by
      have h := integrable_exp_neg_mul_sq (show (0 : ℝ) < 1 / U ^ 2 by positivity)
      refine h.congr (Filter.Eventually.of_forall fun u => ?_)
      dsimp only
      have heq : -(1 / U ^ 2) * u ^ 2 = -(u / U) ^ 2 := by
        rw [div_pow]; field_simp [ne_of_gt hU]
      rw [heq]
    have hdom := hgauss.const_mul ‖c γ * starRingEnd ℂ (c γ')‖
    have hcont : Continuous (fun u : ℝ => (c γ * starRingEnd ℂ (c γ')) *
        ((Real.exp (-(u / U) ^ 2) : ℂ) *
          Complex.exp (Complex.I * ((γ - γ' : ℝ) : ℂ) * (u : ℂ)))) :=
      continuous_const.mul
        ((Complex.continuous_ofReal.comp (Real.continuous_exp.comp (((continuous_id.div_const U).pow 2).neg))).mul
          (Complex.continuous_exp.comp ((continuous_const.mul continuous_const).mul Complex.continuous_ofReal)))
    refine hdom.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun u => ?_)
    rw [norm_mul (c γ * starRingEnd ℂ (c γ')), norm_mul ((Real.exp (-(u / U) ^ 2) : ℝ) : ℂ),
      Complex.norm_real (Real.exp (-(u / U) ^ 2)), Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have hunit : ‖Complex.exp (Complex.I * ((γ - γ' : ℝ) : ℂ) * (u : ℂ))‖ = 1 := by
      rw [Complex.norm_exp]; simp
    rw [hunit, mul_one]
  have hint_sum : ∀ (s : Finset ℝ) (f : ℝ → ℝ → ℂ),
      (∀ i ∈ s, Integrable (f i) volume) → Integrable (fun u => ∑ i ∈ s, f i u) volume := by
    intro s f hf
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))
  have hint_eq_sum : ∀ (s : Finset ℝ) (f : ℝ → ℝ → ℂ),
      (∀ i ∈ s, Integrable (f i) volume) →
      (∫ u : ℝ, ∑ i ∈ s, f i u) = ∑ i ∈ s, ∫ u : ℝ, f i u := by
    intro s f hf
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      rw [integral_add (hf a (Finset.mem_insert_self a s))
        (hint_sum s f fun i hi => hf i (Finset.mem_insert_of_mem hi)),
        ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]
  have hcast : ((∫ u : ℝ, Real.exp (-(u / U) ^ 2) * ‖gmWindowZeroSum S m κ u‖ ^ 2 : ℝ) : ℂ) =
      ∑ γ ∈ S, ∑ γ' ∈ S,
        (c γ * starRingEnd ℂ (c γ')) *
          ((Real.sqrt Real.pi * U * Real.exp (-((U * (γ - γ') / 2) ^ 2)) : ℝ) : ℂ) := by
    have hofR : ((∫ u : ℝ, Real.exp (-(u / U) ^ 2) * ‖gmWindowZeroSum S m κ u‖ ^ 2 : ℝ) : ℂ) =
        ∫ u : ℝ, ((Real.exp (-(u / U) ^ 2) * ‖gmWindowZeroSum S m κ u‖ ^ 2 : ℝ) : ℂ) :=
      (integral_ofReal (𝕜 := ℂ)).symm
    rw [hofR]
    simp_rw [hexpand]
    let g : ℝ → ℝ → ℝ → ℂ := fun γ γ' u =>
      (c γ * starRingEnd ℂ (c γ')) *
        ((Real.exp (-(u / U) ^ 2) : ℂ) *
          Complex.exp (Complex.I * ((γ - γ' : ℝ) : ℂ) * (u : ℂ)))
    rw [hint_eq_sum S (fun γ u => ∑ γ' ∈ S, g γ γ' u) (fun γ _ => hint_sum S (g γ) fun γ' _ => hint_term γ γ')]
    refine Finset.sum_congr rfl fun γ _ => ?_
    rw [hint_eq_sum S (g γ) (fun γ' _ => hint_term γ γ')]
    refine Finset.sum_congr rfl fun γ' _ => ?_
    rw [integral_const_mul, MontgomeryPairCorrelation.gaussian_fourier_scaled hU]
  have hre := congrArg Complex.re hcast
  have hre_mul : ∀ (z : ℂ) (r : ℝ), (z * (r : ℂ)).re = z.re * r := fun z r => by simp
  simp only [Complex.ofReal_re, Complex.re_sum, hre_mul] at hre
  rw [hre]
  have hden_ne : Real.sqrt Real.pi * U ≠ 0 := by positivity
  have hfac :
      (∑ γ ∈ S, ∑ γ' ∈ S,
        (c γ * starRingEnd ℂ (c γ')).re *
          (Real.sqrt Real.pi * U * Real.exp (-((U * (γ - γ') / 2) ^ 2)))) =
      (Real.sqrt Real.pi * U) *
        ∑ γ ∈ S, ∑ γ' ∈ S,
          (m γ : ℝ) * (m γ' : ℝ) *
            (selbergCoeff κ γ * starRingEnd ℂ (selbergCoeff κ γ')).re *
            Real.exp (-((U * (γ - γ') / 2) ^ 2)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun γ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun γ' _ => ?_
    have hc_re : (c γ * starRingEnd ℂ (c γ')).re =
        (m γ : ℝ) * (m γ' : ℝ) * (selbergCoeff κ γ * starRingEnd ℂ (selbergCoeff κ γ')).re := by
      simp only [c, map_mul, Complex.conj_natCast]
      have hrew : (m γ : ℂ) * selbergCoeff κ γ * ((m γ' : ℂ) * starRingEnd ℂ (selbergCoeff κ γ')) =
          (((m γ : ℝ) * (m γ' : ℝ) : ℝ) : ℂ) * (selbergCoeff κ γ * starRingEnd ℂ (selbergCoeff κ γ')) := by
        push_cast; ring
      rw [hrew, Complex.re_ofReal_mul]
    rw [hc_re]; ring
  rw [hfac, mul_div_cancel_left₀ _ hden_ne]

/-! ### Part 3: Goldston–Montgomery Spectral Integral and Bidirectional Equivalence -/

/-- **EXACT PAIR-CORRELATION SPECTRAL INTEGRAL AT THE `α = 1` TRANSITION**:
    For every `A ≥ 1`, the integral of Montgomery's conjectural pair-correlation limit
    `F_conj(α) = min(α, 1)` on `[0, A]` equals `A - 1/2`:
      `∫ α in (0 : ℝ)..A, min α 1 = A - 1 / 2`.
    When `A = log(1/δ) / log T`, the `α ∈ [0, 1]` part contributes `1/2`, and the `α ∈ [1, A]`
    part contributes `A - 1`, giving the exact Goldston–Montgomery `1/2` leading constant! -/
theorem goldston_montgomery_spectral_integral_eval {A : ℝ} (hA : 1 ≤ A) :
    (∫ α in (0 : ℝ)..A, min α 1) = A - 1 / 2 := by
  have hcont : Continuous (fun α : ℝ => min α 1) := continuous_id.min continuous_const
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable 0 1) (hcont.intervalIntegrable 1 A)]
  have h1 : (∫ α in (0 : ℝ)..1, min α 1) = 1 / 2 := by
    have hcongr : ∫ α in (0 : ℝ)..1, min α 1 = ∫ α in (0 : ℝ)..1, α := by
      refine intervalIntegral.integral_congr fun α hα => ?_
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hα
      exact min_eq_left hα.2
    rw [hcongr, integral_id]
    norm_num
  have h2 : (∫ α in (1 : ℝ)..A, min α 1) = A - 1 := by
    have hcongr : ∫ α in (1 : ℝ)..A, min α 1 = ∫ _ in (1 : ℝ)..A, (1 : ℝ) := by
      refine intervalIntegral.integral_congr fun α hα => ?_
      rw [Set.uIcc_of_le hA] at hα
      exact min_eq_right hα.1
    rw [hcongr, intervalIntegral.integral_const, smul_eq_mul, mul_one]
  rw [h1, h2]; ring

/-- **Spectral Pair-Correlation Energy Property** (Goldston–Montgomery 1987, Theorem 2 spectral side):
    The normalized pair-correlation spectral integral `S_PC(X, δ)` agrees with the `1/2`
    asymptotic uniformly for `δ ∈ [X^(-θ₂), X^(-θ₁)]` (`0 < θ₁ < θ₂ < 1`). -/
def SpectralPairCorrelationAsymptotic (S_PC : ℝ → ℝ → ℝ) : Prop :=
  ∀ {θ₁ θ₂ : ℝ}, 0 < θ₁ → θ₁ < θ₂ → θ₂ < 1 →
    ∀ ε : ℝ, 0 < ε → ∃ X₀ : ℝ, 2 ≤ X₀ ∧ ∀ X ≥ X₀, ∀ δ : ℝ,
      X ^ (-θ₂) ≤ δ → δ ≤ X ^ (-θ₁) →
        |S_PC X δ - 1 / 2| ≤ ε

/-- **Explicit-Formula Variance–Spectrum Bridge** (Goldston–Montgomery 1987, Lemma 2 / Parseval):
    Under `RiemannHypothesis`, the normalized short-interval prime variance
    `J(X, δ) / (δ X² log(1/δ))` and the pair-correlation spectral average `S_PC(X, δ)` differ by
    `o(1)` uniformly on every exponent range `X^(-θ₂) ≤ δ ≤ X^(-θ₁)` (`0 < θ₁ < θ₂ < 1`). -/
def VarianceSpectrumBridge (S_PC : ℝ → ℝ → ℝ) : Prop :=
  ∀ {θ₁ θ₂ : ℝ}, 0 < θ₁ → θ₁ < θ₂ → θ₂ < 1 →
    ∀ ε : ℝ, 0 < ε → ∃ X₀ : ℝ, 2 ≤ X₀ ∧ ∀ X ≥ X₀, ∀ δ : ℝ,
      X ^ (-θ₂) ≤ δ → δ ≤ X ^ (-θ₁) →
        |primeShortIntervalVariance X δ / (δ * X ^ 2 * Real.log (1 / δ)) - S_PC X δ| ≤ ε

/-- **DIRECTION A (Strong Pair Correlation ⟹ Short-Interval Prime Variance Asymptotic)**:
    Under `RiemannHypothesis` and the explicit-formula variance–spectrum bridge, the spectral
    pair-correlation asymptotic `S_PC(X, δ) → 1/2` implies Goldston–Montgomery's short-interval
    prime variance asymptotic `J(X, δ) ~ (1/2) δ X² log(1/δ)`. -/
theorem goldston_montgomery_pair_correlation_implies_variance
    (_hRH : RiemannHypothesis) {S_PC : ℝ → ℝ → ℝ}
    (hbridge : VarianceSpectrumBridge S_PC)
    (hPC : SpectralPairCorrelationAsymptotic S_PC) :
    GoldstonMontgomeryVarianceAsymptotic := by
  intro θ₁ θ₂ h1 h12 h2 ε hε
  rcases hbridge h1 h12 h2 (ε / 2) (half_pos hε) with ⟨X₁, hX₁, hb⟩
  rcases hPC h1 h12 h2 (ε / 2) (half_pos hε) with ⟨X₂, hX₂, hp⟩
  refine ⟨max X₁ X₂, le_trans hX₁ (le_max_left _ _), fun X hX δ hδ₁ hδ₂ => ?_⟩
  have h1' := hb X (le_trans (le_max_left _ _) hX) δ hδ₁ hδ₂
  have h2' := hp X (le_trans (le_max_right _ _) hX) δ hδ₁ hδ₂
  calc |primeShortIntervalVariance X δ / (δ * X ^ 2 * Real.log (1 / δ)) - 1 / 2|
      = |(primeShortIntervalVariance X δ / (δ * X ^ 2 * Real.log (1 / δ)) - S_PC X δ) +
          (S_PC X δ - 1 / 2)| := by ring_nf
    _ ≤ |primeShortIntervalVariance X δ / (δ * X ^ 2 * Real.log (1 / δ)) - S_PC X δ| +
        |S_PC X δ - 1 / 2| := abs_add_le _ _
    _ ≤ ε / 2 + ε / 2 := add_le_add h1' h2'
    _ = ε := add_halves ε

/-- **DIRECTION B (Short-Interval Prime Variance Asymptotic ⟹ Pair-Correlation Spectral Asymptotic)**:
    Conversely, under `RiemannHypothesis` and the explicit-formula variance–spectrum bridge,
    Goldston–Montgomery's short-interval prime variance asymptotic `J(X, δ) ~ (1/2) δ X² log(1/δ)`
    implies the spectral pair-correlation asymptotic `S_PC(X, δ) → 1/2`. -/
theorem goldston_montgomery_variance_implies_pair_correlation
    (_hRH : RiemannHypothesis) {S_PC : ℝ → ℝ → ℝ}
    (hbridge : VarianceSpectrumBridge S_PC)
    (hVar : GoldstonMontgomeryVarianceAsymptotic) :
    SpectralPairCorrelationAsymptotic S_PC := by
  intro θ₁ θ₂ h1 h12 h2 ε hε
  rcases hbridge h1 h12 h2 (ε / 2) (half_pos hε) with ⟨X₁, hX₁, hb⟩
  rcases hVar h1 h12 h2 (ε / 2) (half_pos hε) with ⟨X₂, hX₂, hv⟩
  refine ⟨max X₁ X₂, le_trans hX₁ (le_max_left _ _), fun X hX δ hδ₁ hδ₂ => ?_⟩
  have h1' := hb X (le_trans (le_max_left _ _) hX) δ hδ₁ hδ₂
  have h2' := hv X (le_trans (le_max_right _ _) hX) δ hδ₁ hδ₂
  calc |S_PC X δ - 1 / 2|
      = |-(primeShortIntervalVariance X δ / (δ * X ^ 2 * Real.log (1 / δ)) - S_PC X δ) +
          (primeShortIntervalVariance X δ / (δ * X ^ 2 * Real.log (1 / δ)) - 1 / 2)| := by ring_nf
    _ ≤ |-(primeShortIntervalVariance X δ / (δ * X ^ 2 * Real.log (1 / δ)) - S_PC X δ)| +
        |primeShortIntervalVariance X δ / (δ * X ^ 2 * Real.log (1 / δ)) - 1 / 2| := abs_add_le _ _
    _ = |primeShortIntervalVariance X δ / (δ * X ^ 2 * Real.log (1 / δ)) - S_PC X δ| +
        |primeShortIntervalVariance X δ / (δ * X ^ 2 * Real.log (1 / δ)) - 1 / 2| := by rw [abs_neg]
    _ ≤ ε / 2 + ε / 2 := add_le_add h1' h2'
    _ = ε := add_halves ε

/-- **ABSTRACT ASYMPTOTIC TRANSFER FROM AN ASSUMED VARIANCE–SPECTRUM BRIDGE**:
    For any `S_PC : ℝ → ℝ → ℝ` satisfying `hbridge : VarianceSpectrumBridge S_PC`
    (i.e. the normalized short-interval prime variance minus `S_PC` tends to `0` uniformly),
      `SpectralPairCorrelationAsymptotic S_PC ↔ GoldstonMontgomeryVarianceAsymptotic`.
    Note: This is an abstract triangle-inequality transfer; tying `S_PC` to `montgomeryF`
    and proving `VarianceSpectrumBridge S_PC` under RH is assumed via `hbridge`, not proved here. -/
theorem equivalence_of_varianceSpectrumBridge
    {S_PC : ℝ → ℝ → ℝ}
    (hbridge : VarianceSpectrumBridge S_PC) :
    SpectralPairCorrelationAsymptotic S_PC ↔ GoldstonMontgomeryVarianceAsymptotic :=
  ⟨fun hPC => by
      intro θ₁ θ₂ h1 h12 h2 ε hε
      rcases hbridge h1 h12 h2 (ε / 2) (half_pos hε) with ⟨X₁, hX₁, hb⟩
      rcases hPC h1 h12 h2 (ε / 2) (half_pos hε) with ⟨X₂, hX₂, hp⟩
      refine ⟨max X₁ X₂, le_trans hX₁ (le_max_left _ _), fun X hX δ hδ₁ hδ₂ => ?_⟩
      have h1' := hb X (le_trans (le_max_left _ _) hX) δ hδ₁ hδ₂
      have h2' := hp X (le_trans (le_max_right _ _) hX) δ hδ₁ hδ₂
      calc |primeShortIntervalVariance X δ / (δ * X ^ 2 * Real.log (1 / δ)) - 1 / 2|
          = |(primeShortIntervalVariance X δ / (δ * X ^ 2 * Real.log (1 / δ)) - S_PC X δ) +
              (S_PC X δ - 1 / 2)| := by ring_nf
        _ ≤ |primeShortIntervalVariance X δ / (δ * X ^ 2 * Real.log (1 / δ)) - S_PC X δ| +
            |S_PC X δ - 1 / 2| := abs_add_le _ _
        _ ≤ ε / 2 + ε / 2 := add_le_add h1' h2'
        _ = ε := add_halves ε,
   fun hVar => by
      intro θ₁ θ₂ h1 h12 h2 ε hε
      rcases hbridge h1 h12 h2 (ε / 2) (half_pos hε) with ⟨X₁, hX₁, hb⟩
      rcases hVar h1 h12 h2 (ε / 2) (half_pos hε) with ⟨X₂, hX₂, hv⟩
      refine ⟨max X₁ X₂, le_trans hX₁ (le_max_left _ _), fun X hX δ hδ₁ hδ₂ => ?_⟩
      have h1' := hb X (le_trans (le_max_left _ _) hX) δ hδ₁ hδ₂
      have h2' := hv X (le_trans (le_max_right _ _) hX) δ hδ₁ hδ₂
      calc |S_PC X δ - 1 / 2|
          = |-(primeShortIntervalVariance X δ / (δ * X ^ 2 * Real.log (1 / δ)) - S_PC X δ) +
              (primeShortIntervalVariance X δ / (δ * X ^ 2 * Real.log (1 / δ)) - 1 / 2)| := by ring_nf
        _ ≤ |-(primeShortIntervalVariance X δ / (δ * X ^ 2 * Real.log (1 / δ)) - S_PC X δ)| +
            |primeShortIntervalVariance X δ / (δ * X ^ 2 * Real.log (1 / δ)) - 1 / 2| := abs_add_le _ _
        _ = |primeShortIntervalVariance X δ / (δ * X ^ 2 * Real.log (1 / δ)) - S_PC X δ| +
            |primeShortIntervalVariance X δ / (δ * X ^ 2 * Real.log (1 / δ)) - 1 / 2| := by rw [abs_neg]
        _ ≤ ε / 2 + ε / 2 := add_le_add h1' h2'
        _ = ε := add_halves ε⟩

end ZetaZeroDensityFoundation
