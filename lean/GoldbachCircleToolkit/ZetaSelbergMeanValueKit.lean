/-
Copyright (c) 2026 waw129420-tech. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

GoldbachCircleToolkit.ZetaSelbergMeanValueKit: Selberg (1943) 短窗系数界、高斯加权指数和 L² 上界、局部零点聚集界及 selberg_short_window_zero_sum_l2_le
-/
import GoldbachCircleToolkit.ZetaZeroDensityKit

open Complex Metric Finset Filter Topology

namespace ZetaZeroDensityFoundation

/-!
## Part 11: Selberg (1943) Short-Window `L²` Mean-Value Engine for Critical-Line Zero Sums

Toward `L-goldbach-cut-cc757ec7caf7d43f7c7ce82f` (bounding the sum of normalized centered
second moments at dyadic window lengths above `log N` under RH), we prove unconditionally:
1. `selberg_window_coeff_norm_le_two_mul` & `selberg_window_coeff_norm_le_three_div`:
   exact dual bounds `‖c_γ(δ)‖ ≤ min (2 * δ) (3 / |γ|)` for the short-window explicit-formula
   coefficient `c_γ(δ) = (exp ((1/2 + iγ) δ) - 1) / (1/2 + iγ)`;
2. `gaussian_weighted_exponential_sum_l2_le`: general Gaussian-majorized Schur-test `L²` bound
   `∫_{a}^{a+L} ‖∑_{γ ∈ Z} c_γ e^{iγu}‖² du ≤ e √π L ∑_{γ ∈ Z} ‖c_γ‖² (∑_{γ' ∈ Z} e^{-(L²/4)(γ-γ')²})`;
3. `criticalLineZeros_gaussian_cluster_le`: unconditional cluster bound
   `∑_{γ ∈ criticalLineZerosFinset 4 T} e^{-(L²/4)(γ-γ₀)²} ≤ C(L) * log (132 * (T + 1))`
   derived directly from Part 5's `riemann_von_mangoldt_local_unconditional`;
4. `selberg_short_window_zero_sum_l2_le`: unconditional Selberg 1943 short-window `L²` bound
   `∫_{a}^{a+L} ‖∑_{γ ∈ criticalLineZerosFinset 4 T} c_γ(δ) e^{iγu}‖² du ≤ C(L) * δ * (log (132 * (T + 1)))²`.
-/

/-- The short-window explicit-formula coefficient `c_γ(δ) = (exp ((1/2 + iγ) δ) - 1) / (1/2 + iγ)`. -/
noncomputable def selbergCoeff (δ γ : ℝ) : ℂ :=
  (Complex.exp (((1 / 2 : ℂ) + Complex.I * (γ : ℂ)) * (δ : ℂ)) - 1) /
    ((1 / 2 : ℂ) + Complex.I * (γ : ℂ))

/-- Small-frequency bound: `‖selbergCoeff δ γ‖ ≤ 2 * δ` for all `0 < δ ≤ 1` and `γ : ℝ`. -/
theorem selberg_window_coeff_norm_le_two_mul {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (γ : ℝ) :
    ‖selbergCoeff δ γ‖ ≤ 2 * δ := by
  let ρ : ℂ := (1 / 2 : ℂ) + Complex.I * (γ : ℂ)
  have hρ_ne : ρ ≠ 0 := by
    intro h0; have := congrArg Complex.re h0; simp [ρ] at this
  have hftc : (∫ t in (0 : ℝ)..δ, Complex.exp (ρ * (t : ℂ))) =
      (Complex.exp (ρ * (δ : ℂ)) - 1) / ρ := by
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) δ,
        HasDerivAt (fun u : ℝ => Complex.exp (ρ * (u : ℂ)) / ρ) (Complex.exp (ρ * (t : ℂ))) t := by
      intro t _
      have harg : HasDerivAt (fun u : ℝ => ρ * (u : ℂ)) ρ t := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul ρ
      have hd := harg.cexp.div_const ρ
      have hval : Complex.exp (ρ * (t : ℂ)) * ρ / ρ = Complex.exp (ρ * (t : ℂ)) :=
        mul_div_cancel_right₀ _ hρ_ne
      rwa [hval] at hd
    have hcont : Continuous (fun t : ℝ => Complex.exp (ρ * (t : ℂ))) :=
      Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _)]
    simp [sub_div]
  change ‖(Complex.exp (ρ * (δ : ℂ)) - 1) / ρ‖ ≤ 2 * δ
  rw [← hftc]
  have hbound : ∀ t ∈ Set.uIoc (0 : ℝ) δ, ‖Complex.exp (ρ * (t : ℂ))‖ ≤ 2 := by
    intro t ht
    rw [Set.uIoc_of_le (le_of_lt hδ0)] at ht
    rw [Complex.norm_exp]
    have hre : (ρ * (t : ℂ)).re = t / 2 := by simp [ρ]; ring
    rw [hre]
    have hexp_half : Real.exp (1 / 2 : ℝ) ≤ 2 := by
      have h2 : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
      have h3 : Real.exp (1 : ℝ) < 4 := by have := Real.exp_one_lt_d9; linarith
      nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    exact le_trans (Real.exp_le_exp.mpr (by linarith [ht.2])) hexp_half
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const (C := (2 : ℝ)) hbound
  simpa [abs_of_pos hδ0, mul_comm] using hint

/-- High-frequency decay bound: `‖selbergCoeff δ γ‖ ≤ 3 / |γ|` for `0 < δ ≤ 1` and `γ ≠ 0`. -/
theorem selberg_window_coeff_norm_le_three_div {δ γ : ℝ} (_hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hγ : γ ≠ 0) :
    ‖selbergCoeff δ γ‖ ≤ 3 / |γ| := by
  unfold selbergCoeff
  rw [norm_div]
  have hnum : ‖Complex.exp (((1 / 2 : ℂ) + Complex.I * (γ : ℂ)) * (δ : ℂ)) - 1‖ ≤ 3 := by
    have htri : ‖Complex.exp (((1 / 2 : ℂ) + Complex.I * (γ : ℂ)) * (δ : ℂ)) - 1‖ ≤
        ‖Complex.exp (((1 / 2 : ℂ) + Complex.I * (γ : ℂ)) * (δ : ℂ))‖ + 1 := by
      simpa using norm_sub_le _ (1 : ℂ)
    rw [Complex.norm_exp] at htri
    have hre : (((1 / 2 : ℂ) + Complex.I * (γ : ℂ)) * (δ : ℂ)).re = δ / 2 := by simp; ring
    rw [hre] at htri
    have hexp_half : Real.exp (1 / 2 : ℝ) ≤ 2 := by
      have h2 : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
      have h3 : Real.exp (1 : ℝ) < 4 := by have := Real.exp_one_lt_d9; linarith
      nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    have hle : Real.exp (δ / 2) ≤ 2 := le_trans (Real.exp_le_exp.mpr (by linarith)) hexp_half
    linarith
  have hden : |γ| ≤ ‖(1 / 2 : ℂ) + Complex.I * (γ : ℂ)‖ := by
    have h1 := Complex.abs_im_le_norm ((1 / 2 : ℂ) + Complex.I * (γ : ℂ))
    simpa using h1
  exact div_le_div₀ (by norm_num) hnum (abs_pos.mpr hγ) hden

/-- Scaled Gaussian Fourier transform:
    `∫ x : ℝ, exp (-(x / L)^2) * exp (I * ω * x) = √π * L * exp (-(L * ω)^2 / 4)`. -/
private lemma gaussian_scaled_fourier_integral {L : ℝ} (hL : 0 < L) (ω : ℝ) :
    (∫ x : ℝ, (Real.exp (-((x / L) ^ 2)) : ℂ) * Complex.exp (Complex.I * (ω : ℂ) * (x : ℂ))) =
      ((Real.sqrt Real.pi * L * Real.exp (-((L * ω) ^ 2 / 4)) : ℝ) : ℂ) := by
  let b : ℂ := ((L ^ 2)⁻¹ : ℝ)
  have hb_re : 0 < b.re := by dsimp [b]; positivity
  have hfg := fourierIntegral_gaussian hb_re (ω : ℂ)
  have hfun : (fun x : ℝ => (Real.exp (-((x / L) ^ 2)) : ℂ) *
        Complex.exp (Complex.I * (ω : ℂ) * (x : ℂ))) =
      fun x : ℝ => Complex.exp (Complex.I * (ω : ℂ) * (x : ℂ)) * Complex.exp (-b * (x : ℂ) ^ 2) := by
    ext x
    rw [mul_comm, Complex.ofReal_exp]
    congr 2
    push_cast [b]
    field_simp [ne_of_gt hL]
  rw [hfun, hfg]
  have hsqrt : ((Real.pi : ℂ) / b) ^ ((1 : ℂ) / 2) = ((Real.sqrt Real.pi * L : ℝ) : ℂ) := by
    have hdiv : (Real.pi : ℂ) / b = ((Real.pi * L ^ 2 : ℝ) : ℂ) := by
      dsimp [b]; push_cast; field_simp [ne_of_gt hL]
    rw [hdiv, show ((1 : ℂ) / 2) = ((1 / 2 : ℝ) : ℂ) by norm_num,
      ← Complex.ofReal_cpow (by positivity : (0 : ℝ) ≤ Real.pi * L ^ 2)]
    congr 1
    rw [← Real.sqrt_eq_rpow, Real.sqrt_mul (le_of_lt Real.pi_pos), Real.sqrt_sq (le_of_lt hL)]
  have hexp : Complex.exp (-(ω : ℂ) ^ 2 / (4 * b)) = ((Real.exp (-((L * ω) ^ 2 / 4)) : ℝ) : ℂ) := by
    rw [Complex.ofReal_exp]
    congr 1
    dsimp [b]; push_cast
    field_simp [ne_of_gt hL]
  rw [hsqrt, hexp]
  push_cast; ring

private lemma integrable_finset_sum_aux {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ)
    (hf : ∀ i ∈ s, MeasureTheory.Integrable (f i) MeasureTheory.volume) :
    MeasureTheory.Integrable (fun u : ℝ => ∑ i ∈ s, f i u) MeasureTheory.volume := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    have hfun : (fun u : ℝ => ∑ i ∈ insert a t, f i u) = fun u => f a u + ∑ i ∈ t, f i u := by
      ext u; exact Finset.sum_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

private lemma integral_finset_sum_aux {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ)
    (hf : ∀ i ∈ s, MeasureTheory.Integrable (f i) MeasureTheory.volume) :
    (∫ u : ℝ, ∑ i ∈ s, f i u) = ∑ i ∈ s, ∫ u : ℝ, f i u := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    have hfun : (fun u : ℝ => ∑ i ∈ insert a t, f i u) = fun u => f a u + ∑ i ∈ t, f i u := by
      ext u; exact Finset.sum_insert ha
    rw [hfun, Finset.sum_insert ha, MeasureTheory.integral_add
      (hf a (Finset.mem_insert_self a t))
      (integrable_finset_sum_aux t f fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

/-- **Gaussian-Majorized Schur-Test `L²` Mean-Value Inequality**:
    For any `a : ℝ`, `L > 0`, finite frequency set `Z : Finset ℝ`, and coefficients `c : ℝ → ℂ`,
      `∫ u in a..(a + L), ‖∑ γ ∈ Z, c γ * exp (I * γ * u)‖^2
        ≤ Real.exp 1 * Real.sqrt Real.pi * L *
          ∑ γ ∈ Z, ‖c γ‖^2 * ∑ γ' ∈ Z, Real.exp (-(L^2 / 4) * (γ - γ')^2)`. -/
theorem gaussian_weighted_exponential_sum_l2_le (a : ℝ) {L : ℝ} (hL : 0 < L)
    (Z : Finset ℝ) (c : ℝ → ℂ) :
    (∫ u in a..(a + L), ‖∑ γ ∈ Z, c γ * Complex.exp (Complex.I * (γ : ℂ) * (u : ℂ))‖ ^ 2) ≤
      Real.exp 1 * Real.sqrt Real.pi * L *
        ∑ γ ∈ Z, ‖c γ‖ ^ 2 * ∑ γ' ∈ Z, Real.exp (-(L ^ 2 / 4) * (γ - γ') ^ 2) := by
  let S : ℝ → ℂ := fun u => ∑ γ ∈ Z, c γ * Complex.exp (Complex.I * (γ : ℂ) * (u : ℂ))
  let m : ℝ := a + L / 2
  let W : ℝ → ℝ := fun u => Real.exp (-(((u - m) / L) ^ 2))
  -- Step 1: On [a, a + L], 1 ≤ Real.exp 1 * W u, so interval integral ≤ e * full Gaussian integral
  have hS_cont : Continuous S := by dsimp [S]; fun_prop
  have hS_sq_cont : Continuous (fun u : ℝ => ‖S u‖ ^ 2) := (hS_cont.norm).pow 2
  have hW_int : MeasureTheory.Integrable (fun u : ℝ => W u) MeasureTheory.volume := by
    have hg : MeasureTheory.Integrable (fun x : ℝ => Real.exp (-(L ^ 2)⁻¹ * x ^ 2)) MeasureTheory.volume :=
      integrable_exp_neg_mul_sq (by positivity)
    have hshift := hg.comp_sub_right m
    refine hshift.congr (Filter.Eventually.of_forall fun u => ?_)
    dsimp [W]; congr 1; field_simp [ne_of_gt hL]
  have hS_bd : ∃ B : ℝ, ∀ u : ℝ, ‖S u‖ ^ 2 ≤ B := by
    refine ⟨(∑ γ ∈ Z, ‖c γ‖) ^ 2, fun u => ?_⟩
    have h1 : ‖S u‖ ≤ ∑ γ ∈ Z, ‖c γ‖ := by
      calc ‖S u‖ ≤ ∑ γ ∈ Z, ‖c γ * Complex.exp (Complex.I * (γ : ℂ) * (u : ℂ))‖ := norm_sum_le _ _
        _ = ∑ γ ∈ Z, ‖c γ‖ := by
            refine Finset.sum_congr rfl fun γ _ => ?_
            rw [norm_mul, Complex.norm_exp]
            have hre : (Complex.I * (γ : ℂ) * (u : ℂ)).re = 0 := by simp
            rw [hre, Real.exp_zero, mul_one]
    exact pow_le_pow_left₀ (norm_nonneg _) h1 2
  rcases hS_bd with ⟨B, hB⟩
  have hWS_int : MeasureTheory.Integrable (fun u : ℝ => W u * ‖S u‖ ^ 2) MeasureTheory.volume := by
    refine (hW_int.mul_const B).mono' ((Continuous.mul ?_ hS_sq_cont).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun u => ?_)
    · exact Real.continuous_exp.comp ((((continuous_id.sub continuous_const).div_const L).pow 2).neg)
    · rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (le_of_lt (Real.exp_pos _)) (sq_nonneg _))]
      exact mul_le_mul_of_nonneg_left (hB u) (le_of_lt (Real.exp_pos _))
  have hstep1 : (∫ u in a..(a + L), ‖S u‖ ^ 2) ≤ Real.exp 1 * ∫ u : ℝ, W u * ‖S u‖ ^ 2 := by
    rw [intervalIntegral.integral_of_le (by linarith)]
    calc (∫ u in Set.Ioc a (a + L), ‖S u‖ ^ 2)
        ≤ ∫ u in Set.Ioc a (a + L), Real.exp 1 * (W u * ‖S u‖ ^ 2) := by
          refine MeasureTheory.setIntegral_mono_on (hS_sq_cont.integrableOn_Ioc)
            ((hWS_int.const_mul (Real.exp 1)).integrableOn) measurableSet_Ioc fun u hu => ?_
          have h1 : |u - m| ≤ L := by
            rw [abs_le]; dsimp [m]; constructor <;> linarith [hu.1, hu.2]
          have h2 : ((u - m) / L) ^ 2 ≤ 1 := by
            have hdiv : |u - m| / L ≤ 1 := (div_le_one hL).mpr h1
            have : ((u - m) / L) ^ 2 = (|u - m| / L) ^ 2 := by
              rw [div_pow, div_pow, sq_abs]
            rw [this]; nlinarith [div_nonneg (abs_nonneg (u - m)) (le_of_lt hL)]
          have h3 : (1 : ℝ) ≤ Real.exp 1 * W u := by
            dsimp [W]; rw [← Real.exp_add]
            exact Real.one_le_exp (by linarith)
          nlinarith [sq_nonneg ‖S u‖]
      _ ≤ ∫ u : ℝ, Real.exp 1 * (W u * ‖S u‖ ^ 2) :=
          MeasureTheory.setIntegral_le_integral (hWS_int.const_mul (Real.exp 1))
            (Filter.Eventually.of_forall fun u =>
              mul_nonneg (le_of_lt (Real.exp_pos _)) (mul_nonneg (le_of_lt (Real.exp_pos _)) (sq_nonneg _)))
      _ = Real.exp 1 * ∫ u : ℝ, W u * ‖S u‖ ^ 2 := MeasureTheory.integral_const_mul _ _
  -- Step 2: Evaluate ∫ u, W u * ‖S u‖^2 exactly as a double sum via Gaussian Fourier transform
  have hexpand : ∀ u : ℝ, ((W u * ‖S u‖ ^ 2 : ℝ) : ℂ) =
      ∑ γ ∈ Z, ∑ γ' ∈ Z,
        c γ * starRingEnd ℂ (c γ') *
          ((W u : ℂ) * Complex.exp (Complex.I * ((γ - γ' : ℝ) : ℂ) * (u : ℂ))) := by
    intro u
    rw [Complex.ofReal_mul, Complex.ofReal_pow, ← Complex.mul_conj', Finset.sum_mul, map_sum]
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun γ _ => Finset.sum_congr rfl fun γ' _ => ?_
    rw [map_mul, ← Complex.exp_conj]
    have hconj : (starRingEnd ℂ) (Complex.I * (γ' : ℂ) * (u : ℂ)) = -(Complex.I * (γ' : ℂ) * (u : ℂ)) := by
      rw [map_mul, map_mul, Complex.conj_I, Complex.conj_ofReal, Complex.conj_ofReal]; ring
    rw [hconj]
    have hexp_mul : Complex.exp (Complex.I * (γ : ℂ) * (u : ℂ)) *
        Complex.exp (-(Complex.I * (γ' : ℂ) * (u : ℂ))) =
        Complex.exp (Complex.I * ((γ - γ' : ℝ) : ℂ) * (u : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    calc (W u : ℂ) * (c γ * Complex.exp (Complex.I * (γ : ℂ) * (u : ℂ)) *
            ((starRingEnd ℂ) (c γ') * Complex.exp (-(Complex.I * (γ' : ℂ) * (u : ℂ)))))
        = c γ * (starRingEnd ℂ) (c γ') *
            ((W u : ℂ) * (Complex.exp (Complex.I * (γ : ℂ) * (u : ℂ)) *
              Complex.exp (-(Complex.I * (γ' : ℂ) * (u : ℂ))))) := by ring
      _ = c γ * (starRingEnd ℂ) (c γ') *
            ((W u : ℂ) * Complex.exp (Complex.I * ((γ - γ' : ℝ) : ℂ) * (u : ℂ))) := by rw [hexp_mul]
  have hterm_int : ∀ γ γ' : ℝ,
      MeasureTheory.Integrable
        (fun u : ℝ => c γ * starRingEnd ℂ (c γ') *
          ((W u : ℂ) * Complex.exp (Complex.I * ((γ - γ' : ℝ) : ℂ) * (u : ℂ))))
        MeasureTheory.volume := by
    intro γ γ'
    refine (hW_int.const_mul ‖c γ * starRingEnd ℂ (c γ')‖).mono' ?_ (Filter.Eventually.of_forall fun u => ?_)
    · exact (continuous_const.mul ((Complex.continuous_ofReal.comp
        (Real.continuous_exp.comp ((((continuous_id.sub continuous_const).div_const L).pow 2).neg))).mul
        (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)))).aestronglyMeasurable
    · rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
        Complex.norm_exp, show (Complex.I * ((γ - γ' : ℝ) : ℂ) * (u : ℂ)).re = 0 by simp,
        Real.exp_zero, mul_one]
  have hterm_eval : ∀ γ γ' : ℝ,
      (∫ u : ℝ, (W u : ℂ) * Complex.exp (Complex.I * ((γ - γ' : ℝ) : ℂ) * (u : ℂ))) =
        Complex.exp (Complex.I * ((γ - γ' : ℝ) : ℂ) * (m : ℂ)) *
          ((Real.sqrt Real.pi * L * Real.exp (-(L ^ 2 / 4) * (γ - γ') ^ 2) : ℝ) : ℂ) := by
    intro γ γ'
    have hshift : (∫ u : ℝ, (W u : ℂ) * Complex.exp (Complex.I * ((γ - γ' : ℝ) : ℂ) * (u : ℂ))) =
        ∫ x : ℝ, (Real.exp (-((x / L) ^ 2)) : ℂ) *
          Complex.exp (Complex.I * ((γ - γ' : ℝ) : ℂ) * ((x + m : ℝ) : ℂ)) := by
      have h1 := MeasureTheory.integral_add_right_eq_self (μ := MeasureTheory.volume)
        (fun u : ℝ => (W u : ℂ) * Complex.exp (Complex.I * ((γ - γ' : ℝ) : ℂ) * (u : ℂ))) m
      rw [← h1]
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      simp [W]
    rw [hshift]
    have hpull : (fun x : ℝ => (Real.exp (-((x / L) ^ 2)) : ℂ) *
          Complex.exp (Complex.I * ((γ - γ' : ℝ) : ℂ) * ((x + m : ℝ) : ℂ))) =
        fun x : ℝ => Complex.exp (Complex.I * ((γ - γ' : ℝ) : ℂ) * (m : ℂ)) *
          ((Real.exp (-((x / L) ^ 2)) : ℂ) * Complex.exp (Complex.I * ((γ - γ' : ℝ) : ℂ) * (x : ℂ))) := by
      ext x
      have : Complex.exp (Complex.I * ((γ - γ' : ℝ) : ℂ) * ((x + m : ℝ) : ℂ)) =
          Complex.exp (Complex.I * ((γ - γ' : ℝ) : ℂ) * (m : ℂ)) *
          Complex.exp (Complex.I * ((γ - γ' : ℝ) : ℂ) * (x : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      rw [this]; ring
    rw [hpull, MeasureTheory.integral_const_mul, gaussian_scaled_fourier_integral hL (γ - γ')]
    congr 3; ring
  have hfull_eq : ((∫ u : ℝ, W u * ‖S u‖ ^ 2 : ℝ) : ℂ) =
      ∑ γ ∈ Z, ∑ γ' ∈ Z,
        c γ * starRingEnd ℂ (c γ') *
          (Complex.exp (Complex.I * ((γ - γ' : ℝ) : ℂ) * (m : ℂ)) *
            ((Real.sqrt Real.pi * L * Real.exp (-(L ^ 2 / 4) * (γ - γ') ^ 2) : ℝ) : ℂ)) := by
    rw [← Complex.ofRealCLM_apply, ← ContinuousLinearMap.integral_comp_comm Complex.ofRealCLM hWS_int]
    simp only [Complex.ofRealCLM_apply]
    simp_rw [hexpand]
    rw [integral_finset_sum_aux Z _ fun γ _ =>
      integrable_finset_sum_aux Z _ fun γ' _ => hterm_int γ γ']
    refine Finset.sum_congr rfl fun γ _ => ?_
    rw [integral_finset_sum_aux Z _ fun γ' _ => hterm_int γ γ']
    refine Finset.sum_congr rfl fun γ' _ => ?_
    rw [MeasureTheory.integral_const_mul, hterm_eval γ γ']
  -- Step 3: Take norm and apply AM-GM (Schur test): ‖c γ‖ * ‖c γ'‖ ≤ (‖c γ‖^2 + ‖c γ'‖^2) / 2
  have hstep2 : (∫ u : ℝ, W u * ‖S u‖ ^ 2) ≤
      Real.sqrt Real.pi * L *
        ∑ γ ∈ Z, ‖c γ‖ ^ 2 * ∑ γ' ∈ Z, Real.exp (-(L ^ 2 / 4) * (γ - γ') ^ 2) := by
    have hnn : 0 ≤ ∫ u : ℝ, W u * ‖S u‖ ^ 2 :=
      MeasureTheory.integral_nonneg (fun u => mul_nonneg (le_of_lt (Real.exp_pos _)) (sq_nonneg _))
    have hnorm_eq : (∫ u : ℝ, W u * ‖S u‖ ^ 2) = ‖((∫ u : ℝ, W u * ‖S u‖ ^ 2 : ℝ) : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnn]
    rw [hnorm_eq, hfull_eq]
    have htri : ‖∑ γ ∈ Z, ∑ γ' ∈ Z,
        c γ * starRingEnd ℂ (c γ') *
          (Complex.exp (Complex.I * ((γ - γ' : ℝ) : ℂ) * (m : ℂ)) *
            ((Real.sqrt Real.pi * L * Real.exp (-(L ^ 2 / 4) * (γ - γ') ^ 2) : ℝ) : ℂ))‖ ≤
        ∑ γ ∈ Z, ∑ γ' ∈ Z,
          ‖c γ‖ * ‖c γ'‖ * (Real.sqrt Real.pi * L * Real.exp (-(L ^ 2 / 4) * (γ - γ') ^ 2)) := by
      calc _ ≤ ∑ γ ∈ Z, ‖∑ γ' ∈ Z,
            c γ * starRingEnd ℂ (c γ') *
              (Complex.exp (Complex.I * ((γ - γ' : ℝ) : ℂ) * (m : ℂ)) *
                ((Real.sqrt Real.pi * L * Real.exp (-(L ^ 2 / 4) * (γ - γ') ^ 2) : ℝ) : ℂ))‖ :=
            norm_sum_le _ _
        _ ≤ ∑ γ ∈ Z, ∑ γ' ∈ Z,
            ‖c γ * starRingEnd ℂ (c γ') *
              (Complex.exp (Complex.I * ((γ - γ' : ℝ) : ℂ) * (m : ℂ)) *
                ((Real.sqrt Real.pi * L * Real.exp (-(L ^ 2 / 4) * (γ - γ') ^ 2) : ℝ) : ℂ))‖ :=
            Finset.sum_le_sum fun γ _ => norm_sum_le _ _
        _ = _ := by
            refine Finset.sum_congr rfl fun γ _ => Finset.sum_congr rfl fun γ' _ => ?_
            rw [norm_mul, norm_mul, norm_mul, Complex.norm_conj, Complex.norm_exp,
              Complex.norm_real, Real.norm_eq_abs,
              abs_of_nonneg (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (le_of_lt hL)) (le_of_lt (Real.exp_pos _)))]
            have hre : (Complex.I * ((γ - γ' : ℝ) : ℂ) * (m : ℂ)).re = 0 := by simp
            rw [hre, Real.exp_zero, one_mul]
    have hamgm :
        (∑ γ ∈ Z, ∑ γ' ∈ Z,
          ‖c γ‖ * ‖c γ'‖ * (Real.sqrt Real.pi * L * Real.exp (-(L ^ 2 / 4) * (γ - γ') ^ 2))) ≤
        ∑ γ ∈ Z, ∑ γ' ∈ Z,
          ((‖c γ‖ ^ 2 + ‖c γ'‖ ^ 2) / 2) *
            (Real.sqrt Real.pi * L * Real.exp (-(L ^ 2 / 4) * (γ - γ') ^ 2)) := by
      refine Finset.sum_le_sum fun γ _ => Finset.sum_le_sum fun γ' _ => ?_
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      nlinarith [sq_nonneg (‖c γ‖ - ‖c γ'‖)]
    have hsymm :
        (∑ γ ∈ Z, ∑ γ' ∈ Z,
          ((‖c γ‖ ^ 2 + ‖c γ'‖ ^ 2) / 2) *
            (Real.sqrt Real.pi * L * Real.exp (-(L ^ 2 / 4) * (γ - γ') ^ 2))) =
        Real.sqrt Real.pi * L *
          ∑ γ ∈ Z, ‖c γ‖ ^ 2 * ∑ γ' ∈ Z, Real.exp (-(L ^ 2 / 4) * (γ - γ') ^ 2) := by
      have h1 : (∑ γ ∈ Z, ∑ γ' ∈ Z,
          ((‖c γ‖ ^ 2 + ‖c γ'‖ ^ 2) / 2) *
            (Real.sqrt Real.pi * L * Real.exp (-(L ^ 2 / 4) * (γ - γ') ^ 2))) =
          (1 / 2 : ℝ) * (∑ γ ∈ Z, ∑ γ' ∈ Z,
            ‖c γ‖ ^ 2 * (Real.sqrt Real.pi * L * Real.exp (-(L ^ 2 / 4) * (γ - γ') ^ 2))) +
          (1 / 2 : ℝ) * (∑ γ ∈ Z, ∑ γ' ∈ Z,
            ‖c γ'‖ ^ 2 * (Real.sqrt Real.pi * L * Real.exp (-(L ^ 2 / 4) * (γ - γ') ^ 2))) := by
        simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun γ _ => Finset.sum_congr rfl fun γ' _ => by ring
      have hswap : (∑ γ ∈ Z, ∑ γ' ∈ Z,
          ‖c γ'‖ ^ 2 * (Real.sqrt Real.pi * L * Real.exp (-(L ^ 2 / 4) * (γ - γ') ^ 2))) =
          ∑ γ ∈ Z, ∑ γ' ∈ Z,
            ‖c γ‖ ^ 2 * (Real.sqrt Real.pi * L * Real.exp (-(L ^ 2 / 4) * (γ - γ') ^ 2)) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun γ _ => Finset.sum_congr rfl fun γ' _ => ?_
        congr 3; ring
      rw [h1, hswap]
      have hcomb : (1 / 2 : ℝ) * (∑ γ ∈ Z, ∑ γ' ∈ Z,
            ‖c γ‖ ^ 2 * (Real.sqrt Real.pi * L * Real.exp (-(L ^ 2 / 4) * (γ - γ') ^ 2))) +
          (1 / 2 : ℝ) * (∑ γ ∈ Z, ∑ γ' ∈ Z,
            ‖c γ‖ ^ 2 * (Real.sqrt Real.pi * L * Real.exp (-(L ^ 2 / 4) * (γ - γ') ^ 2))) =
          ∑ γ ∈ Z, ∑ γ' ∈ Z,
            ‖c γ‖ ^ 2 * (Real.sqrt Real.pi * L * Real.exp (-(L ^ 2 / 4) * (γ - γ') ^ 2)) := by ring
      rw [hcomb, Finset.mul_sum]
      refine Finset.sum_congr rfl fun γ _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun γ' _ => by ring
    linarith
  calc (∫ u in a..(a + L), ‖S u‖ ^ 2)
      ≤ Real.exp 1 * ∫ u : ℝ, W u * ‖S u‖ ^ 2 := hstep1
    _ ≤ Real.exp 1 * (Real.sqrt Real.pi * L *
          ∑ γ ∈ Z, ‖c γ‖ ^ 2 * ∑ γ' ∈ Z, Real.exp (-(L ^ 2 / 4) * (γ - γ') ^ 2)) :=
        mul_le_mul_of_nonneg_left hstep2 (le_of_lt (Real.exp_pos _))
    _ = Real.exp 1 * Real.sqrt Real.pi * L *
          ∑ γ ∈ Z, ‖c γ‖ ^ 2 * ∑ γ' ∈ Z, Real.exp (-(L ^ 2 / 4) * (γ - γ') ^ 2) := by ring

/-- **UNCONDITIONAL Local Gaussian Cluster Bound for Critical-Line Zeros**:
    For every `L > 0`, there is a constant `C_cl > 0` (depending only on `L`) such that
    for ALL `T ≥ 4` and ALL `γ₀ : ℝ`:
      `∑ γ ∈ criticalLineZerosFinset 4 T, Real.exp (-(L^2 / 4) * (γ - γ₀)^2) ≤ C_cl * Real.log (132 * (T + 1))`. -/
theorem criticalLineZeros_gaussian_cluster_le {L : ℝ} (hL : 0 < L) :
    ∃ C_cl : ℝ, 0 < C_cl ∧ ∀ {T : ℝ}, 4 ≤ T → ∀ γ₀ : ℝ,
      (∑ γ ∈ criticalLineZerosFinset 4 T, Real.exp (-(L ^ 2 / 4) * (γ - γ₀) ^ 2)) ≤
        C_cl * Real.log (132 * (T + 1)) := by
  let α : ℝ := L ^ 2 / 4
  have hα : 0 < α := by positivity
  -- Summability of m ↦ exp (-α * m^2) via comparison with (α * m^2)⁻¹ or geometric series
  have hgeom : Summable (fun m : ℕ => (Real.exp (-α)) ^ m) :=
    summable_geometric_of_lt_one (le_of_lt (Real.exp_pos _)) (Real.exp_lt_one_iff.mpr (by linarith))
  let Sα : ℝ := ∑' m : ℕ, (Real.exp (-α)) ^ m
  have hSα_pos : 0 < Sα := by
    have h0 : (Real.exp (-α)) ^ 0 ≤ Sα :=
      hgeom.le_tsum 0 (fun _ _ => pow_nonneg (le_of_lt (Real.exp_pos _)) _)
    simp at h0; linarith
  have hlog31 : 0 < Real.log (31 / 30 : ℝ) := Real.log_pos (by norm_num)
  let C_cl : ℝ := (3 + 2 * Sα) / Real.log (31 / 30)
  refine ⟨C_cl, by positivity, fun {T} hT γ₀ => ?_⟩
  let N : ℕ := Nat.ceil T + 1
  have hN4 : 4 ≤ N := by
    have h4r : (4 : ℝ) ≤ (Nat.ceil T : ℝ) := le_trans hT (Nat.le_ceil T)
    have h4n : 4 ≤ Nat.ceil T := by exact_mod_cast h4r
    omega
  have hT_lt_N : T < (N : ℝ) := by
    have h1 := Nat.le_ceil T
    have h2 : (N : ℝ) = (Nat.ceil T : ℝ) + 1 := by simp [N]
    linarith
  have hN_le : (N : ℝ) ≤ T + 2 := by
    have h1 : (Nat.ceil T : ℝ) < T + 1 := Nat.ceil_lt_add_one (by linarith)
    have h2 : (N : ℝ) = (Nat.ceil T : ℝ) + 1 := by simp [N]
    linarith
  -- Cover criticalLineZerosFinset 4 T by unit intervals [k, k+1] for k ∈ Ico 4 N
  have hcover : criticalLineZerosFinset 4 T ⊆
      (Finset.Ico 4 N).biUnion (fun k => criticalLineZerosFinset (k : ℝ) ((k : ℝ) + 1)) := by
    intro γ hγ
    simp only [criticalLineZerosFinset, Set.Finite.mem_toFinset, criticalLineZerosIn,
      Set.mem_ofPred_eq] at hγ
    simp only [Finset.mem_biUnion, Finset.mem_Ico, criticalLineZerosFinset,
      Set.Finite.mem_toFinset, criticalLineZerosIn, Set.mem_ofPred_eq]
    let k : ℕ := Nat.floor γ
    have hk4 : 4 ≤ k := Nat.le_floor (by exact_mod_cast hγ.1)
    have hkN : k < N := (Nat.floor_lt (by linarith [hγ.1])).mpr (lt_of_le_of_lt hγ.2.1 hT_lt_N)
    exact ⟨k, ⟨hk4, hkN⟩, Nat.floor_le (by linarith [hγ.1]), le_of_lt (Nat.lt_floor_add_one γ), hγ.2.2⟩
  let w : ℝ → ℝ := fun γ => Real.exp (-α * (γ - γ₀) ^ 2)
  have hw_nn : ∀ γ, 0 ≤ w γ := fun _ => le_of_lt (Real.exp_pos _)
  have hle_units : (∑ γ ∈ criticalLineZerosFinset 4 T, w γ) ≤
      ∑ k ∈ Finset.Ico 4 N, ∑ γ ∈ criticalLineZerosFinset (k : ℝ) ((k : ℝ) + 1), w γ := by
    calc (∑ γ ∈ criticalLineZerosFinset 4 T, w γ)
        ≤ ∑ γ ∈ (Finset.Ico 4 N).biUnion (fun k => criticalLineZerosFinset (k : ℝ) ((k : ℝ) + 1)), w γ :=
          Finset.sum_le_sum_of_subset_of_nonneg hcover (fun γ _ _ => hw_nn γ)
      _ ≤ ∑ k ∈ Finset.Ico 4 N, ∑ γ ∈ criticalLineZerosFinset (k : ℝ) ((k : ℝ) + 1), w γ := by
          classical
          have hbi : ∀ (u : Finset ℕ),
              (∑ γ ∈ u.biUnion (fun k => criticalLineZerosFinset (k : ℝ) ((k : ℝ) + 1)), w γ) ≤
              ∑ k ∈ u, ∑ γ ∈ criticalLineZerosFinset (k : ℝ) ((k : ℝ) + 1), w γ := by
            intro u
            induction u using Finset.induction_on with
            | empty => simp
            | @insert a u ha ih =>
              rw [Finset.biUnion_insert, Finset.sum_insert ha]
              have hunion := Finset.sum_union_inter
                (s₁ := criticalLineZerosFinset (a : ℝ) ((a : ℝ) + 1))
                (s₂ := u.biUnion (fun k => criticalLineZerosFinset (k : ℝ) ((k : ℝ) + 1))) (f := w)
              have hinter : 0 ≤ ∑ γ ∈ criticalLineZerosFinset (a : ℝ) ((a : ℝ) + 1) ∩
                  u.biUnion (fun k => criticalLineZerosFinset (k : ℝ) ((k : ℝ) + 1)), w γ :=
                Finset.sum_nonneg (fun γ _ => hw_nn γ)
              linarith
          exact hbi (Finset.Ico 4 N)
  -- On each unit interval [k, k+1], bound w γ by w_k and card by log(132*(T+1))/log(31/30)
  let k₀ : ℤ := Int.floor γ₀
  let wk : ℕ → ℝ := fun k =>
    if |(k : ℤ) - k₀| ≤ 1 then 1 else Real.exp (-α * ((|(k : ℤ) - k₀| - 1 : ℤ) : ℝ))
  have hunit_bound : ∀ k ∈ Finset.Ico 4 N,
      (∑ γ ∈ criticalLineZerosFinset (k : ℝ) ((k : ℝ) + 1), w γ) ≤
        (Real.log (132 * (T + 1)) / Real.log (31 / 30)) * wk k := by
    intro k hk
    have hk4 : 4 ≤ k := (Finset.mem_Ico.mp hk).1
    have hkN : k < N := (Finset.mem_Ico.mp hk).2
    have hk_le_T1 : (k : ℝ) ≤ T + 1 := by
      have hk_le : k ≤ Nat.ceil T := by omega
      have h1 : (Nat.ceil T : ℝ) < T + 1 := Nat.ceil_lt_add_one (by linarith)
      have h2 : (k : ℝ) ≤ (Nat.ceil T : ℝ) := by exact_mod_cast hk_le
      linarith
    have hw_le : ∀ γ ∈ criticalLineZerosFinset (k : ℝ) ((k : ℝ) + 1), w γ ≤ wk k := by
      intro γ hγ
      simp only [criticalLineZerosFinset, Set.Finite.mem_toFinset, criticalLineZerosIn,
        Set.mem_ofPred_eq] at hγ
      dsimp [wk, w]
      split_ifs with hclose
      · exact Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (γ - γ₀)])
      · push Not at hclose
        have hfl1 : (k₀ : ℝ) ≤ γ₀ := Int.floor_le γ₀
        have hfl2 : γ₀ < (k₀ : ℝ) + 1 := Int.lt_floor_add_one γ₀
        have hgap : ((|(k : ℤ) - k₀| - 1 : ℤ) : ℝ) ≤ |γ - γ₀| := by
          rcases le_or_gt (k₀ : ℤ) (k : ℤ) with hle | hlt
          · have habs : |(k : ℤ) - k₀| = (k : ℤ) - k₀ := abs_of_nonneg (by omega)
            rw [habs]; push_cast
            have : (k : ℝ) - (k₀ : ℝ) - 1 ≤ γ - γ₀ := by linarith [hγ.1, hfl2]
            exact le_trans this (le_abs_self _)
          · have habs : |(k : ℤ) - k₀| = k₀ - (k : ℤ) := by rw [abs_of_neg (by omega), neg_sub]
            rw [habs]; push_cast
            have : (k₀ : ℝ) - (k : ℝ) - 1 ≤ -(γ - γ₀) := by linarith [hγ.2.1, hfl1]
            exact le_trans this (neg_le_abs _)
        have hgap_ge1 : (1 : ℝ) ≤ ((|(k : ℤ) - k₀| - 1 : ℤ) : ℝ) := by
          have : (2 : ℤ) ≤ |(k : ℤ) - k₀| := by omega
          exact_mod_cast (by omega : (1 : ℤ) ≤ |(k : ℤ) - k₀| - 1)
        have hsq_ge : ((|(k : ℤ) - k₀| - 1 : ℤ) : ℝ) ≤ (γ - γ₀) ^ 2 := by
          have h1 : ((|(k : ℤ) - k₀| - 1 : ℤ) : ℝ) ^ 2 ≤ |γ - γ₀| ^ 2 :=
            pow_le_pow_left₀ (by linarith) hgap 2
          rw [sq_abs] at h1
          nlinarith
        exact Real.exp_le_exp.mpr (by nlinarith)
    have hcard : ((criticalLineZerosFinset (k : ℝ) ((k : ℝ) + 1)).card : ℝ) ≤
        Real.log (132 * (T + 1)) / Real.log (31 / 30) := by
      have h1 := riemann_von_mangoldt_local_unconditional (by exact_mod_cast hk4 : (4 : ℝ) ≤ (k : ℝ))
      have hlog_mono : Real.log (132 * (k : ℝ)) ≤ Real.log (132 * (T + 1)) :=
        Real.log_le_log (by exact_mod_cast (by omega : 0 < 132 * k)) (by linarith)
      exact le_trans h1 (div_le_div_of_nonneg_right hlog_mono (le_of_lt hlog31))
    have hwk_nn : 0 ≤ wk k := by dsimp [wk]; split_ifs <;> positivity
    calc (∑ γ ∈ criticalLineZerosFinset (k : ℝ) ((k : ℝ) + 1), w γ)
        ≤ ∑ _γ ∈ criticalLineZerosFinset (k : ℝ) ((k : ℝ) + 1), wk k := Finset.sum_le_sum hw_le
      _ = ((criticalLineZerosFinset (k : ℝ) ((k : ℝ) + 1)).card : ℝ) * wk k := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (Real.log (132 * (T + 1)) / Real.log (31 / 30)) * wk k :=
          mul_le_mul_of_nonneg_right hcard hwk_nn
  -- Bound ∑ k ∈ Ico 4 N, wk k ≤ 3 + 2 * Sα
  have hsum_wk : (∑ k ∈ Finset.Ico 4 N, wk k) ≤ 3 + 2 * Sα := by
    classical
    let sClose := (Finset.Ico 4 N).filter (fun (k : ℕ) => |(k : ℤ) - k₀| ≤ 1)
    let sRight := (Finset.Ico 4 N).filter (fun (k : ℕ) => k₀ + 1 < (k : ℤ))
    let sLeft := (Finset.Ico 4 N).filter (fun (k : ℕ) => (k : ℤ) < k₀ - 1)
    have hsub : Finset.Ico 4 N ⊆ sClose ∪ (sRight ∪ sLeft) := by
      intro k hk
      simp only [Finset.mem_union, sClose, sRight, sLeft, Finset.mem_filter]
      by_cases h1 : |(k : ℤ) - k₀| ≤ 1
      · exact Or.inl ⟨hk, h1⟩
      · have hgt : 1 < |(k : ℤ) - k₀| := not_le.mp h1
        rcases le_or_gt k₀ (k : ℤ) with hle | hlt
        · exact Or.inr (Or.inl ⟨hk, by rw [abs_of_nonneg (by omega)] at hgt; omega⟩)
        · exact Or.inr (Or.inr ⟨hk, by rw [abs_of_neg (by omega)] at hgt; omega⟩)
    have hwk_nn : ∀ k, 0 ≤ wk k := fun k => by dsimp [wk]; split_ifs <;> positivity
    have hsplit : (∑ k ∈ Finset.Ico 4 N, wk k) ≤
        (∑ k ∈ sClose, wk k) + (∑ k ∈ sRight, wk k) + (∑ k ∈ sLeft, wk k) := by
      have h1 := Finset.sum_le_sum_of_subset_of_nonneg (f := wk) hsub (fun k _ _ => hwk_nn k)
      have h2 := Finset.sum_union_inter (s₁ := sClose) (s₂ := sRight ∪ sLeft) (f := wk)
      have h3 := Finset.sum_union_inter (s₁ := sRight) (s₂ := sLeft) (f := wk)
      have hi1 : 0 ≤ ∑ k ∈ sClose ∩ (sRight ∪ sLeft), wk k := Finset.sum_nonneg (fun k _ => hwk_nn k)
      have hi2 : 0 ≤ ∑ k ∈ sRight ∩ sLeft, wk k := Finset.sum_nonneg (fun k _ => hwk_nn k)
      linarith
    have hClose_le : (∑ k ∈ sClose, wk k) ≤ 3 := by
      have hval : (∑ k ∈ sClose, wk k) = (sClose.card : ℝ) := by
        have : ∀ k ∈ sClose, wk k = 1 := fun k hk => by
          have h := (Finset.mem_filter.mp hk).2
          simp [wk, h]
        rw [Finset.sum_congr rfl this]; simp
      rw [hval]
      have hcard3 : sClose.card ≤ 3 := by
        have hinj : sClose.image (fun k : ℕ => ((k : ℤ) - k₀ + 1).toNat) ⊆ Finset.range 3 := by
          intro m hm
          rcases Finset.mem_image.mp hm with ⟨k, hk, rfl⟩
          have h := (Finset.mem_filter.mp hk).2
          have h1 : -1 ≤ (k : ℤ) - k₀ ∧ (k : ℤ) - k₀ ≤ 1 := abs_le.mp h
          simp only [Finset.mem_range]; omega
        have hbi : Set.InjOn (fun k : ℕ => ((k : ℤ) - k₀ + 1).toNat) sClose := by
          intro a ha b hb heq
          have ha' := abs_le.mp (Finset.mem_filter.mp ha).2
          have hb' := abs_le.mp (Finset.mem_filter.mp hb).2
          dsimp at heq; omega
        rw [← Finset.card_image_of_injOn hbi]
        exact le_trans (Finset.card_le_card hinj) (by simp)
      exact_mod_cast hcard3
    have hRight_le : (∑ k ∈ sRight, wk k) ≤ Sα := by
      let fR : ℕ → ℕ := fun k => ((k : ℤ) - k₀ - 1).toNat
      have hinj : Set.InjOn fR sRight := by
        intro a ha b hb heq
        have ha' := (Finset.mem_filter.mp ha).2
        have hb' := (Finset.mem_filter.mp hb).2
        dsimp [fR] at heq; omega
      have heq : (∑ k ∈ sRight, wk k) = ∑ m ∈ sRight.image fR, (Real.exp (-α)) ^ m := by
        rw [Finset.sum_image hinj]
        refine Finset.sum_congr rfl fun k hk => ?_
        have hgt : k₀ + 1 < (k : ℤ) := (Finset.mem_filter.mp hk).2
        have hnot : ¬ |(k : ℤ) - k₀| ≤ 1 := by
          rw [abs_of_nonneg (by omega)]; omega
        dsimp [wk]
        simp only [hnot, ↓reduceIte]; rw [← Real.exp_nat_mul]
        congr 1
        have habs : |(k : ℤ) - k₀| = (k : ℤ) - k₀ := abs_of_nonneg (by omega)
        have hcast : ((fR k : ℕ) : ℝ) = (((k : ℤ) - k₀ - 1 : ℤ) : ℝ) := by
          dsimp [fR]
          have : (((k : ℤ) - k₀ - 1).toNat : ℤ) = (k : ℤ) - k₀ - 1 := Int.toNat_of_nonneg (by omega)
          exact_mod_cast this
        rw [habs, hcast]; ring
      rw [heq]
      exact hgeom.sum_le_tsum (sRight.image fR) (fun _ _ => pow_nonneg (le_of_lt (Real.exp_pos _)) _)
    have hLeft_le : (∑ k ∈ sLeft, wk k) ≤ Sα := by
      let fL : ℕ → ℕ := fun k => (k₀ - (k : ℤ) - 1).toNat
      have hinj : Set.InjOn fL sLeft := by
        intro a ha b hb heq
        have ha' := (Finset.mem_filter.mp ha).2
        have hb' := (Finset.mem_filter.mp hb).2
        dsimp [fL] at heq; omega
      have heq : (∑ k ∈ sLeft, wk k) = ∑ m ∈ sLeft.image fL, (Real.exp (-α)) ^ m := by
        rw [Finset.sum_image hinj]
        refine Finset.sum_congr rfl fun k hk => ?_
        have hlt : (k : ℤ) < k₀ - 1 := (Finset.mem_filter.mp hk).2
        have hnot : ¬ |(k : ℤ) - k₀| ≤ 1 := by
          rw [abs_of_neg (by omega)]; omega
        dsimp [wk]
        simp only [hnot, ↓reduceIte]; rw [← Real.exp_nat_mul]
        congr 1
        have habs : |(k : ℤ) - k₀| = k₀ - (k : ℤ) := by rw [abs_of_neg (by omega), neg_sub]
        have hcast : ((fL k : ℕ) : ℝ) = ((k₀ - (k : ℤ) - 1 : ℤ) : ℝ) := by
          dsimp [fL]
          have : ((k₀ - (k : ℤ) - 1).toNat : ℤ) = k₀ - (k : ℤ) - 1 := Int.toNat_of_nonneg (by omega)
          exact_mod_cast this
        rw [habs, hcast]; ring
      rw [heq]
      exact hgeom.sum_le_tsum (sLeft.image fL) (fun _ _ => pow_nonneg (le_of_lt (Real.exp_pos _)) _)
    linarith
  have hlog_nn : 0 ≤ Real.log (132 * (T + 1)) / Real.log (31 / 30) :=
    div_nonneg (Real.log_nonneg (by linarith)) (le_of_lt hlog31)
  calc (∑ γ ∈ criticalLineZerosFinset 4 T, w γ)
      ≤ ∑ k ∈ Finset.Ico 4 N, ∑ γ ∈ criticalLineZerosFinset (k : ℝ) ((k : ℝ) + 1), w γ := hle_units
    _ ≤ ∑ k ∈ Finset.Ico 4 N, (Real.log (132 * (T + 1)) / Real.log (31 / 30)) * wk k :=
        Finset.sum_le_sum hunit_bound
    _ = (Real.log (132 * (T + 1)) / Real.log (31 / 30)) * ∑ k ∈ Finset.Ico 4 N, wk k :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ (Real.log (132 * (T + 1)) / Real.log (31 / 30)) * (3 + 2 * Sα) :=
        mul_le_mul_of_nonneg_left hsum_wk hlog_nn
    _ = C_cl * Real.log (132 * (T + 1)) := by dsimp [C_cl]; ring

private lemma selberg_coeff_sq_sum_le {δ T : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hT : 4 ≤ T) :
    (∑ γ ∈ criticalLineZerosFinset 4 T, ‖selbergCoeff δ γ‖ ^ 2) ≤
      (38 / Real.log (31 / 30)) * δ * Real.log (132 * (T + 1)) := by
  have hlog31 : 0 < Real.log (31 / 30 : ℝ) := Real.log_pos (by norm_num)
  let Z := criticalLineZerosFinset 4 T
  -- Bound ∑ γ ∈ Z, ‖selbergCoeff δ γ‖^2 ≤ (36 / log(31/30)) * δ * log (132 * (T + 1))
  have hcoeff_sum :
      (∑ γ ∈ Z, ‖selbergCoeff δ γ‖ ^ 2) ≤
        (38 / Real.log (31 / 30)) * δ * Real.log (132 * (T + 1)) := by
    let N : ℕ := Nat.ceil T + 1
    have hT_lt_N : T < (N : ℝ) := by
      have h1 := Nat.le_ceil T
      have h2 : (N : ℝ) = (Nat.ceil T : ℝ) + 1 := by simp [N]
      linarith
    have hcover : Z ⊆ (Finset.Ico 4 N).biUnion (fun k => criticalLineZerosFinset (k : ℝ) ((k : ℝ) + 1)) := by
      intro γ hγ
      simp only [Z, criticalLineZerosFinset, Set.Finite.mem_toFinset, criticalLineZerosIn,
        Set.mem_ofPred_eq] at hγ
      simp only [Finset.mem_biUnion, Finset.mem_Ico, criticalLineZerosFinset,
        Set.Finite.mem_toFinset, criticalLineZerosIn, Set.mem_ofPred_eq]
      let k : ℕ := Nat.floor γ
      have hk4 : 4 ≤ k := Nat.le_floor (by exact_mod_cast hγ.1)
      have hkN : k < N := (Nat.floor_lt (by linarith [hγ.1])).mpr (lt_of_le_of_lt hγ.2.1 hT_lt_N)
      exact ⟨k, ⟨hk4, hkN⟩, Nat.floor_le (by linarith [hγ.1]), le_of_lt (Nat.lt_floor_add_one γ), hγ.2.2⟩
    have hle_units : (∑ γ ∈ Z, ‖selbergCoeff δ γ‖ ^ 2) ≤
        ∑ k ∈ Finset.Ico 4 N, ∑ γ ∈ criticalLineZerosFinset (k : ℝ) ((k : ℝ) + 1),
          ‖selbergCoeff δ γ‖ ^ 2 := by
      calc (∑ γ ∈ Z, ‖selbergCoeff δ γ‖ ^ 2)
          ≤ ∑ γ ∈ (Finset.Ico 4 N).biUnion (fun k => criticalLineZerosFinset (k : ℝ) ((k : ℝ) + 1)),
              ‖selbergCoeff δ γ‖ ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg hcover (fun _ _ _ => sq_nonneg _)
        _ ≤ ∑ k ∈ Finset.Ico 4 N, ∑ γ ∈ criticalLineZerosFinset (k : ℝ) ((k : ℝ) + 1),
              ‖selbergCoeff δ γ‖ ^ 2 := by
            classical
            have hbi : ∀ (u : Finset ℕ),
                (∑ γ ∈ u.biUnion (fun k => criticalLineZerosFinset (k : ℝ) ((k : ℝ) + 1)),
                  ‖selbergCoeff δ γ‖ ^ 2) ≤
                ∑ k ∈ u, ∑ γ ∈ criticalLineZerosFinset (k : ℝ) ((k : ℝ) + 1),
                  ‖selbergCoeff δ γ‖ ^ 2 := by
              intro u
              induction u using Finset.induction_on with
              | empty => simp
              | @insert b u hb ih =>
                rw [Finset.biUnion_insert, Finset.sum_insert hb]
                have hunion := Finset.sum_union_inter
                  (s₁ := criticalLineZerosFinset (b : ℝ) ((b : ℝ) + 1))
                  (s₂ := u.biUnion (fun k => criticalLineZerosFinset (k : ℝ) ((k : ℝ) + 1)))
                  (f := fun γ => ‖selbergCoeff δ γ‖ ^ 2)
                have hinter : 0 ≤ ∑ γ ∈ criticalLineZerosFinset (b : ℝ) ((b : ℝ) + 1) ∩
                    u.biUnion (fun k => criticalLineZerosFinset (k : ℝ) ((k : ℝ) + 1)),
                    ‖selbergCoeff δ γ‖ ^ 2 :=
                  Finset.sum_nonneg (fun _ _ => sq_nonneg _)
                linarith
            exact hbi (Finset.Ico 4 N)
    -- On each unit interval [k, k+1], bound ‖c_γ(δ)‖^2 ≤ min (4 * δ^2) (9 / k^2)
    let M : ℕ := max 4 (Nat.ceil (1 / δ))
    have hM4 : 4 ≤ M := le_max_left _ _
    have hM_ge_inv : 1 / δ ≤ (M : ℝ) :=
      le_trans (Nat.le_ceil (1 / δ)) (by exact_mod_cast le_max_right 4 (Nat.ceil (1 / δ)))
    let b : ℕ → ℝ := fun k => if k < M then 4 * δ ^ 2 else 9 / ((k : ℝ) ^ 2)
    have hunit : ∀ k ∈ Finset.Ico 4 N,
        (∑ γ ∈ criticalLineZerosFinset (k : ℝ) ((k : ℝ) + 1), ‖selbergCoeff δ γ‖ ^ 2) ≤
          (Real.log (132 * (T + 1)) / Real.log (31 / 30)) * b k := by
      intro k hk
      have hk4 : 4 ≤ k := (Finset.mem_Ico.mp hk).1
      have hkN : k < N := (Finset.mem_Ico.mp hk).2
      have hk_le_T1 : (k : ℝ) ≤ T + 1 := by
        have hk_le : k ≤ Nat.ceil T := by omega
        have h1 : (Nat.ceil T : ℝ) < T + 1 := Nat.ceil_lt_add_one (by linarith)
        have h2 : (k : ℝ) ≤ (Nat.ceil T : ℝ) := by exact_mod_cast hk_le
        linarith
      have hterm : ∀ γ ∈ criticalLineZerosFinset (k : ℝ) ((k : ℝ) + 1),
          ‖selbergCoeff δ γ‖ ^ 2 ≤ b k := by
        intro γ hγ
        simp only [criticalLineZerosFinset, Set.Finite.mem_toFinset, criticalLineZerosIn,
          Set.mem_ofPred_eq] at hγ
        dsimp [b]
        split_ifs with hlt
        · have h1 := selberg_window_coeff_norm_le_two_mul hδ0 hδ1 γ
          have h2 : ‖selbergCoeff δ γ‖ ^ 2 ≤ (2 * δ) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) h1 2
          linarith
        · have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
          have hγ_pos : 0 < γ := by linarith [hγ.1]
          have h1 := selberg_window_coeff_norm_le_three_div hδ0 hδ1 (ne_of_gt hγ_pos)
          rw [abs_of_pos hγ_pos] at h1
          have h2 : 3 / γ ≤ 3 / (k : ℝ) := div_le_div_of_nonneg_left (by norm_num) hk_pos hγ.1
          have h3 : ‖selbergCoeff δ γ‖ ^ 2 ≤ (3 / (k : ℝ)) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (le_trans h1 h2) 2
          rw [div_pow] at h3; norm_num at h3; exact h3
      have hcard : ((criticalLineZerosFinset (k : ℝ) ((k : ℝ) + 1)).card : ℝ) ≤
          Real.log (132 * (T + 1)) / Real.log (31 / 30) := by
        have h1 := riemann_von_mangoldt_local_unconditional (by exact_mod_cast hk4 : (4 : ℝ) ≤ (k : ℝ))
        have hlog_mono : Real.log (132 * (k : ℝ)) ≤ Real.log (132 * (T + 1)) :=
          Real.log_le_log (by exact_mod_cast (by omega : 0 < 132 * k)) (by linarith)
        exact le_trans h1 (div_le_div_of_nonneg_right hlog_mono (le_of_lt hlog31))
      have hb_nn : 0 ≤ b k := by dsimp [b]; split_ifs <;> positivity
      calc (∑ γ ∈ criticalLineZerosFinset (k : ℝ) ((k : ℝ) + 1), ‖selbergCoeff δ γ‖ ^ 2)
          ≤ ∑ _γ ∈ criticalLineZerosFinset (k : ℝ) ((k : ℝ) + 1), b k := Finset.sum_le_sum hterm
        _ = ((criticalLineZerosFinset (k : ℝ) ((k : ℝ) + 1)).card : ℝ) * b k := by
            simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (Real.log (132 * (T + 1)) / Real.log (31 / 30)) * b k :=
            mul_le_mul_of_nonneg_right hcard hb_nn
    -- Bound ∑ k ∈ Ico 4 N, b k ≤ 36 * δ
    have hsum_b : (∑ k ∈ Finset.Ico 4 N, b k) ≤ 38 * δ := by
      let K : ℕ := min M N
      have h4K : 4 ≤ K := by
        have hN4 : 4 ≤ N := by
          have h4r : (4 : ℝ) ≤ (Nat.ceil T : ℝ) := le_trans hT (Nat.le_ceil T)
          have h4n : 4 ≤ Nat.ceil T := by exact_mod_cast h4r
          omega
        exact le_min hM4 hN4
      have hKN : K ≤ N := min_le_right _ _
      rw [← Finset.sum_Ico_consecutive b h4K hKN]
      -- Left part: k ∈ Ico 4 K (all have k < M, so b k = 4 * δ^2)
      have hleft : (∑ k ∈ Finset.Ico 4 K, b k) ≤ 20 * δ := by
        have hval : ∀ k ∈ Finset.Ico 4 K, b k = 4 * δ ^ 2 := fun k hk => by
          have hlt : k < M := lt_of_lt_of_le (Finset.mem_Ico.mp hk).2 (min_le_left _ _)
          simp [b, hlt]
        rw [Finset.sum_congr rfl hval, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
        have hK_le : ((K - 4 : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast le_trans (Nat.sub_le K 4) (min_le_left _ _)
        have hM_le : (M : ℝ) ≤ 4 + 1 / δ := by
          have h1 : (Nat.ceil (1 / δ) : ℝ) < 1 / δ + 1 := Nat.ceil_lt_add_one (by positivity)
          by_cases hcmp : 4 ≤ Nat.ceil (1 / δ)
          · have : M = Nat.ceil (1 / δ) := max_eq_right hcmp
            rw [this]; linarith
          · have : M = 4 := max_eq_left (by omega)
            rw [this]; push_cast; linarith [show (0 : ℝ) < 1 / δ by positivity]
        have h1 : ((K - 4 : ℕ) : ℝ) * (4 * δ ^ 2) ≤ (4 + 1 / δ) * (4 * δ ^ 2) :=
          mul_le_mul_of_nonneg_right (le_trans hK_le hM_le) (by positivity)
        have h2 : (4 + 1 / δ) * (4 * δ ^ 2) = 16 * δ ^ 2 + 4 * δ := by field_simp [ne_of_gt hδ0]; ring
        nlinarith
      -- Right part: k ∈ Ico K N (either K = N ⇒ empty, or K = M ⇒ telescoping 1/k^2 ≤ 1/(k-1) - 1/k)
      have hright : (∑ k ∈ Finset.Ico K N, b k) ≤ 18 * δ := by
        by_cases hMN : N ≤ M
        · have hKN_eq : K = N := min_eq_right hMN
          rw [hKN_eq, Finset.Ico_self, Finset.sum_empty]; positivity
        · push Not at hMN
          have hKM_eq : K = M := min_eq_left (le_of_lt hMN)
          rw [hKM_eq]
          have hval : ∀ k ∈ Finset.Ico M N, b k ≤ 9 * (((k - 1 : ℕ) : ℝ)⁻¹ - ((k : ℝ))⁻¹) := by
            intro k hk
            have hkM : M ≤ k := (Finset.mem_Ico.mp hk).1
            have hnot : ¬ k < M := not_lt.mpr hkM
            simp only [b, hnot, ↓reduceIte]
            have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
            have hk1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k - 1)
            have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ k)]; simp
            rw [hcast]
            have hsub : ((k : ℝ) - 1)⁻¹ - (k : ℝ)⁻¹ = 1 / (((k : ℝ) - 1) * (k : ℝ)) := by
              field_simp [ne_of_gt hk_pos, show (k : ℝ) - 1 ≠ 0 by linarith [hcast]]
              ring
            rw [hsub]
            have hle : 1 / ((k : ℝ) ^ 2) ≤ 1 / (((k : ℝ) - 1) * (k : ℝ)) :=
              div_le_div_of_nonneg_left (by norm_num) (mul_pos (by linarith [hcast]) hk_pos)
                (by nlinarith)
            linarith [show 9 / (k : ℝ) ^ 2 = 9 * (1 / (k : ℝ) ^ 2) by ring]
          have htele : ∀ n : ℕ, M ≤ n →
              (∑ k ∈ Finset.Ico M n, 9 * (((k - 1 : ℕ) : ℝ)⁻¹ - ((k : ℝ))⁻¹)) =
              9 * (((M - 1 : ℕ) : ℝ)⁻¹ - ((n - 1 : ℕ) : ℝ)⁻¹) := by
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
          have hM1_ge : (M : ℝ) / 2 ≤ ((M - 1 : ℕ) : ℝ) := by
            rw [Nat.cast_sub (by omega : 1 ≤ M)]; simp
            have hM4r : (4 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM4
            linarith
          have hM1_pos : (0 : ℝ) < ((M - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < M - 1)
          have hinv_le : ((M - 1 : ℕ) : ℝ)⁻¹ ≤ 2 * δ := by
            have h1 : (2 * δ)⁻¹ ≤ ((M - 1 : ℕ) : ℝ) := by
              have hinv : (2 * δ)⁻¹ = (1 / δ) / 2 := by field_simp [ne_of_gt hδ0]
              linarith
            have h2 := inv_anti₀ (by positivity : (0 : ℝ) < (2 * δ)⁻¹) h1
            rwa [inv_inv] at h2
          calc (∑ k ∈ Finset.Ico M N, b k)
              ≤ ∑ k ∈ Finset.Ico M N, 9 * (((k - 1 : ℕ) : ℝ)⁻¹ - ((k : ℝ))⁻¹) :=
                Finset.sum_le_sum hval
            _ = 9 * (((M - 1 : ℕ) : ℝ)⁻¹ - ((N - 1 : ℕ) : ℝ)⁻¹) := htele N (le_of_lt hMN)
            _ ≤ 9 * ((M - 1 : ℕ) : ℝ)⁻¹ := by
                have : 0 ≤ ((N - 1 : ℕ) : ℝ)⁻¹ := by positivity
                linarith
            _ ≤ 9 * (2 * δ) := by linarith
            _ = 18 * δ := by ring
      linarith
    have hlog_nn : 0 ≤ Real.log (132 * (T + 1)) / Real.log (31 / 30) :=
      div_nonneg (Real.log_nonneg (by linarith)) (le_of_lt hlog31)
    calc (∑ γ ∈ Z, ‖selbergCoeff δ γ‖ ^ 2)
        ≤ ∑ k ∈ Finset.Ico 4 N, ∑ γ ∈ criticalLineZerosFinset (k : ℝ) ((k : ℝ) + 1),
            ‖selbergCoeff δ γ‖ ^ 2 := hle_units
      _ ≤ ∑ k ∈ Finset.Ico 4 N, (Real.log (132 * (T + 1)) / Real.log (31 / 30)) * b k :=
          Finset.sum_le_sum hunit
      _ = (Real.log (132 * (T + 1)) / Real.log (31 / 30)) * ∑ k ∈ Finset.Ico 4 N, b k :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ (Real.log (132 * (T + 1)) / Real.log (31 / 30)) * (38 * δ) :=
          mul_le_mul_of_nonneg_left hsum_b hlog_nn
      _ = (38 / Real.log (31 / 30)) * δ * Real.log (132 * (T + 1)) := by ring
  exact hcoeff_sum

/-- **UNCONDITIONAL SELBERG (1943) SHORT-WINDOW `L²` ZERO-SUM MEAN-VALUE THEOREM**:
    For every `L > 0`, there is a universal constant `C_sel > 0` (depending only on `L`) such that
    for ALL `0 < δ ≤ 1`, ALL `T ≥ 4`, and ALL `a : ℝ`:
      `∫ u in a..(a + L), ‖∑ γ ∈ criticalLineZerosFinset 4 T, selbergCoeff δ γ * exp (I * γ * u)‖^2
        ≤ C_sel * δ * (Real.log (132 * (T + 1)))^2`. -/
theorem selberg_short_window_zero_sum_l2_le {L : ℝ} (hL : 0 < L) :
    ∃ C_sel : ℝ, 0 < C_sel ∧ ∀ {δ T : ℝ}, 0 < δ → δ ≤ 1 → 4 ≤ T → ∀ a : ℝ,
      (∫ u in a..(a + L),
        ‖∑ γ ∈ criticalLineZerosFinset 4 T,
          selbergCoeff δ γ * Complex.exp (Complex.I * (γ : ℂ) * (u : ℂ))‖ ^ 2) ≤
        C_sel * δ * (Real.log (132 * (T + 1))) ^ 2 := by
  rcases criticalLineZeros_gaussian_cluster_le hL with ⟨C_cl, hC_cl, hcluster⟩
  have hlog31 : 0 < Real.log (31 / 30 : ℝ) := Real.log_pos (by norm_num)
  let C_sel : ℝ := Real.exp 1 * Real.sqrt Real.pi * L * C_cl * (38 / Real.log (31 / 30))
  refine ⟨C_sel, by positivity, fun {δ T} hδ0 hδ1 hT a => ?_⟩
  let Z := criticalLineZerosFinset 4 T
  have hgauss := gaussian_weighted_exponential_sum_l2_le a hL Z (selbergCoeff δ)
  have hinner :
      (∑ γ ∈ Z, ‖selbergCoeff δ γ‖ ^ 2 * ∑ γ' ∈ Z, Real.exp (-(L ^ 2 / 4) * (γ - γ') ^ 2)) ≤
      (C_cl * Real.log (132 * (T + 1))) * ∑ γ ∈ Z, ‖selbergCoeff δ γ‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun γ _ => ?_
    rw [mul_comm]
    have hsymm : (∑ γ' ∈ Z, Real.exp (-(L ^ 2 / 4) * (γ - γ') ^ 2)) =
        ∑ γ' ∈ Z, Real.exp (-(L ^ 2 / 4) * (γ' - γ) ^ 2) :=
      Finset.sum_congr rfl fun γ' _ => by congr 2; ring
    rw [hsymm]
    exact mul_le_mul_of_nonneg_right (hcluster hT γ) (sq_nonneg _)
  have hcoeff_sum := selberg_coeff_sq_sum_le hδ0 hδ1 hT
  have hcomb :
      (∑ γ ∈ Z, ‖selbergCoeff δ γ‖ ^ 2 * ∑ γ' ∈ Z, Real.exp (-(L ^ 2 / 4) * (γ - γ') ^ 2)) ≤
      (C_cl * (38 / Real.log (31 / 30))) * δ * (Real.log (132 * (T + 1))) ^ 2 := by
    calc _ ≤ (C_cl * Real.log (132 * (T + 1))) * ∑ γ ∈ Z, ‖selbergCoeff δ γ‖ ^ 2 := hinner
      _ ≤ (C_cl * Real.log (132 * (T + 1))) *
            ((38 / Real.log (31 / 30)) * δ * Real.log (132 * (T + 1))) :=
          mul_le_mul_of_nonneg_left hcoeff_sum
            (mul_nonneg (le_of_lt hC_cl) (Real.log_nonneg (by linarith)))
      _ = (C_cl * (38 / Real.log (31 / 30))) * δ * (Real.log (132 * (T + 1))) ^ 2 := by ring
  calc (∫ u in a..(a + L),
          ‖∑ γ ∈ Z, selbergCoeff δ γ * Complex.exp (Complex.I * (γ : ℂ) * (u : ℂ))‖ ^ 2)
      ≤ Real.exp 1 * Real.sqrt Real.pi * L *
          ∑ γ ∈ Z, ‖selbergCoeff δ γ‖ ^ 2 * ∑ γ' ∈ Z, Real.exp (-(L ^ 2 / 4) * (γ - γ') ^ 2) := hgauss
    _ ≤ Real.exp 1 * Real.sqrt Real.pi * L *
          ((C_cl * (38 / Real.log (31 / 30))) * δ * (Real.log (132 * (T + 1))) ^ 2) :=
        mul_le_mul_of_nonneg_left hcomb (by positivity)
    _ = C_sel * δ * (Real.log (132 * (T + 1))) ^ 2 := by dsimp [C_sel]; ring

end ZetaZeroDensityFoundation
