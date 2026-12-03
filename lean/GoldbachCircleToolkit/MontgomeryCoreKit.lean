/-
Copyright (c) 2026 waw129420-tech. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

GoldbachCircleToolkit.MontgomeryCoreKit: Montgomery (1973) 对关联核心工具：高斯傅里叶缩放、s=1 极点 L² 积分、L² 显式公式推出至少 2/3 简单零点及 von Mangoldt 均值桥接
-/
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.ZetaZeros
import Mathlib.Tactic

/-!
# Montgomery's Pair Correlation (1973): Verified Lean 4 Pillars

1. `dirichlet_gaussian_mean_value`:
   Gaussian-weighted L² mean value theorem for Dirichlet polynomials
   `S(t) = ∑ n ∈ Icc 1 N, a n * exp (-I * log n * t)`.
   For `T > 0` and `N ≥ 1`,
     `| (∫ t, exp (-(t/T)^2) * ‖S t‖^2) - √π * T * ∑ n, ‖a n‖^2 |`
     `≤ √π * T * exp (-(T / (2*N))^2) * (∑ n, ‖a n‖)^2`.
   In particular, for `N ≤ T^α` (`0 < α < 1`), the off-diagonal error decays super-polynomially
   (`dirichlet_gaussian_alpha_lt_one`).

2. `fejer_triangle_abs_integral` & `montgomery_two_thirds_simple_zeros`:
   Exact evaluation `∫ α in (-1)..1, (1 - |α|) * |α| = 1 / 3` and Montgomery's 1973 deduction
   that a pair-correlation average multiplicity bound `∑ m(γ)^2 ≤ (4/3 + ε) * N(T)` forces
   at least `(2/3 - ε) * N(T)` simple zeros.
-/

open Complex MeasureTheory Finset Filter
open scoped BigOperators ComplexConjugate Topology FourierTransform

namespace MontgomeryPairCorrelation

/-! ### Part 1: Gaussian-Weighted Mean Value Theorem for Dirichlet Polynomials -/

/-- Exact complex Gaussian Fourier integral:
    `∫ t : ℝ, exp (-(t/T)^2) * exp (I * ω * t) = √π * T * exp (-(T * ω / 2)^2)`. -/
theorem gaussian_fourier_scaled {T : ℝ} (hT : 0 < T) (ω : ℝ) :
    (∫ t : ℝ, (Real.exp (-(t / T) ^ 2) : ℂ) * Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ))) =
      ((Real.sqrt Real.pi * T * Real.exp (-(T * ω / 2) ^ 2) : ℝ) : ℂ) := by
  let b : ℂ := -((1 / T ^ 2 : ℝ) : ℂ)
  have hb : b.re < 0 := by
    dsimp [b]
    exact neg_lt_zero.mpr (by positivity)
  have hfun : (fun t : ℝ =>
      (Real.exp (-(t / T) ^ 2) : ℂ) * Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ))) =
      (fun t : ℝ => Complex.exp (b * (t : ℂ) ^ 2 + (Complex.I * (ω : ℂ)) * (t : ℂ) + 0)) := by
    funext t
    rw [Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    dsimp [b]
    push_cast
    field_simp [hT.ne']
    ring
  rw [hfun, integral_cexp_quadratic hb (Complex.I * (ω : ℂ)) 0]
  have hnegb : -b = ((1 / T ^ 2 : ℝ) : ℂ) := by dsimp [b]; ring
  have hpi_div : (Real.pi : ℂ) / (-b) = ((Real.pi * T ^ 2 : ℝ) : ℂ) := by
    rw [hnegb]
    push_cast
    field_simp [hT.ne']
  have hhalf : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; rfl
  have hsqrt : ((Real.pi : ℂ) / (-b)) ^ (1 / 2 : ℂ) = ((Real.sqrt Real.pi * T : ℝ) : ℂ) := by
    rw [hpi_div, hhalf, ← Complex.ofReal_cpow (by positivity : (0 : ℝ) ≤ Real.pi * T ^ 2)]
    rw [← Real.sqrt_eq_rpow, Real.sqrt_mul Real.pi_pos.le, Real.sqrt_sq hT.le]
  have hexp_arg : (0 : ℂ) - (Complex.I * (ω : ℂ)) ^ 2 / (4 * b) = ((-(T * ω / 2) ^ 2 : ℝ) : ℂ) := by
    dsimp [b]
    have hI2 : (Complex.I : ℂ) ^ 2 = -1 := Complex.I_sq
    rw [mul_pow, hI2]
    push_cast
    field_simp [hT.ne']
    ring
  rw [hsqrt, hexp_arg, ← Complex.ofReal_exp]
  push_cast
  ring

/-- Distinct positive integers `m ≠ n` in `[1, N]` satisfy `|log (m / n)| ≥ 1 / N`. -/
theorem abs_log_div_ge_inv_max {m n N : ℕ} (hm1 : 1 ≤ m) (hn1 : 1 ≤ n)
    (hmN : m ≤ N) (hnN : n ≤ N) (hne : m ≠ n) :
    (1 : ℝ) / (N : ℝ) ≤ |Real.log ((m : ℝ) / (n : ℝ))| := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hmn : (m : ℝ) / (n : ℝ) ≤ 1 - 1 / (N : ℝ) := by
      have h1 : (m : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hlt
      have h2 : (n : ℝ) ≤ (N : ℝ) := by exact_mod_cast hnN
      rw [div_le_iff₀ hn0]
      have h3 : (n : ℝ) / (N : ℝ) ≤ 1 := (div_le_one hN0).mpr h2
      have h4 : (1 - 1 / (N : ℝ)) * (n : ℝ) = (n : ℝ) - (n : ℝ) / (N : ℝ) := by ring
      linarith
    have hlog : Real.log ((m : ℝ) / (n : ℝ)) ≤ -(1 / (N : ℝ)) := by
      have hsub := Real.log_le_sub_one_of_pos (div_pos hm0 hn0)
      linarith
    have hneg := neg_le_abs (Real.log ((m : ℝ) / (n : ℝ)))
    linarith
  · have hnm : (n : ℝ) / (m : ℝ) ≤ 1 - 1 / (N : ℝ) := by
      have h1 : (n : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hgt
      have h2 : (m : ℝ) ≤ (N : ℝ) := by exact_mod_cast hmN
      rw [div_le_iff₀ hm0]
      have h3 : (m : ℝ) / (N : ℝ) ≤ 1 := (div_le_one hN0).mpr h2
      have h4 : (1 - 1 / (N : ℝ)) * (m : ℝ) = (m : ℝ) - (m : ℝ) / (N : ℝ) := by ring
      linarith
    have hlog : Real.log ((n : ℝ) / (m : ℝ)) ≤ -(1 / (N : ℝ)) := by
      have hsub := Real.log_le_sub_one_of_pos (div_pos hn0 hm0)
      linarith
    have hinv : Real.log ((m : ℝ) / (n : ℝ)) = -Real.log ((n : ℝ) / (m : ℝ)) := by
      rw [Real.log_div hm0.ne' hn0.ne', Real.log_div hn0.ne' hm0.ne']; ring
    have hpos := le_abs_self (Real.log ((m : ℝ) / (n : ℝ)))
    linarith

/-- Dirichlet polynomial `S(t) = ∑ n ∈ Icc 1 N, a n * exp (-I * log n * t)`. -/
noncomputable def dirichletPoly (N : ℕ) (a : ℕ → ℂ) (t : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 N, a n * Complex.exp (-Complex.I * (Real.log (n : ℝ) : ℂ) * (t : ℂ))

private lemma integral_finset_sum_aux {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → ℝ → ℂ) (hf : ∀ i ∈ s, Integrable (f i)) :
    (∫ t : ℝ, ∑ i ∈ s, f i t) = ∑ i ∈ s, ∫ t : ℝ, f i t := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a u ha ih =>
    simp_rw [Finset.sum_insert ha]
    have ha_int : Integrable (f a) := hf a (Finset.mem_insert_self a u)
    have hu_int : Integrable (fun t => ∑ i ∈ u, f i t) := by
      have : ∀ v : Finset ι, (∀ i ∈ v, Integrable (f i)) → Integrable (fun t => ∑ i ∈ v, f i t) := by
        intro v hv
        induction v using Finset.induction_on with
        | empty => simp
        | insert x w hx ihw =>
          simp_rw [Finset.sum_insert hx]
          exact (hv x (Finset.mem_insert_self x w)).add (ihw (fun i hi => hv i (Finset.mem_insert_of_mem hi)))
      exact this u (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    rw [integral_add ha_int hu_int, ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

/-- Gaussian-weighted L² mean value theorem for Dirichlet polynomials:
    the diagonal equals `√π * T * ∑ ‖a n‖^2`, and the off-diagonal error is bounded by
    `√π * T * exp (-(T / (2 * N))^2) * (∑ ‖a n‖)^2`. -/
theorem dirichlet_gaussian_mean_value {T : ℝ} (hT : 0 < T) {N : ℕ} (hN : 1 ≤ N) (a : ℕ → ℂ) :
    |(∫ t : ℝ, Real.exp (-(t / T) ^ 2) * ‖dirichletPoly N a t‖ ^ 2) -
        Real.sqrt Real.pi * T * ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2| ≤
      Real.sqrt Real.pi * T * Real.exp (-(T / (2 * (N : ℝ))) ^ 2) *
        (∑ n ∈ Finset.Icc 1 N, ‖a n‖) ^ 2 := by
  let I := Finset.Icc 1 N
  let term (m n : ℕ) (t : ℝ) : ℂ :=
    (a m * conj (a n)) *
      ((Real.exp (-(t / T) ^ 2) : ℂ) *
        Complex.exp (Complex.I * ((Real.log (n : ℝ) - Real.log (m : ℝ) : ℝ) : ℂ) * (t : ℂ)))
  have hexp_int : Integrable (fun t : ℝ => Real.exp (-(t / T) ^ 2)) := by
    have hrew : (fun t : ℝ => Real.exp (-(t / T) ^ 2)) =
        (fun t : ℝ => Real.exp (-(1 / T ^ 2) * t ^ 2)) := by
      funext t; congr 1; field_simp [hT.ne']
    rw [hrew]
    exact integrable_exp_neg_mul_sq (by positivity : (0 : ℝ) < 1 / T ^ 2)
  have hterm_int : ∀ m n : ℕ, Integrable (term m n) := by
    intro m n
    refine (hexp_int.const_mul (‖a m * conj (a n)‖)).mono' ?_ ?_
    · dsimp [term]
      have h1 : Continuous (fun t : ℝ => (Real.exp (-(t / T) ^ 2) : ℂ)) :=
        Complex.continuous_ofReal.comp (Real.continuous_exp.comp ((continuous_id.div_const T).pow 2).neg)
      have h2 : Continuous (fun t : ℝ =>
          Complex.exp (Complex.I * ((Real.log (n : ℝ) - Real.log (m : ℝ) : ℝ) : ℂ) * (t : ℂ))) := by
        fun_prop
      exact (continuous_const.mul (h1.mul h2)).aestronglyMeasurable
    · filter_upwards with t
      dsimp [term]
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      have hunit : ‖Complex.exp (Complex.I * ((Real.log (n : ℝ) - Real.log (m : ℝ) : ℝ) : ℂ) * (t : ℂ))‖ = 1 := by
        rw [show Complex.I * ((Real.log (n : ℝ) - Real.log (m : ℝ) : ℝ) : ℂ) * (t : ℂ) =
          (((Real.log (n : ℝ) - Real.log (m : ℝ)) * t : ℝ) : ℂ) * Complex.I by push_cast; ring]
        exact Complex.norm_exp_ofReal_mul_I _
      rw [hunit, mul_one]
  -- Expand ‖S(t)‖^2 as a complex double sum
  have hexpand : ∀ t : ℝ,
      ((Real.exp (-(t / T) ^ 2) * ‖dirichletPoly N a t‖ ^ 2 : ℝ) : ℂ) =
        ∑ p ∈ I ×ˢ I, term p.1 p.2 t := by
    intro t
    have hnormSq : ((‖dirichletPoly N a t‖ ^ 2 : ℝ) : ℂ) =
        dirichletPoly N a t * conj (dirichletPoly N a t) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [Complex.ofReal_mul, hnormSq]
    unfold dirichletPoly
    rw [map_sum, Finset.sum_mul, Finset.mul_sum]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
    dsimp [term]
    rw [map_mul, ← Complex.exp_conj]
    have hconj : conj (-Complex.I * (Real.log (n : ℝ) : ℂ) * (t : ℂ)) =
        Complex.I * (Real.log (n : ℝ) : ℂ) * (t : ℂ) := by
      rw [map_mul, map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal, Complex.conj_ofReal]
      ring
    rw [hconj]
    have hphase : Complex.exp (-Complex.I * (Real.log (m : ℝ) : ℂ) * (t : ℂ)) *
        Complex.exp (Complex.I * (Real.log (n : ℝ) : ℂ) * (t : ℂ)) =
        Complex.exp (Complex.I * ((Real.log (n : ℝ) - Real.log (m : ℝ) : ℝ) : ℂ) * (t : ℂ)) := by
      rw [← Complex.exp_add]
      congr 1; push_cast; ring
    calc (Real.exp (-(t / T) ^ 2) : ℂ) *
          (a m * Complex.exp (-Complex.I * (Real.log (m : ℝ) : ℂ) * (t : ℂ)) *
            (conj (a n) * Complex.exp (Complex.I * (Real.log (n : ℝ) : ℂ) * (t : ℂ))))
        = (a m * conj (a n)) * ((Real.exp (-(t / T) ^ 2) : ℂ) *
            (Complex.exp (-Complex.I * (Real.log (m : ℝ) : ℂ) * (t : ℂ)) *
              Complex.exp (Complex.I * (Real.log (n : ℝ) : ℂ) * (t : ℂ)))) := by ring
      _ = _ := by rw [hphase]
  -- Integrate both sides
  have hint_eq : ((∫ t : ℝ, Real.exp (-(t / T) ^ 2) * ‖dirichletPoly N a t‖ ^ 2 : ℝ) : ℂ) =
      ∑ p ∈ I ×ˢ I,
        (a p.1 * conj (a p.2)) *
          ((Real.sqrt Real.pi * T *
              Real.exp (-(T * (Real.log (p.2 : ℝ) - Real.log (p.1 : ℝ)) / 2) ^ 2) : ℝ) : ℂ) := by
    have hcast : ((∫ t : ℝ, Real.exp (-(t / T) ^ 2) * ‖dirichletPoly N a t‖ ^ 2 : ℝ) : ℂ) =
        ∫ t : ℝ, ((Real.exp (-(t / T) ^ 2) * ‖dirichletPoly N a t‖ ^ 2 : ℝ) : ℂ) :=
      (Complex.ofRealCLM.integral_comp_comm (by
        have hbd : Integrable (fun t : ℝ => Real.exp (-(t / T) ^ 2) * (∑ n ∈ I, ‖a n‖) ^ 2) :=
          hexp_int.mul_const _
        refine hbd.mono' ?_ ?_
        · have hc : Continuous (fun t : ℝ => Real.exp (-(t / T) ^ 2) * ‖dirichletPoly N a t‖ ^ 2) := by
            unfold dirichletPoly
            fun_prop
          exact hc.aestronglyMeasurable
        · filter_upwards with t
          rw [Real.norm_of_nonneg (by positivity)]
          refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
          apply pow_le_pow_left₀ (norm_nonneg _)
          calc ‖dirichletPoly N a t‖
              ≤ ∑ n ∈ I, ‖a n * Complex.exp (-Complex.I * (Real.log (n : ℝ) : ℂ) * (t : ℂ))‖ :=
                norm_sum_le _ _
            _ = ∑ n ∈ I, ‖a n‖ := by
                refine Finset.sum_congr rfl fun n _ => ?_
                rw [norm_mul, show -Complex.I * (Real.log (n : ℝ) : ℂ) * (t : ℂ) =
                  ((-(Real.log (n : ℝ) * t) : ℝ) : ℂ) * Complex.I by push_cast; ring,
                  Complex.norm_exp_ofReal_mul_I, mul_one])).symm
    rw [hcast]
    simp_rw [hexpand]
    rw [integral_finset_sum_aux (I ×ˢ I) (fun p => term p.1 p.2) (fun p _ => hterm_int p.1 p.2)]
    refine Finset.sum_congr rfl fun p _ => ?_
    dsimp [term]
    rw [integral_const_mul, gaussian_fourier_scaled hT]
  -- Split into diagonal (p.1 = p.2) and off-diagonal (p.1 ≠ p.2)
  have hdiag : (∑ p ∈ (I ×ˢ I).filter (fun p => p.1 = p.2),
      (a p.1 * conj (a p.2)) *
        ((Real.sqrt Real.pi * T *
            Real.exp (-(T * (Real.log (p.2 : ℝ) - Real.log (p.1 : ℝ)) / 2) ^ 2) : ℝ) : ℂ)) =
      ((Real.sqrt Real.pi * T * ∑ n ∈ I, ‖a n‖ ^ 2 : ℝ) : ℂ) := by
    have hbij : (I ×ˢ I).filter (fun p => p.1 = p.2) = I.image (fun n => (n, n)) := by
      ext ⟨m, n⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_image]
      constructor
      · rintro ⟨⟨hm, _⟩, rfl⟩; exact ⟨m, hm, rfl⟩
      · rintro ⟨k, hk, h⟩; cases h; exact ⟨⟨hk, hk⟩, rfl⟩
    rw [hbij, Finset.sum_image (fun x _ y _ h => by simpa using h)]
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    simp only [sub_self, mul_zero, zero_div, zero_pow (by norm_num : 2 ≠ 0), neg_zero,
      Complex.exp_zero, mul_one]
    have hsq : a n * conj (a n) = ((‖a n‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [hsq]
    push_cast; ring
  have hsplit := (Finset.sum_filter_add_sum_filter_not (I ×ˢ I) (fun p => p.1 = p.2)
    (fun p => (a p.1 * conj (a p.2)) *
      ((Real.sqrt Real.pi * T *
          Real.exp (-(T * (Real.log (p.2 : ℝ) - Real.log (p.1 : ℝ)) / 2) ^ 2) : ℝ) : ℂ))).symm
  rw [hsplit, hdiag] at hint_eq
  have hdiff : ((∫ t : ℝ, Real.exp (-(t / T) ^ 2) * ‖dirichletPoly N a t‖ ^ 2 : ℝ) : ℂ) -
      ((Real.sqrt Real.pi * T * ∑ n ∈ I, ‖a n‖ ^ 2 : ℝ) : ℂ) =
      ∑ p ∈ (I ×ˢ I).filter (fun p => p.1 ≠ p.2),
        (a p.1 * conj (a p.2)) *
          ((Real.sqrt Real.pi * T *
              Real.exp (-(T * (Real.log (p.2 : ℝ) - Real.log (p.1 : ℝ)) / 2) ^ 2) : ℝ) : ℂ) := by
    exact sub_eq_of_eq_add' hint_eq
  -- Take norms and bound each off-diagonal term
  have habs_eq : |(∫ t : ℝ, Real.exp (-(t / T) ^ 2) * ‖dirichletPoly N a t‖ ^ 2) -
      Real.sqrt Real.pi * T * ∑ n ∈ I, ‖a n‖ ^ 2| =
      ‖((∫ t : ℝ, Real.exp (-(t / T) ^ 2) * ‖dirichletPoly N a t‖ ^ 2 : ℝ) : ℂ) -
        ((Real.sqrt Real.pi * T * ∑ n ∈ I, ‖a n‖ ^ 2 : ℝ) : ℂ)‖ := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  rw [habs_eq, hdiff]
  calc ‖∑ p ∈ (I ×ˢ I).filter (fun p => p.1 ≠ p.2),
          (a p.1 * conj (a p.2)) *
            ((Real.sqrt Real.pi * T *
                Real.exp (-(T * (Real.log (p.2 : ℝ) - Real.log (p.1 : ℝ)) / 2) ^ 2) : ℝ) : ℂ)‖
      ≤ ∑ p ∈ (I ×ˢ I).filter (fun p => p.1 ≠ p.2),
          ‖(a p.1 * conj (a p.2)) *
            ((Real.sqrt Real.pi * T *
                Real.exp (-(T * (Real.log (p.2 : ℝ) - Real.log (p.1 : ℝ)) / 2) ^ 2) : ℝ) : ℂ)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ p ∈ (I ×ˢ I).filter (fun p => p.1 ≠ p.2),
          ‖a p.1‖ * ‖a p.2‖ * (Real.sqrt Real.pi * T * Real.exp (-(T / (2 * (N : ℝ))) ^ 2)) := by
        refine Finset.sum_le_sum fun p hp => ?_
        obtain ⟨hmem, hne⟩ := Finset.mem_filter.mp hp
        obtain ⟨hm, hn⟩ := Finset.mem_product.mp hmem
        obtain ⟨hm1, hmN⟩ := Finset.mem_Icc.mp hm
        obtain ⟨hn1, hnN⟩ := Finset.mem_Icc.mp hn
        rw [norm_mul, norm_mul, RCLike.norm_conj, Complex.norm_real,
          Real.norm_of_nonneg (by positivity)]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        apply Real.exp_le_exp.mpr
        rw [neg_le_neg_iff]
        have hgap := abs_log_div_ge_inv_max hm1 hn1 hmN hnN hne
        have hm0 : (0 : ℝ) < p.1 := by exact_mod_cast (by omega : 0 < p.1)
        have hn0 : (0 : ℝ) < p.2 := by exact_mod_cast (by omega : 0 < p.2)
        have hlog_eq : |Real.log (p.2 : ℝ) - Real.log (p.1 : ℝ)| = |Real.log ((p.1 : ℝ) / (p.2 : ℝ))| := by
          rw [Real.log_div hm0.ne' hn0.ne', abs_sub_comm]
        have hle_abs : T / (2 * (N : ℝ)) ≤ |T * (Real.log (p.2 : ℝ) - Real.log (p.1 : ℝ)) / 2| := by
          rw [abs_div, abs_mul, abs_of_pos hT, abs_of_pos (by norm_num : (0 : ℝ) < 2), hlog_eq]
          have h1 := mul_le_mul_of_nonneg_left hgap hT.le
          have h2 : T * (1 / (N : ℝ)) / 2 = T / (2 * (N : ℝ)) := by ring
          linarith
        have hsq := pow_le_pow_left₀ (by positivity) hle_abs 2
        simpa only [sq_abs] using hsq
    _ ≤ ∑ p ∈ I ×ˢ I,
          ‖a p.1‖ * ‖a p.2‖ * (Real.sqrt Real.pi * T * Real.exp (-(T / (2 * (N : ℝ))) ^ 2)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)
    _ = Real.sqrt Real.pi * T * Real.exp (-(T / (2 * (N : ℝ))) ^ 2) * (∑ n ∈ I, ‖a n‖) ^ 2 := by
        rw [← Finset.sum_mul, Finset.sum_product]
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
        ring

/-- Super-polynomial off-diagonal decay when `N ≤ T^α` with `0 < α < 1`:
    `exp (-(T / (2 * N))^2) ≤ exp (-(T^(1 - α) / 2)^2)`. -/
theorem dirichlet_gaussian_alpha_lt_one {T α : ℝ} (hT : 1 ≤ T) {N : ℕ} (hN : 1 ≤ N)
    (hN_le : (N : ℝ) ≤ T ^ α) :
    Real.exp (-(T / (2 * (N : ℝ))) ^ 2) ≤ Real.exp (-(T ^ (1 - α) / 2) ^ 2) := by
  have hTpos : 0 < T := by linarith
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  apply Real.exp_le_exp.mpr
  rw [neg_le_neg_iff]
  apply pow_le_pow_left₀ (by positivity)
  have h1 : T / (2 * T ^ α) ≤ T / (2 * (N : ℝ)) :=
    div_le_div_of_nonneg_left hTpos.le (by positivity) (by linarith)
  have h2 : T ^ (1 - α) / 2 = T / (2 * T ^ α) := by
    rw [Real.rpow_sub hTpos, Real.rpow_one]; ring
  linarith

/-! ### Part 2: Montgomery's 1973 2/3 Simple-Zero Theorem -/

/-- Exact evaluation of Montgomery's Fejér triangle integral:
    `∫ α in (-1)..1, (1 - |α|) * |α| = 1 / 3`. -/
theorem fejer_triangle_abs_integral :
    (∫ α in (-1 : ℝ)..(1 : ℝ), (1 - |α|) * |α|) = 1 / 3 := by
  have hsplit : (∫ α in (-1 : ℝ)..(1 : ℝ), (1 - |α|) * |α|) =
      (∫ α in (-1 : ℝ)..(0 : ℝ), (1 - |α|) * |α|) +
      (∫ α in (0 : ℝ)..(1 : ℝ), (1 - |α|) * |α|) := by
    refine (intervalIntegral.integral_add_adjacent_intervals ?_ ?_).symm <;>
      exact ((continuous_const.sub continuous_abs).mul continuous_abs).intervalIntegrable _ _
  have hpos : (∫ α in (0 : ℝ)..(1 : ℝ), (1 - |α|) * |α|) = 1 / 6 := by
    have heq : Set.EqOn (fun α : ℝ => (1 - |α|) * |α|) (fun α : ℝ => α - α ^ 2) (Set.uIcc 0 1) := by
      intro α hα
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hα
      dsimp only
      rw [abs_of_nonneg hα.1]; ring
    rw [intervalIntegral.integral_congr heq]
    have hd : ∀ α ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun x : ℝ => x ^ 2 / 2 - x ^ 3 / 3) (α - α ^ 2) α := by
      intro α _
      have h1 := ((hasDerivAt_pow 2 α).div_const 2).sub ((hasDerivAt_pow 3 α).div_const 3)
      convert h1 using 1; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((continuous_id.sub (continuous_id.pow 2)).intervalIntegrable _ _)]
    norm_num
  have hneg : (∫ α in (-1 : ℝ)..(0 : ℝ), (1 - |α|) * |α|) = 1 / 6 := by
    have heq : Set.EqOn (fun α : ℝ => (1 - |α|) * |α|) (fun α : ℝ => -α - α ^ 2) (Set.uIcc (-1) 0) := by
      intro α hα
      rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 0)] at hα
      dsimp only
      rw [abs_of_nonpos hα.2]; ring
    rw [intervalIntegral.integral_congr heq]
    have hd : ∀ α ∈ Set.uIcc (-1 : ℝ) 0,
        HasDerivAt (fun x : ℝ => -(x ^ 2 / 2) - x ^ 3 / 3) (-α - α ^ 2) α := by
      intro α _
      have h1 := ((hasDerivAt_pow 2 α).div_const 2).neg.sub ((hasDerivAt_pow 3 α).div_const 3)
      convert h1 using 1; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((continuous_id.neg.sub (continuous_id.pow 2)).intervalIntegrable _ _)]
    norm_num
  linarith

/-- Montgomery's 1973 simple-zero lower bound:
    Given a finite set `S` of distinct zeros with multiplicities `m : ι → ℕ` (`m γ ≥ 1`),
    let `N = ∑ γ ∈ S, m γ` be the total zero count (with multiplicity).
    If the Fejér pair-correlation bound gives `∑ γ ∈ S, m(γ)^2 ≤ (1 + ∫_{-1}^1 (1-|α|)|α| + ε) * N`,
    then at least `(2/3 - ε) * N` zeros are simple (`m γ = 1`). -/
theorem montgomery_two_thirds_simple_zeros {ι : Type*} [DecidableEq ι]
    (S : Finset ι) (m : ι → ℕ) (hm : ∀ γ ∈ S, 1 ≤ m γ) {ε : ℝ}
    (hF : (∑ γ ∈ S, ((m γ : ℝ) ^ 2)) ≤
      (1 + (∫ α in (-1 : ℝ)..(1 : ℝ), (1 - |α|) * |α|) + ε) * (∑ γ ∈ S, (m γ : ℝ))) :
    (2 / 3 - ε) * (∑ γ ∈ S, (m γ : ℝ)) ≤
      ((S.filter (fun γ => m γ = 1)).card : ℝ) := by
  rw [fejer_triangle_abs_integral] at hF
  have hpoint : ∀ γ ∈ S, (2 : ℝ) * (m γ : ℝ) - (m γ : ℝ) ^ 2 ≤ if m γ = 1 then (1 : ℝ) else 0 := by
    intro γ hγ
    have h1 : 1 ≤ m γ := hm γ hγ
    by_cases heq : m γ = 1
    · simp only [heq, ite_true]; norm_num
    · simp only [heq, ite_false]
      have h2 : (2 : ℝ) ≤ (m γ : ℝ) := by exact_mod_cast (by omega : 2 ≤ m γ)
      nlinarith
  have hsum : (∑ γ ∈ S, ((2 : ℝ) * (m γ : ℝ) - (m γ : ℝ) ^ 2)) ≤
      ((S.filter (fun γ => m γ = 1)).card : ℝ) := by
    calc (∑ γ ∈ S, ((2 : ℝ) * (m γ : ℝ) - (m γ : ℝ) ^ 2))
        ≤ ∑ γ ∈ S, (if m γ = 1 then (1 : ℝ) else 0) := Finset.sum_le_sum hpoint
      _ = ((S.filter (fun γ => m γ = 1)).card : ℝ) := by
          rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul, mul_one]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum
  linarith

/-! ### Part 3: Critical-Line Zeros of `riemannZeta` & Montgomery's `F(α, T)` -/

/-- The set of critical-line zero ordinates `γ ∈ [0, T]` of `riemannZeta`. -/
def criticalLineZerosSet (T : ℝ) : Set ℝ :=
  {γ : ℝ | 0 ≤ γ ∧ γ ≤ T ∧ riemannZeta ((1 / 2 : ℂ) + Complex.I * (γ : ℂ)) = 0}

/-- By compactness of `[0, T]` and discreteness of `riemannZetaZeros`, there are only finitely
    many critical-line zeros of `riemannZeta` with ordinate in `[0, T]`. -/
theorem criticalLineZerosSet_finite (T : ℝ) : (criticalLineZerosSet T).Finite := by
  let φ : ℝ → ℂ := fun γ => (1 / 2 : ℂ) + Complex.I * (γ : ℂ)
  have hφ_cont : Continuous φ :=
    continuous_const.add (continuous_const.mul Complex.continuous_ofReal)
  have hφ_inj : Function.Injective φ := by
    intro γ₁ γ₂ h
    have h1 : Complex.I * (γ₁ : ℂ) = Complex.I * (γ₂ : ℂ) := add_left_cancel h
    have h2 : (γ₁ : ℂ) = (γ₂ : ℂ) := mul_left_cancel₀ Complex.I_ne_zero h1
    exact Complex.ofReal_injective h2
  have hcomp : IsCompact (φ '' Set.Icc (0 : ℝ) T) := isCompact_Icc.image hφ_cont
  have hfin : ((φ '' Set.Icc (0 : ℝ) T) ∩ riemannZetaZeros).Finite :=
    hcomp.inter_riemannZetaZeros_finite
  have hsub : φ '' criticalLineZerosSet T ⊆ (φ '' Set.Icc (0 : ℝ) T) ∩ riemannZetaZeros := by
    rintro z ⟨γ, ⟨h0, hT, hz⟩, rfl⟩
    exact ⟨⟨γ, ⟨h0, hT⟩, rfl⟩, hz⟩
  exact Set.Finite.of_finite_image (hfin.subset hsub) hφ_inj.injOn

/-- The finite set of critical-line zero ordinates of `riemannZeta` in `[0, T]`. -/
noncomputable def criticalLineZeros (T : ℝ) : Finset ℝ :=
  (criticalLineZerosSet_finite T).toFinset

lemma mem_criticalLineZeros {T γ : ℝ} :
    γ ∈ criticalLineZeros T ↔
      0 ≤ γ ∧ γ ≤ T ∧ riemannZeta ((1 / 2 : ℂ) + Complex.I * (γ : ℂ)) = 0 := by
  simp [criticalLineZeros, criticalLineZerosSet]

/-- Montgomery's pair-correlation weight `w(u) = 4 / (4 + u^2)`. -/
noncomputable def montgomeryWeight (u : ℝ) : ℝ := 4 / (4 + u ^ 2)

lemma montgomeryWeight_pos (u : ℝ) : 0 < montgomeryWeight u := by
  unfold montgomeryWeight
  positivity

lemma montgomeryWeight_zero : montgomeryWeight 0 = 1 := by
  norm_num [montgomeryWeight]

lemma montgomeryWeight_neg (u : ℝ) : montgomeryWeight (-u) = montgomeryWeight u := by
  simp [montgomeryWeight]

/-- Unnormalized Montgomery double sum over a finite set of zero ordinates `S`
    with multiplicities `m`. -/
noncomputable def montgomeryDoubleSum (S : Finset ℝ) (m : ℝ → ℕ) (T α : ℝ) : ℝ :=
  ∑ γ ∈ S, ∑ γ' ∈ S,
    (m γ : ℝ) * (m γ' : ℝ) * montgomeryWeight (γ - γ') * Real.cos (α * (γ - γ') * Real.log T)

/-- Montgomery's normalized pair-correlation function `F(α, T)`. -/
noncomputable def montgomeryF (S : Finset ℝ) (m : ℝ → ℕ) (T α : ℝ) : ℝ :=
  montgomeryDoubleSum S m T α / (∑ γ ∈ S, (m γ : ℝ))

/-- Symmetry `F(-α, T) = F(α, T)`. -/
theorem montgomeryF_symm (S : Finset ℝ) (m : ℝ → ℕ) (T α : ℝ) :
    montgomeryF S m T (-α) = montgomeryF S m T α := by
  dsimp only [montgomeryF, montgomeryDoubleSum]
  refine congrArg (· / _) ?_
  refine Finset.sum_congr rfl fun γ _ => Finset.sum_congr rfl fun γ' _ => ?_
  have hcos : Real.cos (-α * (γ - γ') * Real.log T) = Real.cos (α * (γ - γ') * Real.log T) := by
    have : -α * (γ - γ') * Real.log T = -(α * (γ - γ') * Real.log T) := by ring
    rw [this, Real.cos_neg]
  rw [hcos]

/-- The complex exponential pair-correlation sum equals the real cosine sum `montgomeryDoubleSum`,
    since the sine part is antisymmetric under `γ ↔ γ'`. -/
theorem montgomeryDoubleSum_eq_complex_sum (S : Finset ℝ) (m : ℝ → ℕ) (T α : ℝ) :
    (∑ γ ∈ S, ∑ γ' ∈ S,
      ((m γ : ℂ) * (m γ' : ℂ) * (montgomeryWeight (γ - γ') : ℂ) *
        Complex.exp (Complex.I * ((α * (γ - γ') * Real.log T : ℝ) : ℂ)))) =
    (montgomeryDoubleSum S m T α : ℂ) := by
  have hsin_zero :
      (∑ γ ∈ S, ∑ γ' ∈ S,
        (m γ : ℝ) * (m γ' : ℝ) * montgomeryWeight (γ - γ') *
          Real.sin (α * (γ - γ') * Real.log T)) = 0 := by
    have hswap :
        (∑ γ ∈ S, ∑ γ' ∈ S,
          (m γ : ℝ) * (m γ' : ℝ) * montgomeryWeight (γ - γ') *
            Real.sin (α * (γ - γ') * Real.log T)) =
        -(∑ γ ∈ S, ∑ γ' ∈ S,
          (m γ : ℝ) * (m γ' : ℝ) * montgomeryWeight (γ - γ') *
            Real.sin (α * (γ - γ') * Real.log T)) := by
      conv_lhs => rw [Finset.sum_comm]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun b _ => ?_
      have hw : montgomeryWeight (b - a) = montgomeryWeight (a - b) := by
        rw [← montgomeryWeight_neg]; congr 1; ring
      have hs : Real.sin (α * (b - a) * Real.log T) = -Real.sin (α * (a - b) * Real.log T) := by
        rw [← Real.sin_neg]; congr 1; ring
      rw [hw, hs]; ring
    linarith
  have hterm : ∀ γ γ' : ℝ,
      ((m γ : ℂ) * (m γ' : ℂ) * (montgomeryWeight (γ - γ') : ℂ) *
        Complex.exp (Complex.I * ((α * (γ - γ') * Real.log T : ℝ) : ℂ))) =
      (((m γ : ℝ) * (m γ' : ℝ) * montgomeryWeight (γ - γ') *
          Real.cos (α * (γ - γ') * Real.log T) : ℝ) : ℂ) +
      (((m γ : ℝ) * (m γ' : ℝ) * montgomeryWeight (γ - γ') *
          Real.sin (α * (γ - γ') * Real.log T) : ℝ) : ℂ) * Complex.I := by
    intro γ γ'
    set θ : ℝ := α * (γ - γ') * Real.log T
    set c : ℝ := (m γ : ℝ) * (m γ' : ℝ) * montgomeryWeight (γ - γ')
    have hc : (m γ : ℂ) * (m γ' : ℂ) * (montgomeryWeight (γ - γ') : ℂ) = (c : ℂ) := by
      simp [c]
    have hexp : Complex.exp (Complex.I * (θ : ℂ)) =
        (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I := by
      rw [mul_comm, Complex.exp_mul_I]
      simp [Complex.ofReal_cos, Complex.ofReal_sin]
    rw [hc, hexp]
    push_cast
    ring
  calc (∑ γ ∈ S, ∑ γ' ∈ S,
        ((m γ : ℂ) * (m γ' : ℂ) * (montgomeryWeight (γ - γ') : ℂ) *
          Complex.exp (Complex.I * ((α * (γ - γ') * Real.log T : ℝ) : ℂ))))
      = ∑ γ ∈ S, ∑ γ' ∈ S,
          ((((m γ : ℝ) * (m γ' : ℝ) * montgomeryWeight (γ - γ') *
              Real.cos (α * (γ - γ') * Real.log T) : ℝ) : ℂ) +
           (((m γ : ℝ) * (m γ' : ℝ) * montgomeryWeight (γ - γ') *
              Real.sin (α * (γ - γ') * Real.log T) : ℝ) : ℂ) * Complex.I) := by
        refine Finset.sum_congr rfl fun γ _ => Finset.sum_congr rfl fun γ' _ => hterm γ γ'
    _ = (montgomeryDoubleSum S m T α : ℂ) +
        ((∑ γ ∈ S, ∑ γ' ∈ S,
          (m γ : ℝ) * (m γ' : ℝ) * montgomeryWeight (γ - γ') *
            Real.sin (α * (γ - γ') * Real.log T) : ℝ) : ℂ) * Complex.I := by
        simp only [Finset.sum_add_distrib, ← Finset.sum_mul, montgomeryDoubleSum, Complex.ofReal_sum]
    _ = (montgomeryDoubleSum S m T α : ℂ) := by
        rw [hsin_zero]; simp

/-- Exact evaluation of the Fejér triangle integral at frequency `0`:
    `∫ α in (-1)..1, (1 - |α|) = 1`. -/
theorem fejer_triangle_integral :
    (∫ α in (-1 : ℝ)..(1 : ℝ), (1 - |α|)) = 1 := by
  have hsplit : (∫ α in (-1 : ℝ)..(1 : ℝ), (1 - |α|)) =
      (∫ α in (-1 : ℝ)..(0 : ℝ), (1 - |α|)) + (∫ α in (0 : ℝ)..(1 : ℝ), (1 - |α|)) := by
    refine (intervalIntegral.integral_add_adjacent_intervals ?_ ?_).symm <;>
      exact (continuous_const.sub continuous_abs).intervalIntegrable _ _
  have hpos : (∫ α in (0 : ℝ)..(1 : ℝ), (1 - |α|)) = 1 / 2 := by
    have heq : Set.EqOn (fun α : ℝ => 1 - |α|) (fun α : ℝ => 1 - α) (Set.uIcc 0 1) := by
      intro α hα
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hα
      dsimp only; rw [abs_of_nonneg hα.1]
    rw [intervalIntegral.integral_congr heq]
    have hd : ∀ α ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun x : ℝ => x - x ^ 2 / 2) (1 - α) α := by
      intro α _
      have h1 := (hasDerivAt_id' α).sub ((hasDerivAt_pow 2 α).div_const 2)
      convert h1 using 1; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((continuous_const.sub continuous_id).intervalIntegrable _ _)]
    norm_num
  have hneg : (∫ α in (-1 : ℝ)..(0 : ℝ), (1 - |α|)) = 1 / 2 := by
    have heq : Set.EqOn (fun α : ℝ => 1 - |α|) (fun α : ℝ => 1 + α) (Set.uIcc (-1) 0) := by
      intro α hα
      rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 0)] at hα
      dsimp only; rw [abs_of_nonpos hα.2]; ring
    rw [intervalIntegral.integral_congr heq]
    have hd : ∀ α ∈ Set.uIcc (-1 : ℝ) 0,
        HasDerivAt (fun x : ℝ => x + x ^ 2 / 2) (1 + α) α := by
      intro α _
      have h1 := (hasDerivAt_id' α).add ((hasDerivAt_pow 2 α).div_const 2)
      convert h1 using 1; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((continuous_const.add continuous_id).intervalIntegrable _ _)]
    norm_num
  linarith

/-- Fejér cosine transform at `u = 0`. -/
lemma fejer_cos_integral_zero :
    (∫ α in (-1 : ℝ)..(1 : ℝ), (1 - |α|) * Real.cos (α * 0)) = 1 := by
  simpa using fejer_triangle_integral

/-- Fejér cosine transform at `u ≠ 0`:
    `∫ α in (-1)..1, (1 - |α|) * cos (α * u) = 2 * (1 - cos u) / u^2`. -/
theorem fejer_cos_integral_ne_zero {u : ℝ} (hu : u ≠ 0) :
    (∫ α in (-1 : ℝ)..(1 : ℝ), (1 - |α|) * Real.cos (α * u)) =
      2 * (1 - Real.cos u) / u ^ 2 := by
  have hcont : Continuous (fun α : ℝ => (1 - |α|) * Real.cos (α * u)) :=
    (continuous_const.sub continuous_abs).mul (Real.continuous_cos.comp (continuous_id.mul continuous_const))
  have hsplit : (∫ α in (-1 : ℝ)..(1 : ℝ), (1 - |α|) * Real.cos (α * u)) =
      (∫ α in (-1 : ℝ)..(0 : ℝ), (1 - |α|) * Real.cos (α * u)) +
      (∫ α in (0 : ℝ)..(1 : ℝ), (1 - |α|) * Real.cos (α * u)) :=
    (intervalIntegral.integral_add_adjacent_intervals (hcont.intervalIntegrable _ _)
      (hcont.intervalIntegrable _ _)).symm
  have hpos : (∫ α in (0 : ℝ)..(1 : ℝ), (1 - |α|) * Real.cos (α * u)) =
      (1 - Real.cos u) / u ^ 2 := by
    have heq : Set.EqOn (fun α : ℝ => (1 - |α|) * Real.cos (α * u))
        (fun α : ℝ => (1 - α) * Real.cos (α * u)) (Set.uIcc 0 1) := by
      intro α hα
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hα
      dsimp only; rw [abs_of_nonneg hα.1]
    rw [intervalIntegral.integral_congr heq]
    have hd : ∀ α ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun x : ℝ => (1 - x) * Real.sin (x * u) / u - Real.cos (x * u) / u ^ 2)
          ((1 - α) * Real.cos (α * u)) α := by
      intro α _
      have hlin : HasDerivAt (fun x : ℝ => x * u) u α := by
        simpa using (hasDerivAt_id' α).mul_const u
      have hsin : HasDerivAt (fun x : ℝ => Real.sin (x * u)) (Real.cos (α * u) * u) α :=
        hlin.sin
      have hcos : HasDerivAt (fun x : ℝ => Real.cos (x * u)) (-Real.sin (α * u) * u) α :=
        hlin.cos
      have h1 : HasDerivAt (fun x : ℝ => 1 - x) (-1) α :=
        (hasDerivAt_id' α).const_sub 1
      have hprod := (h1.mul hsin).div_const u
      have hsub := hprod.sub (hcos.div_const (u ^ 2))
      convert hsub using 1
      field_simp [hu]
      ring
    have hint : IntervalIntegrable (fun α : ℝ => (1 - α) * Real.cos (α * u)) volume 0 1 :=
      ((continuous_const.sub continuous_id).mul
        (Real.continuous_cos.comp (continuous_id.mul continuous_const))).intervalIntegrable _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
    simp only [sub_self, zero_mul, zero_div, one_mul, zero_sub, Real.sin_zero, Real.cos_zero]
    field_simp [hu]
    ring
  have hneg : (∫ α in (-1 : ℝ)..(0 : ℝ), (1 - |α|) * Real.cos (α * u)) =
      (1 - Real.cos u) / u ^ 2 := by
    have heq : Set.EqOn (fun α : ℝ => (1 - |α|) * Real.cos (α * u))
        (fun α : ℝ => (1 + α) * Real.cos (α * u)) (Set.uIcc (-1) 0) := by
      intro α hα
      rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 0)] at hα
      dsimp only; rw [abs_of_nonpos hα.2]; ring
    rw [intervalIntegral.integral_congr heq]
    have hd : ∀ α ∈ Set.uIcc (-1 : ℝ) 0,
        HasDerivAt (fun x : ℝ => (1 + x) * Real.sin (x * u) / u + Real.cos (x * u) / u ^ 2)
          ((1 + α) * Real.cos (α * u)) α := by
      intro α _
      have hlin : HasDerivAt (fun x : ℝ => x * u) u α := by
        simpa using (hasDerivAt_id' α).mul_const u
      have hsin : HasDerivAt (fun x : ℝ => Real.sin (x * u)) (Real.cos (α * u) * u) α :=
        hlin.sin
      have hcos : HasDerivAt (fun x : ℝ => Real.cos (x * u)) (-Real.sin (α * u) * u) α :=
        hlin.cos
      have h1 : HasDerivAt (fun x : ℝ => 1 + x) 1 α :=
        (hasDerivAt_id' α).const_add 1
      have hprod := (h1.mul hsin).div_const u
      have hadd := hprod.add (hcos.div_const (u ^ 2))
      convert hadd using 1
      field_simp [hu]
      ring
    have hint : IntervalIntegrable (fun α : ℝ => (1 + α) * Real.cos (α * u)) volume (-1) 0 :=
      ((continuous_const.add continuous_id).mul
        (Real.continuous_cos.comp (continuous_id.mul continuous_const))).intervalIntegrable _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
    simp only [add_zero, zero_mul, Real.sin_zero, Real.cos_zero, mul_zero, zero_div,
      add_neg_cancel, neg_one_mul, Real.cos_neg]
    field_simp [hu]
    ring
  rw [hsplit, hpos, hneg]
  ring

/-- Non-negativity of the Fejér cosine transform for all frequencies `u : ℝ`. -/
theorem fejer_cos_integral_nonneg (u : ℝ) :
    0 ≤ ∫ α in (-1 : ℝ)..(1 : ℝ), (1 - |α|) * Real.cos (α * u) := by
  by_cases hu : u = 0
  · rw [hu, fejer_cos_integral_zero]; norm_num
  · rw [fejer_cos_integral_ne_zero hu]
    apply div_nonneg
    · linarith [Real.cos_le_one u]
    · positivity

private lemma continuous_finset_sum_aux {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → ℝ → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => ∑ i ∈ s, f i x) := by
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | insert a u ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a u)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma intervalIntegral_finset_sum_aux {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → ℝ → ℝ) (a b : ℝ) (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    (∫ x in a..b, ∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x in a..b, f i x := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert x u hx ih =>
    simp_rw [Finset.sum_insert hx]
    have hx_int : IntervalIntegrable (f x) volume a b := hf x (Finset.mem_insert_self x u)
    have hu_int : IntervalIntegrable (fun t => ∑ i ∈ u, f i t) volume a b := by
      have : ∀ v : Finset ι, (∀ i ∈ v, IntervalIntegrable (f i) volume a b) →
          IntervalIntegrable (fun t => ∑ i ∈ v, f i t) volume a b := by
        intro v hv
        induction v using Finset.induction_on with
        | empty => simp
        | insert y w hy ihw =>
          simp_rw [Finset.sum_insert hy]
          exact (hv y (Finset.mem_insert_self y w)).add
            (ihw fun i hi => hv i (Finset.mem_insert_of_mem hi))
      exact this u (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    rw [intervalIntegral.integral_add hx_int hu_int,
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

/-- Unconditional Fejér diagonal lower bound:
    for ANY finite set `S ⊂ ℝ`, multiplicities `m`, and `T : ℝ` with `N = ∑ γ ∈ S, m γ > 0`,
      `∑ γ ∈ S, m(γ)^2 ≤ N * ∫ α in (-1)..1, (1 - |α|) * F(S, m, T, α)`. -/
theorem montgomery_fejer_diagonal_le (S : Finset ℝ) (m : ℝ → ℕ) (T : ℝ)
    (hN : 0 < ∑ γ ∈ S, (m γ : ℝ)) :
    (∑ γ ∈ S, (m γ : ℝ) ^ 2) ≤
      (∑ γ ∈ S, (m γ : ℝ)) *
        (∫ α in (-1 : ℝ)..(1 : ℝ), (1 - |α|) * montgomeryF S m T α) := by
  set N : ℝ := ∑ γ ∈ S, (m γ : ℝ)
  have hN_ne : N ≠ 0 := ne_of_gt hN
  have hmul : N * (∫ α in (-1 : ℝ)..(1 : ℝ), (1 - |α|) * montgomeryF S m T α) =
      ∫ α in (-1 : ℝ)..(1 : ℝ), (1 - |α|) * montgomeryDoubleSum S m T α := by
    rw [← intervalIntegral.integral_const_mul]
    congr 1; ext α
    show N * ((1 - |α|) * (montgomeryDoubleSum S m T α / N)) =
      (1 - |α|) * montgomeryDoubleSum S m T α
    field_simp [hN_ne]
  rw [hmul]
  have hrewrite :
      (∫ α in (-1 : ℝ)..(1 : ℝ), (1 - |α|) * montgomeryDoubleSum S m T α) =
      ∑ γ ∈ S, ∑ γ' ∈ S,
        (m γ : ℝ) * (m γ' : ℝ) * montgomeryWeight (γ - γ') *
          (∫ α in (-1 : ℝ)..(1 : ℝ), (1 - |α|) * Real.cos (α * ((γ - γ') * Real.log T))) := by
    have hfun : (fun α : ℝ => (1 - |α|) * montgomeryDoubleSum S m T α) =
        fun α : ℝ => ∑ γ ∈ S, ∑ γ' ∈ S,
          ((m γ : ℝ) * (m γ' : ℝ) * montgomeryWeight (γ - γ')) *
            ((1 - |α|) * Real.cos (α * ((γ - γ') * Real.log T))) := by
      ext α
      simp only [montgomeryDoubleSum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun γ _ => Finset.sum_congr rfl fun γ' _ => ?_
      ring_nf
    rw [hfun, intervalIntegral_finset_sum_aux]
    · refine Finset.sum_congr rfl fun γ _ => ?_
      rw [intervalIntegral_finset_sum_aux]
      · refine Finset.sum_congr rfl fun γ' _ => ?_
        rw [intervalIntegral.integral_const_mul]
      · intro γ' _
        exact (continuous_const.mul ((continuous_const.sub continuous_abs).mul
          (Real.continuous_cos.comp (continuous_id.mul continuous_const)))).intervalIntegrable _ _
    · intro γ _
      refine (continuous_finset_sum_aux _ _ fun γ' _ => ?_).intervalIntegrable _ _
      exact continuous_const.mul ((continuous_const.sub continuous_abs).mul
        (Real.continuous_cos.comp (continuous_id.mul continuous_const)))
  rw [hrewrite]
  refine Finset.sum_le_sum fun γ hγ => ?_
  have hterm_nonneg : ∀ γ' ∈ S,
      0 ≤ (m γ : ℝ) * (m γ' : ℝ) * montgomeryWeight (γ - γ') *
        (∫ α in (-1 : ℝ)..(1 : ℝ), (1 - |α|) * Real.cos (α * ((γ - γ') * Real.log T))) := by
    intro γ' _
    have hm1 : (0 : ℝ) ≤ (m γ : ℝ) := Nat.cast_nonneg _
    have hm2 : (0 : ℝ) ≤ (m γ' : ℝ) := Nat.cast_nonneg _
    have hw : 0 ≤ montgomeryWeight (γ - γ') := le_of_lt (montgomeryWeight_pos _)
    have hf : 0 ≤ ∫ α in (-1 : ℝ)..(1 : ℝ), (1 - |α|) * Real.cos (α * ((γ - γ') * Real.log T)) :=
      fejer_cos_integral_nonneg _
    positivity
  have hdiag := Finset.single_le_sum hterm_nonneg hγ
  have hdiag_val :
      (m γ : ℝ) * (m γ : ℝ) * montgomeryWeight (γ - γ) *
        (∫ α in (-1 : ℝ)..(1 : ℝ), (1 - |α|) * Real.cos (α * ((γ - γ) * Real.log T))) =
      (m γ : ℝ) ^ 2 := by
    rw [sub_self, zero_mul, montgomeryWeight_zero, fejer_cos_integral_zero]
    ring
  linarith

/-- Exact evaluation of Montgomery's peak term against the Fejér triangle kernel:
    for all `T > 1`,
      `∫ α in (-1)..1, (1 - |α|) * (T ^ (-2 * |α|) * log T) = 1 - (1 - T ^ (-2)) / (2 * log T)`. -/
theorem montgomery_peak_fejer_integral {T : ℝ} (hT : 1 < T) :
    (∫ α in (-1 : ℝ)..(1 : ℝ), (1 - |α|) * (T ^ (-2 * |α|) * Real.log T)) =
      1 - (1 - T ^ (-2 : ℝ)) / (2 * Real.log T) := by
  have hTpos : 0 < T := by linarith
  set L : ℝ := Real.log T
  have hLpos : 0 < L := Real.log_pos hT
  have hLne : L ≠ 0 := ne_of_gt hLpos
  have hcont : Continuous (fun α : ℝ => (1 - |α|) * (T ^ (-2 * |α|) * L)) :=
    (continuous_const.sub continuous_abs).mul
      (((continuous_const.rpow (continuous_const.mul continuous_abs) (fun _ => Or.inl (ne_of_gt hTpos)))).mul
        continuous_const)
  have hsplit : (∫ α in (-1 : ℝ)..(1 : ℝ), (1 - |α|) * (T ^ (-2 * |α|) * L)) =
      (∫ α in (-1 : ℝ)..(0 : ℝ), (1 - |α|) * (T ^ (-2 * |α|) * L)) +
      (∫ α in (0 : ℝ)..(1 : ℝ), (1 - |α|) * (T ^ (-2 * |α|) * L)) :=
    (intervalIntegral.integral_add_adjacent_intervals (hcont.intervalIntegrable _ _)
      (hcont.intervalIntegrable _ _)).symm
  have hpos : (∫ α in (0 : ℝ)..(1 : ℝ), (1 - |α|) * (T ^ (-2 * |α|) * L)) =
      1 / 2 - (1 - Real.exp (-2 * L)) / (4 * L) := by
    have heq : Set.EqOn (fun α : ℝ => (1 - |α|) * (T ^ (-2 * |α|) * L))
        (fun α : ℝ => (1 - α) * (Real.exp (-2 * L * α) * L)) (Set.uIcc 0 1) := by
      intro α hα
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hα
      dsimp only
      rw [abs_of_nonneg hα.1, Real.rpow_def_of_pos hTpos]
      have harg : L * (-2 * α) = -2 * L * α := by ring
      show (1 - α) * (Real.exp (L * (-2 * α)) * L) = (1 - α) * (Real.exp (-2 * L * α) * L)
      rw [harg]
    rw [intervalIntegral.integral_congr heq]
    have hd : ∀ α ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun x : ℝ => ((x - 1) / 2 + 1 / (4 * L)) * Real.exp (-2 * L * x))
          ((1 - α) * (Real.exp (-2 * L * α) * L)) α := by
      intro α _
      have hlin : HasDerivAt (fun x : ℝ => -2 * L * x) (-2 * L) α := by
        simpa using (hasDerivAt_id' α).const_mul (-2 * L)
      have hexp : HasDerivAt (fun x : ℝ => Real.exp (-2 * L * x))
          (Real.exp (-2 * L * α) * (-2 * L)) α := hlin.exp
      have ha : HasDerivAt (fun x : ℝ => (x - 1) / 2) (1 / 2) α :=
        ((hasDerivAt_id' α).sub_const 1).div_const 2
      have h1 : HasDerivAt (fun x : ℝ => (x - 1) / 2 + 1 / (4 * L)) (1 / 2) α :=
        ha.add_const (1 / (4 * L))
      convert h1.mul hexp using 1
      field_simp [hLne]
      ring
    have hint : IntervalIntegrable (fun α : ℝ => (1 - α) * (Real.exp (-2 * L * α) * L)) volume 0 1 :=
      ((continuous_const.sub continuous_id).mul
        ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul continuous_const)).intervalIntegrable _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
    simp only [sub_self, zero_div, zero_add, mul_one, zero_sub, mul_zero, Real.exp_zero]
    field_simp [hLne]
    ring
  have hneg : (∫ α in (-1 : ℝ)..(0 : ℝ), (1 - |α|) * (T ^ (-2 * |α|) * L)) =
      1 / 2 - (1 - Real.exp (-2 * L)) / (4 * L) := by
    have heq : Set.EqOn (fun α : ℝ => (1 - |α|) * (T ^ (-2 * |α|) * L))
        (fun α : ℝ => (1 + α) * (Real.exp (2 * L * α) * L)) (Set.uIcc (-1) 0) := by
      intro α hα
      rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 0)] at hα
      dsimp only
      rw [abs_of_nonpos hα.2, Real.rpow_def_of_pos hTpos]
      have h1 : 1 - -α = 1 + α := by ring
      have h2 : L * (-2 * -α) = 2 * L * α := by ring
      show (1 - -α) * (Real.exp (L * (-2 * -α)) * L) = (1 + α) * (Real.exp (2 * L * α) * L)
      rw [h1, h2]
    rw [intervalIntegral.integral_congr heq]
    have hd : ∀ α ∈ Set.uIcc (-1 : ℝ) 0,
        HasDerivAt (fun x : ℝ => ((x + 1) / 2 - 1 / (4 * L)) * Real.exp (2 * L * x))
          ((1 + α) * (Real.exp (2 * L * α) * L)) α := by
      intro α _
      have hlin : HasDerivAt (fun x : ℝ => 2 * L * x) (2 * L) α := by
        simpa using (hasDerivAt_id' α).const_mul (2 * L)
      have hexp : HasDerivAt (fun x : ℝ => Real.exp (2 * L * x))
          (Real.exp (2 * L * α) * (2 * L)) α := hlin.exp
      have ha : HasDerivAt (fun x : ℝ => (x + 1) / 2) (1 / 2) α :=
        ((hasDerivAt_id' α).add_const 1).div_const 2
      have h1 : HasDerivAt (fun x : ℝ => (x + 1) / 2 - 1 / (4 * L)) (1 / 2) α :=
        ha.sub_const (1 / (4 * L))
      convert h1.mul hexp using 1
      field_simp [hLne]
      ring
    have hint : IntervalIntegrable (fun α : ℝ => (1 + α) * (Real.exp (2 * L * α) * L)) volume (-1) 0 :=
      ((continuous_const.add continuous_id).mul
        ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul continuous_const)).intervalIntegrable _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
    simp only [zero_add, mul_zero, Real.exp_zero, mul_one, neg_add_cancel, zero_div, zero_sub,
      mul_neg_one]
    have hexp_eq : Real.exp (-(2 * L)) = Real.exp (-2 * L) := by congr 1; ring
    rw [hexp_eq]
    field_simp [hLne]
    ring
  rw [hsplit, hpos, hneg]
  have hTpow : T ^ (-2 : ℝ) = Real.exp (-2 * L) := by
    rw [Real.rpow_def_of_pos hTpos]
    show Real.exp (L * (-2 : ℝ)) = Real.exp (-2 * L)
    congr 1; ring
  rw [hTpow]
  field_simp [hLne]
  ring

/-- For all `T > 1`, the Fejér-weighted peak integral is at most `1`. -/
theorem montgomery_peak_fejer_integral_le_one {T : ℝ} (hT : 1 < T) :
    (∫ α in (-1 : ℝ)..(1 : ℝ), (1 - |α|) * (T ^ (-2 * |α|) * Real.log T)) ≤ 1 := by
  rw [montgomery_peak_fejer_integral hT]
  have hTpos : 0 < T := by linarith
  have hLpos : 0 < Real.log T := Real.log_pos hT
  have hTpow_le : T ^ (-2 : ℝ) ≤ 1 := by
    rw [Real.rpow_def_of_pos hTpos]
    have : Real.log T * (-2 : ℝ) ≤ 0 := by nlinarith
    exact Real.exp_le_one_iff.mpr this
  have hfrac : 0 ≤ (1 - T ^ (-2 : ℝ)) / (2 * Real.log T) := by
    apply div_nonneg <;> linarith
  linarith

/-! ### Part 4: Von Mangoldt Mean Value & Truncated Explicit Formula Bridge -/

/-- Prime-power Dirichlet polynomial coefficients `a_n = Λ(n) * √n / x` from Montgomery (1973). -/
noncomputable def vonMangoldtCoeff (x : ℝ) (n : ℕ) : ℂ :=
  ((ArithmeticFunction.vonMangoldt n * Real.sqrt (n : ℝ) / x : ℝ) : ℂ)

/-- Elementary `L¹` bound for the von Mangoldt Dirichlet polynomial coefficients:
    `∑ n ∈ Icc 1 N, Λ(n) * √n ≤ N * √N * log N`. -/
theorem vonMangoldt_l1_sum_le {N : ℕ} (hN : 1 ≤ N) :
    (∑ n ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt n * Real.sqrt (n : ℝ)) ≤
      (N : ℝ) * Real.sqrt (N : ℝ) * Real.log (N : ℝ) := by
  calc (∑ n ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt n * Real.sqrt (n : ℝ))
      ≤ ∑ _n ∈ Finset.Icc 1 N, Real.log (N : ℝ) * Real.sqrt (N : ℝ) := by
        refine Finset.sum_le_sum fun n hn => ?_
        have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).1
        have hnN : (n : ℝ) ≤ (N : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).2
        have hΛ_le : ArithmeticFunction.vonMangoldt n ≤ Real.log (N : ℝ) :=
          le_trans ArithmeticFunction.vonMangoldt_le_log (Real.log_le_log (by linarith) hnN)
        have hsq_le : Real.sqrt (n : ℝ) ≤ Real.sqrt (N : ℝ) := Real.sqrt_le_sqrt hnN
        exact mul_le_mul hΛ_le hsq_le (Real.sqrt_nonneg _)
          (Real.log_nonneg (by exact_mod_cast hN))
    _ = (N : ℝ) * Real.sqrt (N : ℝ) * Real.log (N : ℝ) := by
        simp only [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
        have hcard : N + 1 - 1 = N := Nat.add_sub_cancel N 1
        rw [hcard]; ring

/-- Gaussian-weighted `L²` mean value theorem specialized to the von Mangoldt prime-power
    Dirichlet polynomial `∑_{n=1}^N (Λ(n) √n / x) n^{-it}` for `N ≤ T^α` (`0 < α < 1`). -/
theorem vonMangoldt_gaussian_mean_value {T α x : ℝ} (hT : 1 ≤ T) {N : ℕ} (hN : 1 ≤ N)
    (hNT : (N : ℝ) ≤ T ^ α) (hx : 0 < x) :
    |(∫ t : ℝ, Real.exp (-(t / T) ^ 2) * ‖dirichletPoly N (vonMangoldtCoeff x) t‖ ^ 2) -
        Real.sqrt Real.pi * T *
          (∑ n ∈ Finset.Icc 1 N, (ArithmeticFunction.vonMangoldt n) ^ 2 * (n : ℝ) / x ^ 2)| ≤
      Real.sqrt Real.pi * T * Real.exp (-((T ^ (1 - α) / 2) ^ 2)) *
        (∑ n ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt n * Real.sqrt (n : ℝ) / x) ^ 2 := by
  have hTpos : 0 < T := by linarith
  have hmv := dirichlet_gaussian_mean_value hTpos hN (vonMangoldtCoeff x)
  have hexp := dirichlet_gaussian_alpha_lt_one hT hN hNT
  have hnorm : ∀ n : ℕ, ‖vonMangoldtCoeff x n‖ =
      ArithmeticFunction.vonMangoldt n * Real.sqrt (n : ℝ) / x := by
    intro n
    simp only [vonMangoldtCoeff, Complex.norm_real, Real.norm_eq_abs]
    apply abs_of_nonneg
    have hΛ : 0 ≤ ArithmeticFunction.vonMangoldt n := ArithmeticFunction.vonMangoldt_nonneg
    have hsq : 0 ≤ Real.sqrt (n : ℝ) := Real.sqrt_nonneg _
    positivity
  have hnorm_sq : ∀ n : ℕ, ‖vonMangoldtCoeff x n‖ ^ 2 =
      (ArithmeticFunction.vonMangoldt n) ^ 2 * (n : ℝ) / x ^ 2 := by
    intro n
    rw [hnorm n, div_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
  simp_rw [hnorm_sq, hnorm] at hmv
  refine le_trans hmv ?_
  have hST : 0 ≤ Real.sqrt Real.pi * T := by positivity
  have hsq : 0 ≤ (∑ n ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt n * Real.sqrt (n : ℝ) / x) ^ 2 :=
    sq_nonneg _
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp hST) hsq

/-- Normalized von Mangoldt mean-value upper bound: combining `vonMangoldt_gaussian_mean_value`
    with the PNT diagonal bound `(1/x^2) ∑ Λ(n)^2 n ≤ (1/2) α log T + δ₁` and the
    super-polynomially small off-diagonal error `δ₂` yields the `(1/2) α` prime-power contribution. -/
theorem vonMangoldt_normalized_mean_value_le {T α x δ₁ δ₂ : ℝ} (hT : 1 < T) {N : ℕ} (hN : 1 ≤ N)
    (hNT : (N : ℝ) ≤ T ^ α) (hx : 0 < x)
    (hPNT : (∑ n ∈ Finset.Icc 1 N, (ArithmeticFunction.vonMangoldt n) ^ 2 * (n : ℝ) / x ^ 2) ≤
      (1 / 2) * α * Real.log T + δ₁)
    (hOff : Real.exp (-((T ^ (1 - α) / 2) ^ 2)) *
        (∑ n ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt n * Real.sqrt (n : ℝ) / x) ^ 2 ≤
      δ₂ * Real.log T) :
    (∫ t : ℝ, Real.exp (-(t / T) ^ 2) * ‖dirichletPoly N (vonMangoldtCoeff x) t‖ ^ 2) /
        (Real.sqrt Real.pi * T * Real.log T) ≤
      (1 / 2) * α + δ₁ / Real.log T + δ₂ := by
  have hT1 : 1 ≤ T := le_of_lt hT
  have hLpos : 0 < Real.log T := Real.log_pos hT
  have hTpos : 0 < T := by linarith
  have hsqpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hden : 0 < Real.sqrt Real.pi * T * Real.log T := by positivity
  have hmv := vonMangoldt_gaussian_mean_value hT1 hN hNT hx
  have hupper :
      (∫ t : ℝ, Real.exp (-(t / T) ^ 2) * ‖dirichletPoly N (vonMangoldtCoeff x) t‖ ^ 2) ≤
      Real.sqrt Real.pi * T *
        (∑ n ∈ Finset.Icc 1 N, (ArithmeticFunction.vonMangoldt n) ^ 2 * (n : ℝ) / x ^ 2) +
      Real.sqrt Real.pi * T * Real.exp (-((T ^ (1 - α) / 2) ^ 2)) *
        (∑ n ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt n * Real.sqrt (n : ℝ) / x) ^ 2 := by
    linarith [(abs_le.mp hmv).2]
  have hST : 0 < Real.sqrt Real.pi * T := by positivity
  have h1 : Real.sqrt Real.pi * T *
      (∑ n ∈ Finset.Icc 1 N, (ArithmeticFunction.vonMangoldt n) ^ 2 * (n : ℝ) / x ^ 2) ≤
      Real.sqrt Real.pi * T * ((1 / 2) * α * Real.log T + δ₁) :=
    mul_le_mul_of_nonneg_left hPNT (le_of_lt hST)
  have h2 : Real.sqrt Real.pi * T * Real.exp (-((T ^ (1 - α) / 2) ^ 2)) *
      (∑ n ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt n * Real.sqrt (n : ℝ) / x) ^ 2 ≤
      Real.sqrt Real.pi * T * (δ₂ * Real.log T) := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hOff (le_of_lt hST)
  rw [div_le_iff₀ hden]
  have hrhs : ((1 / 2) * α + δ₁ / Real.log T + δ₂) * (Real.sqrt Real.pi * T * Real.log T) =
      Real.sqrt Real.pi * T * ((1 / 2) * α * Real.log T + δ₁) +
      Real.sqrt Real.pi * T * (δ₂ * Real.log T) := by
    field_simp [ne_of_gt hLpos]
  linarith

/-- End-to-end Montgomery (1973) `2/3` simple-zero theorem on Mathlib's actual critical-line zeros
    `criticalLineZeros T` of `riemannZeta`:
    Given `T > 1`, multiplicities `m γ ≥ 1` with `N = ∑ m γ > 0`, and the `|α| ≤ 1` Montgomery
    explicit-formula bound `F(α, T) ≤ T^(-2|α|) * log T + |α| + ε` on `[-1, 1]`,
    at least `(2/3 - ε) * N` zeros of `riemannZeta` in `[0, T]` are simple. -/
theorem montgomery_zeta_two_thirds_simple_zeros {T ε : ℝ} (hT : 1 < T)
    (m : ℝ → ℕ) (hm : ∀ γ ∈ criticalLineZeros T, 1 ≤ m γ)
    (hN : 0 < ∑ γ ∈ criticalLineZeros T, (m γ : ℝ))
    (hF_bound : ∀ α ∈ Set.Icc (-1 : ℝ) 1,
      montgomeryF (criticalLineZeros T) m T α ≤ T ^ (-2 * |α|) * Real.log T + |α| + ε) :
    (2 / 3 - ε) * (∑ γ ∈ criticalLineZeros T, (m γ : ℝ)) ≤
      (((criticalLineZeros T).filter (fun γ => m γ = 1)).card : ℝ) := by
  have hTpos : 0 < T := by linarith
  have hF_cont : Continuous (fun α : ℝ => montgomeryF (criticalLineZeros T) m T α) := by
    unfold montgomeryF montgomeryDoubleSum
    refine (continuous_finset_sum_aux _ _ fun γ _ => continuous_finset_sum_aux _ _ fun γ' _ => ?_).div_const _
    exact continuous_const.mul
      (Real.continuous_cos.comp ((continuous_id.mul continuous_const).mul continuous_const))
  have hLHS_int : IntervalIntegrable
      (fun α : ℝ => (1 - |α|) * montgomeryF (criticalLineZeros T) m T α) volume (-1) 1 :=
    ((continuous_const.sub continuous_abs).mul hF_cont).intervalIntegrable _ _
  have hpeak_cont : Continuous (fun α : ℝ => (1 - |α|) * (T ^ (-2 * |α|) * Real.log T)) :=
    (continuous_const.sub continuous_abs).mul
      (((continuous_const.rpow (continuous_const.mul continuous_abs)
        (fun _ => Or.inl (ne_of_gt hTpos)))).mul continuous_const)
  have habs_cont : Continuous (fun α : ℝ => (1 - |α|) * |α|) :=
    (continuous_const.sub continuous_abs).mul continuous_abs
  have heps_cont : Continuous (fun α : ℝ => (1 - |α|) * ε) :=
    (continuous_const.sub continuous_abs).mul continuous_const
  have hRHS_int : IntervalIntegrable
      (fun α : ℝ => (1 - |α|) * (T ^ (-2 * |α|) * Real.log T + |α| + ε)) volume (-1) 1 := by
    have : (fun α : ℝ => (1 - |α|) * (T ^ (-2 * |α|) * Real.log T + |α| + ε)) =
        fun α : ℝ => ((1 - |α|) * (T ^ (-2 * |α|) * Real.log T) + (1 - |α|) * |α|) + (1 - |α|) * ε := by
      ext α; ring
    rw [this]
    exact ((hpeak_cont.add habs_cont).add heps_cont).intervalIntegrable _ _
  have hint_le :
      (∫ α in (-1 : ℝ)..(1 : ℝ), (1 - |α|) * montgomeryF (criticalLineZeros T) m T α) ≤
      (∫ α in (-1 : ℝ)..(1 : ℝ), (1 - |α|) * (T ^ (-2 * |α|) * Real.log T + |α| + ε)) := by
    refine intervalIntegral.integral_mono_on (by norm_num) hLHS_int hRHS_int ?_
    intro α hα
    have htri : 0 ≤ 1 - |α| := by
      have : |α| ≤ 1 := abs_le.mpr hα
      linarith
    exact mul_le_mul_of_nonneg_left (hF_bound α hα) htri
  have hsplit_rhs :
      (∫ α in (-1 : ℝ)..(1 : ℝ), (1 - |α|) * (T ^ (-2 * |α|) * Real.log T + |α| + ε)) =
      (∫ α in (-1 : ℝ)..(1 : ℝ), (1 - |α|) * (T ^ (-2 * |α|) * Real.log T)) +
      (∫ α in (-1 : ℝ)..(1 : ℝ), (1 - |α|) * |α|) +
      (∫ α in (-1 : ℝ)..(1 : ℝ), (1 - |α|) * ε) := by
    have hfun : (fun α : ℝ => (1 - |α|) * (T ^ (-2 * |α|) * Real.log T + |α| + ε)) =
        fun α : ℝ => ((1 - |α|) * (T ^ (-2 * |α|) * Real.log T) + (1 - |α|) * |α|) + (1 - |α|) * ε := by
      ext α; ring
    rw [hfun]
    rw [intervalIntegral.integral_add
      (f := fun α : ℝ => (1 - |α|) * (T ^ (-2 * |α|) * Real.log T) + (1 - |α|) * |α|)
      (g := fun α : ℝ => (1 - |α|) * ε)
      ((hpeak_cont.add habs_cont).intervalIntegrable _ _) (heps_cont.intervalIntegrable _ _)]
    rw [intervalIntegral.integral_add
      (f := fun α : ℝ => (1 - |α|) * (T ^ (-2 * |α|) * Real.log T))
      (g := fun α : ℝ => (1 - |α|) * |α|)
      (hpeak_cont.intervalIntegrable _ _) (habs_cont.intervalIntegrable _ _)]
  have heps_int : (∫ α in (-1 : ℝ)..(1 : ℝ), (1 - |α|) * ε) = ε := by
    rw [intervalIntegral.integral_mul_const, fejer_triangle_integral, one_mul]
  have hpeak_le : (∫ α in (-1 : ℝ)..(1 : ℝ), (1 - |α|) * (T ^ (-2 * |α|) * Real.log T)) ≤ 1 :=
    montgomery_peak_fejer_integral_le_one hT
  have hFejer_bound :
      (∫ α in (-1 : ℝ)..(1 : ℝ), (1 - |α|) * montgomeryF (criticalLineZeros T) m T α) ≤
      1 + (∫ α in (-1 : ℝ)..(1 : ℝ), (1 - |α|) * |α|) + ε := by
    linarith [hint_le, hsplit_rhs, heps_int, hpeak_le]
  have hdiag := montgomery_fejer_diagonal_le (criticalLineZeros T) m T hN
  have hsq : (∑ γ ∈ criticalLineZeros T, (m γ : ℝ) ^ 2) ≤
      (1 + (∫ α in (-1 : ℝ)..(1 : ℝ), (1 - |α|) * |α|) + ε) *
        (∑ γ ∈ criticalLineZeros T, (m γ : ℝ)) := by
    have hmul := mul_le_mul_of_nonneg_left hFejer_bound (le_of_lt hN)
    linarith
  exact montgomery_two_thirds_simple_zeros (criticalLineZeros T) m hm hsq

/-! ### Part 5: Montgomery's Lemma 1 (Exact L² Kernel Identity), Fourier-Laplace Transform,
    Unconditional Positivity of `F(α, T)`, and `riemannZeta` Log-Derivative Bridge -/

/-- Exact Fourier-Laplace transform of the prime-side kernel `e^{-|v|}` into Montgomery's
    zero-side Cauchy kernel `2 / (1 + τ^2)`:
      `∫ v : ℝ, (exp (-|v|) : ℂ) * exp (I * τ * v) = 2 / (1 + τ^2)`. -/
theorem cauchy_fourier_laplace (τ : ℝ) :
    (∫ v : ℝ, (Real.exp (-|v|) : ℂ) * Complex.exp (Complex.I * (τ : ℂ) * (v : ℂ))) =
      ((2 / (1 + τ ^ 2) : ℝ) : ℂ) := by
  have hint_abs : Integrable (fun v : ℝ => Real.exp (-|v|)) volume := by
    have hpos : IntegrableOn (fun v : ℝ => Real.exp (-v)) (Set.Ioi 0) volume := by
      simpa using integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) 0
    have hneg : IntegrableOn (fun v : ℝ => Real.exp v) (Set.Iic 0) volume := by
      simpa using integrableOn_exp_mul_Iic (by norm_num : (0 : ℝ) < 1) 0
    have h1 : IntegrableOn (fun v : ℝ => Real.exp (-|v|)) (Set.Ioi 0) volume := by
      refine hpos.congr_fun (fun v hv => ?_) measurableSet_Ioi
      dsimp only; rw [abs_of_pos hv]
    have h2 : IntegrableOn (fun v : ℝ => Real.exp (-|v|)) (Set.Iic 0) volume := by
      refine hneg.congr_fun (fun v hv => ?_) measurableSet_Iic
      dsimp only; rw [abs_of_nonpos hv, neg_neg]
    rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ))]
    exact h2.union h1
  have hcont : Continuous (fun v : ℝ => (Real.exp (-|v|) : ℂ) * Complex.exp (Complex.I * (τ : ℂ) * (v : ℂ))) :=
    (Complex.continuous_ofReal.comp (Real.continuous_exp.comp continuous_abs.neg)).mul
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))
  have hint : Integrable (fun v : ℝ => (Real.exp (-|v|) : ℂ) * Complex.exp (Complex.I * (τ : ℂ) * (v : ℂ))) volume := by
    refine hint_abs.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun v => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have hnorm1 : ‖Complex.exp (Complex.I * (τ : ℂ) * (v : ℂ))‖ = 1 := by
      have : Complex.I * (τ : ℂ) * (v : ℂ) = ((τ * v : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [this, Complex.norm_exp_ofReal_mul_I]
    rw [hnorm1, mul_one]
  rw [← setIntegral_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ)),
    setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi hint.integrableOn hint.integrableOn]
  -- Evaluate the integral on (0, ∞)
  have hIoi : (∫ v in Set.Ioi (0 : ℝ),
      (Real.exp (-|v|) : ℂ) * Complex.exp (Complex.I * (τ : ℂ) * (v : ℂ))) =
      (1 : ℂ) / (1 - Complex.I * (τ : ℂ)) := by
    set c : ℂ := (-1 : ℂ) + Complex.I * (τ : ℂ)
    have hc_ne : c ≠ 0 := by
      intro h
      have hre := congrArg Complex.re h
      simp [c] at hre
    have heq : Set.EqOn
        (fun v : ℝ => (Real.exp (-|v|) : ℂ) * Complex.exp (Complex.I * (τ : ℂ) * (v : ℂ)))
        (fun v : ℝ => Complex.exp (c * (v : ℂ))) (Set.Ioi 0) := by
      intro v hv
      dsimp only
      rw [abs_of_pos hv, Complex.ofReal_exp, ← Complex.exp_add]
      congr 1; simp only [c]; push_cast; ring
    rw [setIntegral_congr_fun measurableSet_Ioi heq]
    have hderiv : ∀ v ∈ Set.Ioi (0 : ℝ),
        HasDerivAt (fun x : ℝ => Complex.exp (c * (x : ℂ)) / c) (Complex.exp (c * (v : ℂ))) v := by
      intro v _
      have hlin : HasDerivAt (fun x : ℝ => c * (x : ℂ)) c v := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := v)).const_mul c
      have hexp : HasDerivAt (fun x : ℝ => Complex.exp (c * (x : ℂ)))
          (Complex.exp (c * (v : ℂ)) * c) v := hlin.cexp
      simpa [mul_div_cancel_right₀ _ hc_ne] using hexp.div_const c
    have hint_c : IntegrableOn (fun v : ℝ => Complex.exp (c * (v : ℂ))) (Set.Ioi 0) volume :=
      hint.integrableOn.congr_fun heq measurableSet_Ioi
    have htend_top : Tendsto (fun x : ℝ => Complex.exp (c * (x : ℂ)) / c) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hnorm : ∀ x : ℝ, ‖Complex.exp (c * (x : ℂ)) / c‖ = Real.exp (-x) / ‖c‖ := by
        intro x
        rw [norm_div, Complex.norm_exp]
        have hre : (c * (x : ℂ)).re = -x := by simp [c]
        rw [hre]
      simp_rw [hnorm]
      have h0 : Tendsto (fun x : ℝ => Real.exp (-x)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
      simpa using h0.div_const ‖c‖
    have hcont0 : ContinuousAt (fun x : ℝ => Complex.exp (c * (x : ℂ)) / c) 0 :=
      ((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).div_const c).continuousAt
    have hres := integral_Ioi_of_hasDerivAt_of_tendsto hcont0.continuousWithinAt hderiv hint_c htend_top
    rw [hres]
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, zero_sub]
    have hneg : -c = 1 - Complex.I * (τ : ℂ) := by simp [c]; ring
    rw [← div_neg, hneg]
  -- Evaluate the integral on (-∞, 0]
  have hIic : (∫ v in Set.Iic (0 : ℝ),
      (Real.exp (-|v|) : ℂ) * Complex.exp (Complex.I * (τ : ℂ) * (v : ℂ))) =
      (1 : ℂ) / (1 + Complex.I * (τ : ℂ)) := by
    set c : ℂ := (1 : ℂ) + Complex.I * (τ : ℂ)
    have hc_ne : c ≠ 0 := by
      intro h
      have hre := congrArg Complex.re h
      simp [c] at hre
    have heq : Set.EqOn
        (fun v : ℝ => (Real.exp (-|v|) : ℂ) * Complex.exp (Complex.I * (τ : ℂ) * (v : ℂ)))
        (fun v : ℝ => Complex.exp (c * (v : ℂ))) (Set.Iic 0) := by
      intro v hv
      dsimp only
      rw [abs_of_nonpos hv, neg_neg, Complex.ofReal_exp, ← Complex.exp_add]
      congr 1; simp only [c]; ring
    rw [setIntegral_congr_fun measurableSet_Iic heq]
    have hderiv : ∀ v ∈ Set.Iio (0 : ℝ),
        HasDerivAt (fun x : ℝ => Complex.exp (c * (x : ℂ)) / c) (Complex.exp (c * (v : ℂ))) v := by
      intro v _
      have hlin : HasDerivAt (fun x : ℝ => c * (x : ℂ)) c v := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := v)).const_mul c
      have hexp : HasDerivAt (fun x : ℝ => Complex.exp (c * (x : ℂ)))
          (Complex.exp (c * (v : ℂ)) * c) v := hlin.cexp
      simpa [mul_div_cancel_right₀ _ hc_ne] using hexp.div_const c
    have hint_c : IntegrableOn (fun v : ℝ => Complex.exp (c * (v : ℂ))) (Set.Iic 0) volume :=
      hint.integrableOn.congr_fun heq measurableSet_Iic
    have htend_bot : Tendsto (fun x : ℝ => Complex.exp (c * (x : ℂ)) / c) atBot (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hnorm : ∀ x : ℝ, ‖Complex.exp (c * (x : ℂ)) / c‖ = Real.exp x / ‖c‖ := by
        intro x
        rw [norm_div, Complex.norm_exp]
        have hre : (c * (x : ℂ)).re = x := by simp [c]
        rw [hre]
      simp_rw [hnorm]
      simpa using Real.tendsto_exp_atBot.div_const ‖c‖
    have hcont0 : ContinuousAt (fun x : ℝ => Complex.exp (c * (x : ℂ)) / c) 0 :=
      ((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).div_const c).continuousAt
    have hres := integral_Iic_of_hasDerivAt_of_tendsto hcont0.continuousWithinAt hderiv hint_c htend_bot
    rw [hres]
    simp [c]
  rw [hIic, hIoi]
  have h1 : (1 : ℂ) + Complex.I * (τ : ℂ) ≠ 0 := by
    intro h; have hre := congrArg Complex.re h; simp at hre
  have h2 : (1 : ℂ) - Complex.I * (τ : ℂ) ≠ 0 := by
    intro h; have hre := congrArg Complex.re h; simp at hre
  rw [div_add_div _ _ h1 h2]
  have hnum : (1 : ℂ) * (1 - Complex.I * (τ : ℂ)) + (1 + Complex.I * (τ : ℂ)) * 1 = (2 : ℂ) := by ring
  have hden : ((1 : ℂ) + Complex.I * (τ : ℂ)) * (1 - Complex.I * (τ : ℂ)) = ((1 + τ ^ 2 : ℝ) : ℂ) := by
    push_cast
    linear_combination -(τ : ℂ) ^ 2 * Complex.I_sq
  rw [hnum, hden]
  push_cast
  rfl

/-- Integrability of the Cauchy kernel product `4 / ((1 + (t - γ)^2) * (1 + (t - γ')^2))`. -/
lemma integrable_cauchy_prod (γ γ' : ℝ) :
    Integrable (fun t : ℝ => (4 : ℝ) / ((1 + (t - γ) ^ 2) * (1 + (t - γ') ^ 2))) volume := by
  have hbase : Integrable (fun t : ℝ => (4 : ℝ) / (1 + (t - γ) ^ 2)) volume := by
    have h1 : Integrable (fun t : ℝ => (1 + t ^ 2)⁻¹) volume := integrable_inv_one_add_sq
    have h2 : Integrable (fun t : ℝ => (1 + (t - γ) ^ 2)⁻¹) volume := h1.comp_sub_right γ
    simpa [div_eq_mul_inv] using h2.const_mul 4
  have hcont : Continuous (fun t : ℝ => (4 : ℝ) / ((1 + (t - γ) ^ 2) * (1 + (t - γ') ^ 2))) :=
    continuous_const.div
      ((continuous_const.add ((continuous_id.sub continuous_const).pow 2)).mul
        (continuous_const.add ((continuous_id.sub continuous_const).pow 2)))
      (fun t => ne_of_gt (by positivity : (0 : ℝ) < (1 + (t - γ) ^ 2) * (1 + (t - γ') ^ 2)))
  refine hbase.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun t => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
  have hge : 1 + (t - γ) ^ 2 ≤ (1 + (t - γ) ^ 2) * (1 + (t - γ') ^ 2) :=
    le_mul_of_one_le_right (by positivity) (by nlinarith)
  exact div_le_div_of_nonneg_left (by norm_num) (by positivity) hge

/-- Exact Cauchy convolution identity giving Montgomery's weight `w(γ - γ') = 4 / (4 + (γ - γ')^2)`:
      `∫ t : ℝ, 4 / ((1 + (t - γ)^2) * (1 + (t - γ')^2)) = 2 * π * montgomeryWeight (γ - γ')`. -/
theorem cauchy_convolution_weight (γ γ' : ℝ) :
    (∫ t : ℝ, (4 : ℝ) / ((1 + (t - γ) ^ 2) * (1 + (t - γ') ^ 2))) =
      2 * Real.pi * montgomeryWeight (γ - γ') := by
  set u : ℝ := γ' - γ
  have hshift :
      (∫ t : ℝ, (4 : ℝ) / ((1 + (t - γ) ^ 2) * (1 + (t - γ') ^ 2))) =
      ∫ t : ℝ, (4 : ℝ) / ((1 + t ^ 2) * (1 + (t - u) ^ 2)) := by
    have h := MeasureTheory.integral_sub_right_eq_self (μ := volume)
      (fun t : ℝ => (4 : ℝ) / ((1 + t ^ 2) * (1 + (t - u) ^ 2))) γ
    rw [← h]
    congr 1; ext t; congr 2; ring_nf; simp [u]; ring
  rw [hshift]
  have hw : montgomeryWeight (γ - γ') = montgomeryWeight u := by
    rw [← montgomeryWeight_neg]; congr 1; simp [u]
  rw [hw]
  have hint : Integrable (fun t : ℝ => (4 : ℝ) / ((1 + t ^ 2) * (1 + (t - u) ^ 2))) volume := by
    simpa [u] using integrable_cauchy_prod 0 u
  by_cases hu : u = 0
  · rw [hu, montgomeryWeight_zero, mul_one]
    have hderiv : ∀ t : ℝ,
        HasDerivAt (fun x : ℝ => 2 * Real.arctan x + 2 * x / (1 + x ^ 2))
          ((4 : ℝ) / ((1 + t ^ 2) * (1 + (t - 0) ^ 2))) t := by
      intro t
      have ha : HasDerivAt (fun x : ℝ => 2 * Real.arctan x) (2 * (1 / (1 + t ^ 2))) t :=
        (Real.hasDerivAt_arctan t).const_mul 2
      have hnum : HasDerivAt (fun x : ℝ => 2 * x) 2 t := by
        simpa using (hasDerivAt_id' t).const_mul 2
      have hden : HasDerivAt (fun x : ℝ => 1 + x ^ 2) (2 * t) t := by
        simpa using (hasDerivAt_pow 2 t).const_add 1
      have hq := hnum.div hden (by positivity : (1 + t ^ 2) ≠ 0)
      convert ha.add hq using 1
      have hpos : 1 + t ^ 2 ≠ 0 := by positivity
      field_simp [hpos]
      ring
    have hdiv_top : Tendsto (fun x : ℝ => 2 * x / (1 + x ^ 2)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun x : ℝ => 2 / (x⁻¹ + x)) atTop (𝓝 0) := by
        have hden : Tendsto (fun x : ℝ => x + x⁻¹) atTop atTop :=
          Filter.Tendsto.atTop_add tendsto_id tendsto_inv_atTop_zero
        have hden' : Tendsto (fun x : ℝ => x⁻¹ + x) atTop atTop := by
          simpa [add_comm] using hden
        exact tendsto_const_nhds.div_atTop hden'
      refine h1.congr' (Filter.eventually_atTop.mpr ⟨1, fun x hx => ?_⟩)
      have hx0 : x ≠ 0 := by linarith
      field_simp [hx0]
    have hdiv_bot : Tendsto (fun x : ℝ => 2 * x / (1 + x ^ 2)) atBot (𝓝 0) := by
      have h1 : Tendsto (fun x : ℝ => 2 / (x⁻¹ + x)) atBot (𝓝 0) := by
        have hden : Tendsto (fun x : ℝ => x + x⁻¹) atBot atBot :=
          Filter.Tendsto.atBot_add tendsto_id tendsto_inv_atBot_zero
        have hden' : Tendsto (fun x : ℝ => x⁻¹ + x) atBot atBot := by
          simpa [add_comm] using hden
        exact tendsto_const_nhds.div_atBot hden'
      refine h1.congr' (Filter.eventually_atBot.mpr ⟨-1, fun x hx => ?_⟩)
      have hx0 : x ≠ 0 := by linarith
      field_simp [hx0]
    have htop : Tendsto (fun x : ℝ => 2 * Real.arctan x + 2 * x / (1 + x ^ 2)) atTop (𝓝 Real.pi) := by
      have h := ((Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).const_mul 2).add hdiv_top
      simpa [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)] using h
    have hbot : Tendsto (fun x : ℝ => 2 * Real.arctan x + 2 * x / (1 + x ^ 2)) atBot (𝓝 (-Real.pi)) := by
      have h := ((Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).const_mul 2).add hdiv_bot
      simpa [mul_neg, mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)] using h
    rw [hu] at hint
    rw [integral_of_hasDerivAt_of_tendsto hderiv hint hbot htop]
    ring
  · -- Case u ≠ 0
    have h4u : 4 + u ^ 2 ≠ 0 := by positivity
    let F : ℝ → ℝ := fun x =>
      montgomeryWeight u *
        (Real.arctan x + Real.arctan (x - u) +
          Real.log ((1 + x ^ 2) / (1 + (x - u) ^ 2)) / u)
    have hderiv : ∀ t : ℝ, HasDerivAt F ((4 : ℝ) / ((1 + t ^ 2) * (1 + (t - u) ^ 2))) t := by
      intro t
      have ha1 : HasDerivAt Real.arctan (1 / (1 + t ^ 2)) t := Real.hasDerivAt_arctan t
      have hsub : HasDerivAt (fun x : ℝ => x - u) 1 t := (hasDerivAt_id' t).sub_const u
      have ha2 : HasDerivAt (fun x : ℝ => Real.arctan (x - u)) (1 / (1 + (t - u) ^ 2)) t := by
        rw [← mul_one (1 / (1 + (t - u) ^ 2))]
        exact (Real.hasDerivAt_arctan (t - u)).comp t hsub
      have hnum : HasDerivAt (fun x : ℝ => 1 + x ^ 2) (2 * t) t := by
        simpa using (hasDerivAt_pow 2 t).const_add 1
      have hden : HasDerivAt (fun x : ℝ => 1 + (x - u) ^ 2) (2 * (t - u)) t := by
        have hsq : HasDerivAt (fun x : ℝ => (x - u) ^ 2) (2 * (t - u)) t := by
          convert hsub.pow 2 using 1
          ring
        exact hsq.const_add 1
      have hq := hnum.div hden (ne_of_gt (by positivity : (0 : ℝ) < 1 + (t - u) ^ 2))
      have hlog : HasDerivAt (fun x : ℝ => Real.log ((1 + x ^ 2) / (1 + (x - u) ^ 2)))
          (((2 * t * (1 + (t - u) ^ 2) - (1 + t ^ 2) * (2 * (t - u))) / (1 + (t - u) ^ 2) ^ 2) /
            ((1 + t ^ 2) / (1 + (t - u) ^ 2))) t :=
        hq.log (ne_of_gt (by positivity : (0 : ℝ) < (1 + t ^ 2) / (1 + (t - u) ^ 2)))
      have htot := ((ha1.add ha2).add (hlog.div_const u)).const_mul (montgomeryWeight u)
      convert htot using 1
      unfold montgomeryWeight
      have hp1 : 1 + t ^ 2 ≠ 0 := by positivity
      have hp2 : 1 + (t - u) ^ 2 ≠ 0 := by positivity
      field_simp [hp1, hp2, hu, h4u]
      ring
    have hratio_top : Tendsto (fun x : ℝ => (1 + x ^ 2) / (1 + (x - u) ^ 2)) atTop (𝓝 1) := by
      have h1 : Tendsto (fun x : ℝ => (x ^ 2)⁻¹ + 1) atTop (𝓝 1) := by
        have : Tendsto (fun x : ℝ => (x ^ 2)⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (by norm_num : 2 ≠ 0))
        simpa using this.add tendsto_const_nhds
      have h2 : Tendsto (fun x : ℝ => (x ^ 2)⁻¹ + (1 - u * x⁻¹) ^ 2) atTop (𝓝 1) := by
        have hinv : Tendsto (fun x : ℝ => x⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
        have hsqinv : Tendsto (fun x : ℝ => (x ^ 2)⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (by norm_num : 2 ≠ 0))
        have hlin : Tendsto (fun x : ℝ => 1 - u * x⁻¹) atTop (𝓝 1) := by
          simpa using tendsto_const_nhds.sub (hinv.const_mul u)
        simpa using hsqinv.add (hlin.pow 2)
      have hdiv : Tendsto (fun x : ℝ => ((x ^ 2)⁻¹ + 1) / ((x ^ 2)⁻¹ + (1 - u * x⁻¹) ^ 2)) atTop (𝓝 1) := by
        have h : Tendsto (fun x : ℝ => ((x ^ 2)⁻¹ + 1) / ((x ^ 2)⁻¹ + (1 - u * x⁻¹) ^ 2)) atTop (𝓝 (1 / 1)) :=
          h1.div h2 (by norm_num)
        rwa [div_one] at h
      refine hdiv.congr' (Filter.eventually_atTop.mpr ⟨1, fun x hx => ?_⟩)
      have hx0 : x ≠ 0 := by linarith
      field_simp [hx0]
    have hratio_bot : Tendsto (fun x : ℝ => (1 + x ^ 2) / (1 + (x - u) ^ 2)) atBot (𝓝 1) := by
      have h1 : Tendsto (fun x : ℝ => (x ^ 2)⁻¹ + 1) atBot (𝓝 1) := by
        have hsq : Tendsto (fun x : ℝ => x ^ 2) atBot atTop := by
          have := (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp (tendsto_neg_atBot_atTop : Tendsto (fun x : ℝ => -x) atBot atTop)
          exact this.congr (fun x => by simp [Function.comp])
        have : Tendsto (fun x : ℝ => (x ^ 2)⁻¹) atBot (𝓝 0) := tendsto_inv_atTop_zero.comp hsq
        simpa using this.add tendsto_const_nhds
      have h2 : Tendsto (fun x : ℝ => (x ^ 2)⁻¹ + (1 - u * x⁻¹) ^ 2) atBot (𝓝 1) := by
        have hinv : Tendsto (fun x : ℝ => x⁻¹) atBot (𝓝 0) := tendsto_inv_atBot_zero
        have hsq : Tendsto (fun x : ℝ => x ^ 2) atBot atTop := by
          have := (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp (tendsto_neg_atBot_atTop : Tendsto (fun x : ℝ => -x) atBot atTop)
          exact this.congr (fun x => by simp [Function.comp])
        have hsqinv : Tendsto (fun x : ℝ => (x ^ 2)⁻¹) atBot (𝓝 0) := tendsto_inv_atTop_zero.comp hsq
        have hlin : Tendsto (fun x : ℝ => 1 - u * x⁻¹) atBot (𝓝 1) := by
          simpa using tendsto_const_nhds.sub (hinv.const_mul u)
        simpa using hsqinv.add (hlin.pow 2)
      have hdiv : Tendsto (fun x : ℝ => ((x ^ 2)⁻¹ + 1) / ((x ^ 2)⁻¹ + (1 - u * x⁻¹) ^ 2)) atBot (𝓝 1) := by
        have h : Tendsto (fun x : ℝ => ((x ^ 2)⁻¹ + 1) / ((x ^ 2)⁻¹ + (1 - u * x⁻¹) ^ 2)) atBot (𝓝 (1 / 1)) :=
          h1.div h2 (by norm_num)
        rwa [div_one] at h
      refine hdiv.congr' (Filter.eventually_atBot.mpr ⟨-1, fun x hx => ?_⟩)
      have hx0 : x ≠ 0 := by linarith
      field_simp [hx0]
    have hlog_top : Tendsto (fun x : ℝ => Real.log ((1 + x ^ 2) / (1 + (x - u) ^ 2)) / u) atTop (𝓝 0) := by
      have h := (Real.continuousAt_log (by norm_num : (1 : ℝ) ≠ 0)).tendsto.comp hratio_top
      simpa [Real.log_one] using h.div_const u
    have hlog_bot : Tendsto (fun x : ℝ => Real.log ((1 + x ^ 2) / (1 + (x - u) ^ 2)) / u) atBot (𝓝 0) := by
      have h := (Real.continuousAt_log (by norm_num : (1 : ℝ) ≠ 0)).tendsto.comp hratio_bot
      simpa [Real.log_one] using h.div_const u
    have ha1_top : Tendsto Real.arctan atTop (𝓝 (Real.pi / 2)) :=
      Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds
    have ha2_top : Tendsto (fun x : ℝ => Real.arctan (x - u)) atTop (𝓝 (Real.pi / 2)) :=
      ha1_top.comp (tendsto_id.atTop_add tendsto_const_nhds)
    have ha1_bot : Tendsto Real.arctan atBot (𝓝 (-(Real.pi / 2))) :=
      Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds
    have ha2_bot : Tendsto (fun x : ℝ => Real.arctan (x - u)) atBot (𝓝 (-(Real.pi / 2))) :=
      ha1_bot.comp (tendsto_id.atBot_add tendsto_const_nhds)
    have htop : Tendsto F atTop (𝓝 (montgomeryWeight u * Real.pi)) := by
      have h := ((ha1_top.add ha2_top).add hlog_top).const_mul (montgomeryWeight u)
      simpa [add_halves] using h
    have hbot : Tendsto F atBot (𝓝 (montgomeryWeight u * (-Real.pi))) := by
      have h := ((ha1_bot.add ha2_bot).add hlog_bot).const_mul (montgomeryWeight u)
      have hval : -(Real.pi / 2) + -(Real.pi / 2) + 0 = -Real.pi := by ring
      simpa [hval] using h
    rw [integral_of_hasDerivAt_of_tendsto hderiv hint hbot htop]
    ring

/-- Montgomery's zero-side Cauchy-weighted sum
    `Z(t) = ∑ γ ∈ S, m(γ) * 2 * T^{i α γ} / (1 + (t - γ)^2)`. -/
noncomputable def montgomeryZeroSum (S : Finset ℝ) (m : ℝ → ℕ) (T α t : ℝ) : ℂ :=
  ∑ γ ∈ S,
    (m γ : ℂ) * (2 : ℂ) * Complex.exp (Complex.I * ((α * γ * Real.log T : ℝ) : ℂ)) /
      ((1 + (t - γ) ^ 2 : ℝ) : ℂ)

private lemma integrable_finset_sum_aux {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → ℝ → ℂ) (hf : ∀ i ∈ s, Integrable (f i) volume) :
    Integrable (fun t => ∑ i ∈ s, f i t) volume := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a u ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a u)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- **Montgomery (1973), Lemma 1**: Exact `L²` identity linking the zero-side Cauchy sum
    to `montgomeryDoubleSum`:
      `∫ t : ℝ, ‖montgomeryZeroSum S m T α t‖^2 = 2 * π * montgomeryDoubleSum S m T α`. -/
theorem montgomeryDoubleSum_eq_l2_norm (S : Finset ℝ) (m : ℝ → ℕ) (T α : ℝ) :
    (∫ t : ℝ, ‖montgomeryZeroSum S m T α t‖ ^ 2) =
      2 * Real.pi * montgomeryDoubleSum S m T α := by
  -- Expand ‖Z(t)‖^2 as a complex double sum
  have hexpand : ∀ t : ℝ,
      ((‖montgomeryZeroSum S m T α t‖ ^ 2 : ℝ) : ℂ) =
      ∑ γ ∈ S, ∑ γ' ∈ S,
        ((m γ : ℂ) * (m γ' : ℂ) *
          Complex.exp (Complex.I * ((α * (γ - γ') * Real.log T : ℝ) : ℂ))) *
        (((4 : ℝ) / ((1 + (t - γ) ^ 2) * (1 + (t - γ') ^ 2)) : ℝ) : ℂ) := by
    intro t
    rw [Complex.ofReal_pow, ← Complex.mul_conj', montgomeryZeroSum, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun γ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun γ' _ => ?_
    have hconj : starRingEnd ℂ
        ((m γ' : ℂ) * (2 : ℂ) * Complex.exp (Complex.I * ((α * γ' * Real.log T : ℝ) : ℂ)) /
          ((1 + (t - γ') ^ 2 : ℝ) : ℂ)) =
        (m γ' : ℂ) * (2 : ℂ) * Complex.exp (-(Complex.I * ((α * γ' * Real.log T : ℝ) : ℂ))) /
          ((1 + (t - γ') ^ 2 : ℝ) : ℂ) := by
      simp only [map_div₀, map_mul, map_natCast, map_ofNat, Complex.conj_ofReal, ← Complex.exp_conj]
      congr 2
      simp only [Complex.conj_I]
      ring
    rw [hconj]
    have hexp_mul :
        Complex.exp (Complex.I * ((α * γ * Real.log T : ℝ) : ℂ)) *
        Complex.exp (-(Complex.I * ((α * γ' * Real.log T : ℝ) : ℂ))) =
        Complex.exp (Complex.I * ((α * (γ - γ') * Real.log T : ℝ) : ℂ)) := by
      rw [← Complex.exp_add]
      congr 1; push_cast; ring
    rw [div_mul_div_comm]
    have hnum :
        ((m γ : ℂ) * (2 : ℂ) * Complex.exp (Complex.I * ((α * γ * Real.log T : ℝ) : ℂ))) *
        ((m γ' : ℂ) * (2 : ℂ) * Complex.exp (-(Complex.I * ((α * γ' * Real.log T : ℝ) : ℂ)))) =
        (m γ : ℂ) * (m γ' : ℂ) * Complex.exp (Complex.I * ((α * (γ - γ') * Real.log T : ℝ) : ℂ)) * (4 : ℂ) := by
      rw [← hexp_mul]; ring
    rw [hnum]
    push_cast
    ring
  have hterm_int : ∀ γ γ' : ℝ,
      Integrable (fun t : ℝ =>
        ((m γ : ℂ) * (m γ' : ℂ) *
          Complex.exp (Complex.I * ((α * (γ - γ') * Real.log T : ℝ) : ℂ))) *
        (((4 : ℝ) / ((1 + (t - γ) ^ 2) * (1 + (t - γ') ^ 2)) : ℝ) : ℂ)) volume := by
    intro γ γ'
    exact ((integrable_cauchy_prod γ γ').ofReal).const_mul _
  have hcomplex :
      ((∫ t : ℝ, ‖montgomeryZeroSum S m T α t‖ ^ 2 : ℝ) : ℂ) =
      ((2 * Real.pi * montgomeryDoubleSum S m T α : ℝ) : ℂ) := by
    change Complex.ofRealCLM (∫ t : ℝ, ‖montgomeryZeroSum S m T α t‖ ^ 2) = _
    rw [← Complex.ofRealCLM.integral_comp_comm]
    · simp_rw [Complex.ofRealCLM_apply, hexpand]
      rw [integral_finset_sum_aux]
      · calc (∑ γ ∈ S, ∫ t : ℝ, ∑ γ' ∈ S,
              ((m γ : ℂ) * (m γ' : ℂ) *
                Complex.exp (Complex.I * ((α * (γ - γ') * Real.log T : ℝ) : ℂ))) *
              (((4 : ℝ) / ((1 + (t - γ) ^ 2) * (1 + (t - γ') ^ 2)) : ℝ) : ℂ))
            = ∑ γ ∈ S, ∑ γ' ∈ S,
                ((m γ : ℂ) * (m γ' : ℂ) *
                  Complex.exp (Complex.I * ((α * (γ - γ') * Real.log T : ℝ) : ℂ))) *
                ((2 * Real.pi * montgomeryWeight (γ - γ') : ℝ) : ℂ) := by
              refine Finset.sum_congr rfl fun γ _ => ?_
              rw [integral_finset_sum_aux _ _ (fun γ' _ => hterm_int γ γ')]
              refine Finset.sum_congr rfl fun γ' _ => ?_
              rw [integral_const_mul]
              have hci := Complex.ofRealCLM.integral_comp_comm (integrable_cauchy_prod γ γ')
              simp only [Complex.ofRealCLM_apply] at hci
              rw [hci, cauchy_convolution_weight]
          _ = ((2 * Real.pi : ℝ) : ℂ) *
              (∑ γ ∈ S, ∑ γ' ∈ S,
                (m γ : ℂ) * (m γ' : ℂ) * (montgomeryWeight (γ - γ') : ℂ) *
                  Complex.exp (Complex.I * ((α * (γ - γ') * Real.log T : ℝ) : ℂ))) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun γ _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun γ' _ => ?_
              push_cast; ring
          _ = ((2 * Real.pi * montgomeryDoubleSum S m T α : ℝ) : ℂ) := by
              rw [montgomeryDoubleSum_eq_complex_sum]
              push_cast; ring
      · intro γ _
        exact integrable_finset_sum_aux _ _ fun γ' _ => hterm_int γ γ'
    · -- Integrability of ‖Z(t)‖^2
      have hZ_int : Integrable (fun t : ℝ => ((‖montgomeryZeroSum S m T α t‖ ^ 2 : ℝ) : ℂ)) volume := by
        simp_rw [hexpand]
        exact integrable_finset_sum_aux _ _ fun γ _ =>
          integrable_finset_sum_aux _ _ fun γ' _ => hterm_int γ γ'
      exact hZ_int.re
  exact Complex.ofReal_injective hcomplex

/-- Unconditional non-negativity of Montgomery's pair-correlation function `F(α, T)`
    for all finite sets `S`, multiplicities `m` with `N > 0`, and all `T, α : ℝ`. -/
theorem montgomeryF_nonneg (S : Finset ℝ) (m : ℝ → ℕ) (T α : ℝ)
    (hN : 0 < ∑ γ ∈ S, (m γ : ℝ)) :
    0 ≤ montgomeryF S m T α := by
  unfold montgomeryF
  apply div_nonneg _ (le_of_lt hN)
  have hl2 := montgomeryDoubleSum_eq_l2_norm S m T α
  have hint_nonneg : 0 ≤ ∫ t : ℝ, ‖montgomeryZeroSum S m T α t‖ ^ 2 :=
    integral_nonneg fun t => sq_nonneg _
  have h2pi : 0 < 2 * Real.pi := by positivity
  nlinarith

/-- Direct bridge to Mathlib's `riemannZeta` logarithmic derivative identity on `Re(s) > 1`:
    `- ζ'(s) / ζ(s) = L(Λ, s)`. -/
theorem zeta_logDeriv_eq_neg_LSeries_vonMangoldt {s : ℂ} (hs : 1 < s.re) :
    -deriv riemannZeta s / riemannZeta s =
      LSeries (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) s :=
  (ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs).symm

/-- Chebyshev `ψ`-bound for the von Mangoldt diagonal sum appearing in
    `vonMangoldt_gaussian_mean_value`:
      `∑_{n=1}^N Λ(n)^2 * n ≤ N * log N * ∑_{n=1}^N Λ(n)`. -/
theorem vonMangoldt_sq_weighted_sum_le_psi {N : ℕ} (hN : 1 ≤ N) :
    (∑ n ∈ Finset.Icc 1 N, (ArithmeticFunction.vonMangoldt n) ^ 2 * (n : ℝ)) ≤
      (N : ℝ) * Real.log (N : ℝ) * (∑ n ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt n) := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun n hn => ?_
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).1
  have hnN : (n : ℝ) ≤ (N : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).2
  have hΛ_nonneg : 0 ≤ ArithmeticFunction.vonMangoldt n := ArithmeticFunction.vonMangoldt_nonneg
  have hΛ_le : ArithmeticFunction.vonMangoldt n ≤ Real.log (N : ℝ) :=
    le_trans ArithmeticFunction.vonMangoldt_le_log (Real.log_le_log (by linarith) hnN)
  have hprod : ArithmeticFunction.vonMangoldt n * (n : ℝ) ≤ Real.log (N : ℝ) * (N : ℝ) :=
    mul_le_mul hΛ_le hnN (by linarith) (Real.log_nonneg (by exact_mod_cast hN))
  calc (ArithmeticFunction.vonMangoldt n) ^ 2 * (n : ℝ)
      = ArithmeticFunction.vonMangoldt n * (ArithmeticFunction.vonMangoldt n * (n : ℝ)) := by ring
    _ ≤ ArithmeticFunction.vonMangoldt n * (Real.log (N : ℝ) * (N : ℝ)) :=
        mul_le_mul_of_nonneg_left hprod hΛ_nonneg
    _ = (N : ℝ) * Real.log (N : ℝ) * ArithmeticFunction.vonMangoldt n := by ring

/-! ### Part 6: Perron-Mellin Kernel Inversion, Vertical-Line Contour Shift, and L² Explicit-Formula Bridge -/

/-- **Montgomery–Perron Kernel Inversion**:
    Inverting `cauchy_fourier_laplace` via Mathlib's Fourier inversion theorem yields
      `(1 / (2 * π)) * ∫ τ : ℝ, (2 / (1 + τ^2)) * exp (-I * τ * v) = exp (-|v|)`
    for all `v : ℝ`. -/
theorem montgomery_perron_kernel_inversion (v : ℝ) :
    ((1 / (2 * Real.pi) : ℝ) : ℂ) *
      (∫ τ : ℝ, ((2 / (1 + τ ^ 2) : ℝ) : ℂ) * Complex.exp (-(Complex.I * (τ : ℂ) * (v : ℂ)))) =
      (Real.exp (-|v|) : ℂ) := by
  let f : ℝ → ℂ := fun x => (Real.exp (-|x|) : ℂ)
  have hf_cont : Continuous f :=
    Complex.continuous_ofReal.comp (Real.continuous_exp.comp continuous_abs.neg)
  have hf_int_real : Integrable (fun x : ℝ => Real.exp (-|x|)) volume := by
    have hpos : IntegrableOn (fun x : ℝ => Real.exp (-x)) (Set.Ioi 0) volume := by
      simpa using integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) 0
    have hneg : IntegrableOn (fun x : ℝ => Real.exp x) (Set.Iic 0) volume := by
      simpa using integrableOn_exp_mul_Iic (by norm_num : (0 : ℝ) < 1) 0
    have h1 : IntegrableOn (fun x : ℝ => Real.exp (-|x|)) (Set.Ioi 0) volume :=
      hpos.congr_fun (fun x hx => by dsimp only; rw [abs_of_pos hx]) measurableSet_Ioi
    have h2 : IntegrableOn (fun x : ℝ => Real.exp (-|x|)) (Set.Iic 0) volume :=
      hneg.congr_fun (fun x hx => by dsimp only; rw [abs_of_nonpos hx, neg_neg]) measurableSet_Iic
    rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ))]
    exact h2.union h1
  have hf_int : Integrable f volume := hf_int_real.ofReal
  -- Compute 𝓕 f w = 2 / (1 + (2π w)^2) using our `cauchy_fourier_laplace`
  have hFf : ∀ w : ℝ, 𝓕 f w = ((2 / (1 + (2 * Real.pi * w) ^ 2) : ℝ) : ℂ) := by
    intro w
    rw [Real.fourier_eq']
    have heq : (fun x : ℝ => Complex.exp (↑(-2 * Real.pi * inner ℝ x w) * Complex.I) • f x) =
        fun x : ℝ => (Real.exp (-|x|) : ℂ) *
          Complex.exp (Complex.I * ((-2 * Real.pi * w : ℝ) : ℂ) * (x : ℂ)) := by
      ext x
      simp only [f, smul_eq_mul, RCLike.inner_apply, conj_trivial]
      rw [mul_comm]
      congr 2; push_cast; ring
    rw [heq, cauchy_fourier_laplace (-2 * Real.pi * w)]
    congr 1; ring_nf
  have hFf_int : Integrable (𝓕 f) volume := by
    have hbase : Integrable (fun w : ℝ => (1 + (2 * Real.pi * w) ^ 2)⁻¹) volume := by
      have h1 : Integrable (fun τ : ℝ => (1 + τ ^ 2)⁻¹) volume := integrable_inv_one_add_sq
      have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
      exact h1.comp_mul_left' h2pi
    have hreal : Integrable (fun w : ℝ => 2 / (1 + (2 * Real.pi * w) ^ 2)) volume := by
      simpa [div_eq_mul_inv] using hbase.const_mul 2
    have hfun : 𝓕 f = fun w => ((2 / (1 + (2 * Real.pi * w) ^ 2) : ℝ) : ℂ) :=
      funext hFf
    rw [hfun]
    exact hreal.ofReal
  -- Apply Mathlib's Fourier inversion at `-v`
  have hinv := congrFun (hf_cont.fourierInv_fourier_eq hf_int hFf_int) (-v)
  rw [Real.fourierInv_eq'] at hinv
  have hrew : (∫ w : ℝ, Complex.exp (↑(2 * Real.pi * inner ℝ w (-v)) * Complex.I) • 𝓕 f w) =
      ∫ w : ℝ, ((2 / (1 + (2 * Real.pi * w) ^ 2) : ℝ) : ℂ) *
        Complex.exp (-(Complex.I * ((2 * Real.pi * w : ℝ) : ℂ) * (v : ℂ))) := by
    congr 1; ext w
    rw [hFf w, smul_eq_mul, mul_comm, RCLike.inner_apply, conj_trivial]
    congr 2; push_cast; ring
  rw [hrew] at hinv
  -- Change of variables τ = 2π w
  have hcov := Measure.integral_comp_mul_left
    (fun τ : ℝ => ((2 / (1 + τ ^ 2) : ℝ) : ℂ) * Complex.exp (-(Complex.I * (τ : ℂ) * (v : ℂ))))
    (2 * Real.pi)
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  rw [abs_of_pos (inv_pos.mpr h2pi_pos)] at hcov
  have hlhs : ((1 / (2 * Real.pi) : ℝ) : ℂ) *
      (∫ τ : ℝ, ((2 / (1 + τ ^ 2) : ℝ) : ℂ) * Complex.exp (-(Complex.I * (τ : ℂ) * (v : ℂ)))) =
      ∫ w : ℝ, ((2 / (1 + (2 * Real.pi * w) ^ 2) : ℝ) : ℂ) *
        Complex.exp (-(Complex.I * ((2 * Real.pi * w : ℝ) : ℂ) * (v : ℂ))) := by
    have hsmul : ((2 * Real.pi)⁻¹ : ℝ) •
        (∫ τ : ℝ, ((2 / (1 + τ ^ 2) : ℝ) : ℂ) * Complex.exp (-(Complex.I * (τ : ℂ) * (v : ℂ)))) =
        ((1 / (2 * Real.pi) : ℝ) : ℂ) *
        (∫ τ : ℝ, ((2 / (1 + τ ^ 2) : ℝ) : ℂ) * Complex.exp (-(Complex.I * (τ : ℂ) * (v : ℂ)))) := by
      rw [Complex.real_smul, one_div]
    rw [← hsmul, ← hcov]
  rw [hlhs, hinv]
  simp [f]

/-- **Montgomery–Perron Mellin Ratio Identity**:
    For all `x > 0` and `n ≥ 1`,
      `(1 / (2 * π)) * ∫ τ : ℝ, (2 / (1 + τ^2)) * exp (-I * τ * log (x / n)) = min (x / n) (n / x)`. -/
theorem montgomery_perron_mellin_ratio {x : ℝ} (hx : 0 < x) {n : ℕ} (hn : 1 ≤ n) :
    ((1 / (2 * Real.pi) : ℝ) : ℂ) *
      (∫ τ : ℝ, ((2 / (1 + τ ^ 2) : ℝ) : ℂ) *
        Complex.exp (-(Complex.I * (τ : ℂ) * (Real.log (x / (n : ℝ)) : ℂ)))) =
      ((min (x / (n : ℝ)) ((n : ℝ) / x) : ℝ) : ℂ) := by
  rw [montgomery_perron_kernel_inversion (Real.log (x / (n : ℝ)))]
  congr 1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hrat_pos : 0 < x / (n : ℝ) := div_pos hx hn_pos
  by_cases hle : x ≤ (n : ℝ)
  · have h1 : x / (n : ℝ) ≤ 1 := (div_le_one hn_pos).mpr hle
    have hlog_nonpos : Real.log (x / (n : ℝ)) ≤ 0 := Real.log_nonpos (le_of_lt hrat_pos) h1
    rw [abs_of_nonpos hlog_nonpos, neg_neg, Real.exp_log hrat_pos]
    have hmin : x / (n : ℝ) ≤ (n : ℝ) / x := by
      rw [div_le_div_iff₀ hn_pos hx]; nlinarith
    exact (min_eq_left hmin).symm
  · have hlt : (n : ℝ) < x := lt_of_not_ge hle
    have h1 : 1 ≤ x / (n : ℝ) := (one_le_div hn_pos).mpr (le_of_lt hlt)
    have hlog_nonneg : 0 ≤ Real.log (x / (n : ℝ)) := Real.log_nonneg h1
    rw [abs_of_nonneg hlog_nonneg, Real.exp_neg, Real.exp_log hrat_pos, inv_div]
    have hmin : (n : ℝ) / x ≤ x / (n : ℝ) := by
      rw [div_le_div_iff₀ hx hn_pos]; nlinarith
    exact (min_eq_right hmin).symm

/-- **Vertical-Line Contour Shift Theorem** (from Mathlib's Cauchy–Goursat rectangle theorem):
    If `f : ℂ → ℂ` is holomorphic on the closed vertical strip `σ₁ ≤ Re(s) ≤ σ₂`,
    integrable along both vertical lines `Re(s) = σ₁` and `Re(s) = σ₂`,
    and its horizontal boundary integrals `∫ x in σ₁..σ₂, f (x ± i R)` vanish as `R → ∞`,
    then the two vertical-line integrals are equal:
      `∫ y : ℝ, f (σ₁ + i y) = ∫ y : ℝ, f (σ₂ + i y)`. -/
theorem vertical_contour_shift_of_differentiableOn {f : ℂ → ℂ} {σ₁ σ₂ : ℝ} (hσ : σ₁ ≤ σ₂)
    (hdiff : DifferentiableOn ℂ f {s : ℂ | σ₁ ≤ s.re ∧ s.re ≤ σ₂})
    (hint₁ : Integrable (fun y : ℝ => f ((σ₁ : ℂ) + (y : ℂ) * Complex.I)) volume)
    (hint₂ : Integrable (fun y : ℝ => f ((σ₂ : ℂ) + (y : ℂ) * Complex.I)) volume)
    (htop : Tendsto (fun R : ℝ => ∫ x in σ₁..σ₂, f ((x : ℂ) + (R : ℂ) * Complex.I)) atTop (𝓝 0))
    (hbot : Tendsto (fun R : ℝ => ∫ x in σ₁..σ₂, f ((x : ℂ) + ((-R : ℝ) : ℂ) * Complex.I)) atTop (𝓝 0)) :
    (∫ y : ℝ, f ((σ₁ : ℂ) + (y : ℂ) * Complex.I)) =
      (∫ y : ℝ, f ((σ₂ : ℂ) + (y : ℂ) * Complex.I)) := by
  have hrect : ∀ R : ℝ,
      (∫ x in σ₁..σ₂, f ((x : ℂ) + ((-R : ℝ) : ℂ) * Complex.I)) -
      (∫ x in σ₁..σ₂, f ((x : ℂ) + (R : ℂ) * Complex.I)) +
      Complex.I * (∫ y in (-R)..R, f ((σ₂ : ℂ) + (y : ℂ) * Complex.I)) -
      Complex.I * (∫ y in (-R)..R, f ((σ₁ : ℂ) + (y : ℂ) * Complex.I)) = 0 := by
    intro R
    set z : ℂ := (σ₁ : ℂ) + ((-R : ℝ) : ℂ) * Complex.I
    set w : ℂ := (σ₂ : ℂ) + (R : ℂ) * Complex.I
    have hz_re : z.re = σ₁ := by simp [z]
    have hz_im : z.im = -R := by simp [z]
    have hw_re : w.re = σ₂ := by simp [w]
    have hw_im : w.im = R := by simp [w]
    have hsub : Set.uIcc z.re w.re ×ℂ Set.uIcc z.im w.im ⊆ {s : ℂ | σ₁ ≤ s.re ∧ s.re ≤ σ₂} := by
      intro s hs
      have hre := hs.1
      rw [hz_re, hw_re, Set.uIcc_of_le hσ] at hre
      exact hre
    have hcauchy := Complex.integral_boundary_rect_eq_zero_of_differentiableOn f z w (hdiff.mono hsub)
    simpa only [hz_re, hz_im, hw_re, hw_im, smul_eq_mul] using hcauchy
  have hv₁ : Tendsto (fun R : ℝ => ∫ y in (-R)..R, f ((σ₁ : ℂ) + (y : ℂ) * Complex.I))
      atTop (𝓝 (∫ y : ℝ, f ((σ₁ : ℂ) + (y : ℂ) * Complex.I))) :=
    intervalIntegral_tendsto_integral hint₁ tendsto_neg_atTop_atBot tendsto_id
  have hv₂ : Tendsto (fun R : ℝ => ∫ y in (-R)..R, f ((σ₂ : ℂ) + (y : ℂ) * Complex.I))
      atTop (𝓝 (∫ y : ℝ, f ((σ₂ : ℂ) + (y : ℂ) * Complex.I))) :=
    intervalIntegral_tendsto_integral hint₂ tendsto_neg_atTop_atBot tendsto_id
  have hlim : Tendsto
      (fun R : ℝ =>
        (∫ x in σ₁..σ₂, f ((x : ℂ) + ((-R : ℝ) : ℂ) * Complex.I)) -
        (∫ x in σ₁..σ₂, f ((x : ℂ) + (R : ℂ) * Complex.I)) +
        Complex.I * (∫ y in (-R)..R, f ((σ₂ : ℂ) + (y : ℂ) * Complex.I)) -
        Complex.I * (∫ y in (-R)..R, f ((σ₁ : ℂ) + (y : ℂ) * Complex.I)))
      atTop
      (𝓝 ((0 - 0) + Complex.I * (∫ y : ℝ, f ((σ₂ : ℂ) + (y : ℂ) * Complex.I)) -
        Complex.I * (∫ y : ℝ, f ((σ₁ : ℂ) + (y : ℂ) * Complex.I)))) :=
    (((hbot.sub htop).add (hv₂.const_mul Complex.I)).sub (hv₁.const_mul Complex.I))
  have hzero : Tendsto
      (fun R : ℝ =>
        (∫ x in σ₁..σ₂, f ((x : ℂ) + ((-R : ℝ) : ℂ) * Complex.I)) -
        (∫ x in σ₁..σ₂, f ((x : ℂ) + (R : ℂ) * Complex.I)) +
        Complex.I * (∫ y in (-R)..R, f ((σ₂ : ℂ) + (y : ℂ) * Complex.I)) -
        Complex.I * (∫ y in (-R)..R, f ((σ₁ : ℂ) + (y : ℂ) * Complex.I)))
      atTop (𝓝 0) := by
    simp_rw [hrect]
    exact tendsto_const_nhds
  have heq := tendsto_nhds_unique hlim hzero
  simp only [sub_self, zero_add, sub_eq_zero] at heq
  exact (mul_left_cancel₀ Complex.I_ne_zero heq).symm

/-- Young / Cauchy–Schwarz `η`-tight inequality for squared complex norms:
    for all `η > 0` and `a, b : ℂ`,
      `‖a + b‖^2 ≤ (1 + η) * ‖a‖^2 + (1 + η⁻¹) * ‖b‖^2`. -/
theorem norm_add_sq_le_with_eta {η : ℝ} (hη : 0 < η) (a b : ℂ) :
    ‖a + b‖ ^ 2 ≤ (1 + η) * ‖a‖ ^ 2 + (1 + η⁻¹) * ‖b‖ ^ 2 := by
  have htri : ‖a + b‖ ≤ ‖a‖ + ‖b‖ := norm_add_le a b
  have hsq : ‖a + b‖ ^ 2 ≤ (‖a‖ + ‖b‖) ^ 2 := by
    nlinarith [norm_nonneg (a + b), norm_nonneg a, norm_nonneg b]
  have hcross : 2 * ‖a‖ * ‖b‖ ≤ η * ‖a‖ ^ 2 + η⁻¹ * ‖b‖ ^ 2 := by
    have h0 : 0 ≤ (Real.sqrt η * ‖a‖ - Real.sqrt η⁻¹ * ‖b‖) ^ 2 := sq_nonneg _
    have hmul : Real.sqrt η * Real.sqrt η⁻¹ = 1 := by
      rw [← Real.sqrt_mul (le_of_lt hη), mul_inv_cancel₀ (ne_of_gt hη), Real.sqrt_one]
    have hsq1 : (Real.sqrt η) ^ 2 = η := Real.sq_sqrt (le_of_lt hη)
    have hsq2 : (Real.sqrt η⁻¹) ^ 2 = η⁻¹ := Real.sq_sqrt (le_of_lt (inv_pos.mpr hη))
    nlinarith
  nlinarith

/-- **L² Explicit-Formula Upper Bound on `montgomeryF`**:
    If Montgomery's zero-side Cauchy sum `Z(t) = montgomeryZeroSum S m T α t` admits a
    decomposition `Z(t) = M(t) + E(t)` (main prime+peak term plus error term) with
    `‖M‖²` and `‖E‖²` integrable on `ℝ`, then for every `η > 0`,
      `montgomeryF S m T α ≤ ((1 + η) * ∫ ‖M t‖^2 + (1 + η⁻¹) * ∫ ‖E t‖^2) / (2 * π * N)`. -/
theorem montgomeryF_le_from_l2_decomp (S : Finset ℝ) (m : ℝ → ℕ) (T α : ℝ)
    (hN : 0 < ∑ γ ∈ S, (m γ : ℝ)) {η : ℝ} (hη : 0 < η)
    (M E : ℝ → ℂ)
    (hdecomp : ∀ t : ℝ, montgomeryZeroSum S m T α t = M t + E t)
    (hM_int : Integrable (fun t : ℝ => ‖M t‖ ^ 2) volume)
    (hE_int : Integrable (fun t : ℝ => ‖E t‖ ^ 2) volume) :
    montgomeryF S m T α ≤
      ((1 + η) * (∫ t : ℝ, ‖M t‖ ^ 2) + (1 + η⁻¹) * (∫ t : ℝ, ‖E t‖ ^ 2)) /
        (2 * Real.pi * ∑ γ ∈ S, (m γ : ℝ)) := by
  have hl2 := montgomeryDoubleSum_eq_l2_norm S m T α
  have hZ_int : Integrable (fun t : ℝ => ‖montgomeryZeroSum S m T α t‖ ^ 2) volume := by
    have hdom : Integrable (fun t : ℝ => (1 + η) * ‖M t‖ ^ 2 + (1 + η⁻¹) * ‖E t‖ ^ 2) volume :=
      (hM_int.const_mul (1 + η)).add (hE_int.const_mul (1 + η⁻¹))
    have hZ_cont : Continuous (fun t : ℝ => ‖montgomeryZeroSum S m T α t‖ ^ 2) := by
      have hc : Continuous (fun t : ℝ => montgomeryZeroSum S m T α t) := by
        unfold montgomeryZeroSum
        have hterm_cont : ∀ a : ℝ,
            Continuous (fun t : ℝ =>
              (m a : ℂ) * (2 : ℂ) * Complex.exp (Complex.I * ((α * a * Real.log T : ℝ) : ℂ)) /
                ((1 + (t - a) ^ 2 : ℝ) : ℂ)) := by
          intro a
          set c : ℂ := (m a : ℂ) * (2 : ℂ) * Complex.exp (Complex.I * ((α * a * Real.log T : ℝ) : ℂ))
          have hinv : Continuous (fun t : ℝ => (1 + (t - a) ^ 2)⁻¹) :=
            (continuous_const.add ((continuous_id.sub continuous_const).pow 2)).inv₀
              (fun t => ne_of_gt (by positivity : (0 : ℝ) < 1 + (t - a) ^ 2))
          have hc : Continuous (fun t : ℝ => c * (((1 + (t - a) ^ 2)⁻¹ : ℝ) : ℂ)) :=
            continuous_const.mul (Complex.continuous_ofReal.comp hinv)
          refine hc.congr fun t => ?_
          simp only [c, Complex.ofReal_inv, div_eq_mul_inv]
        have hsum_cont : ∀ s : Finset ℝ,
            Continuous (fun t : ℝ => ∑ γ ∈ s,
              (m γ : ℂ) * (2 : ℂ) * Complex.exp (Complex.I * ((α * γ * Real.log T : ℝ) : ℂ)) /
                ((1 + (t - γ) ^ 2 : ℝ) : ℂ)) := by
          intro s
          induction s using Finset.induction_on with
          | empty => simpa using (continuous_const : Continuous (fun _ : ℝ => (0 : ℂ)))
          | insert a u ha ih =>
            simp_rw [Finset.sum_insert ha]
            exact (hterm_cont a).add ih
        exact hsum_cont S
      exact hc.norm.pow 2
    refine hdom.mono' hZ_cont.aestronglyMeasurable (Filter.Eventually.of_forall fun t => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), hdecomp t]
    exact norm_add_sq_le_with_eta hη (M t) (E t)
  have hint_le :
      (∫ t : ℝ, ‖montgomeryZeroSum S m T α t‖ ^ 2) ≤
      (1 + η) * (∫ t : ℝ, ‖M t‖ ^ 2) + (1 + η⁻¹) * (∫ t : ℝ, ‖E t‖ ^ 2) := by
    have hdom : Integrable (fun t : ℝ => (1 + η) * ‖M t‖ ^ 2 + (1 + η⁻¹) * ‖E t‖ ^ 2) volume :=
      (hM_int.const_mul (1 + η)).add (hE_int.const_mul (1 + η⁻¹))
    calc (∫ t : ℝ, ‖montgomeryZeroSum S m T α t‖ ^ 2)
        ≤ ∫ t : ℝ, ((1 + η) * ‖M t‖ ^ 2 + (1 + η⁻¹) * ‖E t‖ ^ 2) := by
          refine integral_mono hZ_int hdom fun t => ?_
          rw [hdecomp t]
          exact norm_add_sq_le_with_eta hη (M t) (E t)
      _ = (1 + η) * (∫ t : ℝ, ‖M t‖ ^ 2) + (1 + η⁻¹) * (∫ t : ℝ, ‖E t‖ ^ 2) := by
          rw [integral_add (hM_int.const_mul _) (hE_int.const_mul _),
            integral_const_mul, integral_const_mul]
  unfold montgomeryF
  have h2pi : 0 < 2 * Real.pi := by positivity
  have hden : 0 < 2 * Real.pi * ∑ γ ∈ S, (m γ : ℝ) := by positivity
  rw [div_le_div_iff₀ hN hden]
  have : montgomeryDoubleSum S m T α * (2 * Real.pi * ∑ γ ∈ S, (m γ : ℝ)) =
      (2 * Real.pi * montgomeryDoubleSum S m T α) * ∑ γ ∈ S, (m γ : ℝ) := by ring
  rw [this, ← hl2]
  exact mul_le_mul_of_nonneg_right hint_le (le_of_lt hN)

/-- **End-to-End `riemannZeta` 2/3 Simple-Zero Theorem from L² Explicit-Formula Decomposition**:
    Connects `montgomeryDoubleSum_eq_l2_norm` + `montgomeryF_le_from_l2_decomp` +
    `montgomery_zeta_two_thirds_simple_zeros` directly on `criticalLineZeros T`. -/
theorem montgomery_zeta_two_thirds_from_l2_explicit_formula {T ε η : ℝ}
    (hT : 1 < T) (hη : 0 < η)
    (m : ℝ → ℕ) (hm : ∀ γ ∈ criticalLineZeros T, 1 ≤ m γ)
    (hN : 0 < ∑ γ ∈ criticalLineZeros T, (m γ : ℝ))
    (M E : ℝ → ℝ → ℂ)
    (hdecomp : ∀ α ∈ Set.Icc (-1 : ℝ) 1, ∀ t : ℝ,
      montgomeryZeroSum (criticalLineZeros T) m T α t = M α t + E α t)
    (hM_int : ∀ α ∈ Set.Icc (-1 : ℝ) 1, Integrable (fun t : ℝ => ‖M α t‖ ^ 2) volume)
    (hE_int : ∀ α ∈ Set.Icc (-1 : ℝ) 1, Integrable (fun t : ℝ => ‖E α t‖ ^ 2) volume)
    (hL2_bound : ∀ α ∈ Set.Icc (-1 : ℝ) 1,
      ((1 + η) * (∫ t : ℝ, ‖M α t‖ ^ 2) + (1 + η⁻¹) * (∫ t : ℝ, ‖E α t‖ ^ 2)) /
        (2 * Real.pi * ∑ γ ∈ criticalLineZeros T, (m γ : ℝ)) ≤
      T ^ (-2 * |α|) * Real.log T + |α| + ε) :
    (2 / 3 - ε) * (∑ γ ∈ criticalLineZeros T, (m γ : ℝ)) ≤
      (((criticalLineZeros T).filter (fun γ => m γ = 1)).card : ℝ) := by
  refine montgomery_zeta_two_thirds_simple_zeros hT m hm hN fun α hα => ?_
  exact le_trans
    (montgomeryF_le_from_l2_decomp (criticalLineZeros T) m T α hN hη (M α) (E α)
      (hdecomp α hα) (hM_int α hα) (hE_int α hα))
    (hL2_bound α hα)

/-! ### Part 7: Meromorphic Vertical-Line Residue Shift & Abel Partial Summation for `∑ Λ(n)^2 n` -/

private lemma intervalIntegral_finset_sum_complex {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → ℝ → ℂ) (a b : ℝ) (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    (∫ x in a..b, ∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x in a..b, f i x := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert x u hx ih =>
    simp_rw [Finset.sum_insert hx]
    have hx_int : IntervalIntegrable (f x) volume a b := hf x (Finset.mem_insert_self x u)
    have hu_int : IntervalIntegrable (fun t => ∑ i ∈ u, f i t) volume a b := by
      have : ∀ v : Finset ι, (∀ i ∈ v, IntervalIntegrable (f i) volume a b) →
          IntervalIntegrable (fun t => ∑ i ∈ v, f i t) volume a b := by
        intro v hv
        induction v using Finset.induction_on with
        | empty => simp
        | insert y w hy ihw =>
          simp_rw [Finset.sum_insert hy]
          exact (hv y (Finset.mem_insert_self y w)).add
            (ihw fun i hi => hv i (Finset.mem_insert_of_mem hi))
      exact this u (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    rw [intervalIntegral.integral_add hx_int hu_int,
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

private lemma tendsto_finset_sum_aux {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → ℝ → ℂ) (l : ι → ℂ) (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (l i))) :
    Tendsto (fun R => ∑ i ∈ s, f i R) atTop (𝓝 (∑ i ∈ s, l i)) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a u ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a u)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- Principal-value vertical-line integral of a simple pole `1 / ((a : ℂ) + (y - y₀) * I)`
    for `a ≠ 0`:
    as `R → ∞`, `∫ y in (-R)..R, ((a : ℂ) + ((y - y₀ : ℝ) : ℂ) * I)⁻¹ → (if 0 < a then π else -π)`. -/
theorem pv_vertical_inv_sub_pole {a : ℝ} (ha : a ≠ 0) (y₀ : ℝ) :
    Tendsto
      (fun R : ℝ => ∫ y in (-R)..R, (((a : ℂ) + ((y - y₀ : ℝ) : ℂ) * Complex.I)⁻¹))
      atTop
      (𝓝 ((if 0 < a then Real.pi else -Real.pi : ℝ) : ℂ)) := by
  have ha2_pos : 0 < a ^ 2 := sq_pos_of_ne_zero ha
  have hsplit_pt : ∀ y : ℝ,
      (((a : ℂ) + ((y - y₀ : ℝ) : ℂ) * Complex.I)⁻¹) =
      ((a / (a ^ 2 + (y - y₀) ^ 2) : ℝ) : ℂ) +
        ((-(y - y₀) / (a ^ 2 + (y - y₀) ^ 2) : ℝ) : ℂ) * Complex.I := by
    intro y
    apply Complex.ext
    · simp only [Complex.inv_re, Complex.normSq_apply, Complex.add_re, Complex.ofReal_re,
        Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im, mul_zero, sub_zero, add_zero,
        Complex.add_im, Complex.mul_im, mul_one, zero_add]
      ring
    · simp only [Complex.inv_im, Complex.normSq_apply, Complex.add_re, Complex.ofReal_re,
        Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im, mul_zero, sub_zero, add_zero,
        Complex.add_im, Complex.mul_im, mul_one, zero_add]
      ring
  have hre_eval : ∀ R : ℝ,
      (∫ y in (-R)..R, a / (a ^ 2 + (y - y₀) ^ 2)) =
        Real.arctan ((R - y₀) / a) - Real.arctan ((-R - y₀) / a) := by
    intro R
    have hderiv : ∀ y ∈ Set.uIcc (-R) R,
        HasDerivAt (fun x : ℝ => Real.arctan ((x - y₀) / a)) (a / (a ^ 2 + (y - y₀) ^ 2)) y := by
      intro y _
      have hlin : HasDerivAt (fun x : ℝ => (x - y₀) / a) (1 / a) y :=
        ((hasDerivAt_id' y).sub_const y₀).div_const a
      have hc := (Real.hasDerivAt_arctan ((y - y₀) / a)).comp y hlin
      have hval : 1 / (1 + ((y - y₀) / a) ^ 2) * (1 / a) = a / (a ^ 2 + (y - y₀) ^ 2) := by
        have hden : a ^ 2 + (y - y₀) ^ 2 ≠ 0 := by positivity
        field_simp [ha, hden]
      rw [hval] at hc
      exact hc
    have hint : IntervalIntegrable (fun y : ℝ => a / (a ^ 2 + (y - y₀) ^ 2)) volume (-R) R :=
      (continuous_const.div
        (continuous_const.add ((continuous_id.sub continuous_const).pow 2))
        (fun y => ne_of_gt (by positivity : (0 : ℝ) < a ^ 2 + (y - y₀) ^ 2))).intervalIntegrable _ _
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  have him_eval : ∀ R : ℝ,
      (∫ y in (-R)..R, -(y - y₀) / (a ^ 2 + (y - y₀) ^ 2)) =
        -(1 / 2) * Real.log ((a ^ 2 + (R - y₀) ^ 2) / (a ^ 2 + (-R - y₀) ^ 2)) := by
    intro R
    have hderiv : ∀ y ∈ Set.uIcc (-R) R,
        HasDerivAt (fun x : ℝ => -(1 / 2) * Real.log (a ^ 2 + (x - y₀) ^ 2))
          (-(y - y₀) / (a ^ 2 + (y - y₀) ^ 2)) y := by
      intro y _
      have hsub : HasDerivAt (fun x : ℝ => x - y₀) 1 y := (hasDerivAt_id' y).sub_const y₀
      have hsq : HasDerivAt (fun x : ℝ => (x - y₀) ^ 2) (2 * (y - y₀)) y := by
        convert hsub.pow 2 using 1; ring
      have harg : HasDerivAt (fun x : ℝ => a ^ 2 + (x - y₀) ^ 2) (2 * (y - y₀)) y :=
        hsq.const_add (a ^ 2)
      have hlog := harg.log (ne_of_gt (by positivity : (0 : ℝ) < a ^ 2 + (y - y₀) ^ 2))
      convert hlog.const_mul (-(1 / 2)) using 1
      have hden : a ^ 2 + (y - y₀) ^ 2 ≠ 0 := by positivity
      field_simp [hden]
    have hint : IntervalIntegrable (fun y : ℝ => -(y - y₀) / (a ^ 2 + (y - y₀) ^ 2)) volume (-R) R :=
      (((continuous_id.sub continuous_const).neg).div
        (continuous_const.add ((continuous_id.sub continuous_const).pow 2))
        (fun y => ne_of_gt (by positivity : (0 : ℝ) < a ^ 2 + (y - y₀) ^ 2))).intervalIntegrable _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have hp1 : a ^ 2 + (R - y₀) ^ 2 ≠ 0 := by positivity
    have hp2 : a ^ 2 + (-R - y₀) ^ 2 ≠ 0 := by positivity
    rw [Real.log_div hp1 hp2]
    ring
  have hfull_eval : ∀ R : ℝ,
      (∫ y in (-R)..R, (((a : ℂ) + ((y - y₀ : ℝ) : ℂ) * Complex.I)⁻¹)) =
      ((Real.arctan ((R - y₀) / a) - Real.arctan ((-R - y₀) / a) : ℝ) : ℂ) +
        ((-(1 / 2) * Real.log ((a ^ 2 + (R - y₀) ^ 2) / (a ^ 2 + (-R - y₀) ^ 2)) : ℝ) : ℂ) *
          Complex.I := by
    intro R
    simp_rw [hsplit_pt]
    have hre_int : IntervalIntegrable (fun y : ℝ => a / (a ^ 2 + (y - y₀) ^ 2)) volume (-R) R :=
      (continuous_const.div
        (continuous_const.add ((continuous_id.sub continuous_const).pow 2))
        (fun y => ne_of_gt (by positivity : (0 : ℝ) < a ^ 2 + (y - y₀) ^ 2))).intervalIntegrable _ _
    have him_int : IntervalIntegrable (fun y : ℝ => -(y - y₀) / (a ^ 2 + (y - y₀) ^ 2)) volume (-R) R :=
      (((continuous_id.sub continuous_const).neg).div
        (continuous_const.add ((continuous_id.sub continuous_const).pow 2))
        (fun y => ne_of_gt (by positivity : (0 : ℝ) < a ^ 2 + (y - y₀) ^ 2))).intervalIntegrable _ _
    have h1 : IntervalIntegrable (fun y : ℝ => ((a / (a ^ 2 + (y - y₀) ^ 2) : ℝ) : ℂ)) volume (-R) R :=
      (Complex.continuous_ofReal.comp (continuous_const.div
        (continuous_const.add ((continuous_id.sub continuous_const).pow 2))
        (fun y => ne_of_gt (by positivity : (0 : ℝ) < a ^ 2 + (y - y₀) ^ 2)))).intervalIntegrable _ _
    have h2 : IntervalIntegrable (fun y : ℝ => ((-(y - y₀) / (a ^ 2 + (y - y₀) ^ 2) : ℝ) : ℂ) * Complex.I) volume (-R) R :=
      ((Complex.continuous_ofReal.comp (((continuous_id.sub continuous_const).neg).div
        (continuous_const.add ((continuous_id.sub continuous_const).pow 2))
        (fun y => ne_of_gt (by positivity : (0 : ℝ) < a ^ 2 + (y - y₀) ^ 2)))).mul
          continuous_const).intervalIntegrable _ _
    rw [intervalIntegral.integral_add h1 h2, intervalIntegral.integral_mul_const]
    have hre_c : (∫ y in (-R)..R, ((a / (a ^ 2 + (y - y₀) ^ 2) : ℝ) : ℂ)) =
        ((∫ y in (-R)..R, a / (a ^ 2 + (y - y₀) ^ 2) : ℝ) : ℂ) :=
      Complex.ofRealCLM.intervalIntegral_comp_comm hre_int
    have him_c : (∫ y in (-R)..R, ((-(y - y₀) / (a ^ 2 + (y - y₀) ^ 2) : ℝ) : ℂ)) =
        ((∫ y in (-R)..R, -(y - y₀) / (a ^ 2 + (y - y₀) ^ 2) : ℝ) : ℂ) :=
      Complex.ofRealCLM.intervalIntegral_comp_comm him_int
    rw [hre_c, him_c, hre_eval R, him_eval R]
  simp_rw [hfull_eval]
  have hratio : Tendsto (fun R : ℝ => (a ^ 2 + (R - y₀) ^ 2) / (a ^ 2 + (-R - y₀) ^ 2)) atTop (𝓝 1) := by
    have hinv : Tendsto (fun R : ℝ => R⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
    have hsqinv : Tendsto (fun R : ℝ => (R ^ 2)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (by norm_num : 2 ≠ 0))
    have h1 : Tendsto (fun R : ℝ => a ^ 2 * (R ^ 2)⁻¹ + (1 - y₀ * R⁻¹) ^ 2) atTop (𝓝 1) := by
      have ha_term : Tendsto (fun R : ℝ => a ^ 2 * (R ^ 2)⁻¹) atTop (𝓝 0) := by
        simpa using hsqinv.const_mul (a ^ 2)
      have hlin : Tendsto (fun R : ℝ => 1 - y₀ * R⁻¹) atTop (𝓝 1) := by
        simpa using tendsto_const_nhds.sub (hinv.const_mul y₀)
      simpa using ha_term.add (hlin.pow 2)
    have h2 : Tendsto (fun R : ℝ => a ^ 2 * (R ^ 2)⁻¹ + (-1 - y₀ * R⁻¹) ^ 2) atTop (𝓝 1) := by
      have ha_term : Tendsto (fun R : ℝ => a ^ 2 * (R ^ 2)⁻¹) atTop (𝓝 0) := by
        simpa using hsqinv.const_mul (a ^ 2)
      have hlin : Tendsto (fun R : ℝ => -1 - y₀ * R⁻¹) atTop (𝓝 (-1)) := by
        simpa using tendsto_const_nhds.sub (hinv.const_mul y₀)
      simpa using ha_term.add (hlin.pow 2)
    have hdiv : Tendsto (fun R : ℝ =>
        (a ^ 2 * (R ^ 2)⁻¹ + (1 - y₀ * R⁻¹) ^ 2) / (a ^ 2 * (R ^ 2)⁻¹ + (-1 - y₀ * R⁻¹) ^ 2)) atTop (𝓝 1) := by
      have h : Tendsto (fun R : ℝ =>
          (a ^ 2 * (R ^ 2)⁻¹ + (1 - y₀ * R⁻¹) ^ 2) / (a ^ 2 * (R ^ 2)⁻¹ + (-1 - y₀ * R⁻¹) ^ 2)) atTop (𝓝 (1 / 1)) :=
        h1.div h2 (by norm_num)
      rwa [div_one] at h
    refine hdiv.congr' (Filter.eventually_atTop.mpr ⟨1, fun R hR => ?_⟩)
    have hR0 : R ≠ 0 := by linarith
    field_simp [hR0]
  have him_lim : Tendsto
      (fun R : ℝ => -(1 / 2) * Real.log ((a ^ 2 + (R - y₀) ^ 2) / (a ^ 2 + (-R - y₀) ^ 2)))
      atTop (𝓝 0) := by
    have hlog : Tendsto (fun R : ℝ => Real.log ((a ^ 2 + (R - y₀) ^ 2) / (a ^ 2 + (-R - y₀) ^ 2)))
        atTop (𝓝 0) := by
      have h := (Real.continuousAt_log (by norm_num : (1 : ℝ) ≠ 0)).tendsto.comp hratio
      rwa [Real.log_one] at h
    have hm := hlog.const_mul (-(1 / 2 : ℝ))
    rwa [mul_zero] at hm
  have hre_lim : Tendsto
      (fun R : ℝ => Real.arctan ((R - y₀) / a) - Real.arctan ((-R - y₀) / a))
      atTop (𝓝 (if 0 < a then Real.pi else -Real.pi)) := by
    by_cases hpos : 0 < a
    · simp only [hpos, ite_true]
      have h1 : Tendsto (fun R : ℝ => (R - y₀) / a) atTop atTop :=
        (tendsto_id.atTop_add tendsto_const_nhds).atTop_div_const hpos
      have h2 : Tendsto (fun R : ℝ => (-R - y₀) / a) atTop atBot :=
        ((tendsto_neg_atTop_atBot : Tendsto (fun R : ℝ => -R) atTop atBot).atBot_add
          tendsto_const_nhds).atBot_div_const hpos
      have ha1 : Tendsto (fun R : ℝ => Real.arctan ((R - y₀) / a)) atTop (𝓝 (Real.pi / 2)) :=
        (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp h1
      have ha2 : Tendsto (fun R : ℝ => Real.arctan ((-R - y₀) / a)) atTop (𝓝 (-(Real.pi / 2))) :=
        (Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).comp h2
      have hsub := ha1.sub ha2
      have hval : Real.pi / 2 - -(Real.pi / 2) = Real.pi := by ring
      rwa [hval] at hsub
    · simp only [hpos, ite_false]
      have hneg : a < 0 := lt_of_le_of_ne (le_of_not_gt hpos) ha
      have hna : 0 < -a := neg_pos.mpr hneg
      have h1 : Tendsto (fun R : ℝ => (R - y₀) / a) atTop atBot := by
        have hpos1 : Tendsto (fun R : ℝ => (R - y₀) / (-a)) atTop atTop :=
          (tendsto_id.atTop_add tendsto_const_nhds).atTop_div_const hna
        exact (tendsto_neg_atTop_atBot.comp hpos1).congr fun R => by
          dsimp only [Function.comp_apply]; rw [div_neg, neg_neg]
      have h2 : Tendsto (fun R : ℝ => (-R - y₀) / a) atTop atTop := by
        have hpos2 : Tendsto (fun R : ℝ => (R + y₀) / (-a)) atTop atTop :=
          (tendsto_id.atTop_add tendsto_const_nhds).atTop_div_const hna
        exact hpos2.congr fun R => by field_simp [ha]; ring
      have ha1 : Tendsto (fun R : ℝ => Real.arctan ((R - y₀) / a)) atTop (𝓝 (-(Real.pi / 2))) :=
        (Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).comp h1
      have ha2 : Tendsto (fun R : ℝ => Real.arctan ((-R - y₀) / a)) atTop (𝓝 (Real.pi / 2)) :=
        (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp h2
      have hsub := ha1.sub ha2
      have hval : -(Real.pi / 2) - Real.pi / 2 = -Real.pi := by ring
      rwa [hval] at hsub
  have h1c := (Complex.continuous_ofReal.tendsto _).comp hre_lim
  have h2c := ((Complex.continuous_ofReal.tendsto _).comp him_lim).mul_const Complex.I
  simpa using h1c.add h2c

/-- Horizontal segment integral of a simple pole `1 / ((x ± i R) - s₀)` vanishes as `R → ∞`. -/
lemma horiz_inv_sub_pole_tendsto_zero (σ₁ σ₂ : ℝ) (s₀ : ℂ) (sgn : ℝ) (hsgn : |sgn| = 1) :
    Tendsto
      (fun R : ℝ => ∫ x in σ₁..σ₂, (((x : ℂ) + ((sgn * R : ℝ) : ℂ) * Complex.I) - s₀)⁻¹)
      atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hbound_lim : Tendsto (fun R : ℝ => |σ₂ - σ₁| / (R - |s₀.im|)) atTop (𝓝 0) := by
    have hden : Tendsto (fun R : ℝ => R - |s₀.im|) atTop atTop :=
      tendsto_id.atTop_add tendsto_const_nhds
    exact tendsto_const_nhds.div_atTop hden
  refine squeeze_zero' (Filter.Eventually.of_forall fun R => norm_nonneg _) ?_ hbound_lim
  filter_upwards [Filter.eventually_gt_atTop (|s₀.im|)] with R hR
  have hRpos : 0 < R - |s₀.im| := sub_pos.mpr hR
  have hR0 : 0 ≤ R := le_trans (abs_nonneg _) (le_of_lt hR)
  have hpt : ∀ x ∈ Set.uIoc σ₁ σ₂,
      ‖(((x : ℂ) + ((sgn * R : ℝ) : ℂ) * Complex.I) - s₀)⁻¹‖ ≤ (R - |s₀.im|)⁻¹ := by
    intro x _
    rw [norm_inv]
    have him : R - |s₀.im| ≤ ‖((x : ℂ) + ((sgn * R : ℝ) : ℂ) * Complex.I) - s₀‖ := by
      have h1 : |(((x : ℂ) + ((sgn * R : ℝ) : ℂ) * Complex.I) - s₀).im| ≤
          ‖((x : ℂ) + ((sgn * R : ℝ) : ℂ) * Complex.I) - s₀‖ := Complex.abs_im_le_norm _
      have h2 : (((x : ℂ) + ((sgn * R : ℝ) : ℂ) * Complex.I) - s₀).im = sgn * R - s₀.im := by simp
      rw [h2] at h1
      have h3 : |sgn * R| - |s₀.im| ≤ |sgn * R - s₀.im| := abs_sub_abs_le_abs_sub _ _
      rw [abs_mul, hsgn, one_mul, abs_of_nonneg hR0] at h3
      linarith
    exact inv_anti₀ hRpos him
  have hnorm_le := intervalIntegral.norm_integral_le_of_norm_le_const hpt
  simpa [div_eq_mul_inv, mul_comm] using hnorm_le

/-- **Vertical-Line Meromorphic Residue Shift Theorem** (for any finite set of simple poles `P`
    strictly inside the vertical strip `σ₁ < Re(s₀) < σ₂`):
    If `f(s) - ∑ s₀ ∈ P, r s₀ / (s - s₀)` is holomorphic on `σ₁ ≤ Re(s) ≤ σ₂`, `f` is integrable
    along `Re(s) = σ₁` and `Re(s) = σ₂`, and the horizontal boundary integrals of `f` vanish as
    `R → ∞`, then
      `∫ y : ℝ, f (σ₂ + i y) - ∫ y : ℝ, f (σ₁ + i y) = (2 * π : ℂ) * ∑ s₀ ∈ P, r s₀`. -/
theorem vertical_contour_shift_finite_poles {f : ℂ → ℂ} {σ₁ σ₂ : ℝ} (hσ : σ₁ ≤ σ₂)
    (P : Finset ℂ) (r : ℂ → ℂ)
    (hP : ∀ s₀ ∈ P, σ₁ < s₀.re ∧ s₀.re < σ₂)
    (hdiff : DifferentiableOn ℂ (fun s => f s - ∑ s₀ ∈ P, r s₀ / (s - s₀))
      {s : ℂ | σ₁ ≤ s.re ∧ s.re ≤ σ₂})
    (hint₁ : Integrable (fun y : ℝ => f ((σ₁ : ℂ) + (y : ℂ) * Complex.I)) volume)
    (hint₂ : Integrable (fun y : ℝ => f ((σ₂ : ℂ) + (y : ℂ) * Complex.I)) volume)
    (htop : Tendsto (fun R : ℝ => ∫ x in σ₁..σ₂, f ((x : ℂ) + (R : ℂ) * Complex.I)) atTop (𝓝 0))
    (hbot : Tendsto (fun R : ℝ => ∫ x in σ₁..σ₂, f ((x : ℂ) + ((-R : ℝ) : ℂ) * Complex.I)) atTop (𝓝 0)) :
    (∫ y : ℝ, f ((σ₂ : ℂ) + (y : ℂ) * Complex.I)) -
      (∫ y : ℝ, f ((σ₁ : ℂ) + (y : ℂ) * Complex.I)) =
      ((2 * Real.pi : ℝ) : ℂ) * ∑ s₀ ∈ P, r s₀ := by
  let g : ℂ → ℂ := fun s => f s - ∑ s₀ ∈ P, r s₀ / (s - s₀)
  set M : ℝ := ∑ s₀ ∈ P, |s₀.im|
  have hrect_g : ∀ R : ℝ,
      (∫ x in σ₁..σ₂, g ((x : ℂ) + ((-R : ℝ) : ℂ) * Complex.I)) -
      (∫ x in σ₁..σ₂, g ((x : ℂ) + (R : ℂ) * Complex.I)) +
      Complex.I * (∫ y in (-R)..R, g ((σ₂ : ℂ) + (y : ℂ) * Complex.I)) -
      Complex.I * (∫ y in (-R)..R, g ((σ₁ : ℂ) + (y : ℂ) * Complex.I)) = 0 := by
    intro R
    set z : ℂ := (σ₁ : ℂ) + ((-R : ℝ) : ℂ) * Complex.I
    set w : ℂ := (σ₂ : ℂ) + (R : ℂ) * Complex.I
    have hz_re : z.re = σ₁ := by simp [z]
    have hz_im : z.im = -R := by simp [z]
    have hw_re : w.re = σ₂ := by simp [w]
    have hw_im : w.im = R := by simp [w]
    have hsub : Set.uIcc z.re w.re ×ℂ Set.uIcc z.im w.im ⊆ {s : ℂ | σ₁ ≤ s.re ∧ s.re ≤ σ₂} := by
      intro s hs
      have hre := hs.1
      rw [hz_re, hw_re, Set.uIcc_of_le hσ] at hre
      exact hre
    have hcauchy := Complex.integral_boundary_rect_eq_zero_of_differentiableOn g z w (hdiff.mono hsub)
    simpa only [hz_re, hz_im, hw_re, hw_im, smul_eq_mul] using hcauchy
  -- Helper for horizontal boundary integrals of g (sgn = ±1)
  have hhoriz_g : ∀ (sgn : ℝ), |sgn| = 1 →
      Tendsto (fun R : ℝ => ∫ x in σ₁..σ₂, f ((x : ℂ) + ((sgn * R : ℝ) : ℂ) * Complex.I)) atTop (𝓝 0) →
      Tendsto (fun R : ℝ => ∫ x in σ₁..σ₂, g ((x : ℂ) + ((sgn * R : ℝ) : ℂ) * Complex.I)) atTop (𝓝 0) := by
    intro sgn hsgn hf_lim
    have hpoles : Tendsto
        (fun R : ℝ => ∑ s₀ ∈ P, r s₀ * ∫ x in σ₁..σ₂, (((x : ℂ) + ((sgn * R : ℝ) : ℂ) * Complex.I) - s₀)⁻¹)
        atTop (𝓝 0) := by
      have hsum := tendsto_finset_sum_aux P _ _ fun s₀ _ =>
        (horiz_inv_sub_pole_tendsto_zero σ₁ σ₂ s₀ sgn hsgn).const_mul (r s₀)
      simpa using hsum
    have hsub : Tendsto
        (fun R : ℝ => (∫ x in σ₁..σ₂, f ((x : ℂ) + ((sgn * R : ℝ) : ℂ) * Complex.I)) -
          ∑ s₀ ∈ P, r s₀ * ∫ x in σ₁..σ₂, (((x : ℂ) + ((sgn * R : ℝ) : ℂ) * Complex.I) - s₀)⁻¹)
        atTop (𝓝 0) := by
      simpa using hf_lim.sub hpoles
    refine hsub.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop M] with R hR
    have hR0 : 0 ≤ R := le_trans (Finset.sum_nonneg fun _ _ => abs_nonneg _) (le_of_lt hR)
    have hpole_int : ∀ s₀ ∈ P,
        IntervalIntegrable (fun x : ℝ => r s₀ / (((x : ℂ) + ((sgn * R : ℝ) : ℂ) * Complex.I) - s₀))
          volume σ₁ σ₂ := by
      intro s₀ hs₀
      have hle : |s₀.im| ≤ M := Finset.single_le_sum (f := fun s : ℂ => |s.im|) (fun _ _ => abs_nonneg _) hs₀
      have hne : ∀ x : ℝ, ((x : ℂ) + ((sgn * R : ℝ) : ℂ) * Complex.I) - s₀ ≠ 0 := by
        intro x h
        have him := congrArg Complex.im h
        simp only [Complex.sub_im, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
          Complex.I_im, Complex.I_re, Complex.ofReal_re, mul_one, mul_zero, add_zero, zero_add,
          Complex.zero_im] at him
        have h1 : |sgn * R| = |s₀.im| := by
          have : sgn * R = s₀.im := by linarith
          rw [this]
        rw [abs_mul, hsgn, one_mul, abs_of_nonneg hR0] at h1
        linarith
      have hden_cont : Continuous (fun x : ℝ => ((x : ℂ) + ((sgn * R : ℝ) : ℂ) * Complex.I) - s₀) :=
        (Complex.continuous_ofReal.add continuous_const).sub continuous_const
      have hcont : Continuous (fun x : ℝ => r s₀ / (((x : ℂ) + ((sgn * R : ℝ) : ℂ) * Complex.I) - s₀)) := by
        have hm : Continuous (fun x : ℝ => r s₀ * (((x : ℂ) + ((sgn * R : ℝ) : ℂ) * Complex.I) - s₀)⁻¹) :=
          continuous_const.mul (hden_cont.inv₀ hne)
        exact hm.congr fun x => (div_eq_mul_inv _ _).symm
      exact hcont.intervalIntegrable _ _
    have hsum_int : IntervalIntegrable
        (fun x : ℝ => ∑ s₀ ∈ P, r s₀ / (((x : ℂ) + ((sgn * R : ℝ) : ℂ) * Complex.I) - s₀)) volume σ₁ σ₂ := by
      have : ∀ s : Finset ℂ, (∀ s₀ ∈ s, IntervalIntegrable
          (fun x : ℝ => r s₀ / (((x : ℂ) + ((sgn * R : ℝ) : ℂ) * Complex.I) - s₀)) volume σ₁ σ₂) →
          IntervalIntegrable (fun x : ℝ => ∑ s₀ ∈ s, r s₀ / (((x : ℂ) + ((sgn * R : ℝ) : ℂ) * Complex.I) - s₀))
            volume σ₁ σ₂ := by
        intro s hs
        induction s using Finset.induction_on with
        | empty => simp
        | insert a u ha ih =>
          simp_rw [Finset.sum_insert ha]
          exact (hs a (Finset.mem_insert_self a u)).add
            (ih fun b hb => hs b (Finset.mem_insert_of_mem hb))
      exact this P hpole_int
    have hg_int : IntervalIntegrable
        (fun x : ℝ => g ((x : ℂ) + ((sgn * R : ℝ) : ℂ) * Complex.I)) volume σ₁ σ₂ := by
      have hcont_g : ContinuousOn (fun x : ℝ => g ((x : ℂ) + ((sgn * R : ℝ) : ℂ) * Complex.I)) (Set.uIcc σ₁ σ₂) := by
        have hmap : Set.MapsTo (fun x : ℝ => (x : ℂ) + ((sgn * R : ℝ) : ℂ) * Complex.I)
            (Set.uIcc σ₁ σ₂) {s : ℂ | σ₁ ≤ s.re ∧ s.re ≤ σ₂} := by
          intro x hx
          rw [Set.uIcc_of_le hσ] at hx
          simpa using hx
        exact hdiff.continuousOn.comp
          (Complex.continuous_ofReal.add continuous_const).continuousOn hmap
      exact hcont_g.intervalIntegrable
    have hf_int : IntervalIntegrable
        (fun x : ℝ => f ((x : ℂ) + ((sgn * R : ℝ) : ℂ) * Complex.I)) volume σ₁ σ₂ := by
      have heq : (fun x : ℝ => f ((x : ℂ) + ((sgn * R : ℝ) : ℂ) * Complex.I)) =
          fun x : ℝ => g ((x : ℂ) + ((sgn * R : ℝ) : ℂ) * Complex.I) +
            ∑ s₀ ∈ P, r s₀ / (((x : ℂ) + ((sgn * R : ℝ) : ℂ) * Complex.I) - s₀) := by
        ext x; simp [g]
      rw [heq]
      exact hg_int.add hsum_int
    have hsplit_g :
        (∫ x in σ₁..σ₂, g ((x : ℂ) + ((sgn * R : ℝ) : ℂ) * Complex.I)) =
        (∫ x in σ₁..σ₂, f ((x : ℂ) + ((sgn * R : ℝ) : ℂ) * Complex.I)) -
          ∫ x in σ₁..σ₂, ∑ s₀ ∈ P, r s₀ / (((x : ℂ) + ((sgn * R : ℝ) : ℂ) * Complex.I) - s₀) :=
      intervalIntegral.integral_sub hf_int hsum_int
    rw [hsplit_g, intervalIntegral_finset_sum_complex P _ σ₁ σ₂ hpole_int]
    congr 1
    refine Finset.sum_congr rfl fun s₀ _ => ?_
    simp_rw [div_eq_mul_inv]
    rw [intervalIntegral.integral_const_mul]
  have htop_g : Tendsto (fun R : ℝ => ∫ x in σ₁..σ₂, g ((x : ℂ) + (R : ℂ) * Complex.I)) atTop (𝓝 0) := by
    have h := hhoriz_g 1 (by norm_num) (by simpa using htop)
    simpa using h
  have hbot_g : Tendsto (fun R : ℝ => ∫ x in σ₁..σ₂, g ((x : ℂ) + ((-R : ℝ) : ℂ) * Complex.I)) atTop (𝓝 0) := by
    have h := hhoriz_g (-1) (by norm_num) (by simpa using hbot)
    simpa using h
  -- Vertical limits of g along Re(s) = σ₂ and Re(s) = σ₁
  have hvert_g : ∀ (σ : ℝ) (hσ_ne : ∀ s₀ ∈ P, σ ≠ s₀.re)
      (hσ_sign : ∀ s₀ ∈ P, (if 0 < σ - s₀.re then Real.pi else -Real.pi) =
        if σ = σ₂ then Real.pi else -Real.pi)
      (hint_f : Integrable (fun y : ℝ => f ((σ : ℂ) + (y : ℂ) * Complex.I)) volume),
      Tendsto (fun R : ℝ => ∫ y in (-R)..R, g ((σ : ℂ) + (y : ℂ) * Complex.I)) atTop
        (𝓝 ((∫ y : ℝ, f ((σ : ℂ) + (y : ℂ) * Complex.I)) -
          ((if σ = σ₂ then Real.pi else -Real.pi : ℝ) : ℂ) * ∑ s₀ ∈ P, r s₀)) := by
    intro σ hσ_ne hσ_sign hint_f
    have hv_f : Tendsto (fun R : ℝ => ∫ y in (-R)..R, f ((σ : ℂ) + (y : ℂ) * Complex.I))
        atTop (𝓝 (∫ y : ℝ, f ((σ : ℂ) + (y : ℂ) * Complex.I))) :=
      intervalIntegral_tendsto_integral hint_f tendsto_neg_atTop_atBot tendsto_id
    have hv_poles : Tendsto
        (fun R : ℝ => ∑ s₀ ∈ P, r s₀ * ∫ y in (-R)..R, (((σ : ℂ) + (y : ℂ) * Complex.I) - s₀)⁻¹)
        atTop (𝓝 (((if σ = σ₂ then Real.pi else -Real.pi : ℝ) : ℂ) * ∑ s₀ ∈ P, r s₀)) := by
      have hterm : ∀ s₀ ∈ P,
          Tendsto (fun R : ℝ => r s₀ * ∫ y in (-R)..R, (((σ : ℂ) + (y : ℂ) * Complex.I) - s₀)⁻¹)
            atTop (𝓝 (r s₀ * ((if σ = σ₂ then Real.pi else -Real.pi : ℝ) : ℂ))) := by
        intro s₀ hs₀
        have ha : σ - s₀.re ≠ 0 := sub_ne_zero.mpr (hσ_ne s₀ hs₀)
        have hpv := (pv_vertical_inv_sub_pole ha s₀.im).const_mul (r s₀)
        rw [hσ_sign s₀ hs₀] at hpv
        refine hpv.congr fun R => ?_
        congr 1; congr 1; ext y; congr 1
        apply Complex.ext <;> simp
      have hsum := tendsto_finset_sum_aux P _ _ hterm
      rw [← Finset.sum_mul] at hsum; rwa [mul_comm] at hsum
    refine (hv_f.sub hv_poles).congr fun R => ?_
    have hpole_int : ∀ s₀ ∈ P,
        IntervalIntegrable (fun y : ℝ => r s₀ / (((σ : ℂ) + (y : ℂ) * Complex.I) - s₀)) volume (-R) R := by
      intro s₀ hs₀
      have hne : ∀ y : ℝ, ((σ : ℂ) + (y : ℂ) * Complex.I) - s₀ ≠ 0 := by
        intro y h
        have hre := congrArg Complex.re h
        simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
          Complex.I_re, Complex.I_im, Complex.ofReal_im, mul_zero, Complex.zero_re] at hre
        exact hσ_ne s₀ hs₀ (by linarith)
      have hden_cont : Continuous (fun y : ℝ => ((σ : ℂ) + (y : ℂ) * Complex.I) - s₀) :=
        (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).sub continuous_const
      have hcont : Continuous (fun y : ℝ => r s₀ / (((σ : ℂ) + (y : ℂ) * Complex.I) - s₀)) := by
        have hm : Continuous (fun y : ℝ => r s₀ * (((σ : ℂ) + (y : ℂ) * Complex.I) - s₀)⁻¹) :=
          continuous_const.mul (hden_cont.inv₀ hne)
        exact hm.congr fun y => (div_eq_mul_inv _ _).symm
      exact hcont.intervalIntegrable _ _
    have hsum_int : IntervalIntegrable
        (fun y : ℝ => ∑ s₀ ∈ P, r s₀ / (((σ : ℂ) + (y : ℂ) * Complex.I) - s₀)) volume (-R) R := by
      have : ∀ s : Finset ℂ, (∀ s₀ ∈ s, IntervalIntegrable
          (fun y : ℝ => r s₀ / (((σ : ℂ) + (y : ℂ) * Complex.I) - s₀)) volume (-R) R) →
          IntervalIntegrable (fun y : ℝ => ∑ s₀ ∈ s, r s₀ / (((σ : ℂ) + (y : ℂ) * Complex.I) - s₀))
            volume (-R) R := by
        intro s hs
        induction s using Finset.induction_on with
        | empty => simp
        | insert a u ha ih =>
          simp_rw [Finset.sum_insert ha]
          exact (hs a (Finset.mem_insert_self a u)).add
            (ih fun b hb => hs b (Finset.mem_insert_of_mem hb))
      exact this P hpole_int
    have hf_int : IntervalIntegrable (fun y : ℝ => f ((σ : ℂ) + (y : ℂ) * Complex.I)) volume (-R) R :=
      hint_f.intervalIntegrable
    have hsplit : (∫ y in (-R)..R, g ((σ : ℂ) + (y : ℂ) * Complex.I)) =
        (∫ y in (-R)..R, f ((σ : ℂ) + (y : ℂ) * Complex.I)) -
          ∫ y in (-R)..R, ∑ s₀ ∈ P, r s₀ / (((σ : ℂ) + (y : ℂ) * Complex.I) - s₀) :=
      intervalIntegral.integral_sub hf_int hsum_int
    rw [hsplit, intervalIntegral_finset_sum_complex P _ (-R) R hpole_int]
    congr 1
    refine Finset.sum_congr rfl fun s₀ _ => ?_
    simp_rw [div_eq_mul_inv]
    rw [intervalIntegral.integral_const_mul]
  have hv₂_g : Tendsto (fun R : ℝ => ∫ y in (-R)..R, g ((σ₂ : ℂ) + (y : ℂ) * Complex.I)) atTop
      (𝓝 ((∫ y : ℝ, f ((σ₂ : ℂ) + (y : ℂ) * Complex.I)) - (Real.pi : ℂ) * ∑ s₀ ∈ P, r s₀)) := by
    have h := hvert_g σ₂
      (fun s₀ hs₀ => ne_of_gt (hP s₀ hs₀).2)
      (fun s₀ hs₀ => by simp [sub_pos.mpr (hP s₀ hs₀).2])
      hint₂
    simpa using h
  have hv₁_g : Tendsto (fun R : ℝ => ∫ y in (-R)..R, g ((σ₁ : ℂ) + (y : ℂ) * Complex.I)) atTop
      (𝓝 ((∫ y : ℝ, f ((σ₁ : ℂ) + (y : ℂ) * Complex.I)) - (-Real.pi : ℂ) * ∑ s₀ ∈ P, r s₀)) := by
    by_cases h12 : σ₁ = σ₂
    · have hPempty : P = ∅ := by
        by_contra hne
        obtain ⟨s₀, hs₀⟩ := Finset.nonempty_iff_ne_empty.mpr hne
        have := hP s₀ hs₀
        linarith
      subst hPempty
      have hv := intervalIntegral_tendsto_integral hint₁ tendsto_neg_atTop_atBot tendsto_id
      simpa [g] using hv
    · have h := hvert_g σ₁
        (fun s₀ hs₀ => ne_of_lt (hP s₀ hs₀).1)
        (fun s₀ hs₀ => by
          have hneg : ¬ (0 < σ₁ - s₀.re) := by linarith [(hP s₀ hs₀).1]
          simp [hneg, h12])
        hint₁
      simpa [h12] using h
  have hlim := ((hbot_g.sub htop_g).add (hv₂_g.const_mul Complex.I)).sub (hv₁_g.const_mul Complex.I)
  have hzero : Tendsto
      (fun R : ℝ =>
        (∫ x in σ₁..σ₂, g ((x : ℂ) + ((-R : ℝ) : ℂ) * Complex.I)) -
        (∫ x in σ₁..σ₂, g ((x : ℂ) + (R : ℂ) * Complex.I)) +
        Complex.I * (∫ y in (-R)..R, g ((σ₂ : ℂ) + (y : ℂ) * Complex.I)) -
        Complex.I * (∫ y in (-R)..R, g ((σ₁ : ℂ) + (y : ℂ) * Complex.I)))
      atTop (𝓝 0) := by
    simp_rw [hrect_g]
    exact tendsto_const_nhds
  have heq := tendsto_nhds_unique hlim hzero
  simp only [sub_self, zero_add] at heq
  have hfactor :
      Complex.I * (((∫ y : ℝ, f ((σ₂ : ℂ) + (y : ℂ) * Complex.I)) -
          (∫ y : ℝ, f ((σ₁ : ℂ) + (y : ℂ) * Complex.I))) -
          ((2 * Real.pi : ℝ) : ℂ) * ∑ s₀ ∈ P, r s₀) = 0 := by
    push_cast
    linear_combination heq
  have hsub0 := (mul_eq_zero.mp hfactor).resolve_left Complex.I_ne_zero
  exact sub_eq_zero.mp hsub0

/-- Exact Abel partial-summation identity on `Finset.Icc 1 N`:
    `∑ n ∈ Icc 1 N, a n * b n = (∑ n ∈ Icc 1 N, a n) * b N - ∑ k ∈ Icc 1 (N - 1), (∑ n ∈ Icc 1 k, a n) * (b (k + 1) - b k)`. -/
theorem abel_summation_Icc (a b : ℕ → ℝ) {N : ℕ} (hN : 1 ≤ N) :
    (∑ n ∈ Finset.Icc 1 N, a n * b n) =
      (∑ n ∈ Finset.Icc 1 N, a n) * b N -
        ∑ k ∈ Finset.Icc 1 (N - 1), (∑ n ∈ Finset.Icc 1 k, a n) * (b (k + 1) - b k) := by
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    have hm1 : m + 1 - 1 = m := Nat.add_sub_cancel m 1
    have hIcc_succ : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnotmem : m + 1 ∉ Finset.Icc 1 m := by simp
    have hIcc_m : Finset.Icc 1 m = insert m (Finset.Icc 1 (m - 1)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnotmem_m : m ∉ Finset.Icc 1 (m - 1) := by
      simp only [Finset.mem_Icc]; omega
    have htail :
        (∑ k ∈ Finset.Icc 1 m, (∑ n ∈ Finset.Icc 1 k, a n) * (b (k + 1) - b k)) =
        (∑ n ∈ Finset.Icc 1 m, a n) * (b (m + 1) - b m) +
          ∑ k ∈ Finset.Icc 1 (m - 1), (∑ n ∈ Finset.Icc 1 k, a n) * (b (k + 1) - b k) := by
      conv_lhs => rw [hIcc_m, Finset.sum_insert hnotmem_m]
    rw [hm1, hIcc_succ, Finset.sum_insert hnotmem, Finset.sum_insert hnotmem, ih, htail]
    ring

/-- Exact Abel summation for the von Mangoldt weighted diagonal sum:
    for all `N ≥ 1`,
      `∑ n ∈ Icc 1 N, Λ(n)^2 * n = N * ∑ n ∈ Icc 1 N, Λ(n)^2 - ∑ k ∈ Icc 1 (N - 1), ∑ n ∈ Icc 1 k, Λ(n)^2`. -/
theorem vonMangoldt_sq_weighted_sum_abel {N : ℕ} (hN : 1 ≤ N) :
    (∑ n ∈ Finset.Icc 1 N, (ArithmeticFunction.vonMangoldt n) ^ 2 * (n : ℝ)) =
      (N : ℝ) * (∑ n ∈ Finset.Icc 1 N, (ArithmeticFunction.vonMangoldt n) ^ 2) -
        ∑ k ∈ Finset.Icc 1 (N - 1), ∑ n ∈ Finset.Icc 1 k, (ArithmeticFunction.vonMangoldt n) ^ 2 := by
  have hab := abel_summation_Icc (fun n => (ArithmeticFunction.vonMangoldt n) ^ 2) (fun n => (n : ℝ)) hN
  rw [hab]
  congr 1
  · ring
  · refine Finset.sum_congr rfl fun k _ => ?_
    push_cast
    ring

/-- Deriving the `(1/2) * α * log T` diagonal bound in `vonMangoldt_normalized_mean_value_le`
    directly from `vonMangoldt_sq_weighted_sum_abel` and the PNT asymptotics of
    `ψ₂(k) = ∑_{n≤k} Λ(n)^2`. -/
theorem vonMangoldt_pnt_diagonal_from_abel {T α x δ C : ℝ} (hT : 1 < T)
    (hδ : 0 ≤ δ) {N : ℕ} (hN : 1 ≤ N) (hx : 0 < x) (hNx : (N : ℝ) ≤ x) (hNT : (N : ℝ) ≤ T ^ α)
    (hψ₂_top : (∑ n ∈ Finset.Icc 1 N, (ArithmeticFunction.vonMangoldt n) ^ 2) ≤
      (1 + δ) * (N : ℝ) * Real.log (N : ℝ))
    (hψ₂_avg : (1 - δ) / 2 * (N : ℝ) ^ 2 * Real.log (N : ℝ) - C * (N : ℝ) ^ 2 ≤
      ∑ k ∈ Finset.Icc 1 (N - 1), ∑ n ∈ Finset.Icc 1 k, (ArithmeticFunction.vonMangoldt n) ^ 2) :
    (∑ n ∈ Finset.Icc 1 N, (ArithmeticFunction.vonMangoldt n) ^ 2 * (n : ℝ) / x ^ 2) ≤
      (1 / 2 + 3 / 2 * δ) * α * Real.log T + max C 0 := by
  have hTpos : 0 < T := by linarith
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hlogN_nonneg : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hN1
  have hlogN_le : Real.log (N : ℝ) ≤ α * Real.log T := by
    have h1 := Real.log_le_log hNpos hNT
    rwa [Real.log_rpow hTpos] at h1
  have habel := vonMangoldt_sq_weighted_sum_abel hN
  have hsum_le :
      (∑ n ∈ Finset.Icc 1 N, (ArithmeticFunction.vonMangoldt n) ^ 2 * (n : ℝ)) ≤
      (1 / 2 + 3 / 2 * δ) * (N : ℝ) ^ 2 * Real.log (N : ℝ) + C * (N : ℝ) ^ 2 := by
    have htop_mul : (N : ℝ) * (∑ n ∈ Finset.Icc 1 N, (ArithmeticFunction.vonMangoldt n) ^ 2) ≤
        (N : ℝ) * ((1 + δ) * (N : ℝ) * Real.log (N : ℝ)) :=
      mul_le_mul_of_nonneg_left hψ₂_top (le_of_lt hNpos)
    linarith
  have hsum_div :
      (∑ n ∈ Finset.Icc 1 N, (ArithmeticFunction.vonMangoldt n) ^ 2 * (n : ℝ) / x ^ 2) =
      (∑ n ∈ Finset.Icc 1 N, (ArithmeticFunction.vonMangoldt n) ^ 2 * (n : ℝ)) / x ^ 2 := by
    rw [Finset.sum_div]
  rw [hsum_div]
  have hx2_pos : 0 < x ^ 2 := sq_pos_of_pos hx
  have hN2_le_x2 : (N : ℝ) ^ 2 ≤ x ^ 2 := by nlinarith
  have hcoeff_nonneg : 0 ≤ 1 / 2 + 3 / 2 * δ := by linarith
  have hterm1 : (1 / 2 + 3 / 2 * δ) * (N : ℝ) ^ 2 * Real.log (N : ℝ) ≤
      (1 / 2 + 3 / 2 * δ) * x ^ 2 * (α * Real.log T) := by
    have h1 : (N : ℝ) ^ 2 * Real.log (N : ℝ) ≤ x ^ 2 * (α * Real.log T) :=
      mul_le_mul hN2_le_x2 hlogN_le hlogN_nonneg (le_of_lt hx2_pos)
    nlinarith
  have hterm2 : C * (N : ℝ) ^ 2 ≤ max C 0 * x ^ 2 := by
    calc C * (N : ℝ) ^ 2 ≤ max C 0 * (N : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_right (le_max_left C 0) (sq_nonneg _)
      _ ≤ max C 0 * x ^ 2 :=
          mul_le_mul_of_nonneg_left hN2_le_x2 (le_max_right C 0)
  rw [div_le_iff₀ hx2_pos]
  nlinarith

/-! ### Part 8: Exact Residue `+1` of `-ζ'(s)/ζ(s)` at `s = 1`, Pole-Residue L² Integral,
    and Combined `ψ₂ →` von Mangoldt Normalized Mean-Value Theorem -/

/-- Helper: `G(s) = (s - 1) * riemannZeta s` (with `G(1) = 1`) is entire (`Differentiable ℂ G`). -/
private theorem differentiable_sub_one_mul_riemannZeta :
    Differentiable ℂ (Function.update (fun s : ℂ => (s - 1) * riemannZeta s) 1 1) := by
  set G : ℂ → ℂ := Function.update (fun s : ℂ => (s - 1) * riemannZeta s) 1 1
  have hdiff_ne : DifferentiableOn ℂ G ({1}ᶜ : Set ℂ) := by
    intro s hs
    have hs1 : s ≠ 1 := Set.mem_compl_singleton_iff.mp hs
    have h1 : DifferentiableAt ℂ (fun z : ℂ => (z - 1) * riemannZeta z) s :=
      ((differentiableAt_id.sub (differentiableAt_const 1)).mul (differentiableAt_riemannZeta hs1))
    have heq : G =ᶠ[𝓝 s] (fun z : ℂ => (z - 1) * riemannZeta z) := by
      filter_upwards [isOpen_ne.mem_nhds hs1] with z hz
      exact Function.update_of_ne hz _ _
    exact (h1.congr_of_eventuallyEq heq).differentiableWithinAt
  have hcont1 : ContinuousAt G 1 := by
    simpa only [G, continuousAt_update_same] using riemannZeta_residue_one
  have hdiff_univ : DifferentiableOn ℂ G Set.univ := by
    rw [← Complex.differentiableOn_compl_singleton_and_continuousAt_iff (s := Set.univ) Filter.univ_mem]
    refine ⟨?_, hcont1⟩
    rw [← Set.compl_eq_univ_sdiff]; exact hdiff_ne
  exact differentiableOn_univ.mp hdiff_univ

/-- **Exact Simple-Pole Residue of `-ζ'(s)/ζ(s)` at `s = 1`** (directly from Mathlib's `riemannZeta`):
    `Tendsto (fun s => (s - 1) * (-deriv riemannZeta s / riemannZeta s)) (𝓝[≠] 1) (𝓝 1)`. -/
theorem neg_logDeriv_riemannZeta_residue_one :
    Tendsto (fun s : ℂ => (s - 1) * (-deriv riemannZeta s / riemannZeta s)) (𝓝[≠] 1) (𝓝 1) := by
  set G : ℂ → ℂ := Function.update (fun s : ℂ => (s - 1) * riemannZeta s) 1 1
  have hG_diff : Differentiable ℂ G := differentiable_sub_one_mul_riemannZeta
  have hG_one : G 1 = 1 := Function.update_self 1 1 _
  have hG_cont_deriv : Continuous (deriv G) :=
    (hG_diff.contDiff (n := 2)).continuous_deriv (by norm_num)
  have hlim_ratio : Tendsto (fun s : ℂ => 1 - (s - 1) * deriv G s / G s) (𝓝[≠] 1) (𝓝 1) := by
    have hG_lim : Tendsto G (𝓝[≠] 1) (𝓝 1) := by
      have h : Tendsto G (𝓝[≠] 1) (𝓝 (G 1)) := (hG_diff.continuous.tendsto 1).mono_left nhdsWithin_le_nhds
      rwa [hG_one] at h
    have hdG_lim : Tendsto (deriv G) (𝓝[≠] 1) (𝓝 (deriv G 1)) :=
      (hG_cont_deriv.tendsto 1).mono_left nhdsWithin_le_nhds
    have hsub_lim : Tendsto (fun s : ℂ => s - 1) (𝓝[≠] 1) (𝓝 0) := by
      have h : Tendsto (fun s : ℂ => s - 1) (𝓝 1) (𝓝 (1 - 1)) :=
        (continuous_id.sub continuous_const).tendsto 1
      rw [sub_self] at h
      exact h.mono_left nhdsWithin_le_nhds
    have hnum : Tendsto (fun s : ℂ => (s - 1) * deriv G s) (𝓝[≠] 1) (𝓝 0) := by
      have h := hsub_lim.mul hdG_lim
      rwa [zero_mul] at h
    have hdiv : Tendsto (fun s : ℂ => (s - 1) * deriv G s / G s) (𝓝[≠] 1) (𝓝 0) := by
      have h := hnum.div hG_lim (by norm_num : (1 : ℂ) ≠ 0)
      rwa [zero_div] at h
    have htot : Tendsto (fun s : ℂ => (1 : ℂ) - (s - 1) * deriv G s / G s) (𝓝[≠] 1) (𝓝 ((1 : ℂ) - 0)) := tendsto_const_nhds.sub hdiv
    rwa [sub_zero] at htot
  refine hlim_ratio.congr' ?_
  have hG_ne : ∀ᶠ s in 𝓝[≠] (1 : ℂ), G s ≠ 0 := by
    have hcont : ContinuousAt G 1 := hG_diff.continuous.continuousAt
    have hne : G 1 ≠ 0 := by rw [hG_one]; norm_num
    exact (hcont.eventually_ne hne).filter_mono nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin, hG_ne] with s hs1 hGs_ne
  have hs_sub : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  have hGs_eq : G s = (s - 1) * riemannZeta s := Function.update_of_ne hs1 _ _
  have hζ_ne : riemannZeta s ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hGs_eq; exact hGs_ne hGs_eq
  have hev : G =ᶠ[𝓝 s] (fun z : ℂ => (z - 1) * riemannZeta z) := by
    filter_upwards [isOpen_ne.mem_nhds hs1] with z hz
    exact Function.update_of_ne hz _ _
  have hdG_eq : deriv G s = riemannZeta s + (s - 1) * deriv riemannZeta s := by
    rw [hev.deriv_eq]
    have h1 : HasDerivAt (fun z : ℂ => z - 1) 1 s := (hasDerivAt_id' s).sub_const 1
    have h2 : HasDerivAt riemannZeta (deriv riemannZeta s) s :=
      (differentiableAt_riemannZeta hs1).hasDerivAt
    have hprod : HasDerivAt (fun z : ℂ => (z - 1) * riemannZeta z)
        (1 * riemannZeta s + (s - 1) * deriv riemannZeta s) s := h1.mul h2
    rw [hprod.deriv, one_mul]
  rw [hdG_eq, hGs_eq]
  field_simp [hs_sub, hζ_ne]
  ring

/-- **Removable-Singularity Limit of `-ζ'(s)/ζ(s) - 1/(s - 1)` at `s = 1`**:
    As `s → 1` (`s ≠ 1`), `(-deriv riemannZeta s / riemannZeta s) - 1 / (s - 1)` converges
    to a finite constant (`-deriv G 1`), confirming `s = 1` is a simple pole of `-ζ'/ζ`
    with exact residue `+1`. -/
theorem neg_logDeriv_riemannZeta_sub_pole_tendsto :
    ∃ c : ℂ, Tendsto (fun s : ℂ => (-deriv riemannZeta s / riemannZeta s) - 1 / (s - 1))
      (𝓝[≠] 1) (𝓝 c) := by
  set G : ℂ → ℂ := Function.update (fun s : ℂ => (s - 1) * riemannZeta s) 1 1
  refine ⟨-deriv G 1, ?_⟩
  have hG_diff : Differentiable ℂ G := differentiable_sub_one_mul_riemannZeta
  have hG_one : G 1 = 1 := Function.update_self 1 1 _
  have hG_cont_deriv : Continuous (deriv G) :=
    (hG_diff.contDiff (n := 2)).continuous_deriv (by norm_num)
  have hlim : Tendsto (fun s : ℂ => -deriv G s / G s) (𝓝[≠] 1) (𝓝 (-deriv G 1)) := by
    have hG_lim : Tendsto G (𝓝[≠] 1) (𝓝 1) := by
      have h : Tendsto G (𝓝[≠] 1) (𝓝 (G 1)) := (hG_diff.continuous.tendsto 1).mono_left nhdsWithin_le_nhds
      rwa [hG_one] at h
    have hdG_lim : Tendsto (fun s : ℂ => -deriv G s) (𝓝[≠] 1) (𝓝 (-deriv G 1)) :=
      (hG_cont_deriv.neg.tendsto 1).mono_left nhdsWithin_le_nhds
    have hdiv := hdG_lim.div hG_lim (by norm_num : (1 : ℂ) ≠ 0)
    rwa [div_one] at hdiv
  refine hlim.congr' ?_
  have hG_ne : ∀ᶠ s in 𝓝[≠] (1 : ℂ), G s ≠ 0 := by
    have hcont : ContinuousAt G 1 := hG_diff.continuous.continuousAt
    have hne : G 1 ≠ 0 := by rw [hG_one]; norm_num
    exact (hcont.eventually_ne hne).filter_mono nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin, hG_ne] with s hs1 hGs_ne
  have hs_sub : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  have hGs_eq : G s = (s - 1) * riemannZeta s := Function.update_of_ne hs1 _ _
  have hζ_ne : riemannZeta s ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hGs_eq; exact hGs_ne hGs_eq
  have hev : G =ᶠ[𝓝 s] (fun z : ℂ => (z - 1) * riemannZeta z) := by
    filter_upwards [isOpen_ne.mem_nhds hs1] with z hz
    exact Function.update_of_ne hz _ _
  have hdG_eq : deriv G s = riemannZeta s + (s - 1) * deriv riemannZeta s := by
    rw [hev.deriv_eq]
    have h1 : HasDerivAt (fun z : ℂ => z - 1) 1 s := (hasDerivAt_id' s).sub_const 1
    have h2 : HasDerivAt riemannZeta (deriv riemannZeta s) s :=
      (differentiableAt_riemannZeta hs1).hasDerivAt
    have hprod : HasDerivAt (fun z : ℂ => (z - 1) * riemannZeta z)
        (1 * riemannZeta s + (s - 1) * deriv riemannZeta s) s := h1.mul h2
    rw [hprod.deriv, one_mul]
  rw [hdG_eq, hGs_eq]
  field_simp [hs_sub, hζ_ne]
  ring

/-- **Exact L² Integral of Montgomery's `s = 1` Pole Residue Kernel**:
    For `x ≥ 0`,
      `∫ t : ℝ, ‖(2 * (Real.sqrt x : ℂ)) / (((3 / 2 : ℂ) - Complex.I * t) * ((1 / 2 : ℂ) + Complex.I * t))‖ ^ 2 = (8 * Real.pi / 3) * x`. -/
theorem montgomery_pole_one_l2_integral {x : ℝ} (hx : 0 ≤ x) :
    (∫ t : ℝ,
      ‖(2 * (Real.sqrt x : ℂ)) /
        (((3 / 2 : ℂ) - Complex.I * (t : ℂ)) * ((1 / 2 : ℂ) + Complex.I * (t : ℂ)))‖ ^ 2) =
      (8 * Real.pi / 3) * x := by
  have hpt : ∀ t : ℝ,
      ‖(2 * (Real.sqrt x : ℂ)) /
        (((3 / 2 : ℂ) - Complex.I * (t : ℂ)) * ((1 / 2 : ℂ) + Complex.I * (t : ℂ)))‖ ^ 2 =
      x * (2 / (1 / 4 + t ^ 2) - 2 / (9 / 4 + t ^ 2)) := by
    intro t
    rw [norm_div, norm_mul, norm_mul, div_pow, mul_pow, mul_pow]
    have h2 : ‖(2 : ℂ)‖ ^ 2 = 4 := by norm_num
    have hsq : ‖(Real.sqrt x : ℂ)‖ ^ 2 = x := by
      rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt hx]
    have h32 : ‖(3 / 2 : ℂ) - Complex.I * (t : ℂ)‖ ^ 2 = 9 / 4 + t ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_im, Complex.sub_im, Complex.mul_im, Complex.div_ofNat_re, Complex.div_ofNat_im]
      norm_num; ring
    have h12 : ‖(1 / 2 : ℂ) + Complex.I * (t : ℂ)‖ ^ 2 = 1 / 4 + t ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_im, Complex.add_im, Complex.mul_im, Complex.div_ofNat_re, Complex.div_ofNat_im]
      norm_num; ring
    rw [h2, hsq, h32, h12]
    have hp1 : (1 / 4 : ℝ) + t ^ 2 ≠ 0 := by positivity
    have hp2 : (9 / 4 : ℝ) + t ^ 2 ≠ 0 := by positivity
    field_simp [hp1, hp2]
    ring
  simp_rw [hpt]
  rw [integral_const_mul]
  have hint_c : ∀ c : ℝ, 0 < c →
      Integrable (fun t : ℝ => 2 / (c ^ 2 + t ^ 2)) volume ∧
      (∫ t : ℝ, 2 / (c ^ 2 + t ^ 2)) = 2 * Real.pi / c := by
    intro c hc
    have hc_ne : c ≠ 0 := ne_of_gt hc
    have hscale : Integrable (fun t : ℝ => (1 + (t / c) ^ 2)⁻¹) volume := by
      have h1 : Integrable (fun u : ℝ => (1 + u ^ 2)⁻¹) volume := integrable_inv_one_add_sq
      have h2 := h1.comp_mul_left' (inv_ne_zero hc_ne)
      exact h2.congr (Filter.Eventually.of_forall fun t => by simp [div_eq_inv_mul])
    have hint : Integrable (fun t : ℝ => 2 / (c ^ 2 + t ^ 2)) volume := by
      have hcm := hscale.const_mul (2 / c ^ 2)
      refine hcm.congr (Filter.Eventually.of_forall fun t => ?_)
      have hden : c ^ 2 + t ^ 2 ≠ 0 := by positivity
      field_simp [hc_ne, hden]
    refine ⟨hint, ?_⟩
    have hderiv : ∀ t : ℝ, HasDerivAt (fun u : ℝ => (2 / c) * Real.arctan (u / c))
        (2 / (c ^ 2 + t ^ 2)) t := by
      intro t
      have hlin : HasDerivAt (fun u : ℝ => u / c) (1 / c) t := (hasDerivAt_id' t).div_const c
      have hc1 := ((Real.hasDerivAt_arctan (t / c)).comp t hlin).const_mul (2 / c)
      have hval : (2 / c) * (1 / (1 + (t / c) ^ 2) * (1 / c)) = 2 / (c ^ 2 + t ^ 2) := by
        have hden : c ^ 2 + t ^ 2 ≠ 0 := by positivity
        field_simp [hc_ne, hden]
      rwa [hval] at hc1
    have htop : Tendsto (fun u : ℝ => (2 / c) * Real.arctan (u / c)) atTop (𝓝 ((2 / c) * (Real.pi / 2))) :=
      ((Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp
        (tendsto_id.atTop_div_const hc)).const_mul (2 / c)
    have hbot : Tendsto (fun u : ℝ => (2 / c) * Real.arctan (u / c)) atBot (𝓝 ((2 / c) * (-(Real.pi / 2)))) :=
      ((Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).comp
        (tendsto_id.atBot_div_const hc)).const_mul (2 / c)
    rw [integral_of_hasDerivAt_of_tendsto hderiv hint hbot htop]
    ring
  have h1 := hint_c (1 / 2) (by norm_num)
  have h2 := hint_c (3 / 2) (by norm_num)
  have heq : (fun t : ℝ => 2 / (1 / 4 + t ^ 2) - 2 / (9 / 4 + t ^ 2)) =
      fun t : ℝ => 2 / ((1 / 2 : ℝ) ^ 2 + t ^ 2) - 2 / ((3 / 2 : ℝ) ^ 2 + t ^ 2) := by
    ext t; norm_num
  rw [heq, integral_sub h1.1 h2.1, h1.2, h2.2]
  ring

/-- **Combined `ψ₂ →` von Mangoldt Normalized Mean-Value Theorem**:
    Directly chains `vonMangoldt_pnt_diagonal_from_abel`, `vonMangoldt_l1_sum_le`, and
    `vonMangoldt_normalized_mean_value_le` so only `ψ₂(k) = ∑_{n≤k} Λ(n)^2` bounds and the
    explicit elementary off-diagonal bound are needed. -/
theorem vonMangoldt_normalized_mean_value_from_psi2 {T α x δ C δ₂ : ℝ} (hT : 1 < T)
    (hδ : 0 ≤ δ) {N : ℕ} (hN : 1 ≤ N) (hx : 0 < x) (hNx : (N : ℝ) ≤ x) (hNT : (N : ℝ) ≤ T ^ α)
    (hψ₂_top : (∑ n ∈ Finset.Icc 1 N, (ArithmeticFunction.vonMangoldt n) ^ 2) ≤
      (1 + δ) * (N : ℝ) * Real.log (N : ℝ))
    (hψ₂_avg : (1 - δ) / 2 * (N : ℝ) ^ 2 * Real.log (N : ℝ) - C * (N : ℝ) ^ 2 ≤
      ∑ k ∈ Finset.Icc 1 (N - 1), ∑ n ∈ Finset.Icc 1 k, (ArithmeticFunction.vonMangoldt n) ^ 2)
    (hOff_elem : Real.exp (-((T ^ (1 - α) / 2) ^ 2)) *
        ((N : ℝ) * Real.sqrt (N : ℝ) * Real.log (N : ℝ) / x) ^ 2 ≤ δ₂ * Real.log T) :
    (∫ t : ℝ, Real.exp (-(t / T) ^ 2) * ‖dirichletPoly N (vonMangoldtCoeff x) t‖ ^ 2) /
        (Real.sqrt Real.pi * T * Real.log T) ≤
      (1 / 2 + 3 / 2 * δ) * α + max C 0 / Real.log T + δ₂ := by
  have hPNT_diag := vonMangoldt_pnt_diagonal_from_abel hT hδ hN hx hNx hNT hψ₂_top hψ₂_avg
  have hL1 : (∑ n ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt n * Real.sqrt (n : ℝ) / x) ≤
      (N : ℝ) * Real.sqrt (N : ℝ) * Real.log (N : ℝ) / x := by
    rw [← Finset.sum_div]
    exact div_le_div_of_nonneg_right (vonMangoldt_l1_sum_le hN) (le_of_lt hx)
  have hL1_nonneg : 0 ≤ ∑ n ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt n * Real.sqrt (n : ℝ) / x :=
    Finset.sum_nonneg fun n _ => div_nonneg
      (mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.sqrt_nonneg _)) (le_of_lt hx)
  have hOff : Real.exp (-((T ^ (1 - α) / 2) ^ 2)) *
      (∑ n ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt n * Real.sqrt (n : ℝ) / x) ^ 2 ≤
      δ₂ * Real.log T := by
    have hsq : (∑ n ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt n * Real.sqrt (n : ℝ) / x) ^ 2 ≤
        ((N : ℝ) * Real.sqrt (N : ℝ) * Real.log (N : ℝ) / x) ^ 2 := by
      nlinarith
    exact le_trans (mul_le_mul_of_nonneg_left hsq (le_of_lt (Real.exp_pos _))) hOff_elem
  have hLpos : 0 < Real.log T := Real.log_pos hT
  have hPNT_rew :
      (∑ n ∈ Finset.Icc 1 N, (ArithmeticFunction.vonMangoldt n) ^ 2 * (n : ℝ) / x ^ 2) ≤
      (1 / 2) * α * Real.log T + (3 / 2 * δ * α * Real.log T + max C 0) := by
    linarith
  have hmv := vonMangoldt_normalized_mean_value_le hT hN hNT hx hPNT_rew hOff
  have hsimp : (1 / 2) * α + (3 / 2 * δ * α * Real.log T + max C 0) / Real.log T + δ₂ =
      (1 / 2 + 3 / 2 * δ) * α + max C 0 / Real.log T + δ₂ := by
    field_simp [ne_of_gt hLpos]
    ring
  linarith

end MontgomeryPairCorrelation
