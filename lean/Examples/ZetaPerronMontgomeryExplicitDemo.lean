/-
Copyright (c) 2026 waw129420-tech. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Worked end-to-end drop-in examples covering all seven Part 2/3 modules
(Explicit Formula, Perron & Selberg Mean Value):
1. `ZetaSelbergMeanValueKit`: short-window coefficient bound
   (`selberg_window_coeff_norm_le_two_mul`);
2. `ZetaHorizontalDyadicKit`: pigeonhole horizontal height selection
   (`exists_pigeonhole_horizontal_height`) and dyadic inverse-power sum bound
   (`dyadic_inv_pow_two_sum_le`);
3. `ZetaPerronLogCubeKit`: unconditional short dyadic window energy bound
   (`unconditional_short_dyadic_window_energy_bound`);
4. `MontgomeryCoreKit`: scaled Gaussian Fourier transform at `T = 2, ω = 0`
   (`gaussian_fourier_scaled`);
5. `MontgomeryExplicitFormulaKit`: vertical-line digamma growth bound
   (`digamma_one_add_I_norm_le`);
6. `MontgomeryFormulaProofKit`: Montgomery kernel partial-fraction identity
   and evaluation at `s = 1` (`montgomeryKernel_partial_fraction`,
   `montgomeryKernel_at_one`);
7. `MontgomeryContourKit`: unconditional Montgomery explicit formula at `x = 2`
   (`montgomery_explicit_formula_unconditional`).
-/
import GoldbachCircleToolkit.ZetaSelbergMeanValueKit
import GoldbachCircleToolkit.ZetaHorizontalDyadicKit
import GoldbachCircleToolkit.ZetaPerronLogCubeKit
import GoldbachCircleToolkit.MontgomeryCoreKit
import GoldbachCircleToolkit.MontgomeryExplicitFormulaKit
import GoldbachCircleToolkit.MontgomeryFormulaProofKit
import GoldbachCircleToolkit.MontgomeryContourKit

open Complex ZetaZeroDensityFoundation MontgomeryPairCorrelation

namespace GoldbachCircleToolkitExamples

-- 1. ZetaSelbergMeanValueKit
theorem selbergWindowCoeffDemo {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (γ : ℝ) :
    ‖selbergCoeff δ γ‖ ≤ 2 * δ :=
  selberg_window_coeff_norm_le_two_mul hδ0 hδ1 γ

-- 2. ZetaHorizontalDyadicKit
theorem pigeonholeHorizontalHeightDemo {T : ℝ} (hT : 4 ≤ T) :
    ∃ T' : ℝ, T ≤ T' ∧ T' ≤ T + 1 ∧
      ∀ p : NontrivialZetaZeroMult,
        (2 * (2 * Real.log (132 * T) / Real.log (31 / 30) + 1))⁻¹ ≤ |T' - p.1.1.im| :=
  exists_pigeonhole_horizontal_height hT

theorem dyadicInvPowTwoSumDemo (k₀ k₁ : ℕ) :
    (∑ k ∈ Finset.Ico k₀ k₁, ((2 : ℝ) ^ k)⁻¹) ≤ 2 / (2 : ℝ) ^ k₀ :=
  dyadic_inv_pow_two_sum_le k₀ k₁

-- 3. ZetaPerronLogCubeKit
theorem shortDyadicWindowEnergyDemo :
    let E : ℕ → ℕ → ℝ := fun N j =>
      let P : Polynomial ℂ :=
        ∑ a ∈ Finset.Icc 1 N, Polynomial.monomial a
          (((ArithmeticFunction.vonMangoldt a - (1 : ℝ)) : ℝ) : ℂ)
      let W : Polynomial ℂ := ∑ b ∈ Finset.range ((2 : ℕ) ^ j), Polynomial.X ^ b
      let Q := P * W
      (∑ k ∈ Q.support, ‖Q.coeff k‖ ^ 2) / (((2 : ℕ) ^ j : ℕ) : ℝ)
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 2 ≤ N →
      (∑ j ∈ (Finset.range (Nat.log 2 N + 1)).filter
        (fun j => (((2 : ℕ) ^ j : ℕ) : ℝ) ≤ Real.log (N : ℝ)), E N j) ≤
        C * (N : ℝ) * (Real.log (N : ℝ)) ^ 2 :=
  unconditional_short_dyadic_window_energy_bound

-- 4. MontgomeryCoreKit
theorem montgomeryGaussianFourierZeroFreqDemo :
    (∫ t : ℝ, ((Real.exp (-(t / 2) ^ 2) : ℝ) : ℂ) * Complex.exp (Complex.I * (0 : ℝ) * (t : ℂ))) =
      ((Real.sqrt Real.pi * 2 : ℝ) : ℂ) := by
  have h := gaussian_fourier_scaled (T := 2) (by norm_num) (0 : ℝ)
  simpa using h

-- 5. MontgomeryExplicitFormulaKit
theorem digammaOneAddIGrowthDemo :
    ∃ C : ℝ, 0 < C ∧ ∀ v : ℝ,
      ‖Complex.digamma ((1 : ℂ) + Complex.I * (v : ℂ))‖ ≤ Real.log (|v| + 2) + C :=
  digamma_one_add_I_norm_le

-- 6. MontgomeryFormulaProofKit
theorem montgomeryKernelAtOneDemo (t : ℝ) :
    montgomeryKernel t 1 =
      (2 : ℂ) / (((1 / 2 : ℂ) + Complex.I * (t : ℂ)) * ((3 / 2 : ℂ) - Complex.I * (t : ℂ))) :=
  montgomeryKernel_at_one t

-- 7. MontgomeryContourKit
theorem montgomeryExplicitFormulaAtTwoDemo (t : ℝ) :
    (∑' ρ : NontrivialZetaZero,
      (riemannXiZeroMult ρ : ℂ) * (((2 : ℝ) : ℂ) ^ (ρ.1 - (1 / 2 : ℂ))) * montgomeryKernel t ρ.1) =
    -(((2 : ℝ) : ℂ) ^ (Complex.I * (t : ℂ))) *
      (MontgomeryPairCorrelation.dirichletPoly (Nat.floor (2 : ℝ))
          (MontgomeryPairCorrelation.vonMangoldtCoeff (2 : ℝ)) t +
       ∑' n : ℕ, if Nat.floor (2 : ℝ) < n then
         (ArithmeticFunction.vonMangoldt n : ℂ) * (((2 : ℝ) / ((n : ℝ) * Real.sqrt (n : ℝ)) : ℝ) : ℂ) *
           Complex.exp (-(Complex.I * (Real.log (n : ℝ) : ℂ) * (t : ℂ)))
       else 0) +
    ((((2 : ℝ) : ℂ) ^ (1 / 2 : ℂ)) * montgomeryKernel t 1) +
    ((-deriv riemannZeta (-(1 / 2 : ℂ) + Complex.I * (t : ℂ)) /
        riemannZeta (-(1 / 2 : ℂ) + Complex.I * (t : ℂ))) *
      (((2 : ℝ) : ℂ) ^ ((-1 : ℂ) + Complex.I * (t : ℂ)))) +
    montgomeryLeftIntegral (2 : ℝ) t :=
  montgomery_explicit_formula_unconditional (x := 2) (by norm_num) t

end GoldbachCircleToolkitExamples
