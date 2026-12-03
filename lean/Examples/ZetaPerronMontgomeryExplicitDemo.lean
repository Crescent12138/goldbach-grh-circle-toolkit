/-
Copyright (c) 2026 waw129420-tech. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Worked end-to-end drop-in examples for Part 2/3 (Explicit Formula, Perron &
Selberg Mean Value: `ZetaSelbergMeanValueKit` through `MontgomeryContourKit`):
1. Scaled Gaussian Fourier transform at `T = 2, ω = 0` (`gaussian_fourier_scaled`);
2. Unconditional short dyadic window energy bound (`unconditional_short_dyadic_window_energy_bound`);
3. Unconditional Montgomery explicit formula (`montgomery_explicit_formula_unconditional`).
-/
import GoldbachCircleToolkit.MontgomeryContourKit
import GoldbachCircleToolkit.ZetaPerronLogCubeKit

open Complex ZetaZeroDensityFoundation MontgomeryPairCorrelation

namespace GoldbachCircleToolkitExamples

theorem montgomeryGaussianFourierZeroFreqDemo :
    (∫ t : ℝ, ((Real.exp (-(t / 2) ^ 2) : ℝ) : ℂ) * Complex.exp (Complex.I * (0 : ℝ) * (t : ℂ))) =
      ((Real.sqrt Real.pi * 2 : ℝ) : ℂ) := by
  have h := gaussian_fourier_scaled (T := 2) (by norm_num) (0 : ℝ)
  simpa using h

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
