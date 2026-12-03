/-
Copyright (c) 2026 waw129420-tech. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Worked end-to-end drop-in examples for the 15-module Zeta Foundation &
Montgomery Pair Correlation stack (`ZetaZeroDensityKit` through
`GoldstonMontgomery1987Kit`):
1. Unconditional `Re(s) = 2` lower bound for `riemannZeta` (`riemannZeta_norm_ge_quarter_re_two`);
2. Unconditional Hadamard factorization of `riemannXi` (`riemannXi_hadamard_factorization`);
3. Scaled Gaussian Fourier transform at `T = 2, ω = 0` (`gaussian_fourier_scaled`);
4. Fejér–sinc kernel quadratic bound at `κ = 3` (`fejerSincKernel_le_sq`);
5. Goldston–Montgomery (1987) equivalence under RH (`goldston_montgomery_1987_equivalence`).
-/
import GoldbachCircleToolkit.GoldstonMontgomery1987Kit

open Complex ZetaZeroDensityFoundation MontgomeryPairCorrelation

namespace GoldbachCircleToolkitExamples

theorem zetaReTwoQuarterLowerDemo (T : ℝ) :
    (1 / 4 : ℝ) ≤ ‖riemannZeta (2 + Complex.I * (T : ℂ))‖ :=
  riemannZeta_norm_ge_quarter_re_two T

theorem riemannXiHadamardFactorizationDemo :
    ∃ A B : ℂ, ∀ s : ℂ,
      riemannXi s = Complex.exp (A + B * s) * hadamardProductMult s :=
  riemannXi_hadamard_factorization

theorem montgomeryGaussianFourierZeroFreqDemo :
    (∫ t : ℝ, ((Real.exp (-(t / 2) ^ 2) : ℝ) : ℂ) * Complex.exp (Complex.I * (0 : ℝ) * (t : ℂ))) =
      ((Real.sqrt Real.pi * 2 : ℝ) : ℂ) := by
  have h := gaussian_fourier_scaled (T := 2) (by norm_num) (0 : ℝ)
  simpa using h

theorem goldstonMontgomeryFejerSincBoundDemo (t : ℝ) :
    fejerSincKernel 3 t ≤ 9 := by
  have h := fejerSincKernel_le_sq 3 t
  linarith

theorem goldstonMontgomeryEquivalenceDemo (hRH : RiemannHypothesis)
    {S_PC : ℝ → ℝ → ℝ} (hbridge : VarianceSpectrumBridge S_PC) :
    SpectralPairCorrelationAsymptotic S_PC ↔ GoldstonMontgomeryVarianceAsymptotic :=
  goldston_montgomery_1987_equivalence hRH hbridge

end GoldbachCircleToolkitExamples
