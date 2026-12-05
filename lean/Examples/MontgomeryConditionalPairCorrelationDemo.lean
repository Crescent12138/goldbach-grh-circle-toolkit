/-
Copyright (c) 2026 waw129420-tech. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Worked end-to-end drop-in examples covering all three Part 3/3 modules
(Conditional Pair Correlation):
1. `MontgomeryTheorem1973Kit`: Gaussian `L²` pole bounds at `s = 1` and
   `s = -1/2 + it` (`gaussian_l2_pole_one_bound`,
   `gaussian_l2_pole_neg_half_bound`);
2. `HardyLittlewoodPairCorrelationKit`: off-diagonal shift rearrangement
   identity (`offdiag_sum_rearrange_by_shift`);
3. `GoldstonMontgomery1987Kit`: Fejér–sinc kernel quadratic bound at `κ = 3`
   (`fejerSincKernel_le_sq`) and abstract variance–spectrum equivalence
   transfer (`equivalence_of_varianceSpectrumBridge`).
-/
import GoldbachCircleToolkit.MontgomeryTheorem1973Kit
import GoldbachCircleToolkit.HardyLittlewoodPairCorrelationKit
import GoldbachCircleToolkit.GoldstonMontgomery1987Kit

open Complex ZetaZeroDensityFoundation MontgomeryPairCorrelation

namespace GoldbachCircleToolkitExamples

-- 1. MontgomeryTheorem1973Kit
theorem montgomeryPoleOneGaussianL2Demo {T x : ℝ} (hT : 1 < T) (hx : 1 ≤ x) :
    (∫ t : ℝ, Real.exp (-(t / T) ^ 2) *
        ‖((x : ℂ) ^ (1 / 2 : ℂ)) * montgomeryKernel t 1‖ ^ 2) /
      (Real.sqrt Real.pi * T * Real.log T) ≤
      (8 * Real.sqrt Real.pi / 3) * x / (T * Real.log T) :=
  gaussian_l2_pole_one_bound hT hx

theorem montgomeryPoleNegHalfGaussianL2Demo :
    ∃ K : ℝ, 0 < K ∧ ∀ {T x : ℝ}, 4 ≤ T → 1 ≤ x →
      (∫ t : ℝ, Real.exp (-(t / T) ^ 2) *
          ‖(-deriv riemannZeta (-(1 / 2 : ℂ) + Complex.I * (t : ℂ)) /
              riemannZeta (-(1 / 2 : ℂ) + Complex.I * (t : ℂ))) *
            ((x : ℂ) ^ ((-1 : ℂ) + Complex.I * (t : ℂ)))‖ ^ 2) /
        (Real.sqrt Real.pi * T * Real.log T) ≤
        x ^ (-2 : ℤ) * (Real.log T + K) :=
  gaussian_l2_pole_neg_half_bound

-- 2. HardyLittlewoodPairCorrelationKit
theorem offdiagShiftRearrangeDemo (N : ℕ) (a : ℕ → ℝ) (K : ℕ → ℕ → ℝ)
    (hK_symm : ∀ m n : ℕ, K m n = K n m) :
    (∑ m ∈ Finset.Icc 1 N, ∑ n ∈ (Finset.Icc 1 N).filter (· ≠ m), a m * a n * K m n) =
      2 * ∑ h ∈ Finset.Icc 1 (N - 1), ∑ n ∈ Finset.Icc 1 (N - h),
        a n * a (n + h) * K n (n + h) :=
  offdiag_sum_rearrange_by_shift N a K hK_symm

-- 3. GoldstonMontgomery1987Kit
theorem goldstonMontgomeryFejerSincBoundDemo (t : ℝ) :
    fejerSincKernel 3 t ≤ 9 := by
  have h := fejerSincKernel_le_sq 3 t
  linarith

theorem varianceSpectrumBridgeEquivalenceDemo
    {S_PC : ℝ → ℝ → ℝ} (hbridge : VarianceSpectrumBridge S_PC) :
    SpectralPairCorrelationAsymptotic S_PC ↔ GoldstonMontgomeryVarianceAsymptotic :=
  equivalence_of_varianceSpectrumBridge hbridge

end GoldbachCircleToolkitExamples
