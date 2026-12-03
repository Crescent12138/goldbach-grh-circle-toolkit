/-
Copyright (c) 2026 waw129420-tech. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Worked end-to-end drop-in examples for Part 3/3 (Conditional Pair Correlation:
`MontgomeryTheorem1973Kit` through `GoldstonMontgomery1987Kit`):
1. Fejér–sinc kernel quadratic bound at `κ = 3` (`fejerSincKernel_le_sq`);
2. Abstract variance–spectrum equivalence transfer (`equivalence_of_varianceSpectrumBridge`).
-/
import GoldbachCircleToolkit.GoldstonMontgomery1987Kit

open Complex ZetaZeroDensityFoundation MontgomeryPairCorrelation

namespace GoldbachCircleToolkitExamples

theorem goldstonMontgomeryFejerSincBoundDemo (t : ℝ) :
    fejerSincKernel 3 t ≤ 9 := by
  have h := fejerSincKernel_le_sq 3 t
  linarith

theorem varianceSpectrumBridgeEquivalenceDemo
    {S_PC : ℝ → ℝ → ℝ} (hbridge : VarianceSpectrumBridge S_PC) :
    SpectralPairCorrelationAsymptotic S_PC ↔ GoldstonMontgomeryVarianceAsymptotic :=
  equivalence_of_varianceSpectrumBridge hbridge

end GoldbachCircleToolkitExamples
