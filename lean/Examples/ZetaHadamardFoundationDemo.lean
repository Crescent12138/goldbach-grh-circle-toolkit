/-
Copyright (c) 2026 waw129420-tech. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Worked end-to-end drop-in examples for Part 1/3 (Zeta Zero-Density & Hadamard
Foundation: `ZetaZeroDensityKit` through `ZetaMultiplicityHadamardKit`):
1. Unconditional `Re(s) = 2` lower bound for `riemannZeta` (`riemannZeta_norm_ge_quarter_re_two`);
2. Unconditional local critical-line zero-count bound (`criticalLineZeros_card_le_log`);
3. Unconditional Hadamard factorization of `riemannXi` (`riemannXi_hadamard_factorization`).
-/
import GoldbachCircleToolkit.ZetaMultiplicityHadamardKit

open Complex ZetaZeroDensityFoundation

namespace GoldbachCircleToolkitExamples

theorem zetaReTwoQuarterLowerDemo (T : ℝ) :
    (1 / 4 : ℝ) ≤ ‖riemannZeta (2 + Complex.I * (T : ℂ))‖ :=
  riemannZeta_norm_ge_quarter_re_two T

theorem criticalLineZerosLocalBoundDemo {T : ℝ} (hT : 4 ≤ T) :
    ((criticalLineZerosFinset T (T + 1)).card : ℝ) ≤
      Real.log (132 * T) / Real.log (31 / 30) :=
  criticalLineZeros_card_le_log hT

theorem riemannXiHadamardFactorizationDemo :
    ∃ A B : ℂ, ∀ s : ℂ,
      riemannXi s = Complex.exp (A + B * s) * hadamardProductMult s :=
  riemannXi_hadamard_factorization

end GoldbachCircleToolkitExamples
