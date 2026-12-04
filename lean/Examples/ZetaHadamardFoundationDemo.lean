/-
Copyright (c) 2026 waw129420-tech. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Worked end-to-end drop-in examples covering all five Part 1/3 modules
(Zeta Zero-Density & Hadamard Foundation):
1. `ZetaZeroDensityKit`: unconditional `Re(s) = 2` lower bound
   (`riemannZeta_norm_ge_quarter_re_two`) and local critical-line zero-count
   bound (`criticalLineZeros_card_le_log`);
2. `ZetaCriticalLineHadamardKit`: genus-1 Weierstrass bound
   (`weierstrassE1_norm_sub_one_le`) and entirety / zero-locus of the
   `γ ≥ 4` critical-line canonical product
   (`differentiable_hadamardProduct_criticalLine`,
   `hadamardProduct_criticalLine_eq_zero_iff`);
3. `ZetaGlobalZerosGrowthKit`: full-strip distinct-zero canonical product
   zero-locus matching `riemannXi`
   (`riemannXi_eq_zero_iff_hadamardProduct_allZeros_eq_zero`) and
   unconditional order-`3/2` growth bound
   (`hadamardProductAllZeros_norm_le_order_three_halves`);
4. `ZetaHadamardClosureKit`: entire antiderivative (`entire_exists_antideriv`)
   and Hadamard closure for zero-free order-`3/2` entire quotients
   (`hadamard_quotient_eq_exp_linear`);
5. `ZetaMultiplicityHadamardKit`: unconditional multiplicity-exact Hadamard
   factorization (`riemannXi_hadamard_factorization`) and unconditional
   `-ζ'/ζ` partial-fraction expansion
   (`neg_riemannZeta_logDeriv_hadamard_unconditional`).
-/
import GoldbachCircleToolkit.ZetaZeroDensityKit
import GoldbachCircleToolkit.ZetaCriticalLineHadamardKit
import GoldbachCircleToolkit.ZetaGlobalZerosGrowthKit
import GoldbachCircleToolkit.ZetaHadamardClosureKit
import GoldbachCircleToolkit.ZetaMultiplicityHadamardKit

open Complex ZetaZeroDensityFoundation

namespace GoldbachCircleToolkitExamples

-- 1. ZetaZeroDensityKit
theorem zetaReTwoQuarterLowerDemo (T : ℝ) :
    (1 / 4 : ℝ) ≤ ‖riemannZeta (2 + Complex.I * (T : ℂ))‖ :=
  riemannZeta_norm_ge_quarter_re_two T

theorem criticalLineZerosLocalBoundDemo {T : ℝ} (hT : 4 ≤ T) :
    ((criticalLineZerosFinset T (T + 1)).card : ℝ) ≤
      Real.log (132 * T) / Real.log (31 / 30) :=
  criticalLineZeros_card_le_log hT

-- 2. ZetaCriticalLineHadamardKit (critical-line zeros with γ ≥ 4)
theorem weierstrassE1BoundDemo (z : ℂ) :
    ‖weierstrassE1 z - 1‖ ≤ (1 / 2 : ℝ) * ‖z‖ ^ 2 * Real.exp ‖z‖ :=
  weierstrassE1_norm_sub_one_le z

theorem criticalLineHadamardProductDemo :
    Differentiable ℂ hadamardProductCriticalLine ∧
      ∀ s : ℂ, hadamardProductCriticalLine s = 0 ↔
        ∃ ρ : CriticalLineZeroAboveFour, s = criticalLinePoint ρ :=
  ⟨differentiable_hadamardProduct_criticalLine,
    hadamardProduct_criticalLine_eq_zero_iff⟩

-- 3. ZetaGlobalZerosGrowthKit (full-strip distinct-zero canonical product)
theorem fullStripZerosProductZeroLocusDemo (s : ℂ) :
    riemannXi s = 0 ↔ hadamardProductAllZeros s = 0 :=
  riemannXi_eq_zero_iff_hadamardProduct_allZeros_eq_zero s

theorem fullStripZerosProductGrowthDemo :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ,
      ‖hadamardProductAllZeros s‖ ≤ Real.exp (C * (‖s‖ + 2) ^ (3 / 2 : ℝ)) :=
  hadamardProductAllZeros_norm_le_order_three_halves

-- 4. ZetaHadamardClosureKit (Hadamard closure for zero-free order-3/2 quotients)
theorem entireAntiderivDemo {f : ℂ → ℂ} (hf : Differentiable ℂ f) :
    ∃ F : ℂ → ℂ, ∀ z : ℂ, HasDerivAt F (f z) z :=
  entire_exists_antideriv hf

theorem hadamardClosureQuotientDemo {Q : ℂ → ℂ}
    (hQ : Differentiable ℂ Q) (hQ_ne : ∀ z : ℂ, Q z ≠ 0)
    (hgrowth : ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ,
      ‖Q z‖ ≤ Real.exp (C * (‖z‖ + 2) ^ (3 / 2 : ℝ))) :
    ∃ A B : ℂ, (∀ z : ℂ, Q z = Complex.exp (A + B * z)) ∧
      (∀ z : ℂ, deriv Q z / Q z = B) :=
  hadamard_quotient_eq_exp_linear hQ hQ_ne hgrowth

-- 5. ZetaMultiplicityHadamardKit (multiplicity-exact & unconditional -ζ'/ζ)
theorem riemannXiHadamardFactorizationDemo :
    ∃ A B : ℂ, ∀ s : ℂ,
      riemannXi s = Complex.exp (A + B * s) * hadamardProductMult s :=
  riemannXi_hadamard_factorization

theorem negZetaLogDerivUnconditionalDemo :
    ∃ B : ℂ, ∀ s : ℂ, 0 < s.re → s ≠ 1 → riemannZeta s ≠ 0 →
      -deriv riemannZeta s / riemannZeta s =
        1 / (s - 1) + 1 / s - (Real.log Real.pi : ℂ) / 2 - B +
        (1 / 2 : ℂ) * (deriv Complex.Gamma (s / 2) / Complex.Gamma (s / 2)) -
        hadamardPartialFractionMult s :=
  neg_riemannZeta_logDeriv_hadamard_unconditional

end GoldbachCircleToolkitExamples
