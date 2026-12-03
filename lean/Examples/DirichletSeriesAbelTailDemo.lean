/-
Copyright (c) 2026 Goldbach Proofs Third-Party Resources Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Worked drop-in examples for `GoldbachCircleToolkit.DirichletSeriesAbelTailKit`:
1. Explicit Dirichlet partial sum norm bound at `N = 16`, `ε = 1/2`, `s = 1/2 + 3i`;
2. Integrability of the Riesz inverse Mellin kernel at `c = 2`, `x = 10`.
-/
import GoldbachCircleToolkit.DirichletSeriesAbelTailKit

open Complex MeasureTheory GoldbachCircleToolkit.DirichletAbelTail

namespace GoldbachCircleToolkitExamples

theorem dirichletPartialSumBoundDemo :
    ‖∑ n ∈ Finset.Icc (1 : ℕ) 16, (1 : ℂ) * (n : ℂ) ^ (-((1 / 2 : ℂ) + 3 * Complex.I))‖ ≤ 8 := by
  have h := sum_cpow_norm_le (f := fun _ => (1 : ℂ)) (ε := 1 / 2)
    (s := (1 / 2 : ℂ) + 3 * Complex.I) 16 (by norm_num) (by norm_num)
    (fun _ _ => by simp) (by simp; norm_num)
  have h16 : ((16 : ℕ) : ℝ) ^ (1 / 2 : ℝ) / (1 / 2 : ℝ) = 8 := by
    have hs : ((16 : ℕ) : ℝ) ^ (1 / 2 : ℝ) = 4 := by
      rw [← Real.sqrt_eq_rpow]
      norm_num
    rw [hs]; norm_num
  linarith

theorem rieszKernelIntegrableDemo :
    Integrable (fun t : ℝ =>
      (10 : ℂ) ^ ((2 : ℂ) + (t : ℂ) * Complex.I) /
        (((2 : ℂ) + (t : ℂ) * Complex.I) * ((2 : ℂ) + (t : ℂ) * Complex.I + 1))) volume :=
  riesz_inverse_integrand_integrable (by norm_num) (by norm_num)

end GoldbachCircleToolkitExamples
