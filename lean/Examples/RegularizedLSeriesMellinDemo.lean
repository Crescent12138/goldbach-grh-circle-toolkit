/-
Copyright (c) 2026 Goldbach Proofs Third-Party Resources Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Worked drop-in examples for `GoldbachCircleToolkit.RegularizedLSeriesMellinKit`:
1. Abel summation of `∑_{n ≤ 10} n^{-2}` against `⌊t⌋ t^{-3}`;
2. the bound `‖∑_{n ≤ N} n^{-s}‖ ≤ (∑ n^{-3/2}) N` for `Re s ≥ 1/2`;
3. alternating signs `(-1)^n` as a 2-periodic mean-zero sequence;
4. nonprincipal characters mod `4` have summatory function bounded by `4`;
5. the zeta tail `‖∫_1^∞ (⌊t⌋ - t) t^{-3} dt‖ ≤ 1/2`;
6. the regularized continuation of `1` equals `ζ(s) - 1/(s-1)` for `Re s > 1`;
7. the Riesz kernel `1/2` at `x = 1/2` recovered by inverse Mellin;
8. the Riesz mean of the constant sequence `1` as an inverse Mellin transform.
-/
import GoldbachCircleToolkit.RegularizedLSeriesMellinKit

open Complex GoldbachCircleToolkit.RegularizedLSeriesMellin

namespace GoldbachCircleToolkitExamples

theorem abelSumInverseSquaresDemo :
    ∑ n ∈ Finset.Icc (1 : ℕ) 10, (n : ℂ) ^ (-2 : ℂ) =
      10 * (10 : ℂ) ^ (-2 : ℂ) +
        2 * ∫ t in (1 : ℝ)..10, (⌊t⌋₊ : ℂ) * (t : ℂ) ^ (-3 : ℂ) := by
  have h := weighted_cpow_sum_abel (fun _ => (1 : ℂ)) (N := 10) (by norm_num) 2
  norm_num at h
  exact h

theorem dirichletPolynomialBoundDemo {s : ℂ} (hs : 1 / 2 ≤ s.re) (N : ℕ) :
    ‖∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-s)‖ ≤
      (∑' n : ℕ, (n : ℝ) ^ (-1 - 1 / 2 : ℝ)) * N := by
  have h := norm_weighted_cpow_sum_le (f := fun _ => (1 : ℂ)) (C := 1) (fun _ => by simp)
    (ε := 1 / 2) (by norm_num) (s := s) (by linarith) N
  have h2 : (2 * (1 / 2) : ℝ) = 1 := by norm_num
  rw [h2, Real.rpow_one, one_mul] at h
  simpa using h

theorem alternatingSignSumDemo (N : ℕ) : ‖∑ n ∈ Finset.range N, (-1 : ℝ) ^ n‖ ≤ 2 := by
  have h := norm_sum_range_le_of_periodic (f := fun n => (-1 : ℝ) ^ n) (q := 2) (by norm_num)
    (fun n => by simp [pow_add]) (by simp [Finset.sum_range_succ]) (C := 1) (fun n => by simp) N
  simpa using h

theorem characterSumMod4Demo (χ : DirichletCharacter ℂ 4) (hχ : χ ≠ 1) (N : ℕ) :
    ‖∑ n ∈ Finset.Icc 1 N, χ (n : ZMod 4)‖ ≤ 4 := by
  simpa using norm_dirichletCharacter_sum_Icc_le hχ N

theorem zetaTailBoundDemo :
    ‖cpowTailIntegral (summatoryDiscrepancy (fun _ => 1) 1) 1 2‖ ≤ 1 / 2 := by
  have h := norm_cpowTailIntegral_le (A := summatoryDiscrepancy (fun _ => 1) 1) zero_lt_one
    (fun t ht => norm_summatoryDiscrepancy_one_le (by linarith)) (s := 2) (by norm_num)
  norm_num at h
  exact h

theorem zetaRegularizedDemo {s : ℂ} (hs : 1 < s.re) :
    regularizedLSeries (fun _ => 1) 1 s = riemannZeta s - 1 / (s - 1) := by
  rw [regularizedLSeries_eq_LSeries_sub (C := 1) (fun _ => by simp)
    (fun t ht => norm_summatoryDiscrepancy_one_le (by linarith)) hs]
  rw [← LSeries_one_eq_riemannZeta hs]
  rfl

theorem rieszKernelHalfDemo :
    mellinInv 2 (fun s : ℂ => 1 / (s * (s + 1))) (1 / 2) = 1 / 2 := by
  rw [mellinInv_rieszMeanKernel (by norm_num) (by norm_num),
    rieszMeanKernel_eq_max (by norm_num)]
  norm_num

theorem rieszMeanOnesDemo {x : ℝ} (hx : 0 < x) :
    mellinInv 2 (fun s => LSeries 1 s / (s * (s + 1))) (1 / x) = rieszMeanSum 1 x :=
  mellinInv_LSeries_eq_rieszMeanSum (by norm_num) hx 1
    (LSeriesSummable_one_iff.mpr (by norm_num))

end GoldbachCircleToolkitExamples
