/-
Copyright (c) 2026 ha123-png. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Pure-Mathlib Lean 4.36.0 finite-window variance identities for the Fejer form.
Depends ONLY on Mathlib and `GoldbachCircleToolkit.FejerSamplingKit`
(zero external axioms; strictly [propext, Classical.choice, Quot.sound]).
-/
import Mathlib
import GoldbachCircleToolkit.FejerSamplingKit

section FejerWindowVarianceKitSection

open Finset Real
open scoped ComplexConjugate BigOperators

namespace GoldbachCircleToolkit

/-! ### Finite windows and Fejér-weighted correlations -/

/-- Integer starts of all width-`R` windows meeting the interval `[0,n]` when `R > 0`. -/
def fejerWindowStarts (n R : ℕ) : Finset ℤ :=
  Icc (1 - (R : ℤ)) n

/-- Indices in `[0,n]` belonging to the half-open window `[b,b+R)`. -/
def fejerWindowIndices (n R : ℕ) (b : ℤ) : Finset ℕ :=
  (range (n + 1)).filter (fun k => b ≤ (k : ℤ) ∧ (k : ℤ) < b + (R : ℤ))

private theorem card_fejerWindows_containing_pair {n R k l : ℕ} (hk : k ≤ n) (hl : l ≤ n) :
    ((fejerWindowStarts n R).filter
      (fun b => k ∈ fejerWindowIndices n R b ∧ l ∈ fejerWindowIndices n R b)).card =
        ((R : ℤ) - |(k : ℤ) - (l : ℤ)|).toNat := by
  have hI : (fejerWindowStarts n R).filter
      (fun b => k ∈ fejerWindowIndices n R b ∧ l ∈ fejerWindowIndices n R b) =
      Icc (max (k : ℤ) (l : ℤ) + 1 - (R : ℤ)) (min (k : ℤ) (l : ℤ)) := by
    ext b
    have hk' : k < n + 1 := by omega
    have hl' : l < n + 1 := by omega
    have hkZ : (k : ℤ) ≤ (n : ℤ) := by exact_mod_cast hk
    have hlZ : (l : ℤ) ≤ (n : ℤ) := by exact_mod_cast hl
    have hk₀ : (0 : ℤ) ≤ (k : ℤ) := Int.natCast_nonneg _
    have hl₀ : (0 : ℤ) ≤ (l : ℤ) := Int.natCast_nonneg _
    simp only [fejerWindowStarts, fejerWindowIndices, mem_filter, mem_Icc, mem_range,
      hk', hl', true_and, le_min_iff, sub_le_iff_le_add]
    omega
  rw [hI, Int.card_Icc]
  congr 1
  rcases le_total (k : ℤ) (l : ℤ) with h | h
  · rw [max_eq_right h, min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]
    ring
  · rw [max_eq_left h, min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]
    ring

private theorem cast_card_fejerWindows_containing_pair {n R k l : ℕ}
    (hk : k ≤ n) (hl : l ≤ n) :
    (((fejerWindowStarts n R).filter
      (fun b => k ∈ fejerWindowIndices n R b ∧ l ∈ fejerWindowIndices n R b)).card : ℝ) =
      max 0 ((R : ℝ) - |(((k : ℤ) - (l : ℤ)) : ℝ)|) := by
  rw [card_fejerWindows_containing_pair hk hl]
  rw [← Int.cast_natCast, Int.toNat_eq_max]
  push_cast
  exact max_comm _ _

private theorem card_fejerWindows_containing {n R k : ℕ} (hk : k ≤ n) :
    ((fejerWindowStarts n R).filter (fun b => k ∈ fejerWindowIndices n R b)).card = R := by
  have h := card_fejerWindows_containing_pair (R := R) hk hk
  simpa only [and_self, sub_self, abs_zero, sub_zero, Int.toNat_natCast] using h

/-- Summing coefficient weights over all the windows counts every index
exactly once per unit of window length. -/
private theorem sum_fejerWindowSums (n R : ℕ) (f : ℕ → ℝ) :
    (∑ b ∈ fejerWindowStarts n R, ∑ k ∈ fejerWindowIndices n R b, f k) =
      (R : ℝ) * ∑ k ∈ range (n + 1), f k := by
  calc
    _ = ∑ b ∈ fejerWindowStarts n R,
        ∑ k ∈ range (n + 1), if k ∈ fejerWindowIndices n R b then f k else 0 := by
      apply sum_congr rfl
      intro b _
      rw [← sum_filter]
      apply sum_congr
      · ext k
        simp only [fejerWindowIndices, mem_filter]
        tauto
      · exact fun _ _ => rfl
    _ = ∑ k ∈ range (n + 1),
        ∑ b ∈ fejerWindowStarts n R, if k ∈ fejerWindowIndices n R b then f k else 0 := sum_comm
    _ = _ := by
      rw [mul_sum]
      apply sum_congr rfl
      intro k hk
      rw [← sum_filter, sum_const, card_fejerWindows_containing
        (Nat.le_of_lt_succ (mem_range.mp hk)), nsmul_eq_mul]

/-- The finite bilinear sum weighted by the normalized triangular function of the lag. -/
noncomputable def fejerGram (n R : ℕ) (G : ℕ → ℕ → ℝ) : ℝ :=
  ∑ k ∈ range (n + 1), ∑ l ∈ range (n + 1),
    fejerWeight R ((k : ℤ) - (l : ℤ)) * G k l

/-- The triangularly weighted double sum equals the sum of its restrictions
to all endpoint-truncated windows, divided by the window width `R`. -/
theorem fejerGram_eq_windowAverage {n R : ℕ} (hR : 0 < R) (G : ℕ → ℕ → ℝ) :
    fejerGram n R G =
      (∑ b ∈ fejerWindowStarts n R,
        ∑ k ∈ fejerWindowIndices n R b, ∑ l ∈ fejerWindowIndices n R b, G k l) / (R : ℝ) := by
  let S := range (n + 1)
  let B := fejerWindowStarts n R
  let A := fejerWindowIndices n R
  have hS (b : ℤ) : S.filter (fun k => k ∈ A b) = A b := by
    ext k
    simp only [S, A, fejerWindowIndices, mem_filter]
    tauto
  have hEq (b : ℤ) :
      (∑ k ∈ A b, ∑ l ∈ A b, G k l) = ∑ k ∈ S, ∑ l ∈ S,
        if k ∈ A b ∧ l ∈ A b then G k l else 0 := by
    calc
      _ = ∑ k ∈ S, if k ∈ A b then ∑ l ∈ A b, G k l else 0 := by
        rw [← sum_filter, hS]
      _ = _ := by
        apply sum_congr rfl
        intro k _
        by_cases hk : k ∈ A b
        · simp only [hk, ite_true, true_and, ← sum_filter, hS]
        · simp only [hk, ite_false, false_and, sum_const_zero]
  have hSwap : (∑ b ∈ B, ∑ k ∈ S, ∑ l ∈ S,
      if k ∈ A b ∧ l ∈ A b then G k l else 0) =
      ∑ k ∈ S, ∑ l ∈ S, ∑ b ∈ B,
        if k ∈ A b ∧ l ∈ A b then G k l else 0 := by
    rw [sum_comm]
    apply sum_congr rfl
    intro k _
    rw [sum_comm]

  change _ = (∑ b ∈ B, ∑ k ∈ A b, ∑ l ∈ A b, G k l) / (R : ℝ)
  rw [show (∑ b ∈ B, ∑ k ∈ A b, ∑ l ∈ A b, G k l) =
      ∑ b ∈ B, ∑ k ∈ S, ∑ l ∈ S, if k ∈ A b ∧ l ∈ A b then G k l else 0 by
        exact sum_congr rfl (fun b _ => hEq b), hSwap]
  unfold fejerGram
  change (∑ k ∈ S, ∑ l ∈ S, _) = _
  rw [sum_div]
  apply sum_congr rfl
  intro k hk
  rw [sum_div]
  apply sum_congr rfl
  intro l hl
  have hR' : 0 < (R : ℝ) := by exact_mod_cast hR
  have hWeight (h : ℤ) : fejerWeight R h = max 0 ((R : ℝ) - |(h : ℝ)|) / R := by
    unfold fejerWeight
    rw [← max_div_div_right hR'.le]
    simp [sub_div, hR'.ne']
  simp only [← sum_filter, sum_const, nsmul_eq_mul, hWeight, A, B]
  rw [cast_card_fejerWindows_containing_pair
      (Nat.le_of_lt_succ (mem_range.mp hk)) (Nat.le_of_lt_succ (mem_range.mp hl))]
  push_cast
  ring

/-- For real coefficients with total `S`, subtracting `R * S² / (n + R)` leaves
the sum of squared deviations of all `n + R` window sums from their mean, divided by `R`. -/
theorem fejerGram_sub_mean_sq {n R : ℕ} (hR : 0 < R) (f : ℕ → ℝ) :
    let S := ∑ k ∈ range (n + 1), f k
    let U := (R : ℝ) * S / ((n : ℝ) + R)
    fejerGram n R (fun k l => f k * f l) - (R : ℝ) * S ^ 2 / ((n : ℝ) + R) =
      (∑ b ∈ fejerWindowStarts n R, ((∑ k ∈ fejerWindowIndices n R b, f k) - U) ^ 2) / R := by
  let B := fejerWindowStarts n R
  let F (b : ℤ) := ∑ k ∈ fejerWindowIndices n R b, f k
  let S := ∑ k ∈ range (n + 1), f k
  let U := (R : ℝ) * S / ((n : ℝ) + R)
  have hcard : B.card = n + R := by
    rw [show B = Icc (1 - (R : ℤ)) n by rfl, Int.card_Icc]
    omega
  have hcard' : (B.card : ℝ) = (n : ℝ) + R := by exact_mod_cast hcard
  have htotal : ∑ b ∈ B, F b = (R : ℝ) * S := sum_fejerWindowSums n R f
  have hgram : fejerGram n R (fun k l => f k * f l) = (∑ b ∈ B, F b ^ 2) / R := by
    rw [fejerGram_eq_windowAverage hR]
    apply congrArg (fun x : ℝ => x / R)
    apply sum_congr rfl
    intro b _
    dsimp only [F]
    rw [pow_two, sum_mul]
    simp_rw [mul_sum]
  have hcenter : (∑ b ∈ B, (F b - U) ^ 2) =
      (∑ b ∈ B, F b ^ 2) - 2 * U * ((R : ℝ) * S) + ((n : ℝ) + R) * U ^ 2 := by
    simp_rw [show ∀ b, (F b - U) ^ 2 = F b ^ 2 - (2 * U) * F b + U ^ 2 from fun _ => by ring]
    rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, htotal, sum_const, nsmul_eq_mul, hcard']
  change fejerGram n R (fun k l => f k * f l) - (R : ℝ) * S ^ 2 / ((n : ℝ) + R) =
    (∑ b ∈ B, (F b - U) ^ 2) / R
  rw [hgram, hcenter]
  have hR' : 0 < (R : ℝ) := by exact_mod_cast hR
  have hden : 0 < (n : ℝ) + R := by positivity
  dsimp only [U]
  field_simp [hR'.ne', hden.ne']
  ring

/-- For complex coefficients with total `S`, subtracting `R / (n + R) * ‖S‖²` leaves
the sum of squared norms of the centered window sums, divided by `R`. -/
theorem fejerGram_sub_mean_norm_sq {n R : ℕ} (hR : 0 < R) (f : ℕ → ℂ) :
    let S := ∑ k ∈ range (n + 1), f k
    let α := (R : ℝ) / ((n : ℝ) + R)
    fejerGram n R (fun k l => (f k * conj (f l)).re) - α * ‖S‖ ^ 2 =
      (∑ b ∈ fejerWindowStarts n R,
        ‖(∑ k ∈ fejerWindowIndices n R b, f k) - (α : ℂ) * S‖ ^ 2) / R := by
  let x := fun k => (f k).re
  let y := fun k => (f k).im
  have hgram : fejerGram n R (fun k l => (f k * conj (f l)).re) =
      fejerGram n R (fun k l => x k * x l) + fejerGram n R (fun k l => y k * y l) := by
    simp only [fejerGram, Complex.mul_re, Complex.conj_re, Complex.conj_im, mul_neg,
      sub_neg_eq_add, mul_add, sum_add_distrib, x, y]
  let α := (R : ℝ) / ((n : ℝ) + R)
  have hscale (t : ℝ) : α * t = (R : ℝ) * t / ((n : ℝ) + R) := by dsimp [α]; ring
  have hnorm (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  dsimp only
  change fejerGram n R (fun k l => (f k * conj (f l)).re) -
      α * ‖∑ k ∈ range (n + 1), f k‖ ^ 2 =
    (∑ b ∈ fejerWindowStarts n R,
      ‖(∑ k ∈ fejerWindowIndices n R b, f k) - (α : ℂ) * ∑ k ∈ range (n + 1), f k‖ ^ 2) / R
  rw [hgram]
  simp only [hnorm, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero,
    Complex.re_sum, Complex.im_sum, sum_add_distrib, mul_add, add_div, hscale]
  have hre := fejerGram_sub_mean_sq (n := n) hR x
  have him := fejerGram_sub_mean_sq (n := n) hR y
  dsimp only [x, y] at hre him ⊢
  rw [← hre, ← him]
  ring

/-- The finite Fejér form bounds the squared norm of the full sum, including for
windows wider than the support. -/
theorem fejerGram_ge_scaled_norm_sq {n R : ℕ} (hR : 0 < R) (f : ℕ → ℂ) :
    (R : ℝ) / ((n : ℝ) + R) * ‖∑ k ∈ range (n + 1), f k‖ ^ 2 ≤
      fejerGram n R (fun k l => (f k * conj (f l)).re) := by
  apply sub_nonneg.mp
  rw [fejerGram_sub_mean_norm_sq hR f]
  positivity

end GoldbachCircleToolkit

end FejerWindowVarianceKitSection
