/-
Copyright (c) 2026 Crescent12138. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Pure-Mathlib Lean 4.36.0 Fejér Kernel & Arbitrary-Measure Sobolev-Gallagher Sampling toolkit.
Depends ONLY on Mathlib and `GoldbachCircleToolkit.FareySobolevKit`
(zero external axioms; strictly [propext, Classical.choice, Quot.sound]).

Attribution & Inspiration (see ATTRIBUTION.md for details):
  - Distilled and simplified into pure Mathlib from `BeattyCellKernel` and `BeattyAudit` in
    `goldbach-proofs` (`Conjectures.Goldbach.BeattyCommonExceptions`).
-/
import Mathlib
import GoldbachCircleToolkit.FareySobolevKit

section FejerSamplingKitSection

open Finset Real MeasureTheory
open scoped ComplexConjugate BigOperators ENNReal

namespace GoldbachCircleToolkit

/-! ## Section 1: Phase Helpers & Fejér Kernel on `ℝ` -/

theorem phase_zero : phase 0 = 1 := by
  simp [phase]

theorem phase_neg (x : ℝ) : phase (-x) = conj (phase x) := by
  unfold phase
  rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
  congr 1
  push_cast
  ring

theorem norm_phase (x : ℝ) : ‖phase x‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I (2 * Real.pi * x)

theorem phase_int (k : ℤ) : phase (k : ℝ) = 1 := by
  unfold phase
  have h : (((2 * Real.pi * (k : ℝ) : ℝ) : ℂ) * Complex.I) =
      (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    push_cast
    ring
  rw [h]
  exact Complex.exp_int_mul_two_pi_mul_I k

theorem phase_eq_of_int_sub {x y : ℝ} {k : ℤ} (h : x - y = (k : ℝ)) : phase x = phase y := by
  have hx : x = y + (k : ℝ) := by linarith
  rw [hx, phase_add, phase_int, mul_one]

/-- Distance from a real number `x` to the nearest integer `‖x‖_{ℝ/ℤ}`. -/
noncomputable def distInt (x : ℝ) : ℝ :=
  |x - (round x : ℝ)|

/-- Triangular Fejér Fourier weight `max(0, 1 - |n| / L)`. -/
noncomputable def fejerWeight (L : ℕ) (n : ℤ) : ℝ :=
  max 0 (1 - (|n| : ℝ) / (L : ℝ))

/-- Normalized non-negative Fejér kernel `(1 / L²) |∑_{m < L} e(m α)|²`. -/
noncomputable def fejerKernel (L : ℕ) (α : ℝ) : ℝ :=
  (1 / (L : ℝ) ^ 2) * ‖∑ m ∈ range L, phase ((m : ℝ) * α)‖ ^ 2

theorem fejerWeight_nonneg (L : ℕ) (n : ℤ) : 0 ≤ fejerWeight L n :=
  le_max_left _ _

theorem fejerWeight_le_one (L : ℕ) (n : ℤ) : fejerWeight L n ≤ 1 := by
  unfold fejerWeight
  apply max_le (by norm_num)
  have h : 0 ≤ (|n| : ℝ) / (L : ℝ) := by positivity
  linarith

theorem fejerWeight_zero (L : ℕ) : fejerWeight L 0 = 1 := by
  unfold fejerWeight
  simp

theorem fejerKernel_nonneg (L : ℕ) (α : ℝ) : 0 ≤ fejerKernel L α := by
  unfold fejerKernel
  positivity

/-- Exact Fourier expansion of the Fejér kernel:
`(1 / L) ∑_{-L < n < L} (1 - |n| / L) e(n α) = fejerKernel L α`. -/
theorem fejer_identity {L : ℕ} (hL : 1 ≤ L) (α : ℝ) :
    ((1 / (L : ℝ) : ℝ) : ℂ) *
        ∑ n ∈ Ioo (-(L : ℤ)) (L : ℤ), (fejerWeight L n : ℂ) * phase ((n : ℝ) * α) =
      (fejerKernel L α : ℂ) := by
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  have hnorm_sq : ((‖∑ m ∈ range L, phase ((m : ℝ) * α)‖ ^ 2 : ℝ) : ℂ) =
      ∑ x ∈ range L ×ˢ range L, phase (((x.1 : ℤ) - (x.2 : ℤ) : ℝ) * α) := by
    rw [Complex.ofReal_pow, ← Complex.mul_conj', map_sum, sum_mul_sum, ← sum_product']
    refine sum_congr rfl fun ⟨m₁, m₂⟩ _ => ?_
    rw [← phase_neg, ← phase_add]
    congr 1; push_cast; ring
  have hmaps : ∀ x ∈ range L ×ˢ range L, (x.1 : ℤ) - (x.2 : ℤ) ∈ Ioo (-(L : ℤ)) (L : ℤ) := by
    intro ⟨m₁, m₂⟩ hx
    have h1 := mem_range.mp (mem_product.mp hx).1
    have h2 := mem_range.mp (mem_product.mp hx).2
    exact mem_Ioo.mpr ⟨by omega, by omega⟩
  have hfib_card : ∀ n ∈ Ioo (-(L : ℤ)) (L : ℤ),
      ((range L ×ˢ range L).filter (fun x => (x.1 : ℤ) - (x.2 : ℤ) = n)).card = L - n.natAbs := by
    intro n hn
    have hlo : -(L : ℤ) < n := (mem_Ioo.mp hn).1
    have hhi : n < (L : ℤ) := (mem_Ioo.mp hn).2
    rw [← card_range (L - n.natAbs)]
    by_cases h0 : 0 ≤ n
    · have hna : (n.natAbs : ℤ) = n := Int.natAbs_of_nonneg h0
      refine Finset.card_bij (fun x _ => x.2) ?_ ?_ ?_
      · intro ⟨m₁, m₂⟩ hx
        have h1 := mem_range.mp (mem_product.mp (mem_filter.mp hx).1).1
        have h2 := mem_range.mp (mem_product.mp (mem_filter.mp hx).1).2
        have heq : (m₁ : ℤ) - (m₂ : ℤ) = n := (mem_filter.mp hx).2
        exact mem_range.mpr (by omega)
      · intro ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ heq
        dsimp only at heq
        have e1 : (a₁ : ℤ) - (b₁ : ℤ) = n := (mem_filter.mp h₁).2
        have e2 : (a₂ : ℤ) - (b₂ : ℤ) = n := (mem_filter.mp h₂).2
        exact Prod.ext (by omega) heq
      · intro b hb
        have hb' := mem_range.mp hb
        refine ⟨(b + n.natAbs, b), ?_, rfl⟩
        exact mem_filter.mpr
          ⟨mem_product.mpr ⟨mem_range.mpr (by omega), mem_range.mpr (by omega)⟩, by omega⟩
    · have hna : (n.natAbs : ℤ) = -n := Int.ofNat_natAbs_of_nonpos (by omega)
      refine Finset.card_bij (fun x _ => x.1) ?_ ?_ ?_
      · intro ⟨m₁, m₂⟩ hx
        have h1 := mem_range.mp (mem_product.mp (mem_filter.mp hx).1).1
        have h2 := mem_range.mp (mem_product.mp (mem_filter.mp hx).1).2
        have heq : (m₁ : ℤ) - (m₂ : ℤ) = n := (mem_filter.mp hx).2
        exact mem_range.mpr (by omega)
      · intro ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ heq
        dsimp only at heq
        have e1 : (a₁ : ℤ) - (b₁ : ℤ) = n := (mem_filter.mp h₁).2
        have e2 : (a₂ : ℤ) - (b₂ : ℤ) = n := (mem_filter.mp h₂).2
        exact Prod.ext heq (by omega)
      · intro a ha
        have ha' := mem_range.mp ha
        refine ⟨(a, a + n.natAbs), ?_, rfl⟩
        exact mem_filter.mpr
          ⟨mem_product.mpr ⟨mem_range.mpr (by omega), mem_range.mpr (by omega)⟩, by omega⟩
  have hsum_eq : ∑ x ∈ range L ×ˢ range L, phase (((x.1 : ℤ) - (x.2 : ℤ) : ℝ) * α) =
      ∑ n ∈ Ioo (-(L : ℤ)) (L : ℤ), (((L - n.natAbs : ℕ) : ℝ) : ℂ) * phase ((n : ℝ) * α) := by
    rw [← sum_fiberwise_of_maps_to hmaps]
    refine sum_congr rfl fun n hn => ?_
    have hconst :
        ∑ x ∈ (range L ×ˢ range L).filter (fun x => (x.1 : ℤ) - (x.2 : ℤ) = n),
            phase (((x.1 : ℤ) - (x.2 : ℤ) : ℝ) * α) =
          ∑ _x ∈ (range L ×ˢ range L).filter (fun x => (x.1 : ℤ) - (x.2 : ℤ) = n),
            phase ((n : ℝ) * α) :=
      sum_congr rfl fun x hx => by
        have heq : ((x.1 : ℤ) - (x.2 : ℤ) : ℤ) = n := (mem_filter.mp hx).2
        congr 1; congr 1; exact_mod_cast heq
    rw [hconst, sum_const, hfib_card n hn, nsmul_eq_mul, Complex.ofReal_natCast]
  unfold fejerKernel
  rw [Complex.ofReal_mul, hnorm_sq, hsum_eq, mul_sum, mul_sum]
  refine sum_congr rfl fun n hn => ?_
  have hlo : -(L : ℤ) < n := (mem_Ioo.mp hn).1
  have hhi : n < (L : ℤ) := (mem_Ioo.mp hn).2
  have hna_le : n.natAbs ≤ L := by omega
  have habs_eq : |(n : ℝ)| = (n.natAbs : ℝ) := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  have hfw : fejerWeight L n = 1 - (n.natAbs : ℝ) / (L : ℝ) := by
    unfold fejerWeight
    rw [habs_eq, max_eq_right]
    have h1 : (n.natAbs : ℝ) / (L : ℝ) ≤ 1 := (div_le_one hLpos).mpr (by exact_mod_cast hna_le)
    linarith
  rw [hfw, ← mul_assoc, ← mul_assoc, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
  congr 1; congr 1
  rw [Nat.cast_sub hna_le]
  field_simp

/-- Lower bound `4 * distInt α ≤ ‖phase α - 1‖` on `ℝ`. -/
theorem norm_phase_sub_one_ge (α : ℝ) : 4 * distInt α ≤ ‖phase α - 1‖ := by
  let t : ℝ := α - (round α : ℝ)
  have ht_half : |t| ≤ 1 / 2 := abs_sub_round α
  have hph : phase α = phase t := phase_eq_of_int_sub (k := round α) (by dsimp [t]; ring)
  rw [hph, phase]
  have he : (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I) =
      Complex.I * ((2 * Real.pi * t : ℝ) : ℂ) := mul_comm _ _
  rw [he, Complex.norm_exp_I_mul_ofReal_sub_one]
  have he2 : 2 * Real.pi * t / 2 = Real.pi * t := by ring
  rw [he2, Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hp := Real.pi_pos
  have hsin := Real.mul_le_sin (x := Real.pi * |t|) (by positivity) (by nlinarith)
  have he3 : 2 / Real.pi * (Real.pi * |t|) = 2 * |t| := by field_simp
  rw [he3] at hsin
  have he4 : |Real.sin (Real.pi * t)| = |Real.sin (Real.pi * |t|)| := by
    rcases abs_cases t with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rw [h1]
    rw [mul_neg, Real.sin_neg, abs_neg]
  rw [he4]
  change 4 * |t| ≤ 2 * |Real.sin (Real.pi * |t|)|
  linarith [le_abs_self (Real.sin (Real.pi * |t|))]

/-- Quadratic off-diagonal decay of the Fejér kernel:
`fejerKernel L α ≤ 1 / (4 L² ‖α‖²)` whenever `distInt α > 0`. -/
theorem fejerKernel_le_inv_sq {L : ℕ} (hL : 1 ≤ L) {α : ℝ} (hα : 0 < distInt α) :
    fejerKernel L α ≤ 1 / (4 * (L : ℝ) ^ 2 * (distInt α) ^ 2) := by
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  have hph_ne : phase α ≠ 1 := by
    intro heq
    have h := norm_phase_sub_one_ge α
    rw [heq, sub_self, norm_zero] at h
    linarith
  have hgeom : ∑ m ∈ range L, phase ((m : ℝ) * α) = (phase ((L : ℝ) * α) - 1) / (phase α - 1) := by
    have hpow : ∀ m : ℕ, phase ((m : ℝ) * α) = (phase α) ^ m := by
      intro m
      induction m with
      | zero => simp [phase_zero]
      | succ k ih =>
        push_cast; rw [add_mul, one_mul, phase_add, ih, pow_succ]
    simp_rw [hpow]
    rw [geom_sum_eq hph_ne, ← hpow L]
  have hnum : ‖phase ((L : ℝ) * α) - 1‖ ≤ 2 := by
    calc ‖phase ((L : ℝ) * α) - 1‖
        ≤ ‖phase ((L : ℝ) * α)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by rw [norm_phase, norm_one]; norm_num
  have hden : 4 * distInt α ≤ ‖phase α - 1‖ := norm_phase_sub_one_ge α
  have hsum_le : ‖∑ m ∈ range L, phase ((m : ℝ) * α)‖ ≤ 1 / (2 * distInt α) := by
    rw [hgeom, norm_div]
    calc ‖phase ((L : ℝ) * α) - 1‖ / ‖phase α - 1‖
        ≤ 2 / (4 * distInt α) := div_le_div₀ (by norm_num) hnum (by positivity) hden
      _ = 1 / (2 * distInt α) := by field_simp; ring
  have hsq : ‖∑ m ∈ range L, phase ((m : ℝ) * α)‖ ^ 2 ≤ 1 / (4 * (distInt α) ^ 2) := by
    have h1 := pow_le_pow_left₀ (norm_nonneg _) hsum_le 2
    have h2 : (1 / (2 * distInt α)) ^ 2 = 1 / (4 * (distInt α) ^ 2) := by ring
    linarith
  unfold fejerKernel
  calc (1 / (L : ℝ) ^ 2) * ‖∑ m ∈ range L, phase ((m : ℝ) * α)‖ ^ 2
      ≤ (1 / (L : ℝ) ^ 2) * (1 / (4 * (distInt α) ^ 2)) :=
        mul_le_mul_of_nonneg_left hsq (by positivity)
    _ = 1 / (4 * (L : ℝ) ^ 2 * (distInt α) ^ 2) := by ring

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

/-! ## Section 2: Arbitrary-Measure Grid Sobolev-Gallagher Sampling -/

private instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

/-- Uniform grid partition point `j / M`. -/
noncomputable def gridCut (M j : ℕ) : ℝ :=
  (j : ℝ) / (M : ℝ)

/-- Pointwise Sobolev cell upper bound: on `[a, b]` with `m (b - a) = 1`,
`g x ≤ m ∫_a^b g + ∫_a^b |g'|`. -/
theorem cell_sobolev_upper {g g' : ℝ → ℝ}
    (hd : ∀ x, HasDerivAt g (g' x) x) (hc : Continuous g')
    {m a b x : ℝ} (hm : 0 < m) (hlen : m * (b - a) = 1) (hx : x ∈ Set.Icc a b) :
    g x ≤ m * (∫ v in a..b, g v) + ∫ v in a..b, |g' v| := by
  have hab := hx.1.trans hx.2
  have hg : Continuous g := continuous_iff_continuousAt.mpr fun v => (hd v).continuousAt
  let V := ∫ v in a..b, |g' v|
  have diff (v : ℝ) (hv : v ∈ Set.Icc a b) : g x - g v ≤ V := by
    have osc (l u : ℝ) (hl : a ≤ l) (hlu : l ≤ u) (hu : u ≤ b) : |g u - g l| ≤ V := by
      rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt (a := l) (b := u)
        (fun t _ => hd t) (hc.intervalIntegrable ..)]
      exact (intervalIntegral.abs_integral_le_integral_abs hlu).trans
        (intervalIntegral.integral_mono_interval hl hlu hu
          (Filter.Eventually.of_forall fun _ => abs_nonneg _) (hc.abs.intervalIntegrable ..))
    rcases le_total v x with h | h
    · exact (le_abs_self _).trans (osc v x hv.1 h hx.2)
    · exact (le_abs_self _).trans ((abs_sub_comm (g x) (g v)).le.trans (osc x v hx.1 h hv.2))
  have hi := intervalIntegral.integral_mono_on (μ := volume) hab
    (f := fun _ : ℝ => g x - V) (g := g) intervalIntegrable_const (hg.intervalIntegrable ..)
    (fun v hv => by linarith [diff v hv])
  rw [intervalIntegral.integral_const, smul_eq_mul] at hi
  have hh := mul_le_mul_of_nonneg_left hi hm.le
  rw [← mul_assoc, hlen, one_mul] at hh
  linarith

/-- General Sobolev grid-sampling inequality for ANY finite measure `μ` on `ℝ`:
if every grid cell `(j/M, (j+1)/M]` has `μ`-mass `≤ B`, then
`∫_0^1 g dμ ≤ B (M ∫_0^1 g + ∫_0^1 |g'|)`. -/
theorem measure_grid_sampling (μ : Measure ℝ) [IsFiniteMeasure μ] (M : ℕ) (hM : 0 < M)
    (B : ℝ) (g g' : ℝ → ℝ) (hg : ∀ x, 0 ≤ g x)
    (hd : ∀ x, HasDerivAt g (g' x) x) (hc : Continuous g')
    (hgrid : ∀ j < M, μ.real (Set.Ioc (gridCut M j) (gridCut M (j + 1))) ≤ B) :
    (∫ v in (0 : ℝ)..1, g v ∂μ) ≤
      B * ((M : ℝ) * (∫ v in (0 : ℝ)..1, g v) + ∫ v in (0 : ℝ)..1, |g' v|) := by
  have hm : (0 : ℝ) < M := by exact_mod_cast hM
  have hcont : Continuous g := continuous_iff_continuousAt.mpr fun v => (hd v).continuousAt
  have hzero : gridCut M 0 = 0 := by simp [gridCut]
  have hone : gridCut M M = 1 := by simp [gridCut, hm.ne']
  have hcell (j : ℕ) (hj : j < M) :
      (∫ x in gridCut M j..gridCut M (j + 1), g x ∂μ) ≤ B *
        ((M : ℝ) * (∫ x in gridCut M j..gridCut M (j + 1), g x) +
          ∫ x in gridCut M j..gridCut M (j + 1), |g' x|) := by
    let a := gridCut M j
    let b := gridCut M (j + 1)
    have hab : a ≤ b := by dsimp [a, b, gridCut]; gcongr; simp
    have hlen : (M : ℝ) * (b - a) = 1 := by dsimp [a, b, gridCut]; push_cast; field_simp; ring
    let C := (M : ℝ) * (∫ x in a..b, g x) + ∫ x in a..b, |g' x|
    have hC : 0 ≤ C := add_nonneg
      (mul_nonneg hm.le (intervalIntegral.integral_nonneg hab fun x _ => hg x))
      (intervalIntegral.integral_nonneg hab fun x _ => abs_nonneg _)
    have hi := intervalIntegral.integral_mono_on (μ := μ) hab (f := g)
      (g := fun _ => C) (hcont.intervalIntegrable ..) intervalIntegrable_const
      (fun x hx => cell_sobolev_upper hd hc hm hlen hx)
    rw [intervalIntegral.integral_of_le (f := fun _ => C) hab,
      MeasureTheory.setIntegral_const, smul_eq_mul] at hi
    exact hi.trans (mul_le_mul_of_nonneg_right (hgrid j hj) hC)
  have hs := Finset.sum_le_sum (s := Finset.range M)
    (fun j hj => hcell j (Finset.mem_range.mp hj))
  simp only [← Finset.mul_sum, Finset.sum_add_distrib] at hs
  rw [intervalIntegral.sum_integral_adjacent_intervals (fun i _ => hcont.intervalIntegrable ..),
    intervalIntegral.sum_integral_adjacent_intervals (fun i _ => hcont.intervalIntegrable ..),
    intervalIntegral.sum_integral_adjacent_intervals (fun i _ => hc.abs.intervalIntegrable ..),
    hzero, hone] at hs
  exact hs

/-- Trigonometric polynomial `∑_{j < M} c j • fourier j` as a continuous map on `AddCircle 1`. -/
noncomputable def circlePoly (M : ℕ) (c : ℕ → ℂ) : C(AddCircle (1 : ℝ), ℂ) :=
  ∑ j ∈ Finset.range M, c j • fourier (j : ℤ)

private theorem circlePoly_eval (M : ℕ) (c : ℕ → ℂ) (t : AddCircle (1 : ℝ)) :
    circlePoly M c t = ∑ j ∈ Finset.range M, c j * fourier (j : ℤ) t := by
  simp [circlePoly, ContinuousMap.sum_apply, smul_eq_mul]

/-- Exact Parseval identity on `[0, 1]` for `circlePoly M c`. -/
theorem circlePoly_parseval (M : ℕ) (c : ℕ → ℂ) :
    (∫ x in (0 : ℝ)..1, ‖circlePoly M c (x : AddCircle (1 : ℝ))‖ ^ 2) =
      ∑ j ∈ Finset.range M, ‖c j‖ ^ 2 := by
  let P := circlePoly M c
  let μ := @AddCircle.haarAddCircle 1 inferInstance
  have hv := (orthonormal_fourier (T := 1)).comp (fun j : ℕ => (j : ℤ)) Nat.cast_injective
  have hI := hv.inner_sum c c (Finset.range M)
  have hlp : ContinuousMap.toLp 2 μ ℂ P =
      ∑ j ∈ Finset.range M, c j • fourierLp (T := 1) 2 (j : ℤ) := by
    simp [P, circlePoly, map_sum, map_smul, fourierLp, μ]
  change inner ℂ _ _ = _ at hI
  dsimp only [Function.comp_apply] at hI
  rw [← hlp, MeasureTheory.ContinuousMap.inner_toLp] at hI
  simp_rw [Complex.mul_conj', Complex.conj_mul', ← Complex.ofReal_pow] at hI
  rw [integral_complex_ofReal (μ := μ) (f := fun x => ‖P x‖ ^ 2),
    ← Complex.ofReal_sum, Complex.ofReal_inj] at hI
  have heq := AddCircle.intervalIntegral_preimage 1 0 (fun x => ‖P x‖ ^ 2)
  simp only [zero_add, AddCircle.volume_eq_smul_haarAddCircle, ENNReal.ofReal_one, one_smul] at heq
  exact heq.trans hI

private noncomputable def circlePolySlope (c : ℕ → ℂ) (j : ℕ) : ℂ :=
  c j * (2 * (Real.pi : ℂ) * Complex.I * j)

private theorem circlePoly_hasDerivAt (M : ℕ) (c : ℕ → ℂ) (x : ℝ) :
    HasDerivAt (fun v : ℝ => circlePoly M c (v : AddCircle (1 : ℝ)))
      (circlePoly M (circlePolySlope c) (x : AddCircle (1 : ℝ))) x := by
  simp only [circlePoly_eval]
  apply HasDerivAt.fun_sum
  intro j _
  convert (hasDerivAt_fourier 1 (j : ℤ) x).const_mul (c j) using 1
  simp [circlePolySlope, mul_assoc]

/-- **Large-Sieve / Sobolev-Gallagher Sampling Inequality for Arbitrary Finite Measures**:
If `μ` puts mass `≤ B` in every cell `(j/M, (j+1)/M]`, then for any trigonometric polynomial
of degree `< M`, `∫_0^1 |P(x)|² dμ(x) ≤ (2 + 4 π²) M B ∑_{j < M} |c j|²`. -/
theorem circlePoly_measure_sampling (μ : Measure ℝ) [IsFiniteMeasure μ] (M : ℕ) (hM : 0 < M)
    (B : ℝ) (hB : 0 ≤ B)
    (hgrid : ∀ j < M, μ.real (Set.Ioc (gridCut M j) (gridCut M (j + 1))) ≤ B) (c : ℕ → ℂ) :
    (∫ x in (0 : ℝ)..1, ‖circlePoly M c (x : AddCircle (1 : ℝ))‖ ^ 2 ∂μ) ≤
      ((2 + 4 * Real.pi ^ 2) * (M : ℝ) * B) * ∑ j ∈ Finset.range M, ‖c j‖ ^ 2 := by
  let P : ℝ → ℂ := fun x => circlePoly M c (x : AddCircle (1 : ℝ))
  let D : ℝ → ℂ := fun x => circlePoly M (circlePolySlope c) (x : AddCircle (1 : ℝ))
  let Q := ∑ j ∈ Finset.range M, ‖c j‖ ^ 2
  have hm : (0 : ℝ) < M := by exact_mod_cast hM
  have hpc : Continuous P := (circlePoly M c).continuous.comp (by fun_prop)
  have hdc : Continuous D := (circlePoly M (circlePolySlope c)).continuous.comp (by fun_prop)
  have hvar : Continuous (fun x => 2 * inner ℝ (P x) (D x)) := by fun_prop
  have htrace := measure_grid_sampling μ M hM B (fun x => ‖P x‖ ^ 2) _
    (fun x => sq_nonneg _) (fun x => (circlePoly_hasDerivAt M c x).norm_sq) hvar hgrid
  have hyoung (x : ℝ) : |2 * inner ℝ (P x) (D x)| ≤ (M : ℝ) * ‖P x‖ ^ 2 + ‖D x‖ ^ 2 / (M : ℝ) := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hy : 2 * ‖P x‖ * ‖D x‖ ≤ (M : ℝ) * ‖P x‖ ^ 2 + ‖D x‖ ^ 2 / (M : ℝ) := by
      field_simp
      nlinarith [sq_nonneg ((M : ℝ) * ‖P x‖ - ‖D x‖)]
    nlinarith [abs_real_inner_le_norm (P x) (D x)]
  have hder : (∫ x in (0 : ℝ)..1, ‖D x‖ ^ 2) ≤ (2 * Real.pi * (M : ℝ)) ^ 2 * Q := by
    rw [show (∫ x in (0 : ℝ)..1, ‖D x‖ ^ 2) = _ from circlePoly_parseval M (circlePolySlope c)]
    dsimp [Q]
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j hj
    have hle : (j : ℝ) ≤ M := by exact_mod_cast (Finset.mem_range.mp hj).le
    have hn : ‖circlePolySlope c j‖ = (2 * Real.pi * (j : ℝ)) * ‖c j‖ := by
      simp [circlePolySlope, abs_of_pos Real.pi_pos, mul_comm, mul_left_comm]
    rw [hn, mul_pow]
    gcongr
  have hmajor : Continuous (fun x : ℝ => (M : ℝ) * ‖P x‖ ^ 2 + ‖D x‖ ^ 2 / (M : ℝ)) := by fun_prop
  have hbound := intervalIntegral.integral_mono_on (μ := volume) (by norm_num : (0 : ℝ) ≤ 1)
    (hvar.abs.intervalIntegrable ..) (hmajor.intervalIntegrable ..) (fun x _ => hyoung x)
  rw [intervalIntegral.integral_add
      (f := fun x => (M : ℝ) * ‖P x‖ ^ 2) (g := fun x => ‖D x‖ ^ 2 / (M : ℝ))
      ((continuous_const.mul (hpc.norm.pow 2)).intervalIntegrable ..)
      (((hdc.norm.pow 2).div_const _).intervalIntegrable ..),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_div] at hbound
  have pval : (∫ x in (0 : ℝ)..1, ‖P x‖ ^ 2) = Q := circlePoly_parseval M c
  rw [pval] at hbound htrace
  apply htrace.trans
  calc _ ≤ B * ((M : ℝ) * Q + ((M : ℝ) * Q + ((2 * Real.pi * (M : ℝ)) ^ 2 * Q) / (M : ℝ))) := by
        gcongr
        exact hbound.trans (by gcongr)
    _ = _ := by field_simp; ring

end GoldbachCircleToolkit

end FejerSamplingKitSection
