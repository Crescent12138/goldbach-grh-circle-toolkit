import Mathlib
import Conjectures.Goldbach.DynExceptionEnergy
import Conjectures.Goldbach.DynBlockFirstMass
import Conjectures.Goldbach.DynBlockCollisionBudget

/-!
Skeleton for the frozen proposition
`L-goldbach-dyn-short-restricted-power-saving`.

The short-window exponent is 13/225 (Li, Theorem 6).  The frozen statement asks
for the restricted-summand version with a power saving.  The lemmas below are
fully proved and isolate the exact analytic input that is missing: a uniform
window-scale second moment for the restricted representation count.
-/

namespace DynShortRestricted

open Finset

/-- Window length, exponent 13/225. -/
noncomputable def W (y : ℕ) : ℕ := Nat.floor ((y : ℝ) ^ ((13 : ℝ) / 225))

/-- The square-root prime band. -/
def P (X : ℕ) : Finset ℕ := (Finset.Icc (Nat.sqrt X) (2 * Nat.sqrt X)).filter Nat.Prime

/-- Restricted representation count. -/
def R (X n : ℕ) : ℕ := ((P X).filter (fun p => p ≤ n ∧ Nat.Prime (n - p))).card

/-- The expected main term scale. -/
noncomputable def M (X : ℕ) : ℝ := Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 2

/-- A window is contained in the dyadic range. -/
def InRange (X y : ℕ) : Prop := X ≤ y ∧ y + W y ≤ 2 * X

/-- A verified window always has at most its own length many exceptions. -/
lemma card_exceptions_le_window (R : ℕ → ℕ → ℕ) (X y : ℕ) :
    ((Finset.Icc y (y + W y)).filter (fun n => Even n ∧ R X n = 0)).card ≤ W y + 1 := by
  calc ((Finset.Icc y (y + W y)).filter (fun n => Even n ∧ R X n = 0)).card
      ≤ (Finset.Icc y (y + W y)).card := card_le_card (filter_subset _ _)
    _ = W y + 1 := by
        rw [Nat.card_Icc]
        omega

/-- The exception-energy inequality in the shape used by the proposition: a uniform
positive baseline `b` on the window forces the zero count to be controlled by the
second moment around that baseline. -/
lemma zeros_mul_sq_le_energy (E : Finset ℕ) (r b : ℕ → ℝ) (L : ℝ) (hL : 0 < L)
    (hb : ∀ n ∈ E, L ≤ b n) :
    ((E.filter (fun n => r n = 0)).card : ℝ) * L ^ 2 ≤ ∑ n ∈ E, (r n - b n) ^ 2 :=
  Conjectures.Goldbach.DynExceptionEnergy E r b L hL hb

/-- If the second moment around the baseline is smaller than the baseline squared by
a factor `C * X ^ (-delta)`, then the number of exceptions in that window obeys the
same relative bound.  This is the exact reduction used by the frozen statement. -/
lemma window_bound_of_energy (E : Finset ℕ) (r b : ℕ → ℝ) (L C δ : ℝ) (X : ℕ)
    (hL : 0 < L) (hb : ∀ n ∈ E, L ≤ b n)
    (h : ∑ n ∈ E, (r n - b n) ^ 2 ≤ C * (E.card : ℝ) * (X : ℝ) ^ (-δ) * L ^ 2) :
    ((E.filter (fun n => r n = 0)).card : ℝ) ≤ C * (E.card : ℝ) * (X : ℝ) ^ (-δ) := by
  have hL2 : (0 : ℝ) < L ^ 2 := by positivity
  have hz := zeros_mul_sq_le_energy E r b L hL hb
  have hmain : ((E.filter (fun n => r n = 0)).card : ℝ) * L ^ 2
      ≤ (C * (E.card : ℝ) * (X : ℝ) ^ (-δ)) * L ^ 2 := by
    calc ((E.filter (fun n => r n = 0)).card : ℝ) * L ^ 2
        ≤ ∑ n ∈ E, (r n - b n) ^ 2 := hz
      _ ≤ C * (E.card : ℝ) * (X : ℝ) ^ (-δ) * L ^ 2 := h
      _ = (C * (E.card : ℝ) * (X : ℝ) ^ (-δ)) * L ^ 2 := by ring
  exact (mul_le_mul_iff_of_pos_right hL2).mp hmain

/-- Even numbers in the dyadic range. -/
def E (X : ℕ) : Finset ℕ := (Finset.Icc X (2 * X)).filter Even

/-- The block length used by the verified collision budget, about `X ^ (3/4)`. -/
noncomputable def Wb (X : ℕ) : ℕ := Nat.sqrt X * Nat.sqrt (Nat.sqrt X)

/-- One block of the verified collision budget. -/
noncomputable def B (X y : ℕ) : Finset ℕ := (E X).filter (fun n => y ≤ n ∧ n < y + Wb X)

/-- The block length is at least the square-root scale. -/
lemma Wb_ge_sqrt (X : ℕ) : Nat.sqrt X ≤ Wb X := by
  unfold Wb
  rcases Nat.eq_zero_or_pos X with hX | hX
  · subst hX
    simp
  · have h1 : 1 ≤ Nat.sqrt X := Nat.sqrt_pos.mpr hX
    have h2 : 1 ≤ Nat.sqrt (Nat.sqrt X) := Nat.sqrt_pos.mpr (by omega)
    calc Nat.sqrt X = Nat.sqrt X * 1 := by ring
      _ ≤ Nat.sqrt X * Nat.sqrt (Nat.sqrt X) := Nat.mul_le_mul_left _ h2

/-- A block has at most its own length many entries. -/
lemma block_card_le (X y : ℕ) : (B X y).card ≤ Wb X := by
  unfold B E
  calc (((Finset.Icc X (2 * X)).filter Even).filter (fun n => y ≤ n ∧ n < y + Wb X)).card
      ≤ (Finset.Ico y (y + Wb X)).card := by
        apply card_le_card
        intro n hn
        simp only [mem_filter, mem_Ico] at hn ⊢
        exact ⟨hn.2.1, hn.2.2⟩
    _ = Wb X := by rw [Nat.card_Ico]; omega

/-- The verified block-scale second moment, restated in the notation of this file. -/
theorem block_second_moment :
    ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X → ∀ y : ℕ, X ≤ y → y + Wb X ≤ 2 * X →
      ∑ n ∈ B X y, ((R X n : ℝ)) ^ 2 ≤ C * (Wb X : ℝ) * (M X) ^ 2 := by
  obtain ⟨C, hC, X₀, hX₀⟩ := Conjectures.Goldbach.DynBlockCollisionBudget
  refine ⟨C, hC, X₀, ?_⟩
  intro X hX y hy hy2
  exact hX₀ X hX y hy hy2

/-- The even numbers of one window. -/
noncomputable def Ew (y : ℕ) : Finset ℕ := (Finset.Icc y (y + W y)).filter Even

/-- The window length never exceeds the position, so windows are shorter than the
dyadic scale. -/
lemma W_le_self {y : ℕ} (hy : 1 ≤ y) : W y ≤ y := by
  have hy1 : (1 : ℝ) ≤ (y : ℝ) := by exact_mod_cast hy
  have hle : (y : ℝ) ^ ((13 : ℝ) / 225) ≤ (y : ℝ) ^ (1 : ℝ) := by
    apply Real.rpow_le_rpow_of_exponent_le hy1
    norm_num
  unfold W
  calc Nat.floor ((y : ℝ) ^ ((13 : ℝ) / 225)) ≤ Nat.floor ((y : ℝ) ^ (1 : ℝ)) :=
        Nat.floor_mono hle
    _ = y := by rw [Real.rpow_one, Nat.floor_natCast]

/-- The window length is monotone in the position. -/
lemma W_mono : Monotone W := by
  intro a b hab
  unfold W
  apply Nat.floor_mono
  apply Real.rpow_le_rpow (by positivity)
  exact_mod_cast hab
  norm_num

/-- A window has at most its own length many even numbers. -/
lemma Ew_card_le (y : ℕ) : (Ew y).card ≤ W y + 1 := by
  calc (Ew y).card ≤ (Finset.Icc y (y + W y)).card := card_le_card (filter_subset _ _)
    _ = W y + 1 := by
        rw [Nat.card_Icc]
        omega

/-- Vanishing of the restricted count is the same as having no admissible prime
from the square-root band. -/
lemma R_eq_zero_iff (X n : ℕ) :
    R X n = 0 ↔ ∀ p ∈ P X, p ≤ n → ¬ Nat.Prime (n - p) := by
  unfold R
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  simp only [not_and]

/-- The restricted count never exceeds the size of the prime band. -/
lemma R_le_band (X n : ℕ) : R X n ≤ (P X).card := by
  unfold R
  exact card_filter_le _ _

/-- The prime band has at most twice its radius many elements. -/
lemma band_card_le (X : ℕ) : (P X).card ≤ 2 * Nat.sqrt X + 1 := by
  unfold P
  calc ((Finset.Icc (Nat.sqrt X) (2 * Nat.sqrt X)).filter Nat.Prime).card
      ≤ (Finset.Icc (Nat.sqrt X) (2 * Nat.sqrt X)).card := card_filter_le _ _
    _ = 2 * Nat.sqrt X + 1 - Nat.sqrt X := by rw [Nat.card_Icc]
    _ ≤ 2 * Nat.sqrt X + 1 := by omega

/-- Cauchy-Schwarz in the form used at block scale: a lower bound `S` on the total
mass and an upper bound `B` on the second moment force a positive proportion of
points where the function does not vanish. -/
lemma sq_mass_le_nonzero_card (s : Finset ℕ) (r : ℕ → ℝ) (B S : ℝ) (hS0 : 0 ≤ S)
    (hB : ∑ n ∈ s, (r n) ^ 2 ≤ B) (hS : S ≤ ∑ n ∈ s, r n) :
    S ^ 2 ≤ ((s.card - (s.filter (fun n => r n = 0)).card : ℕ) : ℝ) * B := by
  set t := s.filter (fun n => r n ≠ 0) with ht
  have hsplit : ∑ n ∈ s, r n = ∑ n ∈ t, r n := by
    rw [ht, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro n _
    by_cases h : r n = 0
    · simp [h]
    · simp [h]
  have hsub : t ⊆ s := by
    rw [ht]
    exact Finset.filter_subset _ _
  have hsum2 : ∑ n ∈ t, (r n) ^ 2 ≤ B :=
    le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)) hB
  have hcs := sq_sum_le_card_mul_sum_sq (s := t) (f := r)
  have hcardt : t.card = (s.filter (fun n => ¬ r n = 0)).card := by
    rw [ht]
  have hadd := Finset.card_filter_add_card_filter_not (s := s) (p := fun n => r n = 0)
  have hcardnat : t.card = s.card - (s.filter (fun n => r n = 0)).card := by
    rw [hcardt]
    omega
  have hcard : (t.card : ℝ) = ((s.card - (s.filter (fun n => r n = 0)).card : ℕ) : ℝ) := by
    rw [hcardnat]
  calc S ^ 2 ≤ (∑ n ∈ s, r n) ^ 2 := pow_le_pow_left₀ hS0 hS 2
    _ = (∑ n ∈ t, r n) ^ 2 := by rw [hsplit]
    _ ≤ (t.card : ℝ) * ∑ n ∈ t, (r n) ^ 2 := hcs
    _ ≤ (t.card : ℝ) * B := by
        exact mul_le_mul_of_nonneg_left hsum2 (Nat.cast_nonneg _)
    _ = ((s.card - (s.filter (fun n => r n = 0)).card : ℕ) : ℝ) * B := by rw [hcard]

/-- At block scale, a mass lower bound and the verified second moment force a
positive proportion of non-vanishing entries. -/
theorem block_nonzero_lower (S : ℝ) (hS0 : 0 ≤ S) :
    ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X → ∀ y : ℕ, X ≤ y → y + Wb X ≤ 2 * X →
      S ≤ ∑ n ∈ B X y, (R X n : ℝ) →
      S ^ 2 ≤ (((B X y).card - ((B X y).filter (fun n => R X n = 0)).card : ℕ) : ℝ)
        * (C * (Wb X : ℝ) * (M X) ^ 2) := by
  obtain ⟨C, hC, X₀, hX₀⟩ := block_second_moment
  refine ⟨C, hC, X₀, ?_⟩
  intro X hX y hy hy2 hmass
  have h := sq_mass_le_nonzero_card (B X y) (fun n => (R X n : ℝ))
    (C * (Wb X : ℝ) * (M X) ^ 2) S hS0 (hX₀ X hX y hy hy2) hmass
  simpa only [Nat.cast_eq_zero] using h

/-- The main term squared in the shape used by the block budget. -/
lemma M_sq_eq {X : ℕ} (hX : 2 ≤ X) : (M X) ^ 2 = (X : ℝ) / (Real.log (X : ℝ)) ^ 4 := by
  have hx : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hl : (0 : ℝ) < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast hX)
  have hx2 : (Real.sqrt (X : ℝ)) ^ 2 = (X : ℝ) := Real.sq_sqrt hx.le
  unfold M
  rw [div_pow, hx2]
  ring_nf

/-- The main term is positive once `X` is at least two. -/
lemma M_pos {X : ℕ} (hX : 2 ≤ X) : 0 < M X := by
  have hx : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hl : (0 : ℝ) < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast hX)
  unfold M
  positivity

/-- The real form of the statement, kept separate so that the analytic gap is
visible in one place. -/
def Frozen : Prop :=
  ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X → ∀ y : ℕ, InRange X y →
    (((Finset.Icc y (y + W y)).filter (fun n => Even n ∧ R X n = 0)).card : ℝ)
      ≤ C * ((W y : ℝ) + 1) * (X : ℝ) ^ (-δ)

/-- The frozen proposition follows from a single window-scale second-moment
estimate with a power saving.  This is a *sufficient* condition, not a
necessary one, and it is expected to be FALSE as stated below: it centers the
variance at `M X`, whereas the numerical mean of the restricted count is about
`3.6 * M X`.  A useful reduction should recenter at the true main term. -/
theorem frozen_of_window_energy (C δ : ℝ) (hC : 0 < C) (hδ : 0 < δ) (X₀ : ℕ)
    (hX₀ : 2 ≤ X₀)
    (hlocal : ∀ X : ℕ, X₀ ≤ X → ∀ y : ℕ, InRange X y →
      ∑ n ∈ Ew y, ((R X n : ℝ) - M X) ^ 2
        ≤ C * ((Ew y).card : ℝ) * (X : ℝ) ^ (-δ) * (M X) ^ 2) :
    Frozen := by
  refine ⟨C, δ, hC, hδ, X₀, ?_⟩
  intro X hX y hy
  have hL : 0 < M X := M_pos (le_trans hX₀ hX)
  have hcardR : ((Ew y).card : ℝ) ≤ (W y : ℝ) + 1 := by
    exact_mod_cast Ew_card_le y
  have hXδ : (0 : ℝ) ≤ (X : ℝ) ^ (-δ) := Real.rpow_nonneg (Nat.cast_nonneg X) _
  have hb : ∀ n ∈ Ew y, M X ≤ (fun _ => M X) n := fun n _ => le_rfl
  have hbound := window_bound_of_energy (Ew y) (fun n => (R X n : ℝ)) (fun _ => M X)
    (M X) C δ X hL hb (hlocal X hX y hy)
  have hset : ((Finset.Icc y (y + W y)).filter (fun n => Even n ∧ R X n = 0))
      = (Ew y).filter (fun n => (R X n : ℝ) = 0) := by
    unfold Ew
    rw [Finset.filter_filter]
    apply Finset.filter_congr
    intro n _
    simp only [Nat.cast_eq_zero]
  rw [hset]
  refine le_trans hbound ?_
  have step1 : C * ((Ew y).card : ℝ) ≤ C * ((W y : ℝ) + 1) :=
    mul_le_mul_of_nonneg_left hcardR hC.le
  exact mul_le_mul_of_nonneg_right step1 hXδ

/-- The single missing analytic input, named explicitly. -/
def WindowEnergyGap : Prop :=
  ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ ∃ X₀ : ℕ, 2 ≤ X₀ ∧
    ∀ X : ℕ, X₀ ≤ X → ∀ y : ℕ, InRange X y →
      ∑ n ∈ Ew y, ((R X n : ℝ) - M X) ^ 2
        ≤ C * ((Ew y).card : ℝ) * (X : ℝ) ^ (-δ) * (M X) ^ 2

/-- The platform's frozen proposition, conditional on `WindowEnergyGap`.
The conclusion is the curried form used by the frozen statement. -/
theorem _root_.Conjectures.Goldbach.DynShortRestrictedPowerSaving
    (h : WindowEnergyGap) :
let W := fun y : ℕ => Nat.floor ((y : ℝ) ^ ((13 : ℝ) / 225)); let P := fun X : ℕ => (Finset.Icc (Nat.sqrt X) (2 * Nat.sqrt X)).filter Nat.Prime; let R := fun (X n : ℕ) => ((P X).filter (fun p => p ≤ n ∧ Nat.Prime (n-p))).card; ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀, ∀ y : ℕ, X ≤ y → y + W y ≤ 2 * X → (((Finset.Icc y (y + W y)).filter (fun n => Even n ∧ R X n = 0)).card : ℝ) ≤ C * ((W y : ℝ) + 1) * (X : ℝ) ^ (-δ) := by
  obtain ⟨C, δ, hC, hδ, X₀, hX₀, hlocal⟩ := h
  have hF : Frozen := frozen_of_window_energy C δ hC hδ X₀ hX₀ hlocal
  obtain ⟨C', δ', hC', hδ', X₀', hrest⟩ := hF
  exact ⟨C', δ', hC', hδ', X₀', fun X hX y h1 h2 => hrest X hX y ⟨h1, h2⟩⟩

end DynShortRestricted
