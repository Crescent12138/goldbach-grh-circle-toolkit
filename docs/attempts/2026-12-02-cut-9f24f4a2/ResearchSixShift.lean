import Mathlib

open scoped BigOperators
open Classical

namespace SixShift

abbrev Shift (a : Fin 6 → ℕ) : ℕ := ∑ i : Fin 6, 2 ^ (a i + 1)

abbrev Represents (N : ℕ) (e : ℝ) : Prop :=
  ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧
    ∃ a : Fin 6 → ℕ, N = p + q + Shift a ∧ (Shift a : ℝ) ≤ (N : ℝ) ^ e

noncomputable def count (N : ℕ) (e : ℝ) : ℕ :=
  {z ∈ (Finset.range (N + 1)).product
    (Fintype.piFinset fun _ : Fin 6 => Finset.range (N + 1)) |
      Nat.Prime z.1 ∧ Nat.Prime (N - (z.1 + Shift z.2)) ∧
        (Shift z.2 : ℝ) ≤ (N : ℝ) ^ e}.card

theorem count_pos_iff (N : ℕ) (e : ℝ) : 0 < count N e ↔ Represents N e := by
  classical
  constructor
  · intro hc
    obtain ⟨⟨p,a⟩, hz⟩ := Finset.card_pos.mp hc
    obtain ⟨_, hp, hq, hbudget⟩ := Finset.mem_filter.mp hz
    change Nat.Prime (N - (p + Shift a)) at hq
    have hqpos := hq.pos
    refine ⟨p, N - (p + Shift a), hp, hq, a, ?_, hbudget⟩
    omega
  · rintro ⟨p,q,hp,hq,a,hN,hbudget⟩
    have hpN : p < N + 1 := by omega
    have ha (i : Fin 6) : a i < N + 1 := by
      have hpow : 2 ^ (a i + 1) ≤ Shift a :=
        Finset.single_le_sum (f := fun j => 2 ^ (a j + 1))
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      have hlt : a i + 1 < 2 ^ (a i + 1) := Nat.lt_two_pow_self
      omega
    have hqEq : N - (p + Shift a) = q := by omega
    exact Finset.card_pos.mpr ⟨(p,a), Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr hpN,
        Fintype.mem_piFinset.mpr fun i => Finset.mem_range.mpr (ha i)⟩,
        hp, hqEq.symm ▸ hq, hbudget⟩⟩

abbrev EventuallyRep (e : ℝ) : Prop :=
  ∃ T : ℕ, ∀ N : ℕ, T ≤ N → Even N → Represents N e

abbrev EventuallyCount (e : ℝ) : Prop :=
  ∃ T : ℕ, ∀ N : ℕ, T ≤ N → Even N → 0 < count N e

theorem eventual_iff (e : ℝ) : EventuallyCount e ↔ EventuallyRep e := by
  constructor
  · rintro ⟨T, h⟩
    exact ⟨T, fun N hN he => (count_pos_iff N e).mp (h N hN he)⟩
  · rintro ⟨T, h⟩
    exact ⟨T, fun N hN he => (count_pos_iff N e).mpr (h N hN he)⟩

theorem eventual_mono {e f : ℝ} (hef : e ≤ f) (h : EventuallyRep e) :
    EventuallyRep f := by
  obtain ⟨T,hT⟩ := h
  refine ⟨max 1 T, ?_⟩
  intro N hN heven
  have h1 : 1 ≤ N := (le_max_left 1 T).trans hN
  have h1r : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast h1
  obtain ⟨p,q,hp,hq,a,hs,hb⟩ := hT N ((le_max_right 1 T).trans hN) heven
  exact ⟨p,q,hp,hq,a,hs,hb.trans (Real.rpow_le_rpow_of_exponent_le h1r hef)⟩

-- Both aliases copy the entire frozen statement, including its repeated hypotheses.
abbrev Frozen9f24 : Prop :=
  ∀ x1 ≤ (1 : ℝ), (0 : ℝ) < x1 → x1 ≤ (1 : ℝ) → ∃ (x5 : ℕ), ∀ (x6 : ℕ), x5 ≤ x6 → Even x6 → ∃ (x9 : ℕ) (x10 : ℕ), Nat.Prime x9 ∧ Nat.Prime x10 ∧ ∃ (x11 : Fin (6 : ℕ) → ℕ), x6 = x9 + x10 + ∑ x12 : Fin (6 : ℕ), (2 : ℕ) ^ (x11 x12 + (1 : ℕ)) ∧ (↑(∑ x12 : Fin (6 : ℕ), (2 : ℕ) ^ (x11 x12 + (1 : ℕ))) : ℝ) ≤ (↑x6 : ℝ) ^ x1

abbrev Frozen6d5a : Prop :=
  ∀ (x1 : ℝ), (0 : ℝ) < x1 → (0 : ℝ) < x1 → ∃ (x4 : ℕ), ∀ (x5 : ℕ), x4 ≤ x5 → Even x5 → (0 : ℕ) < {x8 ∈ (Finset.range (x5 + (1 : ℕ))).product (Fintype.piFinset fun (x8 : Fin (6 : ℕ)) => Finset.range (x5 + (1 : ℕ))) | Nat.Prime x8.1 ∧ Nat.Prime (x5 - (x8.1 + ∑ x9 : Fin (6 : ℕ), (2 : ℕ) ^ (x8.2 x9 + (1 : ℕ)))) ∧ (↑(∑ x9 : Fin (6 : ℕ), (2 : ℕ) ^ (x8.2 x9 + (1 : ℕ))) : ℝ) ≤ (↑x5 : ℝ) ^ x1}.card

theorem frozen_iff : Frozen9f24 ↔ Frozen6d5a := by
  constructor
  · intro h e he _
    have hpos : 0 < min e 1 := lt_min he zero_lt_one
    have hle : min e 1 ≤ (1 : ℝ) := min_le_right _ _
    have hrep : EventuallyRep (min e 1) := h _ hle hpos hle
    exact (eventual_iff e).mpr (eventual_mono (min_le_left e 1) hrep)
  · intro h e _ he _
    exact (eventual_iff e).mp (h e he he)

theorem frozen_iff_below_quarter :
    Frozen9f24 ↔ ∀ e : ℝ, 0 < e → e < 1 / 4 → EventuallyRep e := by
  constructor
  · intro h e he heq
    have h1 : e ≤ 1 := by linarith
    exact h e h1 he h1
  · intro h e _ he _
    let d : ℝ := min e (1 / 8)
    have hd0 : 0 < d := lt_min he (by norm_num)
    have hdq : d < 1 / 4 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
    exact eventual_mono (min_le_left _ _) (h d hd0 hdq)

-- Checking any sequence of positive budgets tending down to zero suffices.
theorem frozen_iff_small_sequence (budget : ℕ → ℝ) (hpos : ∀ k, 0 < budget k)
    (hsmall : ∀ e : ℝ, 0 < e → ∃ k, budget k ≤ e) :
    Frozen9f24 ↔ ∀ k, EventuallyCount (budget k) := by
  constructor
  · intro h k
    exact (frozen_iff.mp h) _ (hpos k) (hpos k)
  · intro h e _ he _
    obtain ⟨k,hk⟩ := hsmall e he
    exact eventual_mono hk ((eventual_iff _).mp (h k))

theorem frozen_iff_reciprocals :
    Frozen9f24 ↔ ∀ k : ℕ, EventuallyCount (1 / (k + 1 : ℝ)) := by
  apply frozen_iff_small_sequence
  · intro k
    positivity
  · intro e he
    obtain ⟨k,hk⟩ := exists_nat_one_div_lt he
    exact ⟨k,hk.le⟩

#print axioms count_pos_iff
#print axioms frozen_iff
#print axioms frozen_iff_below_quarter
#print axioms frozen_iff_small_sequence
#print axioms frozen_iff_reciprocals

end SixShift
