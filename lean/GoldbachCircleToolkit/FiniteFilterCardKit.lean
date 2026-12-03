/-
A small pure-Mathlib API for converting finite filter cardinality
statements into elementwise existence statements and conversely.
Independently authored by @CCCAUCHY; Apache-2.0; Mathlib only.
-/
import Mathlib

namespace GoldbachCircleToolkit.FiniteFilterCard

theorem filter_card_pos_iff_exists {α : Type*} [DecidableEq α]
    (s : Finset α) (p : α → Prop) [DecidablePred p] :
    0 < (s.filter p).card ↔ ∃ x ∈ s, p x := by
  constructor
  · intro h
    obtain ⟨x, hx⟩ := Finset.card_pos.mp h
    exact ⟨x, (Finset.mem_filter.mp hx).1, (Finset.mem_filter.mp hx).2⟩
  · rintro ⟨x, hxs, hp⟩
    exact Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨hxs, hp⟩⟩

theorem filter_card_lt_iff_exists_not {α : Type*} [DecidableEq α]
    (s : Finset α) (p : α → Prop) [DecidablePred p] :
    (s.filter p).card < s.card ↔ ∃ x ∈ s, ¬ p x := by
  constructor
  · intro h
    obtain ⟨x, hxs, hnot⟩ := Finset.exists_mem_notMem_of_card_lt_card h
    have hnotp : ¬ p x := by
      intro hp
      exact hnot (Finset.mem_filter.mpr ⟨hxs, hp⟩)
    exact ⟨x, hxs, hnotp⟩
  · rintro ⟨x, hxs, hnot⟩
    exact Finset.card_lt_card ((Finset.filter_ssubset).2 ⟨x, hxs, hnot⟩)

end GoldbachCircleToolkit.FiniteFilterCard
