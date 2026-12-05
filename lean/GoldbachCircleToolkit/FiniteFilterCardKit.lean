/-
A small pure-Mathlib API for converting finite filter cardinality
statements into elementwise existence statements and conversely.

Both statements are short corollaries of Mathlib lemmas.  The wrappers are kept
because counting arguments need the `card` / `<` forms, while Mathlib states
the `Nonempty` / `⊂` forms:

* `filter_card_pos_iff_exists` is `Finset.card_pos` composed with
  `Finset.filter_nonempty_iff`;
* `filter_card_lt_iff_exists_not` is `Finset.filter_ssubset` composed with
  `Finset.card_lt_card`.

Neither statement needs `[DecidableEq α]`: `Finset.filter` only requires
`[DecidablePred p]`.

Independently authored by @CCCAUCHY; Apache-2.0; Mathlib only.
-/
import Mathlib

namespace GoldbachCircleToolkit.FiniteFilterCard

/-- A filtered finset has positive cardinality exactly when the predicate holds
somewhere.  This is `Finset.card_pos` composed with
`Finset.filter_nonempty_iff`; Mathlib states the two halves separately. -/
theorem filter_card_pos_iff_exists {α : Type*} (s : Finset α) (p : α → Prop)
    [DecidablePred p] :
    0 < (s.filter p).card ↔ ∃ x ∈ s, p x :=
  Finset.card_pos.trans Finset.filter_nonempty_iff

/-- A filter drops at least one element exactly when the predicate fails
somewhere.  This is `Finset.filter_ssubset` (`s.filter p ⊂ s ↔ ∃ x ∈ s, ¬p x`)
composed with `Finset.card_lt_card`; Mathlib has no single lemma in the
`card <` form. -/
theorem filter_card_lt_iff_exists_not {α : Type*} (s : Finset α) (p : α → Prop)
    [DecidablePred p] :
    (s.filter p).card < s.card ↔ ∃ x ∈ s, ¬ p x := by
  constructor
  · intro h
    obtain ⟨x, hxs, hnot⟩ := Finset.exists_mem_notMem_of_card_lt_card h
    exact ⟨x, hxs, fun hp => hnot (Finset.mem_filter.mpr ⟨hxs, hp⟩)⟩
  · rintro ⟨x, hxs, hnot⟩
    exact Finset.card_lt_card (Finset.filter_ssubset.mpr ⟨x, hxs, hnot⟩)

end GoldbachCircleToolkit.FiniteFilterCard
