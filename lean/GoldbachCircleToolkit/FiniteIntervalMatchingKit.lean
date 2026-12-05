import Mathlib

/-!
# Matching finite intervals with weighted points

Distinct witnesses give a lower bound on the number of points. If their total
positive integral weight is at most the number of intervals, the witnesses
exhaust the points and every point has weight one.
-/

namespace GoldbachCircleToolkit.FiniteIntervalMatching

/-- Saturation for disjoint predicates on a finite set of weighted points. -/
theorem exists_equiv_of_disjoint_hits {ι α : Type*} [Fintype ι]
    (s : Finset α) (w : α → ℕ) (P : ι → α → Prop)
    (hit : ∀ i, ∃ x ∈ s, P i x)
    (unique_index : ∀ x ∈ s, ∀ i j, P i x → P j x → i = j)
    (positive : ∀ x ∈ s, 0 < w x) (budget : ∑ x ∈ s, w x ≤ Fintype.card ι) :
    ∃ e : ι ≃ ↥s, (∀ i, P i (e i).val) ∧ ∀ x ∈ s, w x = 1 := by
  classical
  choose point mem satisfies using hit
  let f (i : ι) : ↥s := ⟨point i, mem i⟩
  have inj : Function.Injective f := by
    intro i j h
    have eq : point i = point j := congrArg Subtype.val h
    exact unique_index _ (mem j) i j (eq ▸ satisfies i) (satisfies j)
  have lower : Fintype.card ι ≤ s.card := by
    simpa using Fintype.card_le_of_injective f inj
  have card_le_mass : s.card ≤ ∑ x ∈ s, w x := by
    calc
      s.card = ∑ _x ∈ s, (1 : ℕ) := by simp
      _ ≤ ∑ x ∈ s, w x := Finset.sum_le_sum fun x hx => Nat.succ_le_of_lt (positive x hx)
  have eq_card : Fintype.card ι = Fintype.card ↥s := by
    simpa using le_antisymm lower (card_le_mass.trans budget)
  have bij := (Fintype.bijective_iff_injective_and_card f).mpr ⟨inj, eq_card⟩
  refine ⟨Equiv.ofBijective f bij, satisfies, ?_⟩
  intro x hx
  by_contra h
  have hxw := positive x hx
  have strict := Finset.sum_lt_sum (s := s) (f := fun _ => 1) (g := w)
    positive ⟨x, hx, by omega⟩
  have : s.card < ∑ y ∈ s, w y := by simpa using strict
  omega

/-- Each strictly separated closed interval contains exactly its matched point. -/
theorem exists_equiv_of_separated_intervals {n : ℕ} {α β : Type*} [LinearOrder β]
    (s : Finset α) (w : α → ℕ) (coord : α → β) (lo hi : Fin n → β)
    (separated : ∀ i j, i < j → hi i < lo j)
    (hit : ∀ i, ∃ x ∈ s, coord x ∈ Set.Icc (lo i) (hi i))
    (positive : ∀ x ∈ s, 0 < w x) (budget : ∑ x ∈ s, w x ≤ n) :
    ∃ e : Fin n ≃ ↥s, (∀ i, coord (e i).val ∈ Set.Icc (lo i) (hi i)) ∧
      ∀ x ∈ s, w x = 1 := by
  apply exists_equiv_of_disjoint_hits s w (fun i x => coord x ∈ Set.Icc (lo i) (hi i))
    hit _ positive (by simpa using budget)
  intro x _ i j hi_mem hj_mem
  rcases lt_trichotomy i j with h | h | h
  · exact False.elim ((separated i j h).not_ge (hj_mem.1.trans hi_mem.2))
  · exact h
  · exact False.elim ((separated j i h).not_ge (hi_mem.1.trans hj_mem.2))

end GoldbachCircleToolkit.FiniteIntervalMatching
