import Mathlib

namespace WeightedPeeling

open Finset

private theorem weight_eq_erase_add_row {α : Type*} [DecidableEq α]
    (S : Finset α) (w : α → α → ℕ)
    (hsym : ∀ t u, w t u = w u t) (hdiag : ∀ t, w t t = 0)
    {v : α} (hv : v ∈ S) :
    (∑ t ∈ S, ∑ u ∈ S, w t u) =
      (∑ t ∈ S.erase v, ∑ u ∈ S.erase v, w t u) + 2 * (∑ u ∈ S, w v u) := by
  have hcolumn : (∑ t ∈ S.erase v, w t v) = ∑ u ∈ S, w v u := by
    calc
      (∑ t ∈ S.erase v, w t v) = ∑ u ∈ S.erase v, w v u :=
        sum_congr rfl fun u _ => hsym u v
      _ = ∑ u ∈ S, w v u := by
        simpa only [hdiag, zero_add] using S.add_sum_erase (w v) hv
  rw [← S.add_sum_erase (fun t => ∑ u ∈ S, w t u) hv]
  have hrows :
      (∑ t ∈ S.erase v, ∑ u ∈ S, w t u) =
        ∑ t ∈ S.erase v, (w t v + ∑ u ∈ S.erase v, w t u) :=
    sum_congr rfl fun t _ => (S.add_sum_erase (w t) hv).symm
  rw [hrows, sum_add_distrib, hcolumn]
  omega

/-- Removing vertices with row weight at most their cost gives an induced set whose
remaining rows exceed their costs. The total weight lost is at most twice the cost
of the removed vertices. -/
theorem exists_peeling {α : Type*} [DecidableEq α]
    (S : Finset α) (w : α → α → ℕ) (c : α → ℕ)
    (hsym : ∀ t u, w t u = w u t) (hdiag : ∀ t, w t t = 0) :
    ∃ T ⊆ S, (∀ t ∈ T, c t < ∑ u ∈ T, w t u) ∧
      (∑ t ∈ S, ∑ u ∈ S, w t u) ≤
        (∑ t ∈ T, ∑ u ∈ T, w t u) + 2 * (∑ t ∈ S \ T, c t) := by
  classical
  refine Finset.eraseInduction (S := S) (p := fun U =>
    ∃ T ⊆ U, (∀ t ∈ T, c t < ∑ u ∈ T, w t u) ∧
      (∑ t ∈ U, ∑ u ∈ U, w t u) ≤
        (∑ t ∈ T, ∑ u ∈ T, w t u) + 2 * (∑ t ∈ U \ T, c t)) ?_
  intro S ih
  by_cases hcore : ∀ t ∈ S, c t < ∑ u ∈ S, w t u
  · exact ⟨S, Subset.rfl, hcore, by simp⟩
  push Not at hcore
  obtain ⟨v, hv, hlow⟩ := hcore
  obtain ⟨T, hT, hTrow, hTweight⟩ := ih v hv
  have hvT : v ∉ T := fun h => notMem_erase v S (hT h)
  have hdiff : (S \ T).erase v = S.erase v \ T := by
    ext t
    simp only [mem_erase, mem_sdiff]
    tauto
  have hcost : c v + (∑ t ∈ S.erase v \ T, c t) = ∑ t ∈ S \ T, c t := by
    simpa only [hdiff] using (S \ T).add_sum_erase c (mem_sdiff.mpr ⟨hv, hvT⟩)
  refine ⟨T, hT.trans (erase_subset v S), hTrow, ?_⟩
  calc
      (∑ t ∈ S, ∑ u ∈ S, w t u) =
        (∑ t ∈ S.erase v, ∑ u ∈ S.erase v, w t u) + 2 * (∑ u ∈ S, w v u) :=
      weight_eq_erase_add_row S w hsym hdiag hv
      _ ≤ (∑ t ∈ T, ∑ u ∈ T, w t u) + 2 * (∑ t ∈ S \ T, c t) := by omega

end WeightedPeeling

#print axioms WeightedPeeling.exists_peeling
