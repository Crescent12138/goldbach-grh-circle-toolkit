/-
# Finite layer-cake (tail-sum) identities

For a natural-valued function `f` on a finite set `s` bounded by `n`, the total
mass `∑ x ∈ s, f x` equals the sum over the layers `i < n` of the number of
points of `s` whose value exceeds `i`.  This is the finite form of the
layer-cake (or tail-sum) representation used throughout sieve theory and
combinatorial number theory: a bound on every layer bounds the total mass.

Mathlib states the two ingredients separately — `Finset.card_filter` converts a
cardinality into a sum of indicators and `Finset.sum_comm` swaps the order of
summation — but has no packaged layer-cake identity for `Finset`.

Independently authored by @CCCAUCHY; Apache-2.0; Mathlib only.
-/
import Mathlib

namespace GoldbachCircleToolkit.FiniteLayerCake

open Finset

variable {α : Type*}

/-- **Layer-cake identity.** For `f x ≤ n` on `s`, the total mass of `f` is the
sum over the layers `i < n` of the number of points with `i < f x`. -/
theorem sum_eq_sum_card_filter_lt (s : Finset α) (f : α → ℕ) {n : ℕ}
    (h : ∀ x ∈ s, f x ≤ n) :
    ∑ x ∈ s, f x = ∑ i ∈ Finset.range n, (s.filter (fun x => i < f x)).card := by
  have hlayer : ∀ x ∈ s, f x = ∑ i ∈ Finset.range n, (if i < f x then 1 else 0) := by
    intro x hx
    rw [← Finset.card_filter]
    have hset : (Finset.range n).filter (fun i => i < f x) = Finset.range (f x) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_range]
      have hxn := h x hx
      omega
    rw [hset, Finset.card_range]
  calc ∑ x ∈ s, f x
      = ∑ x ∈ s, ∑ i ∈ Finset.range n, (if i < f x then 1 else 0) :=
        Finset.sum_congr rfl hlayer
    _ = ∑ i ∈ Finset.range n, ∑ x ∈ s, (if i < f x then 1 else 0) := Finset.sum_comm
    _ = ∑ i ∈ Finset.range n, (s.filter (fun x => i < f x)).card := by
        refine Finset.sum_congr rfl ?_
        intro i _
        rw [Finset.card_filter]

/-- **Weighted layer-cake identity.** With a natural weight `w`, the weighted
mass is the sum over the layers of the weight of the points above the layer. -/
theorem sum_mul_eq_sum_sum_filter_lt (s : Finset α) (w f : α → ℕ) {n : ℕ}
    (h : ∀ x ∈ s, f x ≤ n) :
    ∑ x ∈ s, w x * f x =
      ∑ i ∈ Finset.range n, ∑ x ∈ s.filter (fun x => i < f x), w x := by
  have hlayer : ∀ x ∈ s, f x = ∑ i ∈ Finset.range n, (if i < f x then 1 else 0) := by
    intro x hx
    rw [← Finset.card_filter]
    have hset : (Finset.range n).filter (fun i => i < f x) = Finset.range (f x) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_range]
      have hxn := h x hx
      omega
    rw [hset, Finset.card_range]
  calc ∑ x ∈ s, w x * f x
      = ∑ x ∈ s, w x * (∑ i ∈ Finset.range n, (if i < f x then 1 else 0)) := by
        refine Finset.sum_congr rfl ?_
        intro x hx
        exact congrArg (fun t => w x * t) (hlayer x hx)
    _ = ∑ x ∈ s, ∑ i ∈ Finset.range n, w x * (if i < f x then 1 else 0) := by
        refine Finset.sum_congr rfl ?_
        intro x _
        rw [Finset.mul_sum]
    _ = ∑ i ∈ Finset.range n, ∑ x ∈ s, w x * (if i < f x then 1 else 0) := Finset.sum_comm
    _ = ∑ i ∈ Finset.range n, ∑ x ∈ s.filter (fun x => i < f x), w x := by
        refine Finset.sum_congr rfl ?_
        intro i _
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl ?_
        intro x _
        by_cases hix : i < f x <;> simp [hix]

/-- **Layer bound implies mass bound.** If every layer of `s` has at most `B`
points, then the total mass is at most `n * B`. -/
theorem sum_le_mul_of_forall_card_filter_le (s : Finset α) (f : α → ℕ) {n B : ℕ}
    (h : ∀ x ∈ s, f x ≤ n)
    (hB : ∀ i ∈ Finset.range n, (s.filter (fun x => i < f x)).card ≤ B) :
    ∑ x ∈ s, f x ≤ n * B := by
  rw [sum_eq_sum_card_filter_lt s f h]
  calc ∑ i ∈ Finset.range n, (s.filter (fun x => i < f x)).card
      ≤ ∑ _i ∈ Finset.range n, B := Finset.sum_le_sum hB
    _ = n * B := by simp [Finset.sum_const]

end GoldbachCircleToolkit.FiniteLayerCake
