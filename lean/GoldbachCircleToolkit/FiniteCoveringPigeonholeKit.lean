/-
# Finite covering and capacity pigeonhole bounds

A finite set that is covered by a family of small sets inherits their total
capacity.  Contrapositively, a sample larger than the total capacity of a
covering family must contain a point outside every member of the family.

This is the abstract form of the standard "exceptional set" counting step in
analytic number theory: a global bound on the size of a bad set does not by
itself control a sparse sample, but it does once the sample is larger than the
total capacity of the bad sets attached to the sample's candidates.

The weighted union bound generalises the local `vonMangoldt` union estimate used
in `ChebyshevKernelSieveKit` from a single weight function to arbitrary
nonnegative real weights.

Independently authored by @CCCAUCHY; Apache-2.0; Mathlib only.
-/
import Mathlib

namespace GoldbachCircleToolkit.FiniteCoveringPigeonhole

open Finset

variable {ι α : Type*}

/-- **Weighted union bound.** The total weight of a finite union is at most the
sum of the total weights of its members, for a nonnegative weight function. -/
theorem sum_biUnion_le [DecidableEq α] (u : Finset ι) (t : ι → Finset α)
    (w : α → ℝ) (hw : ∀ x, 0 ≤ w x) :
    ∑ x ∈ u.biUnion t, w x ≤ ∑ i ∈ u, ∑ x ∈ t i, w x := by
  classical
  induction u using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.biUnion_insert, Finset.sum_insert ha]
      have hsplit : ∑ x ∈ t a ∪ s.biUnion t, w x ≤
          ∑ x ∈ t a, w x + ∑ x ∈ s.biUnion t, w x := by
        have h := Finset.sum_union_inter (s₁ := t a) (s₂ := s.biUnion t) (f := w)
        have hnn : 0 ≤ ∑ x ∈ t a ∩ s.biUnion t, w x :=
          Finset.sum_nonneg fun x _ => hw x
        linarith
      linarith

/-- **Weighted cover bound.** A subset of a finite union has weight at most the
sum of the weights of the members of the union. -/
theorem sum_le_sum_biUnion_of_subset [DecidableEq α] {s : Finset α} {u : Finset ι}
    {t : ι → Finset α} {w : α → ℝ} (hw : ∀ x, 0 ≤ w x) (h : s ⊆ u.biUnion t) :
    ∑ x ∈ s, w x ≤ ∑ i ∈ u, ∑ x ∈ t i, w x :=
  (Finset.sum_le_sum_of_subset_of_nonneg h fun x _ _ => hw x).trans
    (sum_biUnion_le u t w hw)

/-- **Quantitative escape count.** The number of points of `s` lying outside the
union of the family is at least `#s` minus the total cardinality of the family. -/
theorem card_sdiff_biUnion_ge [DecidableEq α] (s : Finset α) (u : Finset ι)
    (t : ι → Finset α) :
    s.card - ∑ i ∈ u, (t i).card ≤ (s \ u.biUnion t).card := by
  classical
  have h1 : (s ∩ u.biUnion t).card + (s \ u.biUnion t).card = s.card :=
    Finset.card_inter_add_card_sdiff s (u.biUnion t)
  have h2 : (s ∩ u.biUnion t).card ≤ ∑ i ∈ u, (t i).card :=
    (Finset.card_le_card Finset.inter_subset_right).trans Finset.card_biUnion_le
  omega

/-- **Weighted escape lemma.** If the total capacity of the family is smaller than
the total weight of the sample, some sample point avoids every member. -/
theorem exists_notMem_of_sum_lt [DecidableEq α] {s : Finset α} {u : Finset ι}
    {t : ι → Finset α} {w : α → ℝ} (hw : ∀ x, 0 ≤ w x)
    (h : ∑ i ∈ u, ∑ x ∈ t i, w x < ∑ x ∈ s, w x) :
    ∃ x ∈ s, ∀ i ∈ u, x ∉ t i := by
  classical
  by_contra hcon
  push Not at hcon
  have hsub : s ⊆ u.biUnion t := fun x hx => Finset.mem_biUnion.mpr (hcon x hx)
  exact absurd (sum_le_sum_biUnion_of_subset hw hsub) (not_le.mpr h)

/-- **Cardinal escape lemma.** If the total cardinality of the family is smaller
than the sample, some sample point avoids every member. -/
theorem exists_notMem_of_sum_card_lt [DecidableEq α] {s : Finset α} {u : Finset ι}
    {t : ι → Finset α} (h : ∑ i ∈ u, (t i).card < s.card) :
    ∃ x ∈ s, ∀ i ∈ u, x ∉ t i := by
  classical
  by_contra hcon
  push Not at hcon
  have hsub : s ⊆ u.biUnion t := fun x hx => Finset.mem_biUnion.mpr (hcon x hx)
  have h1 : s.card ≤ (u.biUnion t).card := Finset.card_le_card hsub
  have h2 : (u.biUnion t).card ≤ ∑ i ∈ u, (t i).card := Finset.card_biUnion_le
  omega

/-- **Uniform capacity escape lemma.** If every member of the family has at most
`b` elements and the sample is larger than `#u * b`, some sample point avoids
every member. -/
theorem exists_notMem_of_card_mul_lt [DecidableEq α] {s : Finset α} {u : Finset ι}
    {t : ι → Finset α} {b : ℕ} (hb : ∀ i ∈ u, (t i).card ≤ b)
    (h : u.card * b < s.card) :
    ∃ x ∈ s, ∀ i ∈ u, x ∉ t i := by
  classical
  refine exists_notMem_of_sum_card_lt ?_
  calc ∑ i ∈ u, (t i).card ≤ ∑ _i ∈ u, b := Finset.sum_le_sum hb
    _ = u.card * b := by simp [Finset.sum_const, mul_comm]
    _ < s.card := h

end GoldbachCircleToolkit.FiniteCoveringPigeonhole
