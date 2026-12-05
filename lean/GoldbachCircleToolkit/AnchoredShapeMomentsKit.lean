import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
/-! Normalize tuples by their minimum coordinate and count the available translations. -/

namespace GoldbachCircleToolkit.AnchoredShapeMomentsKit
section
open scoped BigOperators

namespace AnchoredShape

variable {I : Type*} [Fintype I] {m : ℕ}

private def values (f : I → ℕ) : Finset ℕ := Finset.univ.image f

private theorem mem_values (f : I → ℕ) (i : I) : f i ∈ values f :=
  Finset.mem_image_of_mem _ (Finset.mem_univ _)

variable [Nonempty I]

private theorem values_nonempty (f : I → ℕ) : (values f).Nonempty :=
  Finset.univ_nonempty.image f

/-- The least coordinate of a nonempty finite tuple. -/
def minimum (f : I → ℕ) : ℕ := (values f).min' (values_nonempty f)

/-- The greatest coordinate of a nonempty finite tuple. -/
def maximum (f : I → ℕ) : ℕ := (values f).max' (values_nonempty f)

theorem minimum_le (f : I → ℕ) (i : I) : minimum f ≤ f i :=
  Finset.min'_le _ _ (mem_values f i)

theorem le_minimum (f : I → ℕ) (n : ℕ) (h : ∀ i, n ≤ f i) : n ≤ minimum f := by
  apply Finset.le_min'
  intro x hx
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
  exact h i

theorem le_maximum (f : I → ℕ) (i : I) : f i ≤ maximum f :=
  Finset.le_max' _ _ (mem_values f i)

theorem maximum_le (f : I → ℕ) (n : ℕ) (h : ∀ i, f i ≤ n) : maximum f ≤ n := by
  apply Finset.max'_le
  intro x hx
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
  exact h i

theorem exists_minimum (f : I → ℕ) : ∃ i, f i = minimum f := by
  obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (Finset.min'_mem (values f) (values_nonempty f))
  exact ⟨i, hi⟩

theorem exists_maximum (f : I → ℕ) : ∃ i, f i = maximum f := by
  obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (Finset.max'_mem (values f) (values_nonempty f))
  exact ⟨i, hi⟩

/-- A shape is a tuple in the original box with at least one zero coordinate. -/
abbrev Shape (I : Type*) (m : ℕ) := {s : I → Fin m // ∃ i, (s i).val = 0}

noncomputable instance : Fintype (Shape I m) := by
  classical
  infer_instance

/-- The greatest coordinate of an anchored shape. -/
def span (s : Shape I m) : ℕ := maximum (fun i => (s.val i).val)

theorem minimum_shape (s : Shape I m) : minimum (fun i => (s.val i).val) = 0 := by
  obtain ⟨i, hi⟩ := s.property
  exact Nat.eq_zero_of_le_zero ((minimum_le _ i).trans_eq hi)

/-- The translation parameter of a tuple. -/
def origin (a : I → Fin m) : ℕ := minimum (fun i => (a i).val)

/-- Subtract the minimum from every coordinate, preserving the order of the coordinates. -/
def normalize (a : I → Fin m) : Shape I m := by
  refine ⟨fun i => ⟨(a i).val - origin a, (Nat.sub_le _ _).trans_lt (a i).isLt⟩, ?_⟩
  obtain ⟨i, hi⟩ := exists_minimum (fun i => (a i).val)
  exact ⟨i, Nat.sub_eq_zero_of_le hi.le⟩

theorem translation_bound_iff (s : Shape I m) (d : ℕ) :
    d + span s < m ↔ d < m - span s := by omega

/-- Counting valid translations in the original box gives `m - span s`. -/
theorem card_valid_translations (s : Shape I m) :
    ((Finset.range m).filter (fun d => d + span s < m)).card = m - span s := by
  have h : (Finset.range m).filter (fun d => d + span s < m) =
      Finset.range (m - span s) := by
    ext d
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [h, Finset.card_range]

/-- Reconstruct a tuple by adding an admissible translation to its shape. -/
def reconstruct (s : Shape I m) (d : Fin (m - span s)) : I → Fin m := fun i =>
  ⟨d.val + (s.val i).val, (Nat.add_le_add_left (le_maximum (fun i => (s.val i).val) i) _).trans_lt
    ((translation_bound_iff s d.val).2 d.isLt)⟩

theorem origin_add_span_normalize_lt (a : I → Fin m) : origin a + span (normalize a) < m := by
  obtain ⟨i, hi⟩ := exists_maximum (fun i => ((normalize a).val i).val)
  change (a i).val - origin a = span (normalize a) at hi
  have hmin : origin a ≤ (a i).val := minimum_le _ i
  have hi_lt : (a i).val < m := (a i).isLt
  omega

@[simp] theorem origin_reconstruct (s : Shape I m) (d : Fin (m - span s)) :
    origin (reconstruct s d) = d.val := by
  apply Nat.le_antisymm
  · obtain ⟨i, hi⟩ := s.property
    have h : origin (reconstruct s d) ≤ d.val + (s.val i).val := minimum_le _ i
    simpa [hi] using h
  · apply le_minimum
    intro i
    exact Nat.le_add_right _ _

@[simp] theorem normalize_reconstruct (s : Shape I m) (d : Fin (m - span s)) :
    normalize (reconstruct s d) = s := by
  apply Subtype.ext
  funext i
  apply Fin.ext
  change d.val + (s.val i).val - origin (reconstruct s d) = (s.val i).val
  simp

/-- Tuples in the box correspond bijectively to an anchored shape and its translation. -/
def tupleEquiv (I : Type*) [Fintype I] [Nonempty I] (m : ℕ) :
    (I → Fin m) ≃ Σ s : Shape I m, Fin (m - span s) where
  toFun a := ⟨normalize a, ⟨origin a,
    (translation_bound_iff _ _).1 (origin_add_span_normalize_lt a)⟩⟩
  invFun p := reconstruct p.1 p.2
  left_inv a := by
    funext i
    apply Fin.ext
    change origin a + ((a i).val - origin a) = (a i).val
    have hmin : origin a ≤ (a i).val := minimum_le _ i
    omega
  right_inv := by
    rintro ⟨s, d⟩
    have hs := normalize_reconstruct s d
    refine Sigma.ext hs ?_
    exact (Fin.heq_ext_iff (congrArg (fun s : Shape I m => m - span s) hs)).2
      (origin_reconstruct s d)

open Classical in
/-- Regroup any finite tuple sum, first by shape and then by translation within that shape. -/
theorem sum_tuples_by_shape {A : Type*} [AddCommMonoid A] (f : (I → Fin m) → A) :
    (∑ a, f a) = ∑ s : Shape I m, ∑ d : Fin (m - span s), f (reconstruct s d) := by
  calc
    _ = ∑ p : Σ s : Shape I m, Fin (m - span s), f (reconstruct p.1 p.2) := by
      exact Fintype.sum_equiv (tupleEquiv I m) _ _
        (fun a => congrArg f ((tupleEquiv I m).left_inv a).symm)
    _ = _ := Fintype.sum_sigma _

open Classical in
/-- A translation-invariant weight is counted once for each admissible translation. -/
theorem sum_tuples_of_shape {A : Type*} [AddCommMonoid A] (f : Shape I m → A) :
    (∑ a : I → Fin m, f (normalize a)) = ∑ s : Shape I m, (m - span s) • f s := by
  rw [sum_tuples_by_shape]
  simp

end AnchoredShape
end
end GoldbachCircleToolkit.AnchoredShapeMomentsKit
