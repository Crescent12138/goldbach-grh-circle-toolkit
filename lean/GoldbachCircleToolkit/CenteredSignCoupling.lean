import Mathlib

/-!
# Centered sign couplings for finite sums

A real signed row of total zero has equal positive and negative masses.
The normalized product of these marginals gives a nonnegative coupling.
The theorems `sum_signed_eq_coupled_diff` and `sum_coupled_diff_eq_filter_ne`
rewrite a signed test as a sum of oriented pair differences and remove pairs
with equal responses. The theorem `sum_signed_eq_sum_balanced_class_diff`
applies the construction separately to balanced classes.

Adapted from the contributors' own finite sign-coupling development.
-/

open scoped BigOperators

namespace GoldbachCircleToolkit.CenteredSignCoupling

variable {I R : Type*}

/-- A zero signed total gives equal positive and negative masses. -/
theorem sum_posPart_eq_sum_negPart (s : Finset I) (a : I → ℝ)
    (hzero : ∑ i ∈ s, a i = 0) :
    (∑ i ∈ s, (a i)⁺) = ∑ i ∈ s, (a i)⁻ := by
  apply sub_eq_zero.mp
  rwa [← Finset.sum_sub_distrib, Finset.sum_congr rfl (fun i _ => posPart_sub_negPart (a i))]

/-- A coupling uses the positive masses as row totals and the negative
masses as column totals. -/
structure IsCoupling (s : Finset I) (a : I → ℝ) (γ : I → I → ℝ) : Prop where
  nonneg : ∀ i ∈ s, ∀ j ∈ s, 0 ≤ γ i j
  row : ∀ i ∈ s, (∑ j ∈ s, γ i j) = (a i)⁺
  col : ∀ j ∈ s, (∑ i ∈ s, γ i j) = (a j)⁻

/-- The product of the two marginals, divided by their common mass.
It is the zero coupling when both masses vanish. -/
noncomputable def productCoupling (s : Finset I) (a : I → ℝ) (i j : I) : ℝ :=
  (a i)⁺ * (a j)⁻ / ∑ k ∈ s, (a k)⁺

theorem isCoupling_product (s : Finset I) (a : I → ℝ) (hzero : ∑ i ∈ s, a i = 0) :
    IsCoupling s a (productCoupling s a) := by
  let M := ∑ k ∈ s, (a k)⁺
  have hpos : 0 ≤ M := Finset.sum_nonneg fun i _ => posPart_nonneg (a i)
  have hneg : (∑ i ∈ s, (a i)⁻) = M := (sum_posPart_eq_sum_negPart s a hzero).symm
  change IsCoupling s a (fun i j => (a i)⁺ * (a j)⁻ / M)
  refine ⟨fun i _ j _ => div_nonneg (mul_nonneg (posPart_nonneg _) (negPart_nonneg _)) hpos,
    ?_, ?_⟩
  · intro i hi
    by_cases hM : M = 0
    · have hi0 : (a i)⁺ = 0 := le_antisymm
        ((Finset.single_le_sum (f := fun k => (a k)⁺) (fun k _ => posPart_nonneg (a k)) hi).trans_eq hM)
        (posPart_nonneg _)
      simp [hM, hi0]
    · rw [← Finset.sum_div, ← Finset.mul_sum, hneg, mul_div_cancel_right₀ _ hM]
  · intro j hj
    by_cases hM : M = 0
    · have hj0 : (a j)⁻ = 0 := le_antisymm
        ((Finset.single_le_sum (f := fun k => (a k)⁻) (fun k _ => negPart_nonneg (a k)) hj).trans_eq
          (hneg.trans hM)) (negPart_nonneg _)
      simp [hM, hj0]
    · rw [← Finset.sum_div, ← Finset.sum_mul]
      exact mul_div_cancel_left₀ _ hM

/-- Any coupling reconstructs the signed test as an oriented difference
between the positive and negative positions. -/
theorem sum_signed_eq_coupled_diff (s : Finset I) (a z : I → ℝ) (γ : I → I → ℝ)
    (hγ : IsCoupling s a γ) :
    (∑ i ∈ s, a i * z i) = ∑ i ∈ s, ∑ j ∈ s, γ i j * (z i - z j) := by
  have hrow : (∑ i ∈ s, ∑ j ∈ s, γ i j * z i) = ∑ i ∈ s, (a i)⁺ * z i := by
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [← Finset.sum_mul, hγ.row i hi]
  have hcol : (∑ i ∈ s, ∑ j ∈ s, γ i j * z j) = ∑ j ∈ s, (a j)⁻ * z j := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [← Finset.sum_mul, hγ.col j hj]
  simp_rw [mul_sub, Finset.sum_sub_distrib]
  rw [hrow, hcol, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← sub_mul, posPart_sub_negPart]

/-- Restricting the coupling to unequal test values preserves the full
paired difference. This includes removal of pairs sharing the same value
of any endpoint label through which the test factors. -/
theorem sum_coupled_diff_eq_filter_ne (s : Finset I) (z : I → ℝ) (γ : I → I → ℝ) :
    (∑ i ∈ s, ∑ j ∈ s, γ i j * (z i - z j)) =
      ∑ i ∈ s, ∑ j ∈ s.filter (fun j => z i ≠ z j), γ i j * (z i - z j) := by
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases heq : z i = z j <;> simp [heq]

/-- Couplings in each residue class may be combined after partitioning the
original signed sum by those actual classes. -/
theorem sum_signed_eq_sum_class_coupled_diff [DecidableEq R]
    (s : Finset I) (classes : Finset R) (residue : I → R) (a z : I → ℝ)
    (γ : R → I → I → ℝ) (hcover : ∀ i ∈ s, residue i ∈ classes)
    (hγ : ∀ r ∈ classes, IsCoupling (s.filter (fun i => residue i = r)) a (γ r)) :
    (∑ i ∈ s, a i * z i) = ∑ r ∈ classes,
      ∑ i ∈ s.filter (fun i => residue i = r), ∑ j ∈ s.filter (fun j => residue j = r),
        γ r i j * (z i - z j) := by
  rw [← Finset.sum_fiberwise_of_maps_to hcover (fun i => a i * z i)]
  exact Finset.sum_congr rfl (fun r hr => sum_signed_eq_coupled_diff _ a z (γ r) (hγ r hr))

/-- If each actual residue class is balanced, a canonical nonnegative pairing
within that class suffices for the combined difference identity. -/
theorem sum_signed_eq_sum_balanced_class_diff [DecidableEq R]
    (s : Finset I) (classes : Finset R) (residue : I → R) (a z : I → ℝ)
    (hcover : ∀ i ∈ s, residue i ∈ classes)
    (hzero : ∀ r ∈ classes, ∑ i ∈ s.filter (fun i => residue i = r), a i = 0) :
    (∑ i ∈ s, a i * z i) = ∑ r ∈ classes,
      ∑ i ∈ s.filter (fun i => residue i = r), ∑ j ∈ s.filter (fun j => residue j = r),
        productCoupling (s.filter (fun k => residue k = r)) a i j * (z i - z j) := by
  exact sum_signed_eq_sum_class_coupled_diff s classes residue a z _ hcover
    (fun r hr => isCoupling_product _ a (hzero r hr))

end GoldbachCircleToolkit.CenteredSignCoupling
