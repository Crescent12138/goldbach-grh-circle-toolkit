import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.Complex.Norm
import Mathlib.Tactic.NormNum
/-! 对有限复行删标签，用保留的对角质量及异项绝对和界定剩余能量。 Source and attribution: see the module card. -/

namespace GoldbachCircleToolkit.MaskedDiagonalKit
section
open scoped BigOperators

namespace MaskedDiagonal

variable {ι E : Type*} [DecidableEq ι] [SeminormedAddCommGroup E]

/-- Keep exactly the diagonal terms of the retained set and bound the off-diagonal terms by
the sum over all ordered pairs of distinct indices in the original set. -/
theorem norm_sq_sum_subset_le (terms keep : Finset ι) (hkeep : keep ⊆ terms) (z : ι → E) :
    ‖∑ i ∈ keep, z i‖ ^ 2 ≤ (∑ i ∈ keep, ‖z i‖ ^ 2) +
      ∑ i ∈ terms, ∑ j ∈ terms.erase i, ‖z i‖ * ‖z j‖ := by
  have split_row (i : ι) (hi : i ∈ keep) :
      (∑ j ∈ keep, ‖z i‖ * ‖z j‖) = ‖z i‖ ^ 2 + ∑ j ∈ keep.erase i, ‖z i‖ * ‖z j‖ := by
    rw [pow_two, Finset.add_sum_erase keep (fun j => ‖z i‖ * ‖z j‖) hi]
  have extend_row (i : ι) :
      (∑ j ∈ keep.erase i, ‖z i‖ * ‖z j‖) ≤ ∑ j ∈ terms.erase i, ‖z i‖ * ‖z j‖ :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset_erase i hkeep)
      (fun j _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
  calc
    _ ≤ (∑ i ∈ keep, ‖z i‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le keep z) 2
    _ = ∑ i ∈ keep, ∑ j ∈ keep, ‖z i‖ * ‖z j‖ := by
      rw [pow_two, Finset.sum_mul_sum]
    _ = (∑ i ∈ keep, ‖z i‖ ^ 2) + ∑ i ∈ keep, ∑ j ∈ keep.erase i, ‖z i‖ * ‖z j‖ := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl split_row
    _ ≤ _ := by
      apply add_le_add le_rfl
      refine (Finset.sum_le_sum fun i _ => extend_row i).trans ?_
      exact Finset.sum_le_sum_of_subset_of_nonneg hkeep fun i _ _ =>
        Finset.sum_nonneg fun j _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)

/-- Apply the same estimate to any decidable mask, including the mask that keeps no terms. -/
theorem norm_sq_sum_filter_le (terms : Finset ι) (keep : ι → Prop) [DecidablePred keep]
    (z : ι → E) :
    ‖∑ i ∈ terms.filter keep, z i‖ ^ 2 ≤ (∑ i ∈ terms.filter keep, ‖z i‖ ^ 2) +
      ∑ i ∈ terms, ∑ j ∈ terms.erase i, ‖z i‖ * ‖z j‖ :=
  norm_sq_sum_subset_le terms _ (Finset.filter_subset _ _) z

/-- An arbitrary optional label deletes its one matching term, or keeps all terms for `none`. -/
theorem norm_sq_sum_except_le (terms : Finset ι) (drop : Option ι) (z : ι → E) :
    ‖∑ i ∈ terms.filter (fun i => some i ≠ drop), z i‖ ^ 2 ≤
      (∑ i ∈ terms.filter (fun i => some i ≠ drop), ‖z i‖ ^ 2) +
      ∑ i ∈ terms, ∑ j ∈ terms.erase i, ‖z i‖ * ‖z j‖ :=
  norm_sq_sum_filter_le terms (fun i => some i ≠ drop) z

end MaskedDiagonal
end
end GoldbachCircleToolkit.MaskedDiagonalKit
