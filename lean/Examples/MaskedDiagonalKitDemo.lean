import GoldbachCircleToolkit.MaskedDiagonalKit

namespace GoldbachCircleToolkit.MaskedDiagonalKit
section
open scoped BigOperators

namespace MaskedDiagonalAudit

private def terms : Finset ℕ := {0, 1}
private def z (i : ℕ) : ℂ := if i = 0 then 3 else -2

/-- Deleting the negative term leaves diagonal budget 9 and two ordered cross terms of 6. -/
theorem delete_negative_term :
    ‖∑ i ∈ terms.filter (fun i => some i ≠ some 1), z i‖ ^ 2 ≤ 21 := by
  have h := MaskedDiagonal.norm_sq_sum_except_le terms (some 1) z
  have hkeep : terms.filter (fun i => some i ≠ some 1) = {0} := by decide
  have hzero : terms.erase 0 = {1} := by decide
  have hone : terms.erase 1 = {0} := by decide
  have hne : (0 : ℕ) ∉ ({1} : Finset ℕ) := by decide
  have hbudget : (∑ i ∈ terms.filter (fun i => some i ≠ some 1), ‖z i‖ ^ 2) +
      ∑ i ∈ terms, ∑ j ∈ terms.erase i, ‖z i‖ * ‖z j‖ = 21 := by
    rw [hkeep, show terms = {0, 1} from rfl, Finset.sum_insert hne]
    norm_num [z, show ({0, 1} : Finset ℕ).erase 0 = {1} from hzero,
      show ({0, 1} : Finset ℕ).erase 1 = {0} from hone]
  exact h.trans_eq hbudget

/-- The optional-label interface is defined when the original sum is empty and no label is removed. -/
theorem MaskedDiagonalKitDemo :
    ‖∑ i ∈ (∅ : Finset ℕ).filter (fun i => some i ≠ none), z i‖ ^ 2 ≤ 0 := by
  exact (MaskedDiagonal.norm_sq_sum_except_le (∅ : Finset ℕ) none z).trans_eq (by simp)

end MaskedDiagonalAudit
end
end GoldbachCircleToolkit.MaskedDiagonalKit
