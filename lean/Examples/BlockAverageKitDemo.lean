/-
End-to-end demo for `GoldbachCircleToolkit.BlockAverageKit`.

Adapted from the public MIT-licensed formalization of Erdős problem 1002 by
Shouqiao Wang (`goldbach-proofs`, `lean/Conjectures/Erdos/P1002.lean`); the
standalone extraction and naming are ours. See `docs/attribution.d/BlockAverageKit.md`.
-/
import GoldbachCircleToolkit.BlockAverageKit

open scoped RealInnerProductSpace

namespace GoldbachCircleToolkitExamples

/-- A block of `h` unit vectors whose pairwise inner products are bounded by `δ`
has squared block-sum norm at most `h + h² δ`. -/
theorem blockAverageKitDemo {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {h : ℕ} (f : ℕ → E) {δ : ℝ} (hδ : 0 ≤ δ)
    (hf : ∀ i < h, ‖f i‖ ≤ 1)
    (hc : ∀ i < h, ∀ k < h, i < k → |⟪f i, f k⟫| ≤ δ) :
    ‖∑ i ∈ Finset.range h, f i‖ ^ 2 ≤ (h : ℝ) + h ^ 2 * δ :=
  GoldbachCircleToolkit.inner_block_sq_le f hδ hf hc

end GoldbachCircleToolkitExamples
