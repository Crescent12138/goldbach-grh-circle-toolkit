import GoldbachCircleToolkit.FarWindowZeroClassKit

namespace GoldbachCircleToolkitExamples

open GoldbachCircleToolkit.FarWindowZeroClass

/-- The far-window vanishing theorem for `P = X^3` at the window `[10, 11]`
(`X = 10`, `L = 1`) and the empty set: `P'(10) = 300` dominates
`4 * |3 * 1 * 10 + 0| * 1^2 + 4 * |1| * 1^3 = 124`, so the frozen motif set is
empty at every ambient bound `M`. -/
theorem farWindowZeroClassDemo :
    ∀ M : ℕ, (MSet (Polynomial.X ^ 3) M ∅).card = 0 := by
  refine mother_zero_of_far_window (Polynomial.X ^ 3) (by simp) 10 1 ∅ ?_ ?_
  · intro a ha
    simp at ha
  · simp only [Polynomial.coeff_X_pow]
    norm_num

end GoldbachCircleToolkitExamples
