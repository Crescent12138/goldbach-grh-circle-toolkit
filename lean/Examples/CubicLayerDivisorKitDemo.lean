import GoldbachCircleToolkit.CubicLayerDivisorKit

namespace GoldbachCircleToolkitExamples

open GoldbachCircleToolkit.CubicLayerDivisor

/-- The explicit divisor bound of the layer engine, instantiated at `eps = 1 / 2`:
`tau n <= C * n^(1/2)` for every `n >= 1` with an explicit constant. -/
theorem cubicLayerDivisorDemo :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → ((Nat.divisors n).card : ℝ) ≤ C * (n : ℝ) ^ (1 / 2 : ℝ) :=
  divisor_card_rpow (ε := (1 / 2 : ℝ)) (by norm_num)

end GoldbachCircleToolkitExamples
