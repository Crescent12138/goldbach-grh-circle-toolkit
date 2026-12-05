import GoldbachCircleToolkit.CubicCurveThreefoldEnergyKit

namespace GoldbachCircleToolkitExamples

open GoldbachCircleToolkit.CubicLayerDivisor
open GoldbachCircleToolkit.CubicLayerDivisor.J3CDW
open GoldbachCircleToolkit.CubicCurveThreefold

/-- The cubic two-dimensional triple energy bound at `P = X^3` and `eps = 1`:
the two-condition (`sum` and `sum of P`) collision count of `A^3` is at most
`C * M * |A|^3` on every `A subset [1, M]`. -/
theorem cubicCurveThreefoldEnergyDemo :
    ∃ C : ℝ, 0 < C ∧ ∀ (M : ℕ), 2 ≤ M → ∀ (A : Finset ℕ), A ⊆ Finset.Icc 1 M →
      ((((T A) ×ˢ (T A)).filter (fun xy : (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) =>
          sigma (Polynomial.X ^ 3) xy.1 = sigma (Polynomial.X ^ 3) xy.2)).card : ℝ)
        ≤ C * (M : ℝ) ^ (1 : ℝ) * (A.card : ℝ) ^ 3 :=
  cubic_curve_threefold_energy_le (Polynomial.X ^ 3) (by simp) (ε := (1 : ℝ)) (by norm_num)

end GoldbachCircleToolkitExamples
