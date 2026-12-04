import GoldbachCircleToolkit.CubicCurveFourfoldEnergyKit

namespace GoldbachCircleToolkitExamples

open GoldbachCircleToolkit.CubicLayerDivisor
open GoldbachCircleToolkit.CubicLayerDivisor.J3CDW
open GoldbachCircleToolkit.CubicCurveFourfold
open GoldbachCircleToolkit.CubicCurveFourfold.Quad2D

/-- The exact fibre mechanism `J4 <= |A|^2 * J3` at `P = X^3`: the fourfold
two-condition collision count is at most `|A|^2` times the threefold one. -/
theorem cubicCurveFourfoldJ4Demo (A : Finset ℕ) :
    (((Quad A) ×ˢ (Quad A)).filter
        (fun xy => quadSig (Polynomial.X ^ 3) xy.1 = quadSig (Polynomial.X ^ 3) xy.2)).card
      ≤ A.card ^ 2 * (((T A) ×ˢ (T A)).filter
          (fun xy => sigma (Polynomial.X ^ 3) xy.1 = sigma (Polynomial.X ^ 3) xy.2)).card :=
  J4_le_sq_mul_J3 (Polynomial.X ^ 3) A

/-- The cubic two-dimensional fourfold energy bound at `P = X^3` and `eps = 1`:
the two-condition collision count of `A^4` is at most `C * M * |A|^5`. -/
theorem cubicCurveFourfoldEnergyDemo :
    ∃ C : ℝ, 0 < C ∧ ∀ (M : ℕ), 2 ≤ M → ∀ (A : Finset ℕ), A ⊆ Finset.Icc 1 M →
      ((((A ×ˢ A ×ˢ A ×ˢ A) ×ˢ (A ×ˢ A ×ˢ A ×ˢ A)).filter
          (fun xy : (ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ) =>
            (xy.1.1 + xy.1.2.1 + xy.1.2.2.1 + xy.1.2.2.2 =
                xy.2.1 + xy.2.2.1 + xy.2.2.2.1 + xy.2.2.2.2) ∧
            ((Polynomial.X ^ 3 : Polynomial ℤ).eval ((xy.1.1 : ℕ) : ℤ)
                + (Polynomial.X ^ 3 : Polynomial ℤ).eval ((xy.1.2.1 : ℕ) : ℤ)
                + (Polynomial.X ^ 3 : Polynomial ℤ).eval ((xy.1.2.2.1 : ℕ) : ℤ)
                + (Polynomial.X ^ 3 : Polynomial ℤ).eval ((xy.1.2.2.2 : ℕ) : ℤ)
              = (Polynomial.X ^ 3 : Polynomial ℤ).eval ((xy.2.1 : ℕ) : ℤ)
                + (Polynomial.X ^ 3 : Polynomial ℤ).eval ((xy.2.2.1 : ℕ) : ℤ)
                + (Polynomial.X ^ 3 : Polynomial ℤ).eval ((xy.2.2.2.1 : ℕ) : ℤ)
                + (Polynomial.X ^ 3 : Polynomial ℤ).eval ((xy.2.2.2.2 : ℕ) : ℤ)))).card : ℝ)
        ≤ C * (M : ℝ) ^ (1 : ℝ) * (A.card : ℝ) ^ 5 :=
  two_dim_quad_energy_le (Polynomial.X ^ 3) (by simp) (ε := (1 : ℝ)) (by norm_num)

end GoldbachCircleToolkitExamples
