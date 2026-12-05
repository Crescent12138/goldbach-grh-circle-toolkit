import GoldbachCircleToolkit.UnitaryDivisorDifferencesKit

namespace GoldbachCircleToolkit
section
open UnitaryDivisorDifferences in
theorem UnitaryDivisorDifferencesKitDemo (w : Fin 3 → ℝ) (P : Polynomial ℝ) (h : P.natDegree < 3) (x : ℝ) :
    alternating Finset.univ w P.eval x = 0 :=
  alternating_polynomial_eq_zero _ _ _ _ (by simpa using h)
end

open scoped BigOperators
open UnitaryDivisorDifferences in
/-- Apply the logarithmic finite difference on the three prime-power choices of 30. -/
theorem alternating_log_divisors_thirty (P : Polynomial ℝ) (x : ℝ) (hP : P.natDegree < 3) :
    (∑ S ∈ (30 : ℕ).primeFactors.powerset, (-1 : ℝ) ^ S.card *
      P.eval (x + Real.log (primePowerProduct 30 S : ℝ))) = 0 := by
  have hcard : (30 : ℕ).primeFactors.card = 3 := by
    change (2 * (3 * 5) : ℕ).primeFactors.card = 3
    rw [Nat.primeFactors_mul (a := 2) (b := 3 * 5) (by decide) (by decide),
      Nat.primeFactors_mul (a := 3) (b := 5) (by decide) (by decide),
      (by decide : Nat.Prime 2).primeFactors, (by decide : Nat.Prime 3).primeFactors,
      (by decide : Nat.Prime 5).primeFactors]
    decide
  exact alternating_log_primePower_eq_zero 30 P x (hcard.symm ▸ hP)

end GoldbachCircleToolkit
