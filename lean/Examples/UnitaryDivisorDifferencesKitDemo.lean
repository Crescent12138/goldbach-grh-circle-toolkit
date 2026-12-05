import GoldbachCircleToolkit.UnitaryDivisorDifferencesKit

namespace GoldbachCircleToolkit
section
open UnitaryDivisorDifferences in
theorem UnitaryDivisorDifferencesKitDemo (w : Fin 3 → ℝ) (P : Polynomial ℝ) (h : P.natDegree < 3) (x : ℝ) :
    alternating Finset.univ w P.eval x = 0 :=
  alternating_polynomial_eq_zero _ _ _ _ (by simpa using h)
end
end GoldbachCircleToolkit
