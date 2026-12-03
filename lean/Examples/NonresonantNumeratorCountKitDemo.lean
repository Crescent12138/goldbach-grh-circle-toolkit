import GoldbachCircleToolkit.NonresonantNumeratorCountKit

namespace GoldbachCircleToolkitExamples

open GoldbachCircleToolkit.NonresonantNumerators

/-- Multiplication by 8 modulo 12 sends no reduced numerator within distance 3 of 0 or 12. -/
theorem nonresonantNumeratorCountDemo : (closeNumerators 12 8 (1 / 4)).card = 0 := by
  have bound := card_closeNumerators_le 12 8 (1 / 4) (by decide) (by decide)
  have hgcd : Nat.gcd 8 12 = 4 := by decide
  rw [hgcd] at bound
  norm_num at bound
  exact Finset.card_eq_zero.mpr bound

end GoldbachCircleToolkitExamples
