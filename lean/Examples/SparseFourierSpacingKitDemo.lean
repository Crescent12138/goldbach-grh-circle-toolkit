import GoldbachCircleToolkit.SparseFourierSpacingKit

namespace GoldbachCircleToolkit
section
open scoped BigOperators
open MeasureTheory
theorem SparseFourierSpacingKitDemo (a : ℤ → ℂ) (s : Finset ℤ) :
    (∫ t : AddCircle (1 : ℝ), ‖∑ i ∈ s, a i * fourier i t‖^2 ∂AddCircle.haarAddCircle)
      = ∑ i ∈ s, ‖a i‖^2 :=
  SparseFourierSpacingKit.SparseRowParseval.haar_finset s id (fun _ _ _ _ h => h) a
end
end GoldbachCircleToolkit
