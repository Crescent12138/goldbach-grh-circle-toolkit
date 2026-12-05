import GoldbachCircleToolkit.ConvexWeightCertificatesKit

namespace GoldbachCircleToolkit
section
open scoped BigOperators
theorem ConvexWeightCertificatesKitDemo (f : Fin 5 → Fin 2 → ℝ) (w : Fin 5 → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hs : ∑ i, w i = 1) :
    ∃ (v : Fin 5 → ℝ) (s : Finset (Fin 5)),
      (∀ i, 0 ≤ v i) ∧ (∑ i, v i = 1) ∧ (∑ i, v i • f i = ∑ i, w i • f i) ∧
      s.card ≤ 3 ∧ (∀ i, i ∉ s → v i = 0) :=
  ConvexWeightCertificates.sparse_weights f w hw hs
end
end GoldbachCircleToolkit
