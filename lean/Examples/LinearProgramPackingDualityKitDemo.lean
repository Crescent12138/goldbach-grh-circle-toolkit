import GoldbachCircleToolkit.LinearProgramPackingDualityKit

namespace GoldbachCircleToolkitExamples

open GoldbachCircleToolkit.LinearProgramPackingDuality

/-- Instantiates `lp_strong_duality_eq` on a 1-constraint, 1-variable LP
`max { x | x ≥ 0, x ≤ 1 }` to obtain an optimal primal-dual pair. -/
theorem linearProgramStrongDualityDemo :
    ∃ (x y : Fin 1 → ℝ),
      (∀ j ∈ (Finset.univ : Finset (Fin 1)), 0 ≤ x j) ∧
      (∀ i ∈ (Finset.univ : Finset (Fin 1)),
        ∑ j ∈ (Finset.univ : Finset (Fin 1)), (1 : ℝ) * x j ≤ 1) ∧
      (∀ i ∈ (Finset.univ : Finset (Fin 1)), 0 ≤ y i) ∧
      (∀ j ∈ (Finset.univ : Finset (Fin 1)),
        1 ≤ ∑ i ∈ (Finset.univ : Finset (Fin 1)), y i * (1 : ℝ)) ∧
      ∑ j ∈ (Finset.univ : Finset (Fin 1)), (1 : ℝ) * x j =
        ∑ i ∈ (Finset.univ : Finset (Fin 1)), (1 : ℝ) * y i := by
  refine lp_strong_duality_eq Finset.univ Finset.univ
    (fun _ _ => (1 : ℝ)) (fun _ => 1) (fun _ => 1) ?_ ?_
  · refine ⟨fun _ => 0, fun _ _ => le_refl 0, fun _ _ => ?_⟩
    simp
  · refine ⟨fun _ => 1, fun _ _ => zero_le_one, fun _ _ => ?_⟩
    simp

/-- Instantiates `von_neumann_minimax` on a 2x2 zero-sum game matrix. -/
theorem vonNeumannMinimaxDemo :
    let M : Fin 2 → Fin 2 → ℝ := fun i j => if i = j then 1 else -1
    ∃ (p q : Fin 2 → ℝ) (v : ℝ),
      (∀ i ∈ (Finset.univ : Finset (Fin 2)), 0 ≤ p i) ∧
      (∑ i ∈ (Finset.univ : Finset (Fin 2)), p i = 1) ∧
      (∀ j ∈ (Finset.univ : Finset (Fin 2)), 0 ≤ q j) ∧
      (∑ j ∈ (Finset.univ : Finset (Fin 2)), q j = 1) ∧
      (∀ j ∈ (Finset.univ : Finset (Fin 2)),
        v ≤ ∑ i ∈ (Finset.univ : Finset (Fin 2)), p i * M i j) ∧
      (∀ i ∈ (Finset.univ : Finset (Fin 2)),
        ∑ j ∈ (Finset.univ : Finset (Fin 2)), M i j * q j ≤ v) := by
  exact von_neumann_minimax Finset.univ Finset.univ Finset.univ_nonempty Finset.univ_nonempty _

end GoldbachCircleToolkitExamples
