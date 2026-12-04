/-
Copyright (c) 2026 LiLiuSpectralResearch (LLSR). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Standalone drop-in example shard for `TriangularMobiusCancellationKit`.
-/
import GoldbachCircleToolkit.TriangularMobiusCancellationKit

namespace GoldbachCircleToolkitExamples.TriangularMobiusCancellationKitDemo

open GoldbachCircleToolkit

/-- Balanced `(2, 3)` rational profile (`TriangularMobiusCancellationKit`):
`a = (1/2, 1/2)` and `b = (1/3, 1/3, 1/3)` have quadratic triangular sum `2`. -/
theorem triangularMobiusBalancedDemo :
    TriangularMobiusCancellation.signedTriangle
        (Finset.univ : Finset (Fin 2)) (Finset.univ : Finset (Fin 3))
        ![(1 / 2 : ℝ), 1 / 2] ![(1 / 3 : ℝ), 1 / 3, 1 / 3]
        TriangularMobiusCancellation.quadraticKernel = 2 := by
  have ha : TriangularMobiusCancellation.profileSum (Finset.univ : Finset (Fin 2))
      ![(1 / 2 : ℝ), 1 / 2] = 1 := by
    simp [TriangularMobiusCancellation.profileSum, Fin.sum_univ_two]
    norm_num
  have hb : TriangularMobiusCancellation.profileSum (Finset.univ : Finset (Fin 3))
      ![(1 / 3 : ℝ), 1 / 3, 1 / 3] = 1 := by
    simp [TriangularMobiusCancellation.profileSum, Fin.sum_univ_three]
    norm_num
  have hodd := TriangularMobiusCancellation.signedTriangle_quadratic_odd
    (Finset.univ : Finset (Fin 2)) (Finset.univ : Finset (Fin 3))
    ![(1 / 2 : ℝ), 1 / 2] ![(1 / 3 : ℝ), 1 / 3, 1 / 3]
    Finset.univ_nonempty Finset.univ_nonempty ha hb (by norm_num)
  rw [hodd]
  have hprod : TriangularMobiusCancellation.signedTriangle
      (Finset.univ : Finset (Fin 2)) (Finset.univ : Finset (Fin 3))
      ![(1 / 2 : ℝ), 1 / 2] ![(1 / 3 : ℝ), 1 / 3, 1 / 3]
      TriangularMobiusCancellation.productKernel = 1 := by
    have h23 := TriangularMobiusCancellation.twoThree_triangle_eq_response
      TriangularMobiusCancellation.productKernel
      (fun v _ => by simp [TriangularMobiusCancellation.productKernel])
      (fun u _ => by simp [TriangularMobiusCancellation.productKernel])
      (a := (1 / 2 : ℝ)) (x := (1 / 3 : ℝ)) (y := (1 / 3 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hright : ![(1 / 3 : ℝ), 1 / 3, 1 - 1 / 3 - 1 / 3] = ![(1 / 3 : ℝ), 1 / 3, 1 / 3] := by
      ext i; fin_cases i <;> norm_num
    have hleft : ![(1 / 2 : ℝ), 1 - 1 / 2] = ![(1 / 2 : ℝ), 1 / 2] := by
      ext i; fin_cases i <;> norm_num
    rw [hleft, hright] at h23
    rw [h23]
    norm_num [TriangularMobiusCancellation.profileResponse,
      TriangularMobiusCancellation.responseBase,
      TriangularMobiusCancellation.productKernel,
      TriangularMobiusCancellation.halfCut]
  rw [hprod]
  norm_num

/-- Singleton-edge cancellation (`TriangularMobiusCancellationKit`): when one slot is
a singleton `{0}` with weight `1` and the other has `2 ≤ T.card`, the quadratic
triangular alternating sum vanishes. -/
theorem triangularMobiusSingletonEdgeDemo {κ : Type*} [DecidableEq κ]
    (T : Finset κ) (b : κ → ℝ) (hT : 2 ≤ T.card)
    (hbpos : ∀ j ∈ T, 0 < b j)
    (hbnorm : TriangularMobiusCancellation.profileSum T b = 1) :
    TriangularMobiusCancellation.signedTriangle ({0} : Finset (Fin 1)) T
        (fun _ => 1) b TriangularMobiusCancellation.quadraticKernel = 0 := by
  have hTne : T.Nonempty := Finset.card_pos.mp (by omega)
  rw [TriangularMobiusCancellation.signedTriangle_quadratic_singleton_left
    0 T (fun _ => 1) b rfl hTne hbpos hbnorm]
  have hne1 : T.card ≠ 1 := by omega
  simp [hne1]

/-- Finite grid sign barrier (`TriangularMobiusCancellationKit`): for `G u v = 2 * u * v`
and `k = 7`, there exists a `(2, 3)` profile on the `1/7` grid with strictly positive
triangular alternating sum. -/
theorem triangularMobiusGridBarrierDemo :
    ∃ j ∈ Finset.range 5,
      0 < TriangularMobiusCancellation.signedTriangle
        (Finset.univ : Finset (Fin 2)) (Finset.univ : Finset (Fin 3))
        ![(1 : ℝ) / 7, 1 - (1 : ℝ) / 7]
        ![((j + 1 : ℕ) : ℝ) / 7, (1 : ℝ) / 7, 1 - ((j + 1 : ℕ) : ℝ) / 7 - (1 : ℝ) / 7]
        (fun u v => 2 * u * v) := by
  simpa using TriangularMobiusCancellation.exists_positive_twoThree_grid
    (fun u v => 2 * u * v)
    (fun u v => by ring)
    (fun v _ => by ring)
    (fun u _ => by ring)
    (k := 7) (by omega) (by norm_num)

end GoldbachCircleToolkitExamples.TriangularMobiusCancellationKitDemo
