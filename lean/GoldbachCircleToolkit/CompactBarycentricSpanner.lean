import Mathlib

/-!
# Barycentric spanners of compact real vector sets

Formalization by REDMAY1968, distributed under Apache-2.0.
Awerbuch and Kleinberg, Adaptive Routing with End-to-End Feedback, STOC 2004,
Proposition 2.2. The full-dimensionality hypothesis is given by a nonsingular
tuple of sample vectors. The argument below also covers dimension zero.
-/

namespace GoldbachCircleToolkit

/-- A compact real vector set containing a basis admits a basis in which every
member has coefficients of absolute value at most one. -/
theorem exists_barycentric_spanner_of_isCompact {d : ℕ} (S : Set (Fin d → ℝ))
    (compact : IsCompact S)
    (full : ∃ A : Matrix (Fin d) (Fin d) ℝ, (∀ j, A.col j ∈ S) ∧ A.det ≠ 0) :
    ∃ B : Matrix (Fin d) (Fin d) ℝ, (∀ j, B.col j ∈ S) ∧ B.det ≠ 0 ∧
      ∀ x ∈ S, ∃ c : Fin d → ℝ, (∀ j, |c j| ≤ 1) ∧ B.mulVec c = x := by
  classical
  let T := Set.pi Set.univ (fun _ : Fin d => S)
  let cols (v : Fin d → Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ := fun i j => v j i
  have compactT : IsCompact T := isCompact_univ_pi (fun _ => compact)
  have cont : Continuous cols :=
    continuous_matrix fun i j => (continuous_apply i).comp (continuous_apply j)
  obtain ⟨A, hA, detA⟩ := full
  let a := fun j => A.col j
  have ha : a ∈ T := fun j _ => hA j
  obtain ⟨b, hb, maximum⟩ := compactT.exists_isMaxOn ⟨a, ha⟩ cont.matrix_det.abs.continuousOn
  let B := cols b
  have detB : B.det ≠ 0 := by
    have hle := maximum ha
    change |A.det| ≤ |B.det| at hle
    exact abs_pos.mp ((abs_pos.mpr detA).trans_le hle)
  refine ⟨B, fun j => hb j (Set.mem_univ j), detB, ?_⟩
  intro x hx
  refine ⟨fun j => B.cramer x j / B.det, ?_, ?_⟩
  · intro j
    let u := Function.update b j x
    have hu : u ∈ T := by
      intro k _
      by_cases h : k = j
      · simpa [u, h] using hx
      · simpa [u, Function.update_of_ne h] using hb k (Set.mem_univ k)
    have hcol : cols u = B.updateCol j x := by
      ext i k
      rw [Matrix.updateCol_apply]
      by_cases h : k = j <;> simp [u, B, cols, Function.update, h]
    have hle := maximum hu
    change |(cols u).det| ≤ |B.det| at hle
    rw [hcol] at hle
    rwa [abs_div, div_le_one (abs_pos.mpr detB), Matrix.cramer_apply]
  · ext i
    have h := congrFun (Matrix.mulVec_cramer B x) i
    change (∑ j, B i j * B.cramer x j) = B.det * x i at h
    change (∑ j, B i j * (B.cramer x j / B.det)) = x i
    calc
      _ = (∑ j, B i j * B.cramer x j) / B.det := by simp only [Finset.sum_div, mul_div_assoc]
      _ = x i := by rw [h]; field_simp

end GoldbachCircleToolkit
