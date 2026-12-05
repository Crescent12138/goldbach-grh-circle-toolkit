import GoldbachCircleToolkit.CenteredSignCoupling

/-!
# A finite coupling with equal and unequal responses

The weights at positions `0`, `1`, `2` are `2`, `-1`, `-1`.
Their responses are `4`, `4`, `1`. The product coupling gives unit mass
to both `(0, 1)` and `(0, 2)`. Filtering by unequal responses removes
`(0, 1)` and keeps `(0, 2)`, whose contribution is `3`.
-/

open scoped BigOperators

namespace GoldbachCircleToolkit.CenteredSignCoupling

/-- The finite signed row used in the demo. -/
def demoWeight (i : Fin 3) : ℝ := if i = 0 then 2 else -1

/-- The response used in the demo. Positions `0` and `1` share a response. -/
def demoResponse (i : Fin 3) : ℝ := if i = 2 then 1 else 4

/-- A positive-mass pair is deleted, a second pair contributes `3`, and
the filtered coupling recovers the original signed sum. -/
theorem centeredSignCouplingDemo :
    let s : Finset (Fin 3) := Finset.univ
    let γ := productCoupling s demoWeight
    let eligible := s.filter (fun j => demoResponse 0 ≠ demoResponse j)
    γ 0 1 = 1 ∧ (1 : Fin 3) ∉ eligible ∧
      γ 0 2 = 1 ∧ (2 : Fin 3) ∈ eligible ∧
      γ 0 2 * (demoResponse 0 - demoResponse 2) = 3 ∧
      (∑ i ∈ s, demoWeight i * demoResponse i) = 3 ∧
      (∑ i ∈ s, demoWeight i * demoResponse i) =
        ∑ i ∈ s, ∑ j ∈ s.filter (fun j => demoResponse i ≠ demoResponse j),
          γ i j * (demoResponse i - demoResponse j) := by
  intro s γ eligible
  have hzero : ∑ i ∈ s, demoWeight i = 0 := by
    norm_num [s, Fin.sum_univ_three, demoWeight]
  have hposTwo : (2 : ℝ)⁺ = 2 := by
    rw [posPart_def]
    exact sup_eq_left.mpr (by norm_num)
  have hposNegOne : (-1 : ℝ)⁺ = 0 := by
    rw [posPart_def]
    exact sup_eq_right.mpr (by norm_num)
  have hnegNegOne : (-1 : ℝ)⁻ = 1 := by
    rw [negPart_def, neg_neg]
    exact sup_eq_left.mpr (by norm_num)
  have h01 : γ 0 1 = 1 := by
    norm_num [γ, s, productCoupling, Fin.sum_univ_three, demoWeight, hposTwo, hposNegOne,
      hnegNegOne]
  have h02 : γ 0 2 = 1 := by
    norm_num [γ, s, productCoupling, Fin.sum_univ_three, demoWeight, hposTwo, hposNegOne,
      hnegNegOne]
  refine ⟨h01, ?_, h02, ?_, ?_, ?_, ?_⟩
  · norm_num [eligible, s, demoResponse]
  · norm_num [eligible, s, demoResponse]
  · norm_num [h02, demoResponse]
  · norm_num [s, Fin.sum_univ_three, demoWeight, demoResponse]
  · exact (sum_signed_eq_coupled_diff s demoWeight demoResponse γ
      (isCoupling_product s demoWeight hzero)).trans (sum_coupled_diff_eq_filter_ne s demoResponse γ)

end GoldbachCircleToolkit.CenteredSignCoupling
