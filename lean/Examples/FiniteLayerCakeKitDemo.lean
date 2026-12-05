import GoldbachCircleToolkit.FiniteLayerCakeKit

namespace GoldbachCircleToolkitExamples

open GoldbachCircleToolkit

/-- On `s = {1, 2, 3}` with `f x = x` and `n = 3`, the mass `6` equals the
layer sum `3 + 2 + 1`. -/
theorem finiteLayerCakeDemo :
    ∑ x ∈ ({1, 2, 3} : Finset ℕ), x =
      ∑ i ∈ Finset.range 3,
        (({1, 2, 3} : Finset ℕ).filter (fun x => i < x)).card := by
  have h := FiniteLayerCake.sum_eq_sum_card_filter_lt
    ({1, 2, 3} : Finset ℕ) (fun x : ℕ => x) (n := 3) (by decide)
  simpa using h

/-- Weighted form: `∑ x * x = 1 + 4 + 9 = 14` on `{1, 2, 3}`. -/
theorem finiteLayerCakeWeightedDemo :
    ∑ x ∈ ({1, 2, 3} : Finset ℕ), x * x =
      ∑ i ∈ Finset.range 3,
        ∑ x ∈ ({1, 2, 3} : Finset ℕ).filter (fun x => i < x), x := by
  have h := FiniteLayerCake.sum_mul_eq_sum_sum_filter_lt
    ({1, 2, 3} : Finset ℕ) (fun x : ℕ => x) (fun x : ℕ => x) (n := 3) (by decide)
  simpa using h

/-- Layer bound: each of the three layers has at most three points, so the
mass is at most `3 * 3`. -/
theorem finiteLayerCakeBoundDemo :
    ∑ x ∈ ({1, 2, 3} : Finset ℕ), x ≤ 3 * 3 := by
  exact FiniteLayerCake.sum_le_mul_of_forall_card_filter_le
    ({1, 2, 3} : Finset ℕ) (fun x : ℕ => x) (n := 3) (B := 3) (by decide) (by decide)

end GoldbachCircleToolkitExamples
