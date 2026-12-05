import GoldbachCircleToolkit.SignedFoldedLagsKit

namespace GoldbachCircleToolkit.SignedFoldedLagsKit
section
open FoldedLags Finset
open scoped BigOperators

namespace FoldedLagsExample

/-- Testing the depth-two fold at lag `-3` selects the physical lag `-12`. -/
theorem negativeLag : (∫ x in (0 : ℝ)..1, foldAt 4 (mode (-12)) x * mode 3 x) = 1 := by
  have h := integral_foldAt_mode_mul_test 4 (-12) (-3)
  norm_num at h
  exact h

/-- Reversing the physical lag changes this test response to zero. -/
theorem oppositeLagVanishes : (∫ x in (0 : ℝ)..1, foldAt 4 (mode 12) x * mode 3 x) = 0 := by
  have h := integral_foldAt_mode_mul_test 4 12 (-3)
  norm_num at h
  exact h

private def inputFrequency (i : Fin 3) : ℤ := if i.val = 0 then -1 else -2

private noncomputable def inputWeight (i : Fin 3) : ℂ :=
  if i.val = 0 then 2 else if i.val = 1 then -6 else 1

/-- Lag `-2` has net coefficient `-5` and occurs twice in the list of tested depths. -/
theorem repeatedDepthSignedAverage : (∫ x in (0 : ℝ)..1,
    averageFolds (univ : Finset (Fin 3)) ([0, 1, 1] : List ℕ).get (fun _ => (3 : ℂ)⁻¹)
      (polynomial (univ : Finset (Fin 3)) inputFrequency inputWeight) x * mode 1 x) = (-8 : ℂ) / 3 := by
  let testLag : Fin 3 → ℤ := fun d => (2 : ℤ) ^ ([0, 1, 1] : List ℕ).get d * (-1)
  have h := integral_uniformDepthList_mul_test [0, 1, 1]
    (univ : Finset (Fin 3)) inputFrequency inputWeight ({()} : Finset Unit) (fun _ => -1) (fun _ => 1)
  calc
    _ = (3 : ℂ)⁻¹ * ∑ d : Fin 3,
        coefficient (univ : Finset (Fin 3)) inputFrequency inputWeight (testLag d) := by
      norm_num [polynomial, testLag] at h ⊢
      exact h
    _ = _ := by
      have hsum : (∑ d : Fin 3,
          coefficient (univ : Finset (Fin 3)) inputFrequency inputWeight (testLag d)) = (-8 : ℂ) := by
        rw [Fin.sum_univ_three]
        norm_num [testLag, coefficient, Finset.sum_filter, inputFrequency, inputWeight,
          Fin.sum_univ_three, List.get]
      rw [hsum]
      ring

end FoldedLagsExample
end

section
open FrequencyBlocks

/-- A signed block still contributes to the shared mean and the square budget. -/
theorem signed_block_trigger_and_square_example :
    let s : Finset Bool := {true, false}
    let u : Bool → ℝ := fun i => if i then 1 else -1 / 10
    (1 / 7 < ∑ _ ∈ s.filter (fun i => 3 / 10 < u i), (1 / 2 : ℝ)) ∧
      (4 / 25 < ∑ i ∈ s, (1 / 2 : ℝ) * (u i) ^ 2) := by
  let s : Finset Bool := {true, false}
  let w : Bool → ℝ := fun _ => 1 / 2
  let u : Bool → ℝ := fun i => if i then 1 else -1 / 10
  have hsum (f : Bool → ℝ) : (∑ i ∈ s, f i) = f true + f false := by simp [s]
  have hw : ∀ i ∈ s, 0 ≤ w i := by intro i hi; norm_num [w]
  have hmass : (∑ i ∈ s, w i) = 1 := by norm_num [hsum, w]
  have hu : ∀ i ∈ s, u i ≤ 1 := by intro i hi; cases i <;> norm_num [u]
  have havg : 2 / 5 < ∑ i ∈ s, w i * u i := by norm_num [hsum, w, u]
  exact ⟨one_seventh_lt_trigger_weight s w u hw hmass hu havg,
    four_twentyfifths_lt_weighted_sum_sq s w u hw hmass havg⟩

/-- The same event can be paid for by different active blocks at different points. -/
theorem alternating_block_event_example (a : Bool) :
    let s : Finset Bool := {true, false}
    let u : Bool → Bool → ℝ := fun i b => if i = b then 1 else 0
    (Set.univ : Set Bool).indicator (fun _ => (1 : ℝ)) a ≤
      7 * ∑ i ∈ s, (1 / 2 : ℝ) * ({b | 3 / 10 < u i b} : Set Bool).indicator (fun _ => 1) a := by
  let s : Finset Bool := {true, false}
  let w : Bool → ℝ := fun _ => 1 / 2
  let u : Bool → Bool → ℝ := fun i b => if i = b then 1 else 0
  have hsum (f : Bool → ℝ) : (∑ i ∈ s, f i) = f true + f false := by simp [s]
  have hw : ∀ i ∈ s, 0 ≤ w i := by intro i hi; norm_num [w]
  have hmass : (∑ i ∈ s, w i) = 1 := by norm_num [hsum, w]
  have hu : ∀ b ∈ (Set.univ : Set Bool), ∀ i ∈ s, u i b ≤ 1 := by
    intro b hb i hi
    by_cases h : i = b <;> norm_num [u, h]
  have havg : ∀ b ∈ (Set.univ : Set Bool), 2 / 5 < ∑ i ∈ s, w i * u i b := by
    intro b hb
    cases b <;> norm_num [hsum, w, u]
  exact event_indicator_le_block_indicators s w u Set.univ hw hmass hu havg a
end

section
open scoped BigOperators
open LateProgress.SparseRows

namespace SparseRowsAudit

private def selected (k : Fin 2) : Finset (Fin 2) :=
  if k = 0 then Finset.univ else {0}

private def weights (_ : Fin 2) (q : Fin 2) : ℂ :=
  if q = 0 then Complex.I else -Complex.I

private theorem selected_card (k : Fin 2) : (selected k).card ≤ 2 := by
  simpa using Finset.card_le_card (Finset.subset_univ (selected k))

/-- The first row cancels and the second row has squared norm 1. The full energy is 4. -/
theorem complex_sparse_example :
    (∑ k : Fin 2, ‖∑ q ∈ selected k, weights k q‖ ^ 2) = 1 ∧
      (∑ q : Fin 2, ∑ k : Fin 2, ‖weights k q‖ ^ 2) = 4 ∧
      (1 : ℝ) ≤ (2 : ℝ) * ∑ q : Fin 2, ∑ k : Fin 2, ‖weights k q‖ ^ 2 := by
  have hmass : (∑ k : Fin 2, ‖∑ q ∈ selected k, weights k q‖ ^ 2) = 1 := by
    norm_num [Fin.sum_univ_two, selected, weights, Complex.norm_I]
  refine ⟨hmass, ?_, hmass ▸ sum_sq_norm_sum_le_univ selected weights 2 selected_card⟩
  norm_num [Fin.sum_univ_two, weights, Complex.norm_I]

/-- Multiplying every selected entry by `I` has multiplier cost 1. -/
theorem complex_multiplier_example :
    (∑ k : Fin 2, ‖∑ q ∈ selected k, Complex.I * weights k q‖ ^ 2) ≤
      2 * ∑ k : Fin 2, ∑ q ∈ selected k, ‖weights k q‖ ^ 2 := by
  have h := sum_sq_norm_sum_mul_le_selected Finset.univ selected (fun _ _ => Complex.I)
    weights 2 1 (fun k _ => selected_card k) (by norm_num) (by simp [Complex.norm_I])
  simpa only [Nat.cast_ofNat, one_pow, mul_one] using h

end SparseRowsAudit
end

section
open scoped BigOperators

namespace TriangleSmoothingExample

private def g (x : Fin 2) : ℝ := if x = 0 then 2 else -1

/-- Both shifts of the signed weights `2, -1` are used. The full correlation sum is 2. -/
theorem signed_pair_sum :
    (∑ u : Fin 2, ∑ v : Fin 2, ∑ x : Fin 2, g x * g (x + (v - u))) = 2 := by
  calc
    _ = ∑ x : Fin 2, (∑ u : Fin 2, g (x + u)) ^ 2 :=
      (TriangleSmoothing.sum_sq_eq_correlations Finset.univ g).symm
    _ = _ := by norm_num [Fin.sum_univ_two, g]

/-- The same test has original square sum 5 and therefore budget `2² * 5`. -/
theorem signed_square_sum_le :
    (∑ x : Fin 2, (∑ u : Fin 2, g (x + u)) ^ 2) ≤ 20 := by
  have h := TriangleSmoothing.sum_sq_le_card_sq_mul_sum_sq Finset.univ g
  have hbudget : ((Finset.univ : Finset (Fin 2)).card : ℝ) ^ 2 * ∑ x : Fin 2, g x ^ 2 = 20 := by
    norm_num [Fin.sum_univ_two, g]
  rwa [hbudget] at h

end TriangleSmoothingExample
end

section
open scoped BigOperators
open LateProgress.SignedLagBudget

namespace SignedLagBudgetAudit

private noncomputable def weight (_ : Fin 2) : ℝ := 1 / 2

private def gate (k : Fin 2) : ℝ := if k = 0 then 1 else 2

private def entry (v k : Fin 2) : ℝ :=
  if k = 0 then (if v = 0 then 2 else -2) else (if v = 0 then 3 else 0)

private def keep (v k : Fin 2) : Bool := decide (k = 0 ∨ v = 1)

/-- Opposite retained values cancel at the first lag. The one discarded entry costs three. -/
theorem SignedFoldedLagsKitDemo :
    (∑ k : Fin 2, (∑ v : Fin 2, if keep v k then weight v * entry v k else 0) ^ 2) = 0 ∧
      (∑ v : Fin 2, ∑ k : Fin 2,
        if keep v k then 0 else |gate k * (weight v * entry v k)|) = 3 ∧
      |∑ k : Fin 2, gate k * ∑ v : Fin 2, weight v * entry v k| ≤ 3 := by
  refine ⟨?_, ?_, ?_⟩
  · norm_num [Fin.sum_univ_two, keep, weight, entry]
  · norm_num [Fin.sum_univ_two, keep, weight, gate, entry]
  · have h := abs_weighted_lag_sum_le_discarded_add_retained Finset.univ Finset.univ
      weight gate entry keep
    convert h using 1
    norm_num [Fin.sum_univ_two, keep, weight, gate, entry]

end SignedLagBudgetAudit
end
end GoldbachCircleToolkit.SignedFoldedLagsKit
