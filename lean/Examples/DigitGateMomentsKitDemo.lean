import GoldbachCircleToolkit.DigitGateMomentsKit

namespace GoldbachCircleToolkit.DigitGateMomentsKit
section
namespace DigitalAdditiveResearchExamples

open Finset Filter MeasureTheory

/-- A gate disjoint from its half-turn gets at most half the fourth moment
of a half-turn-invariant norm, even when the norm is evaluated after a shift. -/
theorem halfTurnFourthMoment {E : Set UnitAddCircle} (hE : MeasurableSet E)
    (hsep : ∀ x ∈ E, x + LateFormal.CircleGate.step 2 ∉ E)
    (F : UnitAddCircle → ℂ) (hF : Integrable (fun x => ‖F x‖ ^ 4))
    (hperiod : Function.Periodic (fun x => ‖F x‖) (LateFormal.CircleGate.step 2))
    (v : UnitAddCircle) :
    (∫ x in E, ‖F (x + v)‖ ^ 4) ≤ (1/2 : ℝ) * ∫ x, ‖F x‖ ^ 4 := by
  apply LateFormal.CircleGate.setIntegral_translate_le_of_equidistant_average
    (m := 2) (by decide) hE hF
    (Eventually.of_forall fun x => pow_nonneg (norm_nonneg (F x)) 4)
    (fun x => congrArg (fun z : ℝ => z ^ 4) (hperiod x)) _ v
  refine Eventually.of_forall fun x => ?_
  simp only [sum_range_succ, sum_range_zero, zero_add, zero_nsmul, one_nsmul, add_zero]
  by_cases hx : x ∈ E
  · norm_num [hx, hsep x hx]
  · by_cases h : x + LateFormal.CircleGate.step 2 ∈ E <;> norm_num [hx, h]

private def bump (i t : ℕ) : ℂ := if i = t then 2 else 0
private noncomputable def signedHalf (i : ℕ) : ℂ := if i = 0 then (1/2 : ℂ) else -(1/2 : ℂ)

/-- At each of two nodes a different atom is active. The two signed averages
still supply one fixed pair with a lower bound for its total product energy. -/
theorem fixedPairOnTwoNodes :
    ∃ i ∈ range 2, ∃ j ∈ range 2,
      (2 : ℝ) ≤ JointExtraction.productEnergy (range 2) (fun _ => 1) (bump i) (bump j) := by
  have hrow : ∀ t ∈ range 2, (1 : ℝ) ≤
      ‖JointExtraction.mixedRow (range 2) signedHalf bump t‖ := by
    intro t ht
    have ht' : t = 0 ∨ t = 1 := by
      have := mem_range.mp ht
      omega
    rcases ht' with rfl | rfl <;>
      norm_num [JointExtraction.mixedRow, signedHalf, bump, sum_range_succ]
  have h := JointExtraction.exists_fixed_pair_of_pointwise
    (range 2) (range 2) signedHalf signedHalf bump bump (range 2) (fun _ => 1)
    (fun _ _ => zero_le_one) (by simp) (a := 1) (b := 1) zero_lt_one zero_lt_one hrow hrow
  have hv : JointExtraction.variation (range 2) signedHalf = 1 := by
    norm_num [JointExtraction.variation, signedHalf, sum_range_succ, norm_div]
  simpa [hv] using h

private def midpointTest (i : ℕ) : ℂ := if i = 1 then 2 else 0

/-- A multiplier of height two on the omitted node recovers the loss at
that node from the tested energy, divided by four. -/
theorem retainOutsideMidpoint (f : ℕ → ℂ) :
    (∑ i ∈ range 3, ‖f i‖ ^ 2) - ‖f 1‖ ^ 2 ≤
      ∑ i ∈ ({0, 2} : Finset ℕ), ‖f i‖ ^ 2 := by
  have h := SpectralDeletion.sum_norm_sq_sub_highpass_le_mask
    (range 3) {0, 2} (by decide) (fun _ => 1) f midpointTest
    (fun _ _ => zero_le_one) (c := 4) (by norm_num) (by
      intro i hi hmask
      have hi' : i = 1 := by
        have hb := mem_range.mp hi
        simp at hmask
        omega
      subst i
      norm_num [midpointTest])
  simp only [one_mul] at h
  have htest : (∑ i ∈ range 3, ‖midpointTest i * f i‖ ^ 2) / 4 = ‖f 1‖ ^ 2 := by
    norm_num [sum_range_succ, midpointTest, norm_mul, mul_pow]
  rwa [htest] at h

/-- The stencil sampled at a translated two-dimensional configuration
annihilates an affine function. -/
theorem affineStencilAtFive :
    LateFormal.StencilAverage.stencil (fun t : ℝ => 3 + 2*t) 5
      (fun i : Fin 2 => if i = 0 then 3 else 4) = 0 := by
  let linear : ℝ →+ ℝ := {
    toFun := fun t => 2*t
    map_zero' := mul_zero _
    map_add' := fun _ _ => mul_add _ _ _
  }
  exact LateFormal.StencilAverage.stencil_eq_zero_of_affine _ _ _ 0 3 linear (fun _ => rfl)

/-- Of the primes 3 and 5, the step 3 leaves only 5 active. A selected
partition combines its condition with the dyadic row into one class mod 20. -/
theorem combineActivePrimeWithDyadicRow :
    ∃ a : ℤ, ∀ h : ℤ,
      (h ≡ 3 [ZMOD 4]) ∧ (5 : ℤ) ∣ h + 6 ↔ h ≡ a [ZMOD 20] := by
  have hp : ∀ p ∈ ({3, 5} : Finset ℕ), p.Prime := by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl <;> decide
  have ho : ∀ p ∈ ({3, 5} : Finset ℕ), 2 < p := by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl <;> decide
  have hs : ({5} : Finset ℕ) ⊆ SingularRatio.activePrimes {3, 5} 3 := by
    intro p hp
    rw [mem_singleton] at hp
    subst p
    exact SingularRatio.mem_activePrimes.mpr ⟨by simp, by decide⟩
  have h := SingularRatio.classes_in_dyadic_row
    (left := (∅ : Finset ℕ)) 3 2 3 2 hp ho hs (empty_subset _)
  simpa [SingularRatio.modulus] using h

/-- Translation by the nonzero element contributes a negative amount, and the full pair sum is 1. -/
theorem signedFiberTranslationSum :
    (∑ a : Fin 2, ∑ x : Fin 2, (if x = 0 then (2 : ℝ) else -1) *
      (if x + a = 0 then (2 : ℝ) else -1)) = 1 := by
  rw [LateProgress.FiberPairs.sum_translation_pairs (fun x : Fin 2 => if x = 0 then 2 else -1)]
  norm_num [Fin.sum_univ_two]

/-- Two shells supported in the same cell have total second moment at most `1/4`. -/
theorem twoShellsInOneCell :
    (∑ i ∈ range 2, (∑ _k ∈ range 2, if i = 0 then (1 / 4 : ℝ) else 0) ^ 2) ≤ 1 / 4 :=
  CellMoment.two_shells_single_occupied_cell

/-- The two blocks have errors `-1/4` and `1/2`, with signed mean `1/8`. -/
theorem twoBlocksWithSignedError :
    (1 / 8 : ℝ) < ∑ i ∈ ({true, false} : Finset Bool),
      (1 / 2) * max 0 ((if i then 1 else 0) - 1 / 4) := by
  let s : Finset Bool := {true, false}
  let w : Bool → ℝ := fun _ => 1 / 2
  let x : Bool → ℝ := fun i => if i then 3 / 4 else 1 / 2
  let v : Bool → ℝ := fun i => if i then 1 else 0
  have hsum (f : Bool → ℝ) : (∑ i ∈ s, f i) = f true + f false := by simp [s]
  exact BlockExcess.signed_threshold s w x v (by intro i hi; norm_num [w])
    (by norm_num [hsum, w]) (by norm_num [hsum, w, x]) (by norm_num [hsum, w, x, v])

/-- Substitution by a cosine yields a transfer bound with a doubled angle on the right. -/
theorem DigitGateMomentsKitDemo (θ : ℝ) :
    (Real.exp (2 / 5 * Real.cos θ) * (1 + 6 / 125 * Real.cos θ) +
      Real.exp (-(2 / 5 * Real.cos θ)) * (1 - 6 / 125 * Real.cos θ)) / 2 ≤
        2101 / 2000 * (1 + 6 / 125 * Real.cos (2 * θ)) := by
  rw [Real.cos_two_mul]
  exact BlockTilt.transfer_kernel (Real.abs_cos_le_one θ)

end DigitalAdditiveResearchExamples
end
end GoldbachCircleToolkit.DigitGateMomentsKit
