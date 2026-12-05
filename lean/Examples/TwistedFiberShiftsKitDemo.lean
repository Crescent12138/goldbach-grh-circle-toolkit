import GoldbachCircleToolkit.TwistedFiberShiftsKit

namespace GoldbachCircleToolkit.TwistedFiberShiftsKit
section
open scoped BigOperators ComplexConjugate ENNReal
open Finset MeasureTheory

namespace DigitalAdditiveJointTwistExamples

private def entry (a i : Fin 2) : ℂ := if a = i then Complex.I else -Complex.I

/-- Two rows and two columns with coefficients of modulus one cost a factor four. -/
theorem two_complex_rows (b : Fin 2 → ℂ) :
    (∑ a : Fin 2, ‖∑ i : Fin 2, entry a i * b i‖ ^ 2) ≤
      4 * ∑ i : Fin 2, ‖b i‖ ^ 2 := by
  have hentry (a i : Fin 2) : ‖entry a i‖ ≤ 1 := by
    by_cases h : a = i <;> simp [entry, h, Complex.norm_I]
  have h := SparseRows.sum_norm_sq_le_card_mul_card_mul_sq
    Finset.univ Finset.univ entry b 1 (fun a _ i _ => hentry a i)
  norm_num at h ⊢
  exact h

/-- When the original gate and its translated image are disjoint, their two
energies can be charged to one full energy. -/
theorem disjoint_translated_gates {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (C : Set α) (hC : MeasurableSet C) (τ : α → α) (hτ : MeasurableEmbedding τ)
    (hpres : MeasurePreserving τ μ μ) (E : α → ℝ≥0∞) (hE : Measurable E)
    (hd : Disjoint C (τ '' C)) :
    (∫⁻ x in C, E x ∂μ) + (∫⁻ x in C, E (τ x) ∂μ) ≤ ∫⁻ x, E x ∂μ := by
  let shifts : Bool → α → α := fun b => if b then τ else id
  have hemb : ∀ i ∈ (Finset.univ : Finset Bool), MeasurableEmbedding (shifts i) := by
    intro i _
    cases i
    · simpa [shifts] using (MeasurableEmbedding.id : MeasurableEmbedding (id : α → α))
    · simpa [shifts] using hτ
  have hmeasure : ∀ i ∈ (Finset.univ : Finset Bool), MeasurePreserving (shifts i) μ μ := by
    intro i _
    cases i
    · simpa [shifts] using MeasurePreserving.id μ
    · simpa [shifts] using hpres
  have hoverlap : ∀ᵐ x ∂μ,
      (∑ i : Bool, (shifts i '' C).indicator (fun _ => (1 : ℝ≥0∞)) x) ≤ 1 :=
    Filter.Eventually.of_forall fun x => by
      by_cases hx : x ∈ C
      · have hnot := hd.notMem_of_mem_left hx
        simp [shifts, hx, hnot]
      · by_cases htx : x ∈ τ '' C <;> simp [shifts, hx, htx]
  have h := TranslatedGateEnergy.sum_setLIntegral_comp_le_of_image_overlap
    Finset.univ μ C hC shifts E 1 hemb hmeasure hE hoverlap
  simpa [Fintype.sum_bool, shifts, add_comm] using h

/-- The two residue values are `i` and `3i`. Their centered squared energy times
the number of residues is four. -/
theorem two_residue_scaled_energy :
    let A : Fin 2 → ℂ := fun u => if u = 0 then Complex.I else 3 * Complex.I
    (2 : ℝ) * (∑ u : Fin 2, ‖A u - (∑ v : Fin 2, A v) / 2‖ ^ 2) = 4 :=
  ResidueVariance.two_residue_example

/-- The singleton model values are `i` and `i`, and the actual values are
`2i` and `3i`. The two linear errors and the mixed error cost `1 + 2 + 2`. -/
theorem singleton_pairing_error :
    ‖(2 * Complex.I) * conj (3 * Complex.I) - Complex.I * conj Complex.I‖ ≤ 5 := by
  have h := BilinearGridError.norm_error_le ({()} : Finset Unit)
    (fun _ => 2 * Complex.I) (fun _ => 3 * Complex.I) (fun _ => Complex.I) (fun _ => Complex.I)
  simp only [Finset.sum_singleton] at h
  have hd₂ : 2 * Complex.I - Complex.I = Complex.I := by ring
  have hd₃ : 3 * Complex.I - Complex.I = 2 * Complex.I := by ring
  have hs : Real.sqrt (4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  exact h.trans_eq (by
    norm_num [BilinearGridError.l2Norm, hd₂, hd₃, norm_mul, Complex.norm_I, hs])

/-- Keeping one of two output rows costs at most half of the input mass. The phases are `i`
and `-i` inside the average and `i` outside. -/
theorem half_density_fiber (z : Bool → ℂ) :
    (∑ a ∈ ({true} : Finset Bool), ‖Complex.I *
      ((∑ b : Bool, (if a = b then Complex.I else -Complex.I) * z b) /
        ((Finset.univ : Finset Bool).card : ℂ))‖) ≤ (1 / 2 : ℝ) * ∑ b : Bool, ‖z b‖ := by
  apply FiberMaskAverage.sum_norm_twisted_average_le ({true} : Finset Bool) Finset.univ z
    (fun a b => if a = b then Complex.I else -Complex.I) (fun _ => Complex.I) (1 / 2)
  · have hcard : (Finset.univ : Finset Bool).card = 2 := by decide
    norm_num [hcard]
  · intro a ha b hb
    split <;> simp
  · simp

/-- The two shifts of `Fin 2`, with phases `i` and `-i`, cost at most twice the input energy. -/
theorem two_shift_pair_budget (z : Fin 2 → ℂ) :
    ‖∑ s : Fin 2, ∑ r : Fin 2, entry s r * (z r * conj (z (r + s)))‖ ≤
      2 * ∑ r : Fin 2, ‖z r‖ ^ 2 := by
  have h := ShiftPairBudget.norm_sum_twisted_translate_le Finset.univ z entry
    (fun s _ r => by by_cases h : s = r <;> simp [entry, h])
  norm_num at h ⊢
  exact h

end DigitalAdditiveJointTwistExamples
end

section
namespace MersenneSlotMomentsAudit

open MersenneSlotMoments

/-- Four positive slots `(3,0,0,0)` and four negative slots `(1,0,0,0)` at base eight. -/
theorem TwistedFiberShiftsKitDemo : (72 : ℤ) ≡ 23 [ZMOD 49] := by
  let rows := Finset.range 4
  let a : ℕ → ℕ := fun i => if i = 0 then 3 else 0
  let e : ℕ → ℕ := fun i => if i = 0 then 1 else 0
  have h := quotient_modEq_slot_moments 7 (by norm_num) rows rows a e rfl
  have hp : powerSum 7 rows a = 515 := by norm_num [powerSum, rows, a, Finset.sum_range_succ]
  have hn : powerSum 7 rows e = 11 := by norm_num [powerSum, rows, e, Finset.sum_range_succ]
  have h₁ : slotMoment 1 rows a - slotMoment 1 rows e = 2 := by
    norm_num [slotMoment, rows, a, e, Nat.choose_one_right, Finset.sum_range_succ]
  have h₂ : slotMoment 2 rows a - slotMoment 2 rows e = 3 := by
    norm_num [slotMoment, rows, a, e, Nat.choose, Finset.sum_range_succ]
  rw [hp, hn, h₁, h₂] at h
  exact h

end MersenneSlotMomentsAudit
end
end GoldbachCircleToolkit.TwistedFiberShiftsKit
