import GoldbachCircleToolkit.TwistedFiberShiftsKit

namespace GoldbachCircleToolkit.TwistedFiberShiftsKit
section
open scoped BigOperators ComplexConjugate ENNReal
open Finset MeasureTheory

namespace FiberShiftExamples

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

end FiberShiftExamples
end

section
namespace SlotMomentExamples

open MersenneSlotMoments

/-- Four positive slots `(3,0,0,0)` and four negative slots `(1,0,0,0)` at base eight. -/
theorem baseEightSlotCongruence : (72 : ℤ) ≡ 23 [ZMOD 49] := by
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

end SlotMomentExamples
end

namespace ResidueVarianceExamples

open ResidueVariance
open scoped BigOperators

/-- The vector `(i, 3i)` has mean `2i` and scaled centered energy `4` at `p = 3`. -/
theorem two_residue_scaled_energy :
    let A : Fin 2 → ℂ := fun u => if u = 0 then Complex.I else 3 * Complex.I
    (2 : ℝ) * (∑ u : Fin 2, ‖A u - (∑ v : Fin 2, A v) / 2‖ ^ 2) = 4 := by
  intro A
  have hS : (∑ u : Fin 2, A u) = 4 * Complex.I := by
    norm_num [Fin.sum_univ_two, A]
    ring
  have hE : (∑ u : Fin 2, ‖A u‖ ^ 2) = 10 := by
    norm_num [Fin.sum_univ_two, A, Complex.norm_mul, Complex.norm_I]
  have h := scaled_centered_energy Finset.univ A Finset.univ_nonempty 3 (by simp)
  norm_num [hS, hE, Complex.norm_mul, Complex.norm_I] at h
  simpa [hS] using h

end ResidueVarianceExamples

section
open Finset
open scoped BigOperators

/-- Powers of two hit the residue 2 three times in the first eight exponents modulo 7. -/
theorem geometricHitsModSeven :
    let hits := (range 8).filter (fun r => (2 : ZMod 7) ^ r = 2)
    hits = {1, 4, 7} ∧
      hits.card ≤ 8 / orderOf (ZMod.unitOfCoprime 2 (by decide : Nat.Coprime 2 7)) + 1 := by
  refine ⟨by decide, ?_⟩
  simpa using GeometricResidueHitCount.card_affine_two_hits_le
    (d := 7) (by decide) 8 (1 : (ZMod 7)ˣ) 0 2

private def pairingWeight (i j : Fin 2) : ℝ := if i = j then 2 else 1

/-- The positive two-by-two pairing matrix has row and column cap three. -/
theorem twoByTwoPairingCaps (u v : Fin 2 → ℝ) :
    (∑ i : Fin 2, ∑ j : Fin 2, pairingWeight i j * u i * v j) ≤
      (3 * (∑ i : Fin 2, u i ^ 2) + 3 * ∑ j : Fin 2, v j ^ 2) / 2 := by
  apply CrossLeafDivisorCharge.sum_mul_le_of_row_col_caps
  · intro i _ j _
    by_cases h : i = j <;> norm_num [pairingWeight, h]
  · intro i _
    fin_cases i <;> norm_num [pairingWeight, Fin.sum_univ_two]
  · intro j _
    fin_cases j <;> norm_num [pairingWeight, Fin.sum_univ_two]

private def gram (i j : Fin 2) : ℝ := if i = j then 1 else 0
private def response (i : Fin 2) : ℝ := if i = 0 then 1 else -1

/-- Opposite responses saturate the Bessel estimate for a two-point diagonal Gram matrix. -/
theorem TwistedFiberShiftsKitDemo :
    (∑ i : Fin 2, response i ^ 2 / (1 : ℝ)) ≤ 2 := by
  have h := TripleBoxCorrelation.bessel_of_weighted_symmetric_row_cap
    (univ : Finset (Fin 2)) gram (fun _ => 1) response (T := 2) (M := 1)
    (by norm_num) (by norm_num)
    (by intro i _; norm_num)
    (by intro i _ j _; by_cases hij : i = j <;> norm_num [gram, hij])
    (by intro i _ j _; by_cases hij : i = j <;> simp [gram, hij, Ne.symm])
    (by intro i _; fin_cases i <;> norm_num [gram, Fin.sum_univ_two])
    (by
      intro a
      norm_num [gram, response, Fin.sum_univ_two]
      nlinarith only [sq_nonneg (a 0 + a 1)])
  simpa using h

end

end GoldbachCircleToolkit.TwistedFiberShiftsKit
