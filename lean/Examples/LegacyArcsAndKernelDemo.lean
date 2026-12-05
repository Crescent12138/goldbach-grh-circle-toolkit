/-
Copyright (c) 2026 Crescent12138. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Domain-sharded worked examples migrated from `lean/Examples.lean`:
Circle-method Farey dissection, Gallagher-Sobolev envelopes, Vinogradov & Fejér kernels, and prime-pair / AP Goldbach bridges.

Imported toolkit modules:
- `GoldbachCircleToolkit.FareySobolevKit`
- `GoldbachCircleToolkit.AnalyticTricksKit`
- `GoldbachCircleToolkit.VinogradovReciprocalKit`
- `GoldbachCircleToolkit.FejerSamplingKit`
- `GoldbachCircleToolkit.PlancherelMellinPrimeKit`
- `GoldbachCircleToolkit.ArithProgCircleKit`

Pure Mathlib (zero GRH or external axioms).
-/
import GoldbachCircleToolkit.FareySobolevKit
import GoldbachCircleToolkit.AnalyticTricksKit
import GoldbachCircleToolkit.VinogradovReciprocalKit
import GoldbachCircleToolkit.FejerSamplingKit
import GoldbachCircleToolkit.PlancherelMellinPrimeKit
import GoldbachCircleToolkit.ArithProgCircleKit

namespace GoldbachCircleToolkitExamples

open Finset GoldbachCircleToolkit ArithmeticFunction
open scoped BigOperators Classical

/-- Example 1: On the Farey dissection of order `Q = 3`, summing the integral of `1`
across all Farey arcs recovers `1`. -/
theorem fareyUnitIntegralOrderThree :
    (∑ k ∈ Finset.range (fareyList 3).length,
      ∫ _t in (fareyPt 3 k)..(fareyPt 3 (k + 1)), (1 : ℝ)) = 1 := by
  have h := farey_integral_split (Q := 3) (by decide : 2 ≤ 3) (F := fun _ : ℝ => (1 : ℝ)) continuous_const
  simpa using h.symm

/-- Example 2: Concrete Gallagher-Sobolev short-window envelope on Farey arcs of order `Q = 2`
for the short-window set `E = {100, 102, 104} ⊆ [96, 104]` (`X = 104`, `H = 8`, `Q^2 ≤ H`). -/
theorem shortWindowSobolevDemo :
    let E : Finset ℕ := {100, 102, 104}
    let K : ℝ → ℂ := fun t => ∑ n ∈ E, phase (-(n : ℝ) * t)
    ∃ M : ℕ → ℝ, (∀ k, 0 ≤ M k) ∧
      (∀ k < (fareyList 2).length, ∀ t ∈ Set.Icc (fareyPt 2 k) (fareyPt 2 (k + 1)),
        ‖K t‖ ≤ M k) ∧
      (∑ k ∈ Finset.range (fareyList 2).length, M k ^ 2) ≤ 408 := by
  intro E K
  have hE : E ⊆ Finset.Icc (104 - 8) 104 := by decide
  obtain ⟨M, hM0, hMpt, hMsum⟩ :=
    short_window_sobolev_envelope (X := 104) (H := 8) (Q := 2) (by decide) (by decide) (by decide) hE
  have hcard : (E.card : ℝ) = 3 := by
    have : E.card = 3 := by decide
    exact_mod_cast this
  refine ⟨M, hM0, hMpt, ?_⟩
  have h408 : (17 : ℝ) * (8 : ℝ) * (E.card : ℝ) = 408 := by rw [hcard]; norm_num
  simpa [h408] using hMsum

/-- Example 4: Concrete Vinogradov reciprocal-sum bound at `x = 1 / 2` (`a = 1, q = 2`)
combining `vinogradov_reciprocal_sum` with `circleKernelMass_le`. -/
theorem vinogradovHalfDemo (R : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∑ m ∈ Icc 1 R, 1 / ((m : ℝ) * δ + ‖m • ((1 / 2 : ℝ) : AddCircle (1 : ℝ))‖) ≤
      4 + (1 / δ) * ∑ s ∈ Icc 1 R, 1 / (s : ℝ) + (2 * (R : ℝ) + 2) * 28 * Real.log 5 := by
  have hv := vinogradov_reciprocal_sum (x := (1 / 2 : ℝ)) (a := (1 : ℤ)) (q := 2)
    (by decide) (by decide) (by norm_num) R hδ
  have hL := circleKernelMass_le (δ := (1 / 4 : ℝ)) (by norm_num)
  have h5 : (1 : ℝ) + 1 / (1 / 4 : ℝ) = 5 := by norm_num
  rw [h5] at hL
  have hq4 : (1 : ℝ) / (2 * ((2 : ℕ) : ℝ)) = 1 / 4 := by norm_num
  rw [hq4] at hv
  have h2R : (0 : ℝ) ≤ 2 * (R : ℝ) + 2 := by positivity
  have hcoef : (2 : ℝ) / (2 * δ) = 1 / δ := by field_simp
  push_cast at hv
  rw [hcoef] at hv
  nlinarith

/-- Example 5: Fejér kernel quadratic decay at `α = 1 / 4` (`distInt (1 / 4) = 1 / 4`):
`fejerKernel L (1 / 4) ≤ 4 / L²` for every `L ≥ 1`. -/
theorem fejerQuarterDecayDemo {L : ℕ} (hL : 1 ≤ L) :
    fejerKernel L (1 / 4 : ℝ) ≤ 4 / (L : ℝ) ^ 2 := by
  have hr : round (1 / 4 : ℝ) = 0 := by
    rw [round_eq]
    exact Int.floor_eq_zero_iff.mpr (by norm_num)
  have hd : distInt (1 / 4 : ℝ) = 1 / 4 := by
    unfold distInt
    rw [hr]
    norm_num
  have h := fejerKernel_le_inv_sq hL (α := (1 / 4 : ℝ)) (by rw [hd]; norm_num)
  rw [hd] at h
  have hLpos : (0 : ℝ) < (L : ℝ) ^ 2 := by positivity
  calc fejerKernel L (1 / 4 : ℝ)
      ≤ 1 / (4 * (L : ℝ) ^ 2 * (1 / 4 : ℝ) ^ 2) := h
    _ = 4 / (L : ℝ) ^ 2 := by field_simp

/-- Example 6: Prime-power trimming Goldbach bridge:
any `n ≥ 1` whose von Mangoldt convolution exceeds `4 √n (log n)²` is a sum of two primes. -/
theorem primePairBridgeDemo {n : ℕ} (hn : 1 ≤ n)
    (hgt : 4 * Real.sqrt n * (Real.log n) ^ 2 <
      ∑ k ∈ range (n + 1), vonMangoldt k * vonMangoldt (n - k)) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = n :=
  exists_prime_pair_of_mangoldtConv_gt hn hgt

/-- Example 7: Prescribed-residue Goldbach bridge (`ArithProgCircleKit`):
whenever the residue-filtered von Mangoldt convolution exceeds `4 √n (log n)²`,
`n` admits primes `p + r = n` with `p ≡ a (mod q)` and `r ≡ b (mod q)`. -/
theorem apPrescribedResidueBridgeDemo {q a b n : ℕ} (hn : 1 ≤ n)
    (hgt : 4 * Real.sqrt n * (Real.log n) ^ 2 < apMangoldtConv q a b n) :
    ∃ p r : ℕ, Nat.Prime p ∧ Nat.Prime r ∧ p + r = n ∧ Nat.mod p q = a ∧ Nat.mod r q = b :=
  ap_exists_prime_pair_of_mangoldtConv_gt hn hgt

end GoldbachCircleToolkitExamples
