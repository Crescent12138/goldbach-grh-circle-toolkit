/-
Copyright (c) 2026 Crescent12138. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Domain-sharded worked examples migrated from `lean/Examples.lean`:
Finite Selberg kernel minimum energy, Selberg squarefree wheel sieve, Buchstab survivor level split, logarithmic depth conservation, AP block sieve trimming, and Ramaré parity identity.

Imported toolkit modules:
- `GoldbachCircleToolkit.FiniteSelbergKernelKit`
- `GoldbachCircleToolkit.SelbergSieveWheelKit`
- `GoldbachCircleToolkit.BuchstabLevelKit`
- `GoldbachCircleToolkit.DepthConservationKit`
- `GoldbachCircleToolkit.ApBlockSieveTrimKit`
- `GoldbachCircleToolkit.RamareParityIdentityKit`

Pure Mathlib (zero GRH or external axioms).
-/
import GoldbachCircleToolkit.FiniteSelbergKernelKit
import GoldbachCircleToolkit.SelbergSieveWheelKit
import GoldbachCircleToolkit.BuchstabLevelKit
import GoldbachCircleToolkit.DepthConservationKit
import GoldbachCircleToolkit.ApBlockSieveTrimKit
import GoldbachCircleToolkit.RamareParityIdentityKit

namespace GoldbachCircleToolkitExamples

open Finset GoldbachCircleToolkit ArithmeticFunction
open scoped BigOperators Classical

/-- Example 17a: Selberg odd-squarefree sieve weight identity (`SelbergSieveWheelKit`):
the double sum over odd squarefree coprime pairs `d * m < z` equals the single sum
`∑_{k < z} ∏_{p | k} p / (p - 2)`. -/
theorem selbergLambdaAbsSumDemo (z : ℕ) :
    (∑ d ∈ (Finset.range z).filter (fun d => Nat.mod d 2 = 1 ∧ ∏ p ∈ d.primeFactors, p = d),
        (∏ p ∈ d.primeFactors, ((p : ℝ) - 1) / ((p : ℝ) - 2)) *
          ∑ m ∈ (Finset.range z).filter
              (fun m => Nat.mod m 2 = 1 ∧ ∏ p ∈ m.primeFactors, p = m ∧ Nat.Coprime m d ∧ d * m < z),
            (1 : ℝ) / ∏ p ∈ m.primeFactors, ((p : ℝ) - 2)) =
      ∑ k ∈ (Finset.range z).filter (fun k => Nat.mod k 2 = 1 ∧ ∏ p ∈ k.primeFactors, p = k),
        ∏ p ∈ k.primeFactors, (p : ℝ) / ((p : ℝ) - 2) :=
  selberg_lambda_abs_sum_identity z

/-- Example 17b: Squarefree wheel admissible residue bound (`SelbergSieveWheelKit`) at
wheel `W = 30 = 2 * 3 * 5` and target `n = 14` (`gcd(30, 14) = 2`):
`30 * |wheelAdmissible 30 14| ≤ φ(30)^2 * (2 / 1) = 128`. -/
theorem wheelThirtyAdmissibleDemo :
    (30 : ℝ) * ((wheelAdmissible 30 14).card : ℝ) ≤ 128 := by
  have hsq30 : Squarefree (30 : ℕ) := by
    intro d hd
    have hle : d * d ≤ 30 := Nat.le_of_dvd (by decide) hd
    have hd_le : d ≤ 5 := by nlinarith
    interval_cases d
    · norm_num at hd
    · exact isUnit_one
    · norm_num at hd
    · norm_num at hd
    · norm_num at hd
    · norm_num at hd
  have h := squarefree_wheel_residue_bound (W := 30) (by decide) hsq30 14
  have htot : (30 : ℕ).totient = 8 := by decide
  have hgcd : Nat.gcd 30 14 = 2 := by decide
  have hwf : wheelFactor 2 = 2 := by
    unfold wheelFactor
    have hp2 : (2 : ℕ).primeFactors = {2} := Nat.Prime.primeFactors Nat.prime_two
    rw [hp2]
    norm_num
  rw [htot, hgcd, hwf] at h
  norm_num at h
  exact h

/-- Example 17c: Binary 6-power ordered multiplicity cap (`77,760`) paired with exact
6-power-of-two decomposition of `M = 25` (`SelbergSieveWheelKit`). -/
theorem binarySixPowerMultiplicityDemo (s : ℕ) :
    (orderedPowerReps 2 6 s).card ≤ 77760 ∧
      ∃ f : Fin 6 → ℕ, ∑ i : Fin 6, 2 ^ (f i) = 25 :=
  ⟨card_orderedPowerReps_binary_six s, exists_exact_k_pow_two_sum (by decide) (by decide)⟩

/-- A squarefree product of three distinct primes has zero full logarithmic-depth
signed divisor sum.  Equivalently, the mixed third difference of its prime logs
cancels, independently of any prime-distribution theorem or cutoff choice. -/
theorem depthConservationKitDemo : GoldbachCircleToolkit.DepthConservation.depthSum 30 = 0 := by
  have hs : Squarefree 30 := by
    intro a ha
    have hle : a * a ≤ 30 := Nat.le_of_dvd (by decide) ha
    have hsmall : a ≤ 5 := by nlinarith
    interval_cases a
    · norm_num at ha
    · exact isUnit_one
    · norm_num at ha
    · norm_num at ha
    · norm_num at ha
    · norm_num at ha
  apply GoldbachCircleToolkit.DepthConservation.squarefree_depthSum_eq_zero_of_three_le_card hs
  norm_num [Nat.primeFactors]

/-- Example 24: AP block `ψ` step, quotient-sieve deletion, factorial primality reflection,
and dyadic-shift band trimming (`ApBlockSieveTrimKit`). -/
theorem apBlockSieveTrimDemo {q a l u : ℕ} (hl : 0 < l) (hlu : l ≤ u) :
    (let b := apBlock q a l u
     apPsi q a l + blockProperPowerMass b + (blockPrimeCount b : ℝ) * Real.log l ≤ apPsi q a u ∧
     apPsi q a u ≤ apPsi q a l + blockProperPowerMass b + (blockPrimeCount b : ℝ) * Real.log u) ∧
    (∀ n : ℕ, 10 < n → n < 11 ^ 2 → (n.Prime ↔ n.Coprime (Nat.factorial 10))) :=
  ⟨apPsi_block_step hl hlu, fun _ hlo hhi => prime_iff_coprime_factorial (by decide) hlo hhi⟩

section FiniteSelbergExample

open GoldbachCircleToolkit.FiniteSelbergKernel

/-- With one event of probability one third, the least second moment is two thirds. -/
theorem finiteSelbergOneEventDemo (c : Finset Unit → ℝ)
    (hc : series (fun _ : Unit => (1 / 3 : ℝ)) {∅, {()}} c (fun _ => false) = 1) :
    (2 / 3 : ℝ) ≤ expect (fun _ : Unit => (1 / 3 : ℝ))
      (fun x => (series (fun _ : Unit => (1 / 3 : ℝ)) {∅, {()}} c x) ^ 2) := by
  have hG : (3 / 2 : ℝ) =
      ∑ A ∈ ({∅, {()}} : Finset (Finset Unit)), term (fun _ => (1 / 3 : ℝ)) A := by
    norm_num [term, odds, Finset.sum_insert]
  have h := minimum_energy (fun _ : Unit => (1 / 3 : ℝ)) (fun _ => by norm_num)
    (fun _ => by norm_num) {∅, {()}} c (3 / 2) hG (by norm_num) hc
  norm_num at h ⊢
  exact h

end FiniteSelbergExample

/-- End-to-end demonstration of `RamareParityIdentityKit`:
verifies reflected `ArithmeticFunction.liouville` dilation invariance `C(3 * 10; 3 ∣ m) = C(10)`
and the filtered prime-subset Cauchy-Schwarz bound on `{2, 3, 4, 5, 6}`. -/
theorem ramareParityIdentityDemo :
    ((∑ m ∈ (Finset.Ico 1 30).filter (3 ∣ ·),
        ArithmeticFunction.liouville m * ArithmeticFunction.liouville (30 - m)) =
      ∑ a ∈ Finset.Ico 1 10,
        ArithmeticFunction.liouville a * ArithmeticFunction.liouville (10 - a)) ∧
    (‖∑ _q ∈ ({2, 3, 4, 5, 6} : Finset ℕ).filter Nat.Prime, (1 : ℂ)‖ ^ 2 ≤
      ((({2, 3, 4, 5, 6} : Finset ℕ).filter Nat.Prime).card : ℝ) *
        ∑ _q ∈ ({2, 3, 4, 5, 6} : Finset ℕ), ‖(1 : ℂ)‖ ^ 2) := by
  refine ⟨?_, ?_⟩
  · simpa using (GoldbachCircleToolkit.RamareParity.reflected_liouville_dilation_eq (d := 3) (N := 10) (by decide))
  · exact GoldbachCircleToolkit.RamareParity.cofactor_cauchy_schwarz_prime_indicator {2, 3, 4, 5, 6} (fun _ => (1 : ℂ))

end GoldbachCircleToolkitExamples

/-- End-to-end call of `GoldbachCircleToolkit.surv_card_split` at `n = 66`,
where the window is `[22, 44]` and `⌊66^(1/3)⌋ = 4`. -/
theorem buchstabLevelDemo :
    (GoldbachCircleToolkit.band 66 4 27).card + (GoldbachCircleToolkit.surv 66 27).card
      = (GoldbachCircleToolkit.surv 66 4).card := by
  have h := GoldbachCircleToolkit.surv_card_split (n := 66) (by decide : (4 : Nat) <= 27)
  omega
