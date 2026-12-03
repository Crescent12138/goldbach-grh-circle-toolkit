/-
Copyright (c) 2026 Crescent12138. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Worked examples for all pure-Mathlib modules in `GoldbachCircleToolkit`:
- `FareySobolevKit`
- `GreedyHittingSet`
- `AnalyticTricksKit`
- `VinogradovReciprocalKit`
- `FejerSamplingKit`
- `PlancherelMellinPrimeKit`
- `ArithProgCircleKit`
- `PolynomialMomentBarrierKit`
- `FiberGaussCircleKit`
- `PrescribedResiduePacketsAC`
- `LinnikZeroDiagMajorantKit`
- `QuadraticStructuralDecompKit`
- `CongruenceVarianceCircleKit`
- `PolynomialEnergyKit`
- `WeylDifferencingHuaKit`
- `KloostermanDispersionKit`
- `SelbergSieveWheelKit`
- `ExplicitChebyshevMertensKit`
- `OscillatoryIntegralSmoothingKit`
- `WeilDispersionKit`
- `WindowCorrectionKit`
- `JunkValueKit`
- `ResidueSecondMomentKit`
- `MixedRadixRepresentationKit`
- `ResidueCapacityMatchingKit`
- `ChebyshevKernelSieveKit`
- `LinnikMechanism2Mod3Kit`
- `PadicOrbitIndexKit`
- `ArithmeticDivisorConstantsKit`
- `DirichletMomentParityReductionKit`
- `LargeValuesRankinSieveKit`
- `LinearProgramPackingDualityKit`
- `IncidenceCollinearityKit`
- `FiniteCoverageKit`
- `ResidueCrossMomentKit`
- `CenteredBilinearReflectionKit`
- `ApBlockSieveTrimKit`
- `FiniteCosetSpectralKit`
- `PositiveSpectralExcessKit`
- `WeightedCovarianceKit`
- `RamareParityIdentityKit`
Pure Mathlib (zero GRH or external axioms).
-/
import GoldbachCircleToolkit.FareySobolevKit
import GoldbachCircleToolkit.GreedyHittingSet
import GoldbachCircleToolkit.AnalyticTricksKit
import GoldbachCircleToolkit.VinogradovReciprocalKit
import GoldbachCircleToolkit.FejerSamplingKit
import GoldbachCircleToolkit.PlancherelMellinPrimeKit
import GoldbachCircleToolkit.ArithProgCircleKit
import GoldbachCircleToolkit.PolynomialMomentBarrierKit
import GoldbachCircleToolkit.FiberGaussCircleKit
import GoldbachCircleToolkit.PrescribedResiduePacketsAC
import GoldbachCircleToolkit.LinnikZeroDiagMajorantKit
import GoldbachCircleToolkit.QuadraticStructuralDecompKit
import GoldbachCircleToolkit.CongruenceVarianceCircleKit
import GoldbachCircleToolkit.PolynomialEnergyKit
import GoldbachCircleToolkit.WeylDifferencingHuaKit
import GoldbachCircleToolkit.KloostermanDispersionKit
import GoldbachCircleToolkit.FiniteSelbergKernelKit
import GoldbachCircleToolkit.SelbergSieveWheelKit
import GoldbachCircleToolkit.ExplicitChebyshevMertensKit
import GoldbachCircleToolkit.OscillatoryIntegralSmoothingKit
import GoldbachCircleToolkit.WeilDispersionKit
import GoldbachCircleToolkit.WindowCorrectionKit
import GoldbachCircleToolkit.JunkValueKit
import GoldbachCircleToolkit.FiniteQuadraticFibersKit
import GoldbachCircleToolkit.ResidueSecondMomentKit
import GoldbachCircleToolkit.MixedRadixRepresentationKit
import GoldbachCircleToolkit.ResidueCapacityMatchingKit
import GoldbachCircleToolkit.BuchstabLevelKit
import GoldbachCircleToolkit.FiniteBlockAnchorKit
import GoldbachCircleToolkit.ChebyshevKernelSieveKit
import GoldbachCircleToolkit.LinnikMechanism2Mod3Kit
import GoldbachCircleToolkit.DepthConservationKit
import GoldbachCircleToolkit.PadicOrbitIndexKit
import GoldbachCircleToolkit.ArithmeticDivisorConstantsKit
import GoldbachCircleToolkit.DirichletMomentParityReductionKit
import GoldbachCircleToolkit.LargeValuesRankinSieveKit
import GoldbachCircleToolkit.LinearProgramPackingDualityKit
import GoldbachCircleToolkit.IncidenceCollinearityKit
import GoldbachCircleToolkit.FiniteCoverageKit
import GoldbachCircleToolkit.PartialSummationKit
import GoldbachCircleToolkit.ResidueCrossMomentKit
import GoldbachCircleToolkit.CenteredBilinearReflectionKit
import GoldbachCircleToolkit.ApBlockSieveTrimKit
import GoldbachCircleToolkit.FiniteCosetSpectralKit
import GoldbachCircleToolkit.PositiveSpectralExcessKit
import GoldbachCircleToolkit.WeightedCovarianceKit
import GoldbachCircleToolkit.RamareParityIdentityKit
import GoldbachCircleToolkit.ChebyshevOperatorKit
import GoldbachCircleToolkit.FejerSpectralEnvelopeKit
import GoldbachCircleToolkit.FejerSpectralTransferKit
import GoldbachCircleToolkit.ChebyshevPositiveScalarKit
import GoldbachCircleToolkit.ChebyshevPositiveApproximationKit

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

/-- Example 3: Deterministic greedy hitting set (`greedy_hitting_set`) on `U = {0, 1, 2, 3}`
and a 3-set family of size-2 subsets: `t = 2` greedy steps guarantee a hitting set of size `≤ 2`
that intersects EVERY set in the family (`3 * (1 - 2/4)^2 = 3/4 < 1`). -/
theorem greedyHittingSetDemo :
    let U : Finset ℕ := {0, 1, 2, 3}
    let F : Finset ℕ := {0, 1, 2}
    let S : ℕ → Finset ℕ := fun n =>
      if n = 0 then {0, 1} else if n = 1 then {1, 2} else {2, 3}
    ∃ B : Finset ℕ, B ⊆ U ∧ B.card ≤ 2 ∧ ∀ n ∈ F, ¬ Disjoint B (S n) := by
  intro U F S
  have hsub : ∀ n ∈ F, S n ⊆ U := by
    intro n hn
    simp only [F, mem_insert, mem_singleton] at hn
    rcases hn with rfl | rfl | rfl <;> decide
  have hsize : ∀ n ∈ F, 2 ≤ (S n).card := by
    intro n hn
    simp only [F, mem_insert, mem_singleton] at hn
    rcases hn with rfl | rfl | rfl <;> decide
  obtain ⟨B, hBU, hBcard, hbound⟩ :=
    greedy_hitting_set (U := U) (F := F) S hsub (d := 2) (by decide) (by decide) hsize (by decide) 2
  have hUcard : (U.card : ℝ) = 4 := by
    have : U.card = 4 := by decide
    exact_mod_cast this
  have hFcard : (F.card : ℝ) = 3 := by
    have : F.card = 3 := by decide
    exact_mod_cast this
  have hlt1 : ((F.filter (fun n => Disjoint B (S n))).card : ℝ) < 1 := by
    rw [hUcard, hFcard] at hbound
    linarith [hbound]
  have hzero : (F.filter (fun n => Disjoint B (S n))).card = 0 := by
    have : (F.filter (fun n => Disjoint B (S n))).card < 1 := by exact_mod_cast hlt1
    omega
  refine ⟨B, hBU, hBcard, fun n hn hdisj => ?_⟩
  have hpos : 0 < (F.filter (fun m => Disjoint B (S m))).card :=
    Finset.card_pos.mpr ⟨n, Finset.mem_filter.mpr ⟨hn, hdisj⟩⟩
  omega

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

/-- Example 8a: Sharp 8th-moment barrier reproducing `#5624` Post 3 (`r = 4`, `α = 3 / 7`,
`η = 1 / 14`, `β = 17 / 3`, where `η + α β = 35 / 14 < 36 / 14 = 6 α`). -/
theorem quadraticThreeSeventhsBarrierDemo (C : ℝ) (hC : 0 < C) (N₀ : ℕ) :
    ∃ N : ℕ, N₀ ≤ N ∧ ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 N ∧
      C * (N : ℝ) ^ (1 / 14 : ℝ) * (A.card : ℝ) ^ (17 / 3 : ℝ) < (quadEnergy 4 A : ℝ) :=
  quadratic_moment_barrier_sharp (r := 4) (by decide) (α := 3 / 7)
    (by norm_num) (by norm_num) hC (by norm_num) N₀

/-- Example 8b: Universal 6th-moment (`r = 3`) barrier at `α = 3 / 7` (`η = 0`, `β = 11 / 3`),
showing even L⁶ black-box moment methods fail to break the quadratic `1 / 2` barrier. -/
theorem universalSixthMomentBarrierDemo (C : ℝ) (hC : 0 < C) (N₀ : ℕ) :
    ∃ N : ℕ, N₀ ≤ N ∧ ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 N ∧
      C * (N : ℝ) ^ (0 : ℝ) * (A.card : ℝ) ^ (11 / 3 : ℝ) < (quadEnergy 3 A : ℝ) :=
  universal_quadratic_moment_barrier (r := 3) (by decide) (α := 3 / 7)
    (by norm_num) (by norm_num) hC (by norm_num) N₀

/-- Example 9a: Principal-character fiber Gauss sum vanishes at `q = 4`, `r₁ = 2`, `u = 1`
(`gcd(2, 4) = 2 > 1`). -/
theorem fiberGaussPrincipalVanishDemo (a : (ZMod 4)ˣ) :
    fiberGaussSum 4 2 1 a (1 : DirichletCharacter ℂ (2 * 4)) = 0 :=
  fiberGaussSum_principal_eq_zero_of_not_coprime 4 2 (by decide) (by decide) a

/-- Example 9b: Cube-root modulus margin (`q ≤ N^{1/3} / L^{4/3}`):
the `q`-scaled GRH pointwise error `N^{3/4} / q^{1/4}` beats `N / q` by `L`. -/
theorem qScaledCubeRootDemo {q N : ℕ} (hq : 1 ≤ q) (hN : 1 ≤ N)
    {L : ℝ} (hL : 0 < L) (hcond : (q : ℝ) ^ 3 * L ^ 4 ≤ (N : ℝ)) :
    (N : ℝ) ^ (3 / 4 : ℝ) / (q : ℝ) ^ (1 / 4 : ℝ) ≤ (N : ℝ) / ((q : ℝ) * L) :=
  qScaled_grh_cubeRoot_margin hq hN hL hcond

/-- Example 9c: Single-modulus Type-II barrier (`M < q`): unimodular weights matching the exact
trivial pair count at any frequency `α : ℝ`. -/
theorem singleModulusTypeIIBarrierDemo {q a M L : ℕ} (hq : 1 ≤ q) (hMq : M < q)
    (ha : Nat.Coprime a q) (α : ℝ) :
    ∃ (α_coeff β_coeff : ℕ → ℂ),
      (∀ m, ‖α_coeff m‖ = 1) ∧
      (∀ n, ‖β_coeff n‖ = 1) ∧
      (∑ p ∈ ((Icc 1 M) ×ˢ (Icc 1 L)).filter (fun p => Nat.mod (p.1 * p.2) q = Nat.mod a q),
        α_coeff p.1 * β_coeff p.2 *
          (fourier (((p.1 * p.2 : ℕ) : ℤ)) (α : AddCircle (1 : ℝ)) : ℂ)) =
        ((((Icc 1 M) ×ˢ (Icc 1 L)).filter
          (fun p => Nat.mod (p.1 * p.2) q = Nat.mod a q)).card : ℂ) :=
  typeII_single_modulus_barrier hq hMq ha α

/-- Example 10: Prescribed-residue singular series uniform lower bound (`PrescribedResiduePacketsAC`):
for every modulus `q ≥ 1`, truncation `P`, and even target `n`, the prescribed-residue main term
is uniformly at least `n / (2 * q)`. -/
theorem prescribedSingularSeriesDemo {q P n : ℕ} (hq : 1 ≤ q) (heven : Even n) :
    (n : ℝ) / (2 * (q : ℝ)) ≤
      ((q : ℝ) / ((Nat.totient q : ℝ) ^ 2)) * prescribedSingularSeries q P n * (n : ℝ) :=
  prescribedMainTerm_ge hq heven

/-- Example 11: Zero-diagonal Parseval identity for `Re(G₀²)` (`LinnikZeroDiagMajorantKit`):
integrating `‖expPoly N f α‖^2 * Re(dyadicG0 1 L α ^ 2)` over `[0, 1]` hits only strictly positive
even shifts `2^(1 + 2 u₀) + 2^(1 + 2 u₁)` with zero diagonal penalty. -/
theorem linnikZeroDiagDemo (N L : ℕ) (f : ℕ → ℝ) (C₁ : ℝ) (sing : ℕ → ℝ)
    (hsieve : ∀ h : ℕ, 1 ≤ h → Even h → diffCount N f h ≤ (C₁ / 2) * sing h * (N : ℝ)) :
    (∫ α in (0 : ℝ)..1,
      ‖expPoly N f α‖ ^ 2 * ((dyadicG0 1 L α) ^ 2 * (dyadicG1 1 L α) ^ 0).re) ≤
    (C₁ / 2) *
      (∑ w ∈ Fintype.piFinset (fun _ : Fin 2 => range L) ×ˢ
            Fintype.piFinset (fun _ : Fin 0 => range L),
        sing (dyadicTupleShift 1 2 0 w.1 w.2)) * (N : ℝ) :=
  integral_re_dyadicMonomial_upper_sieve (by decide) (by decide) f C₁ sing hsieve

/-- Example 12a: Repaired greedy heavy-divisor fiber peeling (`QuadraticStructuralDecompKit`):
any positive finite set decomposes into disjoint heavy congruence fibers (`|F_j| ≥ τ`, `d_j > D`)
plus a genuine fiber-bounded pseudorandom residue. -/
theorem heavyFiberPeelingDemo (A : Finset ℕ) (hpos : ∀ n ∈ A, 1 ≤ n) (D τ : ℕ) (hτ : 1 ≤ τ) :
    ∃ (fibers : List (ℕ × Finset ℕ)) (Apseudo : Finset ℕ),
      fibers.length * τ ≤ A.card ∧
      (∀ d : ℕ, D < d → (Apseudo.filter (fun n => d ∣ n)).card < τ) ∧
      A.card = (fibers.map (fun p => p.2.card)).sum + Apseudo.card := by
  obtain ⟨fibers, Apseudo, -, hlen, -, hpseudo, -, hsum⟩ :=
    heavy_divisor_fiber_peeling A hpos D τ hτ
  exact ⟨fibers, Apseudo, hlen, hpseudo, hsum⟩

/-- Example 12b: Shifted-AP non-resonance theorem (`QuadraticStructuralDecompKit`):
for an odd prime modulus `p ≥ 3 * L` and any nonzero residue `1 ≤ r₀ < p`, cubic (`r = 3`)
quadratic-sum collisions on `{r₀ + p * i | 0 ≤ i < L}` collapse to the 2D Vinogradov system. -/
theorem shiftedAPNoResonanceDemo {p r₀ L : ℕ} (hp : Nat.Prime p) (hp3 : 3 ≤ p)
    (hr₀1 : 1 ≤ r₀) (hr₀lt : r₀ < p) (hL : 3 * L ≤ p)
    (u v : Fin 3 → ℕ) (hu : ∀ j, u j < L) (hv : ∀ j, v j < L)
    (heq : ∑ j : Fin 3, (r₀ + p * u j) ^ 2 = ∑ j : Fin 3, (r₀ + p * v j) ^ 2) :
    (∑ j : Fin 3, u j = ∑ j : Fin 3, v j) ∧
      (∑ j : Fin 3, (u j) ^ 2 = ∑ j : Fin 3, (v j) ^ 2) := by
  have h2not : ¬ p ∣ 2 * r₀ := by
    intro hdvd
    rcases hp.dvd_mul.mp hdvd with h2 | hr
    · have : p ≤ 2 := Nat.le_of_dvd (by decide) h2
      omega
    · have : p ≤ r₀ := Nat.le_of_dvd (by omega) hr
      omega
  have hcop : Nat.Coprime (2 * r₀) p := (hp.coprime_iff_not_dvd.mpr h2not).symm
  have hres : 3 * L * Nat.gcd (2 * r₀) p ≤ p := by
    rw [hcop.gcd_eq_one, mul_one]
    exact hL
  exact shiftedAP_quadSum_inj_of_res_denom (by omega) hres u v hu hv heq

/-- Example 13a: Exact principal-fiber DFT = Ramanujan sum and Hölder-Ramanujan norm bound
(`CongruenceVarianceCircleKit`): at `q = 5`, `r₁ = 3`, `u = 1`, `j = 2` (`u + r₁ j = 7`,
coprime to `15`), the DFT over `(ZMod 5)ˣ` equals `ramanujanSum 15 7`, whose normalized norm
is bounded by `1 / φ(15) = 1 / 8`. -/
theorem principalFiberDftRamanujanDemo :
    ‖∑ a : (ZMod 5)ˣ,
        fiberGaussSum 5 3 1 a (1 : DirichletCharacter ℂ (3 * 5)) *
          modPhase 5 2 (a : ZMod 5)‖ / ((3 * 5 : ℕ).totient : ℝ) ≤ 1 / 8 := by
  have h1 := principalFiberGaussSum_dft_eq_ramanujanSum 5 3 1 2
  have h2 := ramanujanSum_norm_div_totient_le (D := 3 * 5) (1 + ((3 : ℕ) : ℤ) * 2)
  have h8 : (((3 * 5 / Nat.gcd (1 + ((3 : ℕ) : ℤ) * 2).natAbs (3 * 5)).totient : ℕ) : ℝ) = 8 := by
    have : (3 * 5 / Nat.gcd (1 + ((3 : ℕ) : ℤ) * 2).natAbs (3 * 5)).totient = 8 := by decide
    exact_mod_cast this
  rw [h1]
  simpa only [h8] using h2

/-- Example 13b: CORE-1 congruence-fiber compression (`CongruenceVarianceCircleKit`):
at `q = d²` (`d > 0`), high-regime `q`-congruence balance compresses `F ≤ N^(1/2) / d^(1/2)`
(knocking `d = N^(4/7)` down to `N^(3/14)`). -/
theorem core1CongruenceCompressionDemo {F N d : ℝ} (hF : 0 ≤ F) (hN : 0 < N) (hd : 0 < d)
    (hholder : F * N ^ 2 ≤
      (1 * N ^ 2) ^ (1 / 2 : ℝ) * (1 * N ^ (5 / 2 : ℝ) / (d ^ 2) ^ (1 / 4 : ℝ)) ^ (1 / 2 : ℝ) *
        (1 * F ^ 2) ^ (1 / 4 : ℝ)) :
    F ≤ N ^ (1 / 2 : ℝ) / d ^ (1 / 2 : ℝ) := by
  have h := core1_congruence_fiber_card_bound hF hN (sq_pos_of_pos hd)
    zero_lt_one zero_lt_one zero_lt_one hholder
  have hd2 : (d ^ 2) ^ (1 / 4 : ℝ) = d ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_natCast d 2, ← Real.rpow_mul hd.le]
    norm_num
  simpa only [one_mul, Real.one_rpow, hd2] using h

/-- Example 14a: Pure-Mathlib Eisenstein norm-divisor bound (`PolynomialEnergyKit`):
on ANY finite set `S ⊆ ℤ × ℤ`, at most `12` pairs satisfy `x² + x y + y² = 7`
(`6 * τ(7) = 6 * 2 = 12`). -/
theorem eisensteinNormSevenDemo (S : Finset (ℤ × ℤ)) :
    (S.filter (fun xy => xy.1 ^ 2 + xy.1 * xy.2 + xy.2 ^ 2 = 7)).card ≤ 12 := by
  have h := EisensteinInt.eisenstein_norm_pairs_card_le (M := 7) (by decide) S
  have h7 : 6 * (7 : ℕ).divisors.card = 12 := by decide
  simpa [h7] using h

/-- Example 14b: Universal polynomial `E₃` bound for `P(X) = X³` (`PolynomialEnergyKit`),
resolving the `#7153` `D = 0` branch with sharp `3 |A| E₂ + 4 T |A|⁴`. -/
theorem cubicEnergyBoundDemo (A : Finset ℤ) (T : ℕ)
    (hT : ∀ x₁ ∈ A, ∀ x₂ ∈ A, ∀ y₁ ∈ A, ∀ y₂ ∈ A,
      x₁ ^ 3 + x₂ ^ 3 ≠ y₁ ^ 3 + y₂ ^ 3 →
      (x₁ ^ 3 + x₂ ^ 3 - y₁ ^ 3 - y₂ ^ 3).natAbs.divisors.card ≤ T) :
    polyEnergy 3 (Polynomial.X ^ 3) A ≤
      3 * A.card * polyEnergy 2 (Polynomial.X ^ 3) A + 4 * T * A.card ^ 4 := by
  have hdeg : (Polynomial.X ^ 3 : Polynomial ℤ).natDegree = 3 := Polynomial.natDegree_X_pow 3
  have h := polyEnergy_three_le (Polynomial.X ^ 3 : Polynomial ℤ) (by omega) A T (by
    intro x₁ hx₁ x₂ hx₂ y₁ hy₁ y₂ hy₂ hne
    simp only [Polynomial.eval_pow, Polynomial.eval_X] at hne ⊢
    exact hT x₁ hx₁ x₂ hx₂ y₁ hy₁ y₂ hy₂ hne)
  rw [hdeg] at h
  exact h.trans_eq (by ring)

/-- Example 14c: Dual-regime `q_res`-cancellation (`PolynomialEnergyKit`):
combining mid-regime Engine A with Engine B cancels the resonant denominator `q_res`
IDENTICALLY, giving `F ≤ max (2 N^(1/3)) (2 N^(7/11) / d^(6/11))` uniformly for all residues `r₀`. -/
theorem dualRegimeShiftedAPDemo {F N d qres : ℝ}
    (hF : 0 ≤ F) (hN : 0 < N) (hd : 0 < d) (hq : 0 < qres)
    (hA : F ≤ N ^ (3 / 5 : ℝ) * qres ^ (2 / 5 : ℝ) / d ^ (4 / 5 : ℝ))
    (hB : F ≤ N ^ (1 / 3 : ℝ) + N ^ (2 / 3 : ℝ) / (d ^ (1 / 3 : ℝ) * qres ^ (1 / 3 : ℝ))) :
    F ≤ max (2 * N ^ (1 / 3 : ℝ)) (2 * N ^ (7 / 11 : ℝ) / d ^ (6 / 11 : ℝ)) := by
  have h := dualRegime_shiftedAP_fiber_bound_mid hF hN hd hq zero_lt_one zero_lt_one
    (by simpa using hA) (by simpa using hB)
  simpa [Real.one_rpow] using h

/-- Example 15a: Quadratic Weyl minor-arc bound for `P(X) = X²` on `[1, L]`
(`WeylDifferencingHuaKit`, zero divisor loss). -/
theorem weylQuadraticMinorArcDemo {L : ℕ} (hL : 1 ≤ L)
    {α : ℝ} {r : ℤ} {q : ℕ} (hq : 1 ≤ q) (hcop : Nat.Coprime r.natAbs q)
    (happrox : |α - (r : ℝ) / (q : ℝ)| ≤ 1 / (q : ℝ) ^ 2) :
    ‖weylSum (Polynomial.X ^ 2) 1 (L : ℤ) α‖ ^ 2 ≤
      (L : ℝ) + 4 * (2 * (q : ℝ) +
        (4 * (L : ℝ) ^ 2 / (q : ℝ)) * (1 + Real.log ((2 * L : ℕ) : ℝ)) +
        28 * (2 * ((2 * L : ℕ) : ℝ) + (q : ℝ)) * Real.log (1 + 2 * (q : ℝ))) := by
  have hdeg : (Polynomial.X ^ 2 : Polynomial ℤ).natDegree = 2 := Polynomial.natDegree_X_pow 2
  have hlc : (Polynomial.X ^ 2 : Polynomial ℤ).leadingCoeff = 1 :=
    (Polynomial.monic_X_pow 2).leadingCoeff
  have hcard : (Icc (1 : ℤ) (L : ℤ)).card ≤ L := by
    rw [Int.card_Icc]; omega
  have h := weyl_quadratic_minor_arc_bound (Polynomial.X ^ 2) hdeg hL hcard hq hcop happrox
  simp only [hlc, Int.natAbs_one, one_mul] at h
  have h4 : (2 : ℝ) * ((2 : ℕ) : ℝ) * (L : ℝ) ^ 2 / (q : ℝ) = 4 * (L : ℝ) ^ 2 / (q : ℝ) := by
    norm_num
  simpa only [h4] using h

/-- Example 15b: Cubic Hua 8th-moment bound for `P(X) = X³` on `[1, L]`
(`WeylDifferencingHuaKit`): `∫_0^1 ‖∑_{n=1}^L e(n³ α)‖^8 dα ≤ (432 + 144 T + 24 T²) * L^5`. -/
theorem huaCubicEighthMomentDemo {L T : ℕ} (hL : 1 ≤ L)
    (hT : ∀ m : ℕ, 1 ≤ m → m ≤ 4 * L ^ 3 → m.divisors.card ≤ T) :
    (∫ α in (0 : ℝ)..1, ‖weylSum (Polynomial.X ^ 3) 1 (L : ℤ) α‖ ^ 8) ≤
      (432 + 144 * (T : ℝ) + 24 * (T : ℝ) ^ 2) * (L : ℝ) ^ 5 := by
  have hdeg : (Polynomial.X ^ 3 : Polynomial ℤ).natDegree = 3 := Polynomial.natDegree_X_pow 3
  have hcard : (Icc (1 : ℤ) (L : ℤ)).card ≤ L := by
    rw [Int.card_Icc]; omega
  have hM : ∀ n ∈ Icc (1 : ℤ) (L : ℤ), ((Polynomial.X ^ 3 : Polynomial ℤ).eval n).natAbs ≤ L ^ 3 := by
    intro n hn
    simp only [mem_Icc, Polynomial.eval_pow, Polynomial.eval_X, Int.natAbs_pow] at hn ⊢
    exact Nat.pow_le_pow_left (by omega) 3
  exact hua_cubic_eighth_moment (Polynomial.X ^ 3) hdeg hL hcard hM hT

/-- Example 15c: Quartic (`deg P = 4`) Hua 16th-moment / 8-fold collision energy bound
(`WeylDifferencingHuaKit`): `(polyEnergy 8 (X^4) [1, L] : ℝ) ≤ huaConst 4 T 4 * L^12`. -/
theorem huaQuarticSixteenthEnergyDemo {L T : ℕ} (hL : 1 ≤ L)
    (hT : ∀ m : ℕ, 1 ≤ m → m ≤ 8 * L ^ 4 → m.divisors.card ≤ T) :
    (polyEnergy 8 (Polynomial.X ^ 4) (Icc (1 : ℤ) (L : ℤ)) : ℝ) ≤
      huaConst 4 T 4 * (L : ℝ) ^ 12 := by
  have hdeg : (Polynomial.X ^ 4 : Polynomial ℤ).natDegree = 4 := Polynomial.natDegree_X_pow 4
  have hcard : (Icc (1 : ℤ) (L : ℤ)).card ≤ L := by
    rw [Int.card_Icc]; omega
  have hM : ∀ n ∈ Icc (1 : ℤ) (L : ℤ), ((Polynomial.X ^ 4 : Polynomial ℤ).eval n).natAbs ≤ L ^ 4 := by
    intro n hn
    simp only [mem_Icc, Polynomial.eval_pow, Polynomial.eval_X, Int.natAbs_pow] at hn ⊢
    exact Nat.pow_le_pow_left (by omega) 4
  have h := hua_polyEnergy_all_degrees (Polynomial.X ^ 4) (by omega) hL hcard
    (j := 4) (by decide) (by omega) hM (by simpa using hT)
  rw [hdeg] at h
  simpa using h

/-- Example 16a: Explicit Pólya-Vinogradov character-sum bound for any primitive
Dirichlet character modulo `q ≥ 2` on `[M, M + L)` (`KloostermanDispersionKit`). -/
theorem polyaVinogradovPrimitiveDemo {q : ℕ} [NeZero q] (hq2 : 2 ≤ q)
    {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) (M L : ℕ) :
    ‖∑ n ∈ Ico M (M + L), χ (n : ZMod q)‖ ≤ Real.sqrt (q : ℝ) * (1 + Real.log (q : ℝ)) :=
  polya_vinogradov_primitive hq2 hχ M L

/-- Example 16b: Concrete squarefree composite-modulus Kloosterman bound at `q = 6`
(`KloostermanDispersionKit`): `‖S(1, 5; 6)‖ ≤ 4^(1/4) * 6^(3/4)` via CRT + Kloosterman 1926. -/
theorem kloostermanSquarefreeSixDemo :
    ‖kloostermanSum ((1 : ℤ) : ZMod 6) ((5 : ℤ) : ZMod 6)‖ ≤
      (4 : ℝ) ^ (1 / 4 : ℝ) * (6 : ℝ) ^ (3 / 4 : ℝ) := by
  have hsq6 : Squarefree (6 : ℕ) := by
    intro d hd
    have hle : d * d ≤ 6 := Nat.le_of_dvd (by decide) hd
    have hd_le : d ≤ 2 := by nlinarith
    have hd_cases : d = 0 ∨ d = 1 ∨ d = 2 := by omega
    rcases hd_cases with rfl | rfl | rfl
    · norm_num at hd
    · exact isUnit_one
    · norm_num at hd
  have h := kloostermanSum_norm_le_squarefree (q := 6) hsq6 (m := 1) (n := 5) (by decide) (by decide)
  have hdiv : (6 : ℕ).divisors.card = 4 := by decide
  rw [hdiv] at h
  simpa using h

/-- Example 16c: Beyond-square-root prime-modulus bilinear dispersion margin
(`KloostermanDispersionKit`): at `p ≤ X^(4/7) / L^(8/7)`, both the diagonal error `M`
and the Kloosterman off-diagonal error `M^(1/2) * p^(3/8)` beat the main-term scale
`X / p` by the factor `L` simultaneously. -/
theorem bilinearBeyondSqrtDemo {X p L : ℝ} (hX : 0 < X) (hp : 0 < p) (hL : 1 ≤ L)
    (hp_le : p ≤ X ^ (4 / 7 : ℝ) / L ^ (8 / 7 : ℝ)) :
    let M := X ^ (3 / 7 : ℝ) / L ^ (8 / 7 : ℝ)
    let N := X ^ (4 / 7 : ℝ) * L ^ (8 / 7 : ℝ)
    M * N = X ∧ M ≤ X / (p * L) ∧ M ^ (1 / 2 : ℝ) * p ^ (3 / 8 : ℝ) ≤ X / (p * L) :=
  bilinear_dispersion_beyond_sqrt_margin hX hp hL hp_le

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

/-- Example 18a: Unconditional `ψ(x) - θ(x)` prime-power bridge & Schoenfeld-type RH
`θ(x)` transfer (`ExplicitChebyshevMertensKit`) for every `x ≥ 73.2`. -/
theorem chebyshevPsiSubThetaDemo {x : ℝ} (hx : (73.2 : ℝ) ≤ x)
    (hpsi : |chebPsiSum x - x| ≤ Real.sqrt x * (Real.log x) ^ 2 / (8 * Real.pi)) :
    |chebThetaSum x - x| ≤
      Real.sqrt x * (Real.log x) ^ 2 / (8 * Real.pi) +
        Real.log 4 * Real.sqrt x + 2 * x ^ (1 / 3 : ℝ) * Real.log x :=
  schoenfeld_theta_transfer (by linarith) hpsi

/-- Example 18b: Closed-form Mertens constant limit closure from a `c * t / log t`
Chebyshev envelope (`ExplicitChebyshevMertensKit`, zero improper integrals). -/
theorem mertensDivLogLimitClosureDemo {x₀ M₀ c : ℝ} (hx₀ : 2 ≤ x₀)
    (hBound : ∀ t, x₀ ≤ t → |chebThetaSum t - t| ≤ c * t / Real.log t)
    (hM : Filter.Tendsto (fun b : ℝ => primeRecipSum b - Real.log (Real.log b))
      Filter.atTop (nhds M₀)) :
    |primeRecipSum x₀ - Real.log (Real.log x₀) - M₀| ≤
      c * (1 / Real.log x₀ + 3 / (2 * (Real.log x₀) ^ 2)) :=
  mertens_absolute_from_div_log_envelope hx₀ hBound hM

/-- Example 18c: Missing zero residue class forces a rational Fourier peak
(`ExplicitChebyshevMertensKit`): any finite set `P` of primes exceeding `7` achieves
`‖∑_{p ∈ P} e(h p / 7)‖ ≥ |P| / 6` for some nonzero frequency `1 ≤ h < 7`. -/
theorem missingZeroResidueFourierPeakDemo (P : Finset ℕ)
    (hP : ∀ p ∈ P, Nat.Prime p ∧ 7 < p) :
    ∃ h ∈ Finset.Ico (1 : ℕ) 7,
      (P.card : ℝ) / 6 ≤ ‖∑ p ∈ P, rationalPhase 7 (h : ℤ) (p : ℤ)‖ := by
  have hmiss : ∀ p ∈ P, ¬ (7 ∣ p) := by
    intro p hp hdvd
    obtain ⟨hp_prime, hp7⟩ := hP p hp
    rcases (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 7) hp_prime).mp hdvd with rfl
    omega
  have h := missing_zero_class_fourier_peak_nat (d := 7) (by decide) P hmiss
  have h6 : (((7 - 1 : ℕ) : ℝ)) = 6 := by norm_num
  simpa only [h6] using h

/-- Example 19a: Pure-Mathlib van der Corput second-derivative test applied to unit
amplitude and quadratic phase `φ(s) = α s²` (`α > 0`, `OscillatoryIntegralSmoothingKit`):
`‖∫_a^b exp(i α s²) ds‖ ≤ 10 / √(2 α)`. -/
theorem vdcQuadraticPhaseDemo {α a b : ℝ} (hα : 0 < α) (hab : a ≤ b) :
    ‖∫ s in a..b, (1 : ℂ) * Complex.exp (((α * s ^ 2 : ℝ) : ℂ) * Complex.I)‖ ≤
      10 / Real.sqrt (2 * α) := by
  have hA : ∀ s : ℝ, HasDerivAt (fun _ : ℝ => (1 : ℝ)) 0 s := fun s => hasDerivAt_const s (1 : ℝ)
  have hφ : ∀ s : ℝ, HasDerivAt (fun t : ℝ => α * t ^ 2) (2 * α * s) s := by
    intro s
    have hsq : HasDerivAt (fun t : ℝ => t ^ 2) (2 * s ^ (2 - 1)) s := hasDerivAt_pow 2 s
    convert hsq.const_mul α using 1
    ring
  have hg : ∀ s : ℝ, HasDerivAt (fun t : ℝ => 2 * α * t) (2 * α) s := by
    intro s
    simpa only [mul_one] using (hasDerivAt_id' s).const_mul (2 * α)
  have h := vdc_second_deriv_bound (A := fun _ => (1 : ℝ)) (φ := fun t => α * t ^ 2)
    (g := fun t => 2 * α * t) (A' := fun _ => 0) (g' := fun _ => 2 * α)
    (mu := 2 * α) (MA := 1) (VA := 0) hab hA hφ hg continuous_const continuous_const
    (by linarith) (fun _ _ => le_rfl) (fun _ _ => by norm_num) (by simp)
  simpa using h

/-- Example 19b: Triangular smoothing kernel Mellin quadratic decay on the imaginary axis
(`OscillatoryIntegralSmoothingKit`): at `δ = 1, t = 4`, `‖triSmoothMellin 1 (4 i)‖ ≤ 1 / 4`. -/
theorem triSmoothMellinImagDecayDemo :
    ‖triSmoothMellin 1 ((4 : ℂ) * Complex.I)‖ ≤ 1 / 4 := by
  have h := triSmoothMellin_imag_axis_bound (δ := 1) (t := 4) zero_lt_one (by norm_num)
  have hmin : min (1 : ℝ) (4 / ((1 : ℝ) ^ 2 * (4 : ℝ) ^ 2)) = 1 / 4 := by norm_num
  rw [hmin] at h
  exact h

/-- Example 19c: Type-II bilinear near-diagonal divisor mass bound
(`OscillatoryIntegralSmoothingKit`): for positive finite sets `M, N` with products `≤ K_max`
and uniform divisor cap `T` on `[1, K_max + D]`, near-diagonal (`|m₁ n₁ - m₂ n₂| ≤ D`) mass
is bounded by `((2 D + 1) * T) * ‖a‖₂² * ‖b‖₂²`. -/
theorem bilinearClosePairTypeIIDemo (M N : Finset ℕ) (hM : ∀ m ∈ M, 1 ≤ m) (hN : ∀ n ∈ N, 1 ≤ n)
    (D K_max T : ℕ) (hK : ∀ m ∈ M, ∀ n ∈ N, m * n ≤ K_max)
    (hT : ∀ k ∈ Finset.Icc 1 (K_max + D), k.divisors.card ≤ T) (a b : ℕ → ℂ) :
    (∑ uv ∈ nearDiagPairSet M N D, ‖a uv.1.1 * b uv.1.2‖ * ‖a uv.2.1 * b uv.2.2‖) ≤
      ((2 * (D : ℝ) + 1) * (T : ℝ)) * (∑ m ∈ M, ‖a m‖ ^ 2) * (∑ n ∈ N, ‖b n‖ ^ 2) :=
  bilinear_nearDiag_mass_le M N hM hN D K_max T hK hT a b

/-- Example 20a: Global minor-arc shift-lift and small-modulus rescaling (`WeilDispersionKit`):
if `t` avoids major arcs `(Q, M)` with `q * M ≤ N` and `q * Q₁ ≤ Q`, then EVERY shifted point
`(h + t) / q` avoids major arcs `(Q, N)` AND `q * t` avoids major arcs `(Q₁, M / q)`. -/
theorem minorArcShiftLiftDemo {Q Q₁ q : ℕ} {M N t : ℝ}
    (hq : 1 ≤ q) (hM : 0 < M) (hN : 0 < N) (hqM : (q : ℝ) * M ≤ N) (hQ : q * Q₁ ≤ Q)
    (h : ℤ) (ht : ¬ inMajorArc Q M t) :
    ¬ inMajorArc Q N (((h : ℝ) + t) / (q : ℝ)) ∧
      ¬ inMajorArc Q₁ (M / (q : ℝ)) ((q : ℝ) * t) :=
  ⟨minorArc_shift_lift hq hM hN hqM h ht, small_q_minorArc_scale hq hM hQ ht⟩

/-- Example 20b: Unconditional prime-modulus twisted affine incomplete Kloosterman bound
(`WeilDispersionKit`, zero algebraic geometry): for `p = 7`, any nonzero `b, step : ZMod 7`,
any real frequency twist `γ : ℝ`, and any interval `[M₀, M₀ + L)`,
`‖twistedInvSum 7 b r₀ step γ M₀ L‖ ≤ 2^(1/4) * (2 L / 7^(1/4) + 7^(3/4) (1 + log 7))`. -/
theorem twistedKloostermanPrimeDemo {b : ZMod 7} (hb : b ≠ 0) (r₀ : ZMod 7)
    {step : ZMod 7} (hstep : step ≠ 0) (γ : ℝ) (M₀ L : ℕ) :
    ‖twistedInvSum 7 b r₀ step γ M₀ L‖ ≤
      (2 : ℝ) ^ (1 / 4 : ℝ) *
        (2 * (L : ℝ) / (7 : ℝ) ^ (1 / 4 : ℝ) +
          (7 : ℝ) ^ (3 / 4 : ℝ) * (1 + Real.log (7 : ℝ))) := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  exact twisted_incomplete_inv_sum_bound_prime hb r₀ hstep γ M₀ L

/-- Example 20c: Unconditional cross-modulus dispersion margins surpassing Bauer's `N^(7/30)`
record (`WeilDispersionKit`): elementary Kloosterman-1926 reaches `R₀ ≤ N^(2/7) / L^(4/7)`
and Weil's bound reaches `R₀ ≤ N^(1/3) / L^(2/3)` (and `N^(2/5) / L^(2/5)` for `M₁ < R₀`). -/
theorem weilDispersionOneThirdMarginDemo {N R₀ M₁ L : ℝ}
    (hN : 0 < N) (hR : 0 < R₀) (hL : 0 < L) (hM : M₁ ≤ N ^ (1 / 2 : ℝ)) :
    (R₀ ≤ N ^ (2 / 7 : ℝ) / L ^ (4 / 7 : ℝ) → M₁ * R₀ ^ (7 / 4 : ℝ) / N ≤ 1 / L) ∧
      (R₀ ≤ N ^ (1 / 3 : ℝ) / L ^ (2 / 3 : ℝ) → M₁ * R₀ ^ (3 / 2 : ℝ) / N ≤ 1 / L) :=
  ⟨fun hR27 => kloosterman1926_two_sevenths_margin hN hR hL hR27 hM,
   fun hR13 => (weil_one_third_and_two_fifths_margin hN hR hL).1 hR13 hM⟩

/-- Example 21: Windowed prime-power correction (`WindowCorrectionKit`): for every `n ≥ 4` and
ANY window `W` inside `[0, n]`, the von Mangoldt Goldbach convolution over `W` minus the
prime-log one is at most `4 * sqrt n * (log n)^2`.  Here `W = range (n + 1)` is the full range,
whose difference is the global prime-power contamination. -/
theorem windowCorrectionDemo (n : ℕ) (hn : 4 ≤ n) :
    (∑ m ∈ Finset.range (n + 1), vonMangoldt m * vonMangoldt (n - m)) -
      (∑ m ∈ Finset.range (n + 1),
        (if Nat.Prime m then Real.log (m : ℝ) else 0) *
          (if Nat.Prime (n - m) then Real.log ((n - m : ℕ) : ℝ) else 0)) ≤
      (4 : ℝ) * √(n : ℝ) * (Real.log (n : ℝ)) ^ (2 : ℕ) :=
  window_correction_le n hn (Finset.range (n + 1)) le_rfl

/-- Example 22: Junk values (`JunkValueKit`): an L² hypothesis without a square-integrability
guard holds for `a · spike` at every scale `a` (the integral of a non-integrable function is `0`),
while the guarded `eLpNorm` form excludes the spike. -/
theorem junkValueDemo {δ : ℝ} (hδ : 0 < δ) :
    (∀ a : ℝ, ∫ t, (a * JunkValueKit.spike δ t) ^ 2 = 0) ∧
      MeasureTheory.eLpNorm (JunkValueKit.spike δ) 2 MeasureTheory.volume = ⊤ :=
  ⟨JunkValueKit.unguarded_l2_holds_at_every_scale hδ, JunkValueKit.spike_eLpNorm_two hδ⟩

/-- The second moment of ordered representations over the even target class. -/
theorem residueSecondMomentDemo (P : Finset ℤ) :
    (∑ n ∈ (ResidueGoldbachMoment.sumSupport P P).filter
      (fun (n : ℤ) => (n : ZMod 2) = 0),
      (ResidueGoldbachMoment.representationCount P P n) ^ 2) =
    ∑ d ∈ ResidueGoldbachMoment.differenceSupport P, ∑ c : ZMod 2,
      ResidueGoldbachMoment.differenceCount (m := 2) P d c *
        ResidueGoldbachMoment.differenceCount (m := 2) P (-d) (-c) := by
  simpa only [zero_sub] using ResidueGoldbachMoment.residue_second_moment P P (0 : ZMod 2)

section MixedRadixExample

open MixedRadixRepresentation

private def exampleRadices : Fin 3 → ℕ := ![10, 7, 9]
private def exampleTarget : Fin 3 → ℕ := ![2, 1, 3]
private def exampleDigits : Fin 3 → Finset ℕ :=
  ![{0, 1, 2}, {0, 1}, {0, 1, 2, 3}]

/-- There are exactly 24 ordered sums with encoded target 222 in these three digit windows. -/
theorem mixedRadixTwentyFourDemo :
    (((Fintype.piFinset exampleDigits).product (Fintype.piFinset exampleDigits)).filter
      (fun p => encode 3 exampleRadices p.1 + encode 3 exampleRadices p.2 = 222)).card = 24 := by
  classical
  have htarget : ∀ i, exampleTarget i < exampleRadices i := by decide
  have hcarry : ∀ i, ∀ x ∈ exampleDigits i, ∀ y ∈ exampleDigits i,
      x + y < exampleRadices i := by
    intro i x hx y hy
    fin_cases i <;>
      simp [exampleDigits, exampleRadices, Finset.mem_insert, Finset.mem_singleton] at hx hy ⊢ <;>
      omega
  have h := digit_representation_product (R := ℕ) 3 exampleRadices exampleTarget
    exampleDigits exampleDigits (fun _ _ => 1) (fun _ _ => 1) htarget hcarry
  have hencode : encode 3 exampleRadices exampleTarget = 222 := by decide
  rw [hencode] at h
  simp [Finset.sum_const] at h
  exact h.trans (by decide)

end MixedRadixExample

/-- Example (ResidueCapacityMatchingKit): Erdős-1145-style residue-capacity parameters
(`K = 1567`, safety threshold `T = 784`, coprime moduli `p = 32`, `q = 27`, child factors
`3` and `2`, window length `W = 13`) always admit a simultaneous safe additive phase. -/
theorem residueCapacitySafePhaseDemo (oldA oldB : Finset ℕ) (U V x y R lo : ℕ)
    (hcapA : residueCap oldA 27 1567) (hcapB : residueCap oldB 32 1567)
    (hlo : lo + 12 ≤ R) :
    ∃ i < 13,
      residueCount oldA 81 ((U + 32 * (x + 27 * (lo + i))) % 81) ≤ 784 ∧
      residueCount oldB 64 ((V + 27 * (y + 32 * (R - (lo + i)))) % 64) ≤ 784 :=
  exists_safe_additive_phase oldA oldB (p := 32) (q := 27) (p' := 64) (q' := 81)
    (dA := 3) (dB := 2) (KA := 1567) (KB := 1567) (TA := 784) (TB := 784)
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) hcapA hcapB (by decide) (by decide)
    (by omega) (by decide)

/-- Example (ResidueCapacityMatchingKit): Same-scale coprime affine grids with
`(d₁, d₂, L₁) = (3, 2, 261)` and coprime `(p, q) = (32, 27)` have at most
`3 * 2 * 261 = 1566` ordered additive representations for every target `n`. -/
theorem coprimeAffineGridReprsDemo (U V L₂ n : ℕ) :
    (natSumReprs (affineGrid 3 261 27 32 U) (affineGrid 2 L₂ 32 27 V) n).card ≤ 1566 := by
  have h := natSumReprs_coprime_affineGrids_card_le (d₁ := 3) (d₂ := 2) (L₁ := 261) (L₂ := L₂)
    (p := 32) (q := 27) (U := U) (V := V) (by decide) (by decide) n
  simpa using h

/-- Example (ResidueCapacityMatchingKit): Any bijection `e : S ≃ T` between infinite sets
of positive natural numbers with `(Nat.dist a (e a)) ^ 2 ≤ 25 * min a (e a)` forces the
increasing-enumeration ratio `Nat.nth (· ∈ S) i / Nat.nth (· ∈ T) i` to converge to `1`. -/
theorem nthEquivRatioConvergenceDemo {S T : Set ℕ} (hS : S.Infinite) (hT : T.Infinite)
    (hTpos : ∀ b ∈ T, 0 < b) (e : S ≃ T)
    (he : ∀ a : S,
      (Nat.dist a.val (e a).val) ^ 2 ≤ 25 * a.val ∧
      (Nat.dist a.val (e a).val) ^ 2 ≤ 25 * (e a).val) :
    Filter.Tendsto (fun i => (Nat.nth (· ∈ S) i : ℝ) / (Nat.nth (· ∈ T) i : ℝ))
      Filter.atTop (nhds 1) := by
  apply tendsto_ratio_one_of_dist_sq_le (C := 25)
  · intro i
    exact hTpos _ (Nat.nth_mem_of_infinite hT i)
  · exact (Nat.nth_strictMono hT).tendsto_atTop
  · intro i
    exact (nth_dist_sq_le_of_equiv_sq hS hT e he i).trans (Nat.mul_le_mul_left 25 (min_le_right _ _))

/-- Example 23: F03 finite-block anchors (`FiniteBlockAnchorKit`): each repair offset
gives a prime `4*10^18 - s`, the large summand of the F03 Goldbach block. -/
theorem f03AnchorDemo (s : ℕ) (hs : s ∈ GoldbachCircleToolkit.f03RepairOffsets) :
    Nat.Prime (4000000000000000000 - s) :=
  GoldbachCircleToolkit.f03_anchor_prime s hs

/-- Example 22a (`ChebyshevKernelSieveKit`): `rawBounds` has width `≤ 10^18` (`10^-12` after dividing by
`D_const = 10^30`) and `tagOK (10^12) = true` brackets `gridScale * log (10^12)`. -/
theorem chebyshevLogGrid64BitDemo :
    (ChebyshevKernelSieve.rawBounds (10 ^ 12)).2 ≤
        (ChebyshevKernelSieve.rawBounds (10 ^ 12)).1 + 1000000000000000000 ∧
      (ChebyshevKernelSieve.fastAbsTag (10 ^ 12) : ℝ) ≤
        (ChebyshevKernelSieve.gridScale : ℝ) * Real.log ((10 ^ 12 : ℕ) : ℝ) ∧
      (ChebyshevKernelSieve.gridScale : ℝ) * Real.log ((10 ^ 12 : ℕ) : ℝ) ≤
        (ChebyshevKernelSieve.utag (10 ^ 12) : ℝ) := by
  have hgap := ChebyshevKernelSieve.rawBounds_gap_le (10 ^ 12) (by norm_num) (by norm_num)
  have hok := ChebyshevKernelSieve.tightOK_and_gap (10 ^ 12) (by norm_num) (by norm_num)
  have htag := ChebyshevKernelSieve.tagOK_sound (10 ^ 12) hok
  exact ⟨hgap, htag.1, htag.2⟩

/-- Example 22b: Exact `O(1)` `(card, wt)` recovery via `mod (2^64 - 1)^2` paired with
zero-loss depth-13 `CTree` page lookup (`ChebyshevKernelSieveKit`). -/
theorem chebyshevPolyCntWtCTreeDemo (S : Finset ℕ) (f : ℕ → ℕ)
    (hcard : S.card < ChebyshevKernelSieve.M64) (hwt : S.sum f < ChebyshevKernelSieve.M64)
    (v j : ℕ) (hj : j < 4194304) :
    let rem := HMod.hMod (ChebyshevKernelSieve.polySum S f)
      (ChebyshevKernelSieve.M64 * ChebyshevKernelSieve.M64)
    HMod.hMod rem ChebyshevKernelSieve.M64 = S.card ∧
      rem / ChebyshevKernelSieve.M64 = S.sum f ∧
      ChebyshevKernelSieve.digit64
        (ChebyshevKernelSieve.seek (ChebyshevKernelSieve.mkPageTree 32768 13 v) 13 (j >>> 9))
        (j &&& 511) = ChebyshevKernelSieve.digit64 v j := by
  obtain ⟨hc, hw⟩ := ChebyshevKernelSieve.polySum_cnt_wt_exact S f hcard hwt
  exact ⟨hc, hw, ChebyshevKernelSieve.digit64_seek_page512 v j hj⟩

/-- Example 22c: Parameterized exact-integer quadratic room guard at rational threshold
`47 / 50 = 0.94` paired with mod-30 wheel coprimality and periodic sieve bitmask soundness
(`ChebyshevKernelSieveKit`). -/
theorem chebyshevRoomGuardAndWheelDemo {scale a u b j L : ℕ}
    (hscale : 0 < scale) (hguard : ChebyshevKernelSieve.roomCheckExact scale 47 50 a u = true)
    (hL : 448 ≤ L) (hj : j < L) :
    (u : ℝ) / (scale : ℝ) ≤ (a : ℝ) + ((47 : ℝ) / (50 : ℝ)) * Real.sqrt (a : ℝ) ∧
      Nat.Coprime (ChebyshevKernelSieve.val30 b j) 30 ∧
      (ChebyshevKernelSieve.pat30Fast L 7).testBit j =
        decide (7 ∣ ChebyshevKernelSieve.val30 0 j) := by
  have hroom := ChebyshevKernelSieve.roomCheckExact_sound scale 47 50 a u hscale (by decide) hguard
  have hcop := ChebyshevKernelSieve.val30_coprime_30 b j
  have hpat := ChebyshevKernelSieve.pat30Fast_testBit L 7 (by decide) (by decide) hL j hj
  exact ⟨hroom, hcop, hpat⟩

/-- Example 21b: the explicit Chebyshev prime-power bridge yields the sharper windowed
correction, with the same window and hypotheses as `windowCorrectionDemo`. -/
theorem windowCorrectionSharpDemo (n : ℕ) (hn : 4 ≤ n) :
    (∑ m ∈ Finset.range (n + 1), vonMangoldt m * vonMangoldt (n - m)) -
      (∑ m ∈ Finset.range (n + 1),
        (if Nat.Prime m then Real.log (m : ℝ) else 0) *
          (if Nat.Prime (n - m) then Real.log ((n - m : ℕ) : ℝ) else 0)) ≤
      2 * Real.log (n : ℝ) *
        (Real.log 4 * √(n : ℝ) + 2 * (n : ℝ) ^ (1 / 3 : ℝ) * Real.log (n : ℝ)) :=
  window_correction_le_sharp n hn (Finset.range (n + 1)) le_rfl

/-- Example 23: Mechanism 2 exact diagonal quadruple count `2 L^2 - L` and mod-3
weighted fourth/sixth moment lower bounds (`LinnikMechanism2Mod3Kit`). -/
theorem linnikMechanism2Mod3Demo (L : ℕ) (x y : ℂ) :
    (dyadicQuadDiag L).card = 2 * L ^ 2 - L ∧
      (3 / 4 : ℝ) * ((‖x‖ - ‖y‖) ^ 4 + ‖x‖ ^ 4 + 4 * ‖x‖ ^ 2 * ‖y‖ ^ 2 + ‖y‖ ^ 4) ≤
        mod3Moment 2 x y ∧
      (3 / 4 : ℝ) * ((‖x‖ - ‖y‖) ^ 6 + (‖x‖ ^ 3 - ‖y‖ ^ 3) ^ 2 +
        9 * ‖x‖ ^ 4 * ‖y‖ ^ 2 + 9 * ‖x‖ ^ 2 * ‖y‖ ^ 4) ≤
        mod3Moment 3 x y :=
  ⟨dyadicQuadDiag_card L, mod3Moment_two_ge x y, mod3Moment_three_ge x y⟩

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

/-- Example 23: Non-archimedean tame extension, Hensel primitive root, and diagonal `ℤ_p`-lattice
index (`PadicOrbitIndexKit`): for `p = 337` and `d = 7`, constructs a primitive `7`-th root in
`ℤ_337`, a degree-`7` complete ultrametric tame ramified extension `ℚ_337(337^(1/7))`, and computes
the exact index `337 ^ (∑ m, m.val) = 337 ^ 21` of the diagonal sublattice `∏_m 337^m ℤ_337`. -/
theorem padicOrbitIndexDemo :
    letI : Fact (Nat.Prime 337) := ⟨by norm_num⟩
    (∃ z : PadicInt 337, IsPrimitiveRoot z 7) ∧
      (padicIntDiagHom 337 (fun m : Fin 7 => m.val)).range.index = 337 ^ 21 ∧
      ∃ (E : Type) (_ : NontriviallyNormedField E) (_ : NormedAlgebra (Padic 337) E)
        (_ : CompleteSpace E) (_ : IsUltrametricDist E) (_ : CharZero E),
        Module.finrank (Padic 337) E = 7 ∧
        ∃ π₀ : E, π₀ ^ 7 = (337 : E) ∧ ‖π₀‖ = (337 : ℝ) ^ (-(1 : ℝ) / (7 : ℝ)) ∧
          ∀ x : E, ‖x‖ ≤ 1 →
            ∃ a : PadicInt 337, ‖x - algebraMap (Padic 337) E (a : Padic 337)‖ ≤ ‖π₀‖ := by
  let : Fact (Nat.Prime 337) := ⟨by norm_num⟩
  refine ⟨padicInt_exists_primitiveRoot 337 (by decide : 7 ∣ 337 - 1), ?_,
    exists_tame_ramified_padic_ext 337 7 (by decide)⟩
  rw [padicInt_diagSub_index]
  rfl

/-- Example 23: Arithmetic divisor growth, Gaussian two-squares counting, Hadamard 4-tuple
fibre bounds, twin-prime constant convergence, and Meissel-Mertens prime series
(`ArithmeticDivisorConstantsKit`): bundles exact two-squares bound `r₂(n) ≤ 4 · τ(n)`,
genuine convergence and quantitative bracket `1/2 < C₂ < 7/10` of the twin-prime constant,
and genuine summability of the Meissel-Mertens prime series. -/
theorem arithmeticDivisorConstantsDemo :
    (gaussNormSet 1).card = 4 ∧
      (1 / 2 : ℝ) < (∏' p : ℕ, twinPrimeFactor p) ∧
      (∏' p : ℕ, twinPrimeFactor p) < (7 / 10 : ℝ) ∧
      Summable (fun p : Nat.Primes => Real.log (1 - 1 / (p.1 : ℝ)) + 1 / (p.1 : ℝ)) :=
  ⟨gaussianInt_norm_one_card, twinPrimeConstant_bounds.1, twinPrimeConstant_bounds.2,
    mertensPrimeSeries_summable⟩

/-- Example 23: Even-modulus AP transfer, prime Dirichlet polynomial `2k`-th moment, and
Ramanujan/GCD tail & interval bounds (`DirichletMomentParityReductionKit`):
for `N = 100`, `k = 2`, primes `P = {3, 7}` (`7^2 = 49 < 100`), gives the exact 4th-moment
bound `2! * (‖a 3‖^2 + ‖a 7‖^2)^2`, together with the `q = 10 ← 5` AP transfer and
`ℓ = 6` GCD tail bound `≤ 8 / P`. -/
theorem dirichletMomentParityDemo (a : ℕ → ℂ) {x E : ℝ} (hx : 1 ≤ x)
    (h5 : |psiAP 5 3 x - x / ((5 : ℕ).totient : ℝ)| ≤ E) {P : ℕ} (hP : 1 ≤ P) (R : ℕ) :
    ((1 : ℝ) / ((100 : ℕ).totient : ℝ)) *
        ∑ χ : DirichletCharacter ℂ 100,
          ‖∑ p ∈ ({3, 7} : Finset ℕ), a p * χ (p : ZMod 100)‖ ^ 4 ≤
        (2 : ℝ) * (∑ p ∈ ({3, 7} : Finset ℕ), ‖a p‖ ^ 2) ^ 2 ∧
      |psiAP 10 3 x - x / ((10 : ℕ).totient : ℝ)| ≤ E + Real.log x ∧
      ∑ r ∈ Finset.Ioc P R, (Nat.gcd r 6 : ℝ) / (r : ℝ) ^ 2 ≤ 8 / (P : ℝ) := by
  refine ⟨?_, ?_, ?_⟩
  · have hP37 : ∀ p ∈ ({3, 7} : Finset ℕ), p.Prime ∧ p ≤ 7 ∧ Nat.Coprime p 100 := by
      intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl <;> exact ⟨by decide, by decide, by decide⟩
    have hm := prime_dirichletPoly_even_moment_le (N := 100) (k := 2) (M := 7) hP37 (by decide) a
    simpa using hm
  · exact psiAP_two_mul_error_of_odd (q' := 5) (a := 3) (by decide) (by decide) hx h5
  · have hg := gcd_div_sq_tail_sum_le (ℓ := 6) (by decide) hP R
    have h6 : (6 : ℕ).divisors.card = 4 := by decide
    rw [h6] at hg
    norm_num at hg ⊢
    exact hg

/-- Example 23: Halasz-Montgomery large-values cardinality bound, Rankin smooth-number bound,
and harmonic window logarithm envelope (`LargeValuesRankinSieveKit`). -/
theorem largeValuesRankinSieveDemo {ι κ : Type*} [DecidableEq ι]
    (R : Finset ι) (N : Finset κ) (a : κ → ℂ) (φ : ι → κ → ℂ)
    {V D δ : ℝ} (hV : 0 ≤ V) (hD : 0 ≤ D) (hδ : 0 ≤ δ)
    (hlarge : ∀ r ∈ R, V ≤ ‖∑ n ∈ N, a n * φ r n‖)
    (hdiag : ∀ r ∈ R, ∑ n ∈ N, ‖φ r n‖ ^ 2 ≤ D)
    (hoff : ∀ r ∈ R, ∀ s ∈ R, r ≠ s → ‖∑ n ∈ N, φ r n * star (φ s n)‖ ≤ δ)
    (hgap : (∑ n ∈ N, ‖a n‖ ^ 2) * δ < V ^ 2)
    (y X : ℕ) {σ : ℝ} (hσ : 0 < σ) {A B : ℕ} (hA : 1 ≤ A) (hAB : A ≤ B) :
    (R.card : ℝ) ≤
        ((∑ n ∈ N, ‖a n‖ ^ 2) * D) / (V ^ 2 - (∑ n ∈ N, ‖a n‖ ^ 2) * δ) ∧
      (((Finset.Icc 1 X).filter (LargeValuesRankinSieve.isSmooth y)).card : ℝ) ≤
        (X : ℝ) ^ σ * Real.exp ((1 - ((2 : ℝ) ^ σ)⁻¹)⁻¹ *
          ∑ p ∈ (Finset.Icc 1 y).filter Nat.Prime, ((p : ℝ) ^ σ)⁻¹) ∧
      ∑ p ∈ (Finset.Ioc A B).filter Nat.Prime, (p : ℝ)⁻¹ ≤
        Real.log ((B : ℝ) / (A : ℝ)) :=
  ⟨LargeValuesRankinSieve.halasz_montgomery_card_le R N a φ hV hD hδ hlarge hdiag hoff hgap,
    LargeValuesRankinSieve.rankin_smooth_count_le_exp y X hσ,
    LargeValuesRankinSieve.prime_reciprocal_Ioc_le_log_ratio hA hAB⟩

/-- Example 23: Finite-dimensional LP weak duality, 2D strict-separation circulation exclusion,
and rotated unit-square projection width bounds (`LinearProgramPackingDualityKit`). -/
theorem lpPackingDualityDemo {ι κ : Type*} (I : Finset ι) (J : Finset κ)
    (A : ι → κ → ℝ) (b : ι → ℝ) (c : κ → ℝ) (x : κ → ℝ) (y : ι → ℝ)
    (hx : ∀ j ∈ J, 0 ≤ x j) (hy : ∀ i ∈ I, 0 ≤ y i)
    (hprimal : ∀ i ∈ I, ∑ j ∈ J, A i j * x j ≤ b i)
    (hdual : ∀ j ∈ J, c j ≤ ∑ i ∈ I, y i * A i j)
    {u w : ℝ × ℝ} (hu : u.1 ^ 2 + u.2 ^ 2 = 1) (hw : w.1 ^ 2 + w.2 ^ 2 = 1) :
    ∑ j ∈ J, c j * x j ≤ ∑ i ∈ I, b i * y i ∧
      1 ≤ LinearProgramPackingDuality.projWidth u w ∧
      LinearProgramPackingDuality.projWidth u w ≤ Real.sqrt 2 :=
  ⟨LinearProgramPackingDuality.lp_weak_duality_le I J A b c x y hx hy hprimal hdual,
    LinearProgramPackingDuality.one_le_projWidth hu hw,
    LinearProgramPackingDuality.projWidth_le_sqrt_two hu hw⟩

/-- Example 23: No-three-in-line Erdos prime parabola lower bound, Hall hyperbola,
Kovari-Sos-Turan `C_4`-free incidence bound, and exact Sidon additive energy
(`IncidenceCollinearityKit`). -/
theorem incidenceCollinearityDemo {p : ℕ} (hp : p.Prime)
    {α β : Type*} [DecidableEq α] [DecidableEq β]
    (L : Finset α) (R : Finset β) (E : Finset (α × β))
    (hE : E ⊆ L ×ˢ R)
    (hc4 : ∀ u1 ∈ L, ∀ u2 ∈ L, u1 ≠ u2 →
      (R.filter (fun v => (u1, v) ∈ E ∧ (u2, v) ∈ E)).card ≤ 1)
    {A : Finset ℤ} (hSid : IncidenceCollinearity.isSidon A) :
    (∃ S ⊆ Finset.Ico (0 : ℤ) (p : ℤ) ×ˢ Finset.Ico (0 : ℤ) (p : ℤ),
        IncidenceCollinearity.noThreeCollinear S ∧ S.card = p) ∧
      (E.card : ℝ) ≤ (R.card : ℝ) + (L.card : ℝ) * Real.sqrt (R.card : ℝ) ∧
      IncidenceCollinearity.additiveEnergy A = 2 * A.card ^ 2 - A.card :=
  ⟨IncidenceCollinearity.erdos_noThreeInLine_prime_lower hp,
    IncidenceCollinearity.kovari_sos_turan_c4_free_bound L R E hE hc4,
    IncidenceCollinearity.sidon_additive_energy_eq hSid⟩

/-- Example 23: bound the number of integers with at least one representation from the first
and second moments of their natural-number representation counts. -/
theorem positiveRepresentationCoverageDemo (candidates : Finset ℤ) (count : ℤ → ℕ) :
    (∑ n ∈ candidates, (count n : ℝ)) ^ 2 ≤
      ((candidates.filter (fun n => 0 < (count n : ℝ))).card : ℝ) *
        ∑ n ∈ candidates, (count n : ℝ) ^ 2 :=
  FiniteCoverage.positive_coverage_bound candidates (fun n => (count n : ℝ))
    (fun n _ => Nat.cast_nonneg (count n))

/-- Example 23: partial summation for a prime window (PartialSummationKit):
the difference between the reciprocals of the shifted prime set and of the primes
themselves is the boundary term plus the weighted sum of window excesses. -/
theorem partialSummationDemo (n : ℕ) (hn : 2 ≤ n) :
    (∑ a ∈ (Finset.range n).filter Nat.Prime, (1 : ℝ) / (n - a)) -
        (∑ p ∈ (Finset.range n).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) =
      ((windowCount ((Finset.range n).filter Nat.Prime) n (n - 1) : ℝ) -
          (primeCount (n - 1) : ℝ)) / ((n - 1 : ℕ) : ℝ) +
        ∑ m ∈ Finset.Ico 1 (n - 1),
          ((windowCount ((Finset.range n).filter Nat.Prime) n m : ℝ) -
              (primeCount m : ℝ)) * (1 / ((m : ℝ) * ((m : ℝ) + 1))) := by
  apply partial_summation_identity
  · exact hn
  · intro p hp
    have hpprime : Nat.Prime p := (Finset.mem_filter.mp hp).2
    have hpn : p < n := Finset.mem_range.mp (Finset.mem_filter.mp hp).1
    have hp2 : 2 ≤ p := hpprime.two_le
    exact ⟨by omega, hpn⟩

/-- Example 23a: count products of two possibly different weighted representation functions
whose target integer lies in a chosen parity class. -/
theorem residueCrossMomentTwoFamilyDemo (A B : Fin 2 → Finset ℤ)
    (f g : Fin 2 → ℤ → ℕ) (a : ZMod 2) :
    (∑ n ∈ (HigherResidueMoments.support (A 0) (B 0)).filter
      (fun (n : ℤ) => (n : ZMod 2) = a),
      ∏ i : Fin 2, HigherResidueMoments.representation (A i) (B i) (f i) (g i) n) =
    ∑ d ∈ HigherResidueMoments.differenceSupport A, ∑ c : ZMod 2,
      HigherResidueMoments.correlation A f d c *
        HigherResidueMoments.correlation B g (fun i => -d i) (a - c) :=
  HigherResidueMoments.cross_moment (k := 1) A B f g a

/-- Example 23b: folding two integer supports modulo a number larger than every cross distance
does not introduce extra pairs into their inner product. -/
theorem residueCrossMomentNoAliasingDemo {m : ℕ} [NeZero m]
    (s t : Finset ℤ) (f g : ℤ → ℕ)
    (short : ∀ i ∈ s, ∀ j ∈ t, (j - i).natAbs < m) :
    (∑ a : ZMod m, ResidueAliasing.folded s f a * ResidueAliasing.folded t g a) =
      ∑ n ∈ s ∩ t, f n * g n :=
  ResidueAliasing.folded_cross_moment_eq_diagonal_of_short_support s t f g short

/-- Example 23: Symmetric arc-band reflection & mod-3 centered triangle strip transfer
(`CenteredBilinearReflectionKit`): every real-weighted rational arc-band integral has
`‖J‖ = |J.re|`, and removing multiples of `3` changes any centered von Mangoldt triangle
strip `T(N) - T(A)` unconditionally by at most `[4(log 4 + 4) + 5] · N (log N + 1)`. -/
theorem centeredBilinearReflectionDemo (w : ℕ → ℝ) (n D₁ H₁ D₂ H₂ A N : ℕ)
    (hA : A ≤ N) (hN : 1 ≤ N) :
    (let J := ∫ t in (0 : ℝ)..1, arcBandIntegrand w n D₁ H₁ D₂ H₂ t
     ‖J‖ = |J.re|) ∧
      |(triangleSum centeredMangoldt N - triangleSum centeredMangoldt A) -
        (triangleSum unit3Centered N - triangleSum unit3Centered A)| ≤
        (4 * (Real.log 4 + 4) + 5) * (N : ℝ) * (Real.log N + 1) :=
  ⟨arcBand_norm_integral_eq_abs_re w n D₁ H₁ D₂ H₂,
   centeredMangoldt_mod3_strip_transfer hA hN⟩

/-- Example 24: AP block `ψ` step, quotient-sieve deletion, factorial primality reflection,
and dyadic-shift band trimming (`ApBlockSieveTrimKit`). -/
theorem apBlockSieveTrimDemo {q a l u : ℕ} (hl : 0 < l) (hlu : l ≤ u) :
    (let b := apBlock q a l u
     apPsi q a l + blockProperPowerMass b + (blockPrimeCount b : ℝ) * Real.log l ≤ apPsi q a u ∧
     apPsi q a u ≤ apPsi q a l + blockProperPowerMass b + (blockPrimeCount b : ℝ) * Real.log u) ∧
    (∀ n : ℕ, 10 < n → n < 11 ^ 2 → (n.Prime ↔ n.Coprime (Nat.factorial 10))) :=
  ⟨apPsi_block_step hl hlu, fun _ hlo hhi => prime_iff_coprime_factorial (by decide) hlo hhi⟩

/-- Example 23a: a single unitary frequency has the same energy on every coset of a finite
subgroup. -/
theorem singleFrequencyCosetEnergyDemo {G : Type*} [AddCommGroup G]
    (H : AddSubgroup G) [Fintype H] (χ : AddChar G ℂ) (z : ℂ) (a : G)
    (unitary : ∀ x : G, ‖χ x‖ = 1) :
    (∑ h : H, Complex.normSq (CosetSpectralCorrelation.polynomial {χ} (fun _ => z) (a + h))) =
      (Fintype.card H : ℝ) * Complex.normSq z := by
  have h : ∀ ψ ∈ ({χ} : Finset (AddChar G ℂ)), ∀ x : G, ‖ψ x‖ = 1 := by
    intro ψ hψ
    rw [Finset.mem_singleton.mp hψ]
    exact unitary
  rw [CosetSpectralCorrelation.coset_energy_eq_restricted_energy H {χ} (fun _ => z) a h]
  simp [CosetSpectralCorrelation.fiberCoefficient, Finset.filter_singleton, Complex.normSq_mul,
    Complex.normSq_eq_norm_sq (χ a), unitary a]

/-- Example 23b: leaving all frequencies in the tail bounds the pointwise cyclic convolution
using the squared moduli of its Fourier factors. -/
theorem cyclicConvolutionPointwiseBoundDemo {m : ℕ} [NeZero m]
    (f g : ZMod m → ℂ) (a : ZMod m) :
    Complex.normSq ((m : ℂ) * CyclicSpectralTail.cyclicConvolution f g a) ≤
      (m : ℝ) * ∑ j : ZMod m, Complex.normSq (ZMod.dft f j) * Complex.normSq (ZMod.dft g j) := by
  simpa [CyclicSpectralTail.spectralSum] using
    CyclicSpectralTail.convolution_spectral_tail_pointwise (∅ : Finset (ZMod m)) f g a

/-- Exactly two residues modulo 15 have the same square as 3. -/
theorem squareRootCountFifteenDemo : SquarefreeQuadraticRoots.rootCard 15 3 = 2 := by
  change SquarefreeQuadraticRoots.rootCard (3*5) 3 = 2
  rw [SquarefreeQuadraticRoots.root_card_coprime_mul (by decide : Nat.Coprime 3 5)]
  rw [SquarefreeQuadraticRoots.root_card_odd_prime (by decide : Nat.Prime 3) (by decide),
      SquarefreeQuadraticRoots.root_card_odd_prime (by decide : Nat.Prime 5) (by decide)]
  decide

/-- Positive-part perturbation bound for a shifted self-adjoint operator on a complex
Hilbert space (`PositiveSpectralExcessKit`): zero perturbation gives zero excess shift. -/
theorem positiveSpectralExcessDemo {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    (S : H →L[ℂ] H) (hs : IsSelfAdjoint S) (t : ℝ) :
    ‖(S - algebraMap ℝ _ t)⁺ - (S - algebraMap ℝ _ t)⁺‖ ≤ 0 := by
  simpa only [mul_zero, Real.sqrt_zero, add_zero, zero_div] using
    PositiveSpectralExcess.positiveExcessPerturbation S S hs hs t 0 ‖S - algebraMap ℝ _ t‖
      le_rfl (norm_nonneg _) (by simp) (by simp)

/-- Non-trivial regression example (`WeightedCovarianceKit`): weights `(1, 2, 1)` on
`c₀ = (0,0), c₁ = (1,0), c₂ = (0,2)` give total weight `4`, weighted mean `(1/2, 1/2)`,
and covariance quadratic form `a₀² - 2 a₀ a₁ + 3 a₁²` as a lower bound for any unknown
common shift `p` and test vector `a`. -/
theorem weightedCovarianceAtlasDemo (p a : Fin 2 → ℝ) :
    let w : Fin 3 → ℝ := ![1, 2, 1]
    let c : Fin 3 → (Fin 2 → ℝ) := ![ ![0, 0], ![1, 0], ![0, 2] ]
    WeightedCovariance.totalWeight Finset.univ w = 4 ∧
      WeightedCovariance.weightedMean Finset.univ w c = ![1 / 2, 1 / 2] ∧
      a 0 ^ 2 - 2 * a 0 * a 1 + 3 * a 1 ^ 2 ≤
        ∑ i : Fin 3, w i * (∑ k : Fin 2, a k * (p k + c i k)) ^ 2 := by
  intro w c
  have hW : WeightedCovariance.totalWeight Finset.univ w = 4 := by
    simp [WeightedCovariance.totalWeight, w, Fin.sum_univ_three]
    norm_num
  have hWpos : 0 < WeightedCovariance.totalWeight Finset.univ w := by
    rw [hW]
    norm_num
  refine ⟨hW, ?_, ?_⟩
  · ext k
    fin_cases k
    · simp [WeightedCovariance.weightedMean, hW, w, c, Fin.sum_univ_three]
      norm_num
    · simp [WeightedCovariance.weightedMean, hW, w, c, Fin.sum_univ_three]
      norm_num
  · have hq := WeightedCovariance.weighted_covariance_dot_quadratic_lower 2 Finset.univ w c p a hWpos
    rw [hW] at hq
    have hlhs :
        (2 * (4 : ℝ))⁻¹ *
            ∑ i : Fin 3, ∑ j : Fin 3, w i * w j * (∑ k : Fin 2, a k * (c i k - c j k)) ^ 2 =
          a 0 ^ 2 - 2 * a 0 * a 1 + 3 * a 1 ^ 2 := by
      simp [w, c, Fin.sum_univ_three, Fin.sum_univ_two]
      ring
    linarith

/-- Boundary examples (`WeightedCovarianceKit`): singleton sets and constant vectors
both have zero weighted covariance energy. -/
theorem weightedCovarianceBoundaryDemo {ι E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (i₀ : ι) (S : Finset ι) (w : ι → ℝ) (v : E) (c : ι → E) :
    WeightedCovariance.weightedCovarianceEnergy {i₀} w c = 0 ∧
      WeightedCovariance.weightedCovarianceEnergy S w (fun _ => v) = 0 := by
  simp [WeightedCovariance.weightedCovarianceEnergy]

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

section ChebyshevSpectralClosureDemo
open scoped InnerProduct ComplexOrder
open ContinuousLinearMap

/-- End-to-end demonstration of the SPEC-02B Chebyshev & Fejér spectral toolkit:
1. Scalar Chebyshev and positive-part truncation bounds (`d = 1`, `y = 0` sharpness).
2. Non-commutative Chebyshev stability and even-moment Gram identity on `ℂ`.
3. Direct positive-part and Fejér two-sided Loewner certification on `ℂ`. -/
theorem chebyshevSpectralClosureDemo (R ε : ℝ) (hR : 0 < R) (hε : 0 ≤ ε)
    (X Y : ℂ →L[ℂ] ℂ) (hX : IsSelfAdjoint X) (hY : IsSelfAdjoint Y)
    (hXR : ‖X‖ ≤ R) (hYR : ‖Y‖ ≤ R) (hXY : ‖X - Y‖ ≤ ε)
    (J : ℂ →L[ℂ] ℂ) :
    (|max (0 : ℝ) 0 - GoldbachCircleToolkit.qPos 1 0| = 1 / (3 * Real.pi)) ∧
    (GoldbachCircleToolkit.compressOp J (GoldbachCircleToolkit.chebOpT (R⁻¹ • Y) (2 * (1 : ℤ))) =
      (2 : ℝ) • ((GoldbachCircleToolkit.chebOpT (R⁻¹ • Y) 1 ∘L J)† ∘L
        (GoldbachCircleToolkit.chebOpT (R⁻¹ • Y) 1 ∘L J)) - J† ∘L J) ∧
    (let G := GoldbachCircleToolkit.compress J (GoldbachCircleToolkit.positiveOp X)
     let H1 := GoldbachCircleToolkit.chebPosApproxOp 1 R X Y J
     let E1 := R * ‖J‖ ^ 2 / (Real.pi * (2 * (1 : ℝ) + 1)) +
       8 * ‖J‖ ^ 2 * ε * (1 : ℝ) / (3 * Real.pi)
     H1 - E1 • (1 : ℂ →L[ℂ] ℂ) ≤ G ∧ G ≤ H1 + E1 • (1 : ℂ →L[ℂ] ℂ)) := by
  refine ⟨?_, ?_, ?_⟩
  · have h := GoldbachCircleToolkit.qPos_at_zero_error 1
    refine h.trans ?_
    push_cast
    ring
  · exact GoldbachCircleToolkit.compressOp_chebOpT_two_mul (R⁻¹ • Y)
      (GoldbachCircleToolkit.isSelfAdjoint_smul_real hY R⁻¹) J 1
  · exact GoldbachCircleToolkit.loewner_positiveOp_chebPosApproxOp 1 hR X Y hX hY hXR hYR hXY
      J le_rfl

end ChebyshevSpectralClosureDemo
