/-
Copyright (c) 2026 Crescent12138. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Domain-sharded worked examples migrated from `lean/Examples.lean`:
Fiber Gauss sums, prescribed-residue singular series, Linnik zero-diagonal & mod-3 majorants, congruence-fiber variance, and centered arc-band reflection.

Imported toolkit modules:
- `GoldbachCircleToolkit.FiberGaussCircleKit`
- `GoldbachCircleToolkit.PrescribedResiduePacketsAC`
- `GoldbachCircleToolkit.LinnikZeroDiagMajorantKit`
- `GoldbachCircleToolkit.CongruenceVarianceCircleKit`
- `GoldbachCircleToolkit.LinnikMechanism2Mod3Kit`
- `GoldbachCircleToolkit.CenteredBilinearReflectionKit`

Pure Mathlib (zero GRH or external axioms).
-/
import GoldbachCircleToolkit.FiberGaussCircleKit
import GoldbachCircleToolkit.PrescribedResiduePacketsAC
import GoldbachCircleToolkit.LinnikZeroDiagMajorantKit
import GoldbachCircleToolkit.CongruenceVarianceCircleKit
import GoldbachCircleToolkit.LinnikMechanism2Mod3Kit
import GoldbachCircleToolkit.CenteredBilinearReflectionKit

namespace GoldbachCircleToolkitExamples

open Finset GoldbachCircleToolkit ArithmeticFunction
open scoped BigOperators Classical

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

end GoldbachCircleToolkitExamples
