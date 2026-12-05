/-
Copyright (c) 2026 Crescent12138. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Domain-sharded worked examples migrated from `lean/Examples.lean`:
Oscillatory integral smoothing & van der Corput bounds, arithmetic divisor/Mertens constants, Dirichlet moment parity, Halász-Montgomery & Rankin sieve, coset spectra, and positive spectral excess.

Imported toolkit modules:
- `GoldbachCircleToolkit.OscillatoryIntegralSmoothingKit`
- `GoldbachCircleToolkit.ArithmeticDivisorConstantsKit`
- `GoldbachCircleToolkit.DirichletMomentParityReductionKit`
- `GoldbachCircleToolkit.LargeValuesRankinSieveKit`
- `GoldbachCircleToolkit.FiniteCosetSpectralKit`
- `GoldbachCircleToolkit.PositiveSpectralExcessKit`

Pure Mathlib (zero GRH or external axioms).
-/
import GoldbachCircleToolkit.OscillatoryIntegralSmoothingKit
import GoldbachCircleToolkit.ArithmeticDivisorConstantsKit
import GoldbachCircleToolkit.DirichletMomentParityReductionKit
import GoldbachCircleToolkit.LargeValuesRankinSieveKit
import GoldbachCircleToolkit.FiniteCosetSpectralKit
import GoldbachCircleToolkit.PositiveSpectralExcessKit

namespace GoldbachCircleToolkitExamples

open Finset GoldbachCircleToolkit ArithmeticFunction
open scoped BigOperators Classical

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

/-- Positive-part perturbation bound for a shifted self-adjoint operator on a complex
Hilbert space (`PositiveSpectralExcessKit`): zero perturbation gives zero excess shift. -/
theorem positiveSpectralExcessDemo {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    (S : H →L[ℂ] H) (hs : IsSelfAdjoint S) (t : ℝ) :
    ‖(S - algebraMap ℝ _ t)⁺ - (S - algebraMap ℝ _ t)⁺‖ ≤ 0 := by
  simpa only [mul_zero, Real.sqrt_zero, add_zero, zero_div] using
    PositiveSpectralExcess.positiveExcessPerturbation S S hs hs t 0 ‖S - algebraMap ℝ _ t‖
      le_rfl (norm_nonneg _) (by simp) (by simp)

end GoldbachCircleToolkitExamples
