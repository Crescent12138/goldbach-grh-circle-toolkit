import GoldbachCircleToolkit.DIHybridLargeSieveKit
import Mathlib

set_option maxHeartbeats 1000000

/-!
# Finite bilinear-form infrastructure for DI Proposition 3

This module formalizes the finite Cauchy--Schwarz reduction used for the
quadratic forms in Proposition 3. The arithmetic estimate for the
cusp-dependent Kloosterman kernel is kept as an explicit hypothesis until its
definition and the paper's Lemma 2.6 are formalized.
-/

public section

open scoped BigOperators

namespace GoldbachCircleToolkit
namespace DIProposition3

/-- The finite quadratic form with kernel `S` and an additional phase. -/
noncomputable def quadraticForm {ι : Type*} (s : Finset ι) (b : ι → ℂ)
    (S phase : ι → ι → ℂ) : ℂ :=
  ∑ m ∈ s, ∑ n ∈ s,
    b m * star (b n) * S m n * phase m n

/-- A uniform pointwise kernel bound controls the quadratic form by the
square of the `ℓ¹` norm of its coefficients, provided the phase has unit
modulus. -/
theorem norm_quadraticForm_le_l1_sq {ι : Type*} (s : Finset ι)
    (b : ι → ℂ) (S phase : ι → ι → ℂ) {K : ℝ} (_hK : 0 ≤ K)
    (hS : ∀ m ∈ s, ∀ n ∈ s, ‖S m n‖ ≤ K)
    (hphase : ∀ m ∈ s, ∀ n ∈ s, ‖phase m n‖ = 1) :
    ‖quadraticForm s b S phase‖ ≤
      K * (∑ m ∈ s, ‖b m‖) ^ 2 := by
  classical
  unfold quadraticForm
  calc
    ‖∑ m ∈ s, ∑ n ∈ s,
        b m * star (b n) * S m n * phase m n‖ ≤
        ∑ m ∈ s, ∑ n ∈ s,
          ‖b m * star (b n) * S m n * phase m n‖ := by
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun m hm => norm_sum_le _ _)
    _ ≤ ∑ m ∈ s, ∑ n ∈ s, K * (‖b m‖ * ‖b n‖) := by
      apply Finset.sum_le_sum
      intro m hm
      apply Finset.sum_le_sum
      intro n hn
      have hnorm :
          ‖b m * star (b n) * S m n * phase m n‖ =
            (‖b m‖ * ‖b n‖) * ‖S m n‖ := by
        rw [norm_mul, norm_mul, norm_mul, norm_star, hphase m hm n hn]
        ring
      rw [hnorm]
      calc
        (‖b m‖ * ‖b n‖) * ‖S m n‖ ≤ (‖b m‖ * ‖b n‖) * K :=
          mul_le_mul_of_nonneg_left (hS m hm n hn)
            (mul_nonneg (norm_nonneg (b m)) (norm_nonneg (b n)))
        _ = K * (‖b m‖ * ‖b n‖) := by ring
    _ = K * (∑ m ∈ s, ‖b m‖) ^ 2 := by
      calc
        (∑ m ∈ s, ∑ n ∈ s, K * (‖b m‖ * ‖b n‖)) =
            K * ∑ m ∈ s, ∑ n ∈ s, ‖b m‖ * ‖b n‖ := by
          simp_rw [← Finset.mul_sum]
        _ = K * ((∑ m ∈ s, ‖b m‖) * (∑ n ∈ s, ‖b n‖)) := by
          rw [Finset.sum_mul_sum]
        _ = K * (∑ m ∈ s, ‖b m‖) ^ 2 := by rw [pow_two]

/-- The finite quadratic form is bounded by the kernel constant times the
cardinality of the index set and the squared `ℓ²` norm. -/
theorem norm_quadraticForm_le_card_mul_energy {ι : Type*}
    (s : Finset ι) (b : ι → ℂ) (S phase : ι → ι → ℂ) {K : ℝ}
    (hK : 0 ≤ K)
    (hS : ∀ m ∈ s, ∀ n ∈ s, ‖S m n‖ ≤ K)
    (hphase : ∀ m ∈ s, ∀ n ∈ s, ‖phase m n‖ = 1) :
    ‖quadraticForm s b S phase‖ ≤
      K * (s.card : ℝ) * (∑ m ∈ s, ‖b m‖ ^ 2) := by
  classical
  let L : ℝ := ∑ m ∈ s, ‖b m‖
  let E : ℝ := ∑ m ∈ s, ‖b m‖ ^ 2
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hcard : 0 ≤ (s.card : ℝ) := Nat.cast_nonneg _
  have hcs : L ≤ Real.sqrt E * Real.sqrt (s.card : ℝ) := by
    dsimp [L, E]
    have h := Real.sum_mul_le_sqrt_mul_sqrt s
      (fun m => ‖b m‖) (fun _ => (1 : ℝ))
    simpa [Finset.sum_const, nsmul_eq_mul] using h
  have hcsSq : L ^ 2 ≤ (s.card : ℝ) * E := by
    have hprod : 0 ≤ Real.sqrt E * Real.sqrt (s.card : ℝ) :=
      mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    have hsum : 0 ≤ L + Real.sqrt E * Real.sqrt (s.card : ℝ) :=
      add_nonneg hL hprod
    have hdiff : 0 ≤ Real.sqrt E * Real.sqrt (s.card : ℝ) - L :=
      sub_nonneg.mpr hcs
    have hmul := mul_nonneg hdiff hsum
    have hsE : Real.sqrt E ^ 2 = E := Real.sq_sqrt hE
    have hsCard : Real.sqrt (s.card : ℝ) ^ 2 = (s.card : ℝ) :=
      Real.sq_sqrt hcard
    dsimp [L]
    nlinarith [hmul, hsE, hsCard]
  have hl1 := norm_quadraticForm_le_l1_sq s b S phase hK hS hphase
  calc
    ‖quadraticForm s b S phase‖ ≤ K * L ^ 2 := by simpa [L] using hl1
    _ ≤ K * ((s.card : ℝ) * E) := mul_le_mul_of_nonneg_left hcsSq hK
    _ = K * (s.card : ℝ) * E := by ring
    _ = K * (s.card : ℝ) * (∑ m ∈ s, ‖b m‖ ^ 2) := by rfl

/-- The oscillatory factor from DI Proposition 3, using the convention
`e(x) = exp(2π i x)`. -/
noncomputable def diOscillatoryPhase (θ c : ℝ) (m n : ℕ) : ℂ :=
  Complex.exp (Complex.I *
    ((4 * Real.pi * θ * Real.sqrt ((m : ℝ) * n) / c : ℝ) : ℂ))

theorem diOscillatoryPhase_norm (θ c : ℝ) (m n : ℕ) :
    ‖diOscillatoryPhase θ c m n‖ = 1 := by
  exact Complex.norm_exp_I_mul_ofReal _

/-- The finite DI-shaped bilinear form. The kernel parameter is left abstract:
for an application to Proposition 3 it must be instantiated with the
cusp-dependent Kloosterman sum and supplied with its arithmetic bound. -/
noncomputable def bilinearKloostermanForm (s : Finset ℕ) (b : ℕ → ℂ)
    (S : ℕ → ℕ → ℂ) (θ c : ℝ) : ℂ :=
  quadraticForm s b S (fun m n => diOscillatoryPhase θ c m n)

/-- A uniform pointwise bound for a Kloosterman kernel gives the elementary
finite-energy estimate for the DI-shaped bilinear form. -/
theorem norm_bilinearKloostermanForm_le_card_mul_energy
    (s : Finset ℕ) (b : ℕ → ℂ) (S : ℕ → ℕ → ℂ) (θ c : ℝ)
    {K : ℝ} (hK : 0 ≤ K)
    (hS : ∀ m ∈ s, ∀ n ∈ s, ‖S m n‖ ≤ K) :
    ‖bilinearKloostermanForm s b S θ c‖ ≤
      K * (s.card : ℝ) * (∑ m ∈ s, ‖b m‖ ^ 2) := by
  unfold bilinearKloostermanForm
  exact norm_quadraticForm_le_card_mul_energy s b S _ hK hS
    (fun m hm n hn => diOscillatoryPhase_norm θ c m n)

/-! ## The exact dyadic form appearing in Proposition 3 -/

/--
The finite sum `Bₐ(θ,c,N)` from Deshouillers--Iwaniec, Proposition 3,
with the coefficient sequence represented by `b` and its cusp Kloosterman
kernel represented by `S`.  The index set is exactly the integers
`N < n ≤ 2N`, with `N` allowed to be real as in the paper.
-/
noncomputable def proposition3B (N θ c : ℝ) (b : ℕ → ℂ)
    (S : ℕ → ℕ → ℂ) : ℂ :=
  bilinearKloostermanForm (DIHybridLargeSieve.dyadicIndices N) b S θ c

/-- The squared coefficient norm `‖b_N‖₂²` in Proposition 3. -/
noncomputable def proposition3CoefficientEnergy (N : ℝ) (b : ℕ → ℂ) : ℝ :=
  DIHybridLargeSieve.dyadicCoefficientEnergy N b

theorem proposition3B_eq_double_sum (N θ c : ℝ) (b : ℕ → ℂ)
    (S : ℕ → ℕ → ℂ) :
    proposition3B N θ c b S =
      ∑ m ∈ DIHybridLargeSieve.dyadicIndices N,
        ∑ n ∈ DIHybridLargeSieve.dyadicIndices N,
          b m * star (b n) * S m n * diOscillatoryPhase θ c m n := by
  rfl

theorem proposition3CoefficientEnergy_eq_sum (N : ℝ) (b : ℕ → ℂ) :
    proposition3CoefficientEnergy N b =
      ∑ n ∈ DIHybridLargeSieve.dyadicIndices N, ‖b n‖ ^ 2 := by
  rfl

/-- Generic finite-energy estimate for the exact dyadic DI form.  This is a
reduction lemma; the pointwise arithmetic estimate for the cusp kernel must
still be proved separately to obtain any of (1.25)--(1.27). -/
theorem norm_proposition3B_le_card_mul_energy
    (N θ c : ℝ) (b : ℕ → ℂ) (S : ℕ → ℕ → ℂ)
    {K : ℝ} (hK : 0 ≤ K)
    (hS : ∀ m ∈ DIHybridLargeSieve.dyadicIndices N,
      ∀ n ∈ DIHybridLargeSieve.dyadicIndices N, ‖S m n‖ ≤ K) :
    ‖proposition3B N θ c b S‖ ≤
      K * (DIHybridLargeSieve.dyadicIndices N).card * proposition3CoefficientEnergy N b := by
  simpa [proposition3B, proposition3CoefficientEnergy,
    DIHybridLargeSieve.dyadicCoefficientEnergy] using
    norm_bilinearKloostermanForm_le_card_mul_energy
      (DIHybridLargeSieve.dyadicIndices N) b S θ c hK hS

/-- Conditional reduction of the first DI Proposition 3 estimate. The
arithmetic input is stated explicitly in the shape supplied by a Weil bound
for a cusp Kloosterman sum. The theorem proves the analytic summation step and
does not assert that the current cusp model satisfies this input. -/
theorem norm_proposition3B_le_weil_gcd_energy
    (N θ : ℝ) (hN : 0 < N) (c : ℕ) (hc : 0 < c)
    (b : ℕ → ℂ) (S : ℕ → ℕ → ℂ)
    {K : ℝ} (hK : 0 ≤ K)
    (hS : ∀ m ∈ DIHybridLargeSieve.dyadicIndices N,
      ∀ n ∈ DIHybridLargeSieve.dyadicIndices N,
        ‖S m n‖ ≤ K * (c.divisors.card : ℝ) * Real.sqrt (c : ℝ) *
          Real.sqrt ((Nat.gcd (Nat.gcd m n) c : ℕ) : ℝ)) :
    ‖proposition3B N θ (c : ℝ) b S‖ ≤
      2 * K * (c.divisors.card : ℝ) ^ 2 * Real.sqrt (c : ℝ) * N *
        proposition3CoefficientEnergy N b := by
  classical
  let s := DIHybridLargeSieve.dyadicIndices N
  let τ : ℝ := (c.divisors.card : ℝ)
  let A : ℝ := K * τ * Real.sqrt (c : ℝ)
  have hA : 0 ≤ A := by dsimp [A, τ]; positivity
  have hsum :
      ‖∑ m ∈ s, ∑ n ∈ s,
        b m * star (b n) * S m n * diOscillatoryPhase θ (c : ℝ) m n‖ ≤
        ∑ m ∈ s, ∑ n ∈ s,
          ‖b m * star (b n) * S m n * diOscillatoryPhase θ (c : ℝ) m n‖ := by
    calc
      ‖∑ m ∈ s, ∑ n ∈ s,
          b m * star (b n) * S m n * diOscillatoryPhase θ (c : ℝ) m n‖ ≤
          ∑ m ∈ s, ‖∑ n ∈ s,
            b m * star (b n) * S m n * diOscillatoryPhase θ (c : ℝ) m n‖ :=
        norm_sum_le _ _
      _ ≤ ∑ m ∈ s, ∑ n ∈ s,
          ‖b m * star (b n) * S m n * diOscillatoryPhase θ (c : ℝ) m n‖ := by
        apply Finset.sum_le_sum
        intro m hm
        exact norm_sum_le _ _
  have hterm (m n : ℕ) (hm : m ∈ s) (hn : n ∈ s) :
      ‖b m * star (b n) * S m n * diOscillatoryPhase θ (c : ℝ) m n‖ ≤
        A * (‖b m‖ * ‖b n‖ *
          Real.sqrt ((Nat.gcd (Nat.gcd m n) c : ℕ) : ℝ)) := by
    have hnorm :
        ‖b m * star (b n) * S m n * diOscillatoryPhase θ (c : ℝ) m n‖ =
          ‖b m‖ * ‖b n‖ * ‖S m n‖ := by
      simp [diOscillatoryPhase_norm]
    rw [hnorm]
    calc
      ‖b m‖ * ‖b n‖ * ‖S m n‖ ≤
          ‖b m‖ * ‖b n‖ *
            (K * (c.divisors.card : ℝ) * Real.sqrt (c : ℝ) *
              Real.sqrt ((Nat.gcd (Nat.gcd m n) c : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left (hS m hm n hn) (by positivity)
      _ = A * (‖b m‖ * ‖b n‖ *
            Real.sqrt ((Nat.gcd (Nat.gcd m n) c : ℕ) : ℝ)) := by
        dsimp [A, τ]
        ring
  have htermSum :
      (∑ m ∈ s, ∑ n ∈ s,
        ‖b m * star (b n) * S m n * diOscillatoryPhase θ (c : ℝ) m n‖) ≤
      ∑ m ∈ s, ∑ n ∈ s,
        A * (‖b m‖ * ‖b n‖ *
          Real.sqrt ((Nat.gcd (Nat.gcd m n) c : ℕ) : ℝ)) := by
    apply Finset.sum_le_sum
    intro m hm
    apply Finset.sum_le_sum
    intro n hn
    exact hterm m n hm hn
  have hfactor :
      (∑ m ∈ s, ∑ n ∈ s,
        A * (‖b m‖ * ‖b n‖ *
          Real.sqrt ((Nat.gcd (Nat.gcd m n) c : ℕ) : ℝ))) =
      A * (∑ m ∈ s, ∑ n ∈ s,
        ‖b m‖ * ‖b n‖ *
          Real.sqrt ((Nat.gcd (Nat.gcd m n) c : ℕ) : ℝ)) := by
    calc
      (∑ m ∈ s, ∑ n ∈ s,
          A * (‖b m‖ * ‖b n‖ *
            Real.sqrt ((Nat.gcd (Nat.gcd m n) c : ℕ) : ℝ))) =
        ∑ m ∈ s, A * (∑ n ∈ s,
          ‖b m‖ * ‖b n‖ *
            Real.sqrt ((Nat.gcd (Nat.gcd m n) c : ℕ) : ℝ)) := by
          apply Finset.sum_congr rfl
          intro m hm
          rw [← Finset.mul_sum]
      _ = A * (∑ m ∈ s, ∑ n ∈ s,
          ‖b m‖ * ‖b n‖ *
            Real.sqrt ((Nat.gcd (Nat.gcd m n) c : ℕ) : ℝ)) := by
          rw [← Finset.mul_sum]
  have henergy := DIHybridLargeSieve.dyadic_gcd_weighted_energy_le N hN c hc b
  calc
    ‖proposition3B N θ (c : ℝ) b S‖ =
        ‖∑ m ∈ s, ∑ n ∈ s,
          b m * star (b n) * S m n * diOscillatoryPhase θ (c : ℝ) m n‖ := by
      rw [proposition3B_eq_double_sum]
    _ ≤ ∑ m ∈ s, ∑ n ∈ s,
          ‖b m * star (b n) * S m n * diOscillatoryPhase θ (c : ℝ) m n‖ := hsum
    _ ≤ ∑ m ∈ s, ∑ n ∈ s,
          A * (‖b m‖ * ‖b n‖ *
            Real.sqrt ((Nat.gcd (Nat.gcd m n) c : ℕ) : ℝ)) := htermSum
    _ = A * (∑ m ∈ s, ∑ n ∈ s,
          ‖b m‖ * ‖b n‖ *
            Real.sqrt ((Nat.gcd (Nat.gcd m n) c : ℕ) : ℝ)) := hfactor
    _ ≤ A * ((2 * N * τ) * proposition3CoefficientEnergy N b) := by
      dsimp [τ]
      exact mul_le_mul_of_nonneg_left henergy hA
    _ = 2 * K * (c.divisors.card : ℝ) ^ 2 * Real.sqrt (c : ℝ) * N *
          proposition3CoefficientEnergy N b := by
      dsimp [A, τ]
      ring

end DIProposition3
end GoldbachCircleToolkit
