import Mathlib

/-!
Interface record for the platform lemma `L-goldbach-mertens-tail-js32`.

This file contains **definitions only**: the three named analytic premises used by the
conditional reduction, and the shape of the frozen conclusion.  It contains no proof of
the task and no unverified task proof body.
-/

noncomputable section

open scoped BigOperators

namespace MertensTailJs32Interface

/-- Chebyshev theta: sum of `log p` over primes `p <= t`. -/
def theta (t : ℝ) : ℝ :=
  ∑ p ∈ (Finset.Icc 1 ⌊t⌋₊).filter Nat.Prime, Real.log (p : ℝ)

/-- Buethe 2018, Theorem 2, equation (1.6): upper deviation, restricted to `[10^12, 10^19]`. -/
def BuetheUpper : Prop :=
  ∀ t : ℝ, (10 : ℝ) ^ 12 ≤ t → t ≤ (10 : ℝ) ^ 19 → t - theta t ≤ 1.95 * Real.sqrt t

/-- Buethe 2018, Theorem 2, equation (1.7): lower deviation, restricted to `[10^12, 10^19]`. -/
def BuetheLower : Prop :=
  ∀ t : ℝ, (10 : ℝ) ^ 12 ≤ t → t ≤ (10 : ℝ) ^ 19 → 0.05 * Real.sqrt t < t - theta t

/-- BKLNW 2021, tail row `8.6315e-7`, for `t >= 10^19`. -/
def BklNWTail : Prop :=
  ∀ t : ℝ, (10 : ℝ) ^ 19 ≤ t → |theta t - t| ≤ 8.6315e-7 * t / Real.log t

/-- Meissel-Mertens constant in the standard closed form (frozen definition). -/
def M0 : ℝ :=
  Real.eulerMascheroniConstant +
    ∑' p : Nat.Primes, (Real.log (1 - 1 / (p.1 : ℝ)) + 1 / (p.1 : ℝ))

/-- The frozen two-sided conclusion shape (strict reciprocal prime sum over `p < x`). -/
def Frozen : Prop :=
  ∀ x : ℝ, (10 : ℝ) ^ 12 < x →
    (Real.log (Real.log x) + M0 - (2.964e-6 : ℝ) / Real.log x
        ≤ ∑ p ∈ (Finset.range (Nat.ceil x)).filter Nat.Prime, (1 : ℝ) / (p : ℝ)
     ∧ ∑ p ∈ (Finset.range (Nat.ceil x)).filter Nat.Prime, (1 : ℝ) / (p : ℝ)
        ≤ Real.log (Real.log x) + M0 + (6.836e-6 : ℝ) / Real.log x)

/-- The shape of the conditional reduction: the three premises imply the frozen statement. -/
def ConditionalReduction : Prop :=
  BuetheUpper → BuetheLower → BklNWTail → Frozen

end MertensTailJs32Interface
