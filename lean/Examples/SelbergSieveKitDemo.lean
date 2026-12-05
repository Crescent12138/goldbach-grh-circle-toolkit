/-
Copyright (c) 2026 the goldbach-proofs-resources contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Worked examples for `GoldbachCircleToolkit.SelbergSieveKit`.
-/
import GoldbachCircleToolkit.SelbergSieveKit

namespace GoldbachCircleToolkit

namespace SelbergSieve

open Finset

/-! ## Example: the fundamental lemma for the modulus 6 -/

/-- For the modulus `6` the fundamental lemma reads as follows: the number of
integers `n <= N` coprime to `6` is at most `(N+1)/3 + 4`. -/
example (N : ℕ) :
    ((Finset.range (N + 1)).filter (fun n => Nat.Coprime n 6)).card
      ≤ (N + 1) * (3 : ℝ)⁻¹ + 4 := by
  have h := fundamental_lemma N 6 (by decide)
  have hpf : (6 : ℕ).primeFactors = {2, 3} := by decide
  have hcard : (6 : ℕ).divisors.card = 4 := by decide
  rw [hpf, hcard] at h
  have hval : ∏ p ∈ ({2, 3} : Finset ℕ), (1 - (p : ℝ)⁻¹) = (3 : ℝ)⁻¹ := by
    norm_num
  rwa [hval] at h

/-! ## Example: the pair count is exact for small moduli -/

/-- The number of `u <= 12` with `2 ∣ u` and `3 ∣ (12 - u)` is `3`: the
solutions are `0`, `6` and `12`. -/
example :
    ((Finset.range 13).filter (fun u => 2 ∣ u ∧ 3 ∣ (12 - u))).card = 3 := by
  decide

/-! ## Example: the two dimensional local factor for one prime -/

/-- For the single prime `5` the local factor of the pair sieve is `1 - 2/5`. -/
example :
    ∑ d ∈ (5 : ℕ).divisors, ∑ e ∈ (5 : ℕ).divisors,
        (if d.Coprime e then
          ((ArithmeticFunction.moebius d : ℝ) / (d : ℝ))
            * ((ArithmeticFunction.moebius e : ℝ) / (e : ℝ)) else 0)
      = (1 : ℝ) - 2 / 5 := by
  have h := sum_coprime_pairs_prod_primes {(5 : ℕ)} (by decide)
  have hfac : ({(5 : ℕ)} : Finset ℕ).prod (fun p => p) = 5 := by decide
  rw [hfac] at h
  simpa using h

end SelbergSieve

end GoldbachCircleToolkit
