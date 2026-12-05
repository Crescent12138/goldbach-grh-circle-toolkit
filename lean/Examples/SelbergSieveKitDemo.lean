/-
Copyright (c) 2026 the goldbach-proofs-resources contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Worked examples for `GoldbachCircleToolkit.SelbergSieveKit`.
-/
import GoldbachCircleToolkit.SelbergSieveKit

namespace GoldbachCircleToolkit

namespace SelbergSieve

open Finset

/-! ## Example: the fundamental lemma, in the shape it is stated -/

/-- The fundamental lemma with the modulus `1`: every integer is coprime to `1`,
and the Euler product over an empty set of primes is `1`. -/
example (N : ℕ) :
    ((Finset.range (N + 1)).filter (fun n => Nat.Coprime n 1)).card
      ≤ (N + 1) * (∏ p ∈ (1 : ℕ).primeFactors, (1 - (p : ℝ)⁻¹))
        + (1 : ℕ).divisors.card :=
  fundamental_lemma N 1 squarefree_one

/-! ## Example: the pair count is exact for two small moduli -/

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
  have h := sum_coprime_pairs_prod_primes {(5 : ℕ)} (by
    intro p hp
    simp only [Finset.mem_singleton] at hp
    subst hp
    exact Nat.prime_five)
  simpa using h

end SelbergSieve

end GoldbachCircleToolkit
