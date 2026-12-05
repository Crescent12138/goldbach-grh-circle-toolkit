/-
Copyright (c) 2026 waw129420-tech. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Worked end-to-end drop-in examples for `DirichletCharacterCountingKit`:
1. Total character count `#{χ mod d} = φ(d)`;
2. Exact even/odd character parity split for `d ≥ 3`;
3. Exact conductor-divisibility count `#{χ mod d : cond(χ) ∣ k} = φ(k)`;
4. Exact average log-conductor identity `∑ log(cond χ) = φ(d) * (log d - ∑_{p ∣ d} log p / (p - 1))`.
-/
import GoldbachCircleToolkit.DirichletCharacterCountingKit

open scoped BigOperators Classical
open GoldbachCircleToolkit.DirichletCharacterCounting

namespace GoldbachCircleToolkitExamples

theorem dirichletCharCardDemo (d : ℕ) [NeZero d] :
    (Finset.univ : Finset (DirichletCharacter ℂ d)).card = Nat.totient d :=
  card_dirichletCharacter_eq_totient d

theorem dirichletCharEvenOddDemo (d : ℕ) [NeZero d] (hd : 3 ≤ d) :
    ((Finset.univ : Finset (DirichletCharacter ℂ d)).filter (fun χ => χ.Even)).card * 2 =
        Nat.totient d ∧
      ((Finset.univ : Finset (DirichletCharacter ℂ d)).filter (fun χ => χ.Odd)).card * 2 =
        Nat.totient d :=
  ⟨card_even_characters d hd, card_odd_characters d hd⟩

theorem dirichletConductorDvdDemo (d k : ℕ) [NeZero d] [NeZero k] (hk : k ∣ d) :
    ((Finset.univ : Finset (DirichletCharacter ℂ d)).filter (fun χ => χ.conductor ∣ k)).card =
      Nat.totient k :=
  card_conductor_dvd_eq d k hk

theorem dirichletAvgLogCondDemo (d : ℕ) [NeZero d] :
    ∑ χ : DirichletCharacter ℂ d, Real.log (χ.conductor : ℝ) =
      (Nat.totient d : ℝ) *
        (Real.log (d : ℝ) - ∑ p ∈ d.primeFactors, Real.log (p : ℝ) / ((p : ℝ) - 1)) :=
  sum_log_conductor_eq_prime_sum d

end GoldbachCircleToolkitExamples
