/-
Copyright (c) 2026 liangjingjing-pm. Released under the Apache 2.0 license.

Finite complementary-divisor switching on a half-open interval. The theorem
`sum_Ico_divisorsAntidiagonal_tail` groups the factor pairs by their second
coordinate. The weights take values in any additive commutative monoid.
The proof uses Mathlib's antidiagonal-to-divisors identity and finite Fubini.
-/
import Mathlib

namespace GoldbachCircleToolkit

open Finset

/-- Group the pairs `d * k = n` with `D < d` by `k`. For each positive `k`
the inner sum sees just the multiples of `k` strictly above `D * k`.
No positivity assumption on the endpoints is needed: at `n = 0` both
descriptions have empty support. -/
theorem sum_Ico_divisorsAntidiagonal_tail {A : Type*} [AddCommMonoid A]
    (lo hi D : ℕ) (w : ℕ → ℕ → A) :
    (∑ n ∈ Ico lo hi, ∑ dk ∈ n.divisorsAntidiagonal with D < dk.1, w dk.1 dk.2) =
      ∑ k ∈ Ico 1 hi, ∑ n ∈ Ico lo hi with k ∣ n ∧ D * k < n, w (n / k) k := by
  classical
  calc
    _ = ∑ n ∈ Ico lo hi, ∑ k ∈ Ico 1 hi with k ∣ n ∧ D * k < n, w (n / k) k := by
      apply sum_congr rfl
      intro n hn
      rw [sum_filter, Nat.sum_divisorsAntidiagonal' (fun d k => if D < d then w d k else 0),
        ← sum_filter]
      apply sum_congr _ (fun _ _ => rfl)
      ext k
      simp only [mem_filter, Nat.mem_divisors, mem_Ico]
      constructor
      · rintro ⟨⟨hd, hn₀⟩, hD⟩
        have hk := Nat.pos_of_dvd_of_pos hd (Nat.pos_of_ne_zero hn₀)
        refine ⟨⟨hk, (Nat.le_of_dvd (Nat.pos_of_ne_zero hn₀) hd).trans_lt (mem_Ico.mp hn).2⟩,
          hd, ?_⟩
        simpa only [Nat.div_mul_cancel hd] using (Nat.mul_lt_mul_right hk).mpr hD
      · rintro ⟨⟨hk, _⟩, hd, hD⟩
        have hn₀ : 0 < n := lt_of_le_of_lt (Nat.zero_le _) hD
        refine ⟨⟨hd, hn₀.ne'⟩, (Nat.mul_lt_mul_right hk).mp ?_⟩
        simpa only [Nat.div_mul_cancel hd] using hD
    _ = _ := by
      simp only [sum_filter]
      exact sum_comm

end GoldbachCircleToolkit
