/-
Bonferroni inequalities for truncated inclusion–exclusion.

For a natural number `x` and a distinguished index `j`, the alternating partial
sums of the inclusion–exclusion expansion of the indicator of `{j}` bound that
indicator from below when truncated at an odd level and from above when
truncated at an even level.  Rewritten with descending factorials, the
truncations become the Bonferroni inequalities used in rare-event bounds and in
sieve-theoretic estimates.

Adapted from the public MIT-licensed formalization of Erdős problem 1002 by
Shouqiao Wang (`goldbach-proofs`, `lean/Conjectures/Erdos/P1002.lean`, commit
`2eeb92bc`), where these inequalities form the combinatorial layer of the
Poisson-factorial moment method.  The Bonferroni proof blocks below correspond
line-by-line to the upstream proof after declaration renames and comment
changes; the regrouping into a standalone module is ours.  The upstream MIT
notice is retained below.

MIT License

Copyright (c) 2026 Shouqiao Wang

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the ‘Software’), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED ‘AS IS’, WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/
import Mathlib

open Finset
open scoped Nat

namespace GoldbachCircleToolkit

/-- The product of two binomial coefficients is a descending factorial divided
by two factorials. -/
theorem choose_mul_choose_sub_eq_descFactorial_div (x j k : ℕ) :
    (x.choose j : ℝ) * ((x - j).choose k : ℝ) =
      (x.descFactorial (j + k) : ℝ) / ((j ! : ℝ) * (k ! : ℝ)) := by
  have hnat :
      (j ! * k !) * (x.choose j * (x - j).choose k) =
        x.descFactorial (j + k) := by
    calc
      (j ! * k !) * (x.choose j * (x - j).choose k) =
          (x - j).descFactorial k * x.descFactorial j := by
        rw [Nat.descFactorial_eq_factorial_mul_choose,
          Nat.descFactorial_eq_factorial_mul_choose]
        ring
      _ = x.descFactorial (j + k) := by
        simpa using Nat.descFactorial_mul_descFactorial
          (n := x) (k := j) (m := j + k) (Nat.le_add_right j k)
  have hreal :
      ((j ! : ℝ) * (k ! : ℝ)) *
          ((x.choose j : ℝ) * ((x - j).choose k : ℝ)) =
        (x.descFactorial (j + k) : ℝ) := by
    exact_mod_cast hnat
  field_simp
  nlinarith

/-- The alternating binomial sum identity behind the Bonferroni truncations. -/
theorem alternating_sum_choose_eq (y K : ℕ) (hy : 0 < y) :
    (∑ k ∈ range (K + 1), (-1 : ℝ) ^ k * (y.choose k : ℝ)) =
      (-1 : ℝ) ^ K * ((y - 1).choose K : ℝ) := by
  have h := Int.alternating_sum_range_choose_eq_choose (n := y - 1) (m := K)
  rw [Nat.sub_add_cancel hy] at h
  exact_mod_cast h

/-- The degenerate case `y = 0`: the alternating sum over `[0, K]` is `1`. -/
theorem alternating_sum_choose_zero (K : ℕ) :
    (∑ k ∈ range (K + 1), (-1 : ℝ) ^ k * ((0 : ℕ).choose k : ℝ)) = 1 := by
  rw [sum_eq_single 0]
  · simp
  · intro b hb hb0
    rw [Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hb0)]
    simp
  · simp

/-- The Bonferroni truncation of order `K` at a distinguished index `j`. -/
def bonferroni (j K x : ℕ) : ℝ :=
  (x.choose j : ℝ) *
    ∑ k ∈ range (K + 1), (-1 : ℝ) ^ k * ((x - j).choose k : ℝ)

/-- Odd Bonferroni truncations are lower bounds for the singleton indicator. -/
theorem bonferroni_odd_le_indicator (j q x : ℕ) :
    bonferroni j (2 * q + 1) x ≤ if x = j then 1 else 0 := by
  rcases lt_trichotomy x j with hx | rfl | hx
  · simp [bonferroni, Nat.choose_eq_zero_of_lt hx, hx.ne]
  · simp [bonferroni, alternating_sum_choose_zero]
  · have hy : 0 < x - j := Nat.sub_pos_of_lt hx
    rw [ite_eq_right hx.ne']
    rw [bonferroni, alternating_sum_choose_eq (x - j) (2 * q + 1) hy]
    simp [pow_succ, pow_mul]
    positivity

/-- Even Bonferroni truncations are upper bounds for the singleton indicator. -/
theorem indicator_le_bonferroni_even (j q x : ℕ) :
    (if x = j then 1 else 0) ≤ bonferroni j (2 * q) x := by
  rcases lt_trichotomy x j with hx | rfl | hx
  · simp [bonferroni, Nat.choose_eq_zero_of_lt hx, hx.ne]
  · simp [bonferroni, alternating_sum_choose_zero]
  · have hy : 0 < x - j := Nat.sub_pos_of_lt hx
    rw [ite_eq_right hx.ne']
    rw [bonferroni, alternating_sum_choose_eq (x - j) (2 * q) hy]
    simp only [pow_mul, neg_one_sq, one_pow]
    positivity

/-- The Bonferroni truncation rewritten as a descending-factorial expansion,
the form used in factorial-moment estimates. -/
theorem bonferroni_eq_sum_descFactorial (j K x : ℕ) :
    bonferroni j K x =
      ∑ k ∈ range (K + 1),
        ((-1 : ℝ) ^ k / ((j ! : ℝ) * (k ! : ℝ))) *
          (x.descFactorial (j + k) : ℝ) := by
  rw [bonferroni, mul_sum]
  apply sum_congr rfl
  intro k _
  calc
    (x.choose j : ℝ) * ((-1 : ℝ) ^ k * ((x - j).choose k : ℝ)) =
        (-1 : ℝ) ^ k * ((x.choose j : ℝ) * ((x - j).choose k : ℝ)) := by ring
    _ = _ := by
      rw [choose_mul_choose_sub_eq_descFactorial_div]
      ring

end GoldbachCircleToolkit
