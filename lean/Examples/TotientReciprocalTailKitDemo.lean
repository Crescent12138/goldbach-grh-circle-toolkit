/-
Copyright (c) 2026 kehangzhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Worked examples for `GoldbachCircleToolkit.TotientReciprocalTailKit`:
1. the reciprocal totients of the squares beyond `d = 10` sum to at most `4 / 5`;
2. at most one prime `p < 30` has `9 ∣ 30 - p`, because `gcd(30, 3) > 1`;
3. at most `100 / 49` primes `p < 100` have `49 ∣ 100 - p`.
-/
import GoldbachCircleToolkit.TotientReciprocalTailKit

namespace GoldbachCircleToolkitExamples

/-- Beyond `d = 10` the reciprocal totients of the squares sum to at most `4 / 5`. -/
theorem totientSquareTailDemo (Y : ℕ) :
    (∑ d ∈ Finset.Ioc 10 Y, (1:ℝ) / (Nat.totient (d ^ 2) : ℝ)) ≤ 4 / 5 := by
  have h := GoldbachCircleToolkit.TotientReciprocalTail.sum_inv_totient_sq_tail 10 Y (by norm_num)
  have e : (8:ℝ) / ((10:ℕ):ℝ) = 4 / 5 := by norm_num
  rw [e] at h
  exact h

/-- A reflected class modulo `9` that shares the factor `3` with `30` holds at most one prime. -/
theorem reflectedSquareClassDemo :
    (((Finset.range 30).filter Nat.Prime).filter (fun p => 3 ^ 2 ∣ 30 - p)).card ≤ 1 :=
  GoldbachCircleToolkit.TotientReciprocalTail.card_primes_sq_dvd_sub_le_one (by decide)

/-- The trivial count in the reflected class modulo `49`. -/
theorem reflectedClassCountDemo :
    (((Finset.range 100).filter Nat.Prime).filter (fun p => 49 ∣ 100 - p)).card ≤ 2 :=
  GoldbachCircleToolkit.TotientReciprocalTail.card_primes_dvd_sub_le_div 100 49

end GoldbachCircleToolkitExamples
