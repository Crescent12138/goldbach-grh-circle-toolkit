/-
Copyright (c) 2026 kehangzhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Worked examples for `GoldbachCircleToolkit.RamanujanGcdBoundKit`:
1. `‖c_12(8)‖ ≤ gcd(8, 12) = 4`;
2. for the frequency `6` (four divisors) the sizes of `c_q(6)` over `q ≤ Q` total at most `4 Q`.
-/
import GoldbachCircleToolkit.RamanujanGcdBoundKit

namespace GoldbachCircleToolkitExamples

/-- `‖c_12(8)‖ ≤ 4`. -/
theorem ramanujanGcdBoundDemo :
    ‖GoldbachCircleToolkit.CoprimeRamanujan.ramanujanSum 12 8‖ ≤ 4 := by
  have h := GoldbachCircleToolkit.RamanujanGcdBound.ramanujanSum_norm_le_gcd 12 (by norm_num) 8
  have hg : Nat.gcd (Int.natAbs 8) 12 = 4 := by decide
  rw [hg] at h
  exact_mod_cast h

/-- `∑_{q ≤ Q} ‖c_q(6)‖ ≤ 4 Q`. -/
theorem ramanujanSumL1Demo (Q : ℕ) :
    ∑ q ∈ Finset.Icc 1 Q, ‖GoldbachCircleToolkit.CoprimeRamanujan.ramanujanSum q 6‖ ≤
      4 * (Q:ℝ) := by
  have h := GoldbachCircleToolkit.RamanujanGcdBound.sum_norm_ramanujanSum_le 6 (by norm_num) Q
  have hd : (Int.natAbs 6).divisors.card = 4 := by decide
  rw [hd] at h
  push_cast at h
  linarith

end GoldbachCircleToolkitExamples
