/-
Copyright (c) 2026 sceneriiii. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GoldbachCircleToolkit.QuarticFiberKit

namespace GoldbachCircleToolkitExamples

open GoldbachCircleToolkit.QuarticFiber

/-- A zero-resultant fiber with quadratic difference 21 gives a product of 63. -/
theorem quarticResonantDivisorDemo (a b c d : ℤ)
    (hR : resultant a b c d = 0)
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d)
    (hD : quadraticGap a b c d = 21) :
    ((a - b) - (c - d)) * ((a - b) + (c - d)) = 63 := by
  calc
    _ = 3 * quadraticGap a b c d := resonant_divisor_product a b c d hR hac had hbc hbd
    _ = 63 := by norm_num [hD]

/-- The same invariants and cross differences identify an integer quadruple. -/
theorem quarticReconstructionDemo (a b c d : ℤ)
    (hh : linearGap a b c d = -1)
    (hD : quadraticGap a b c d = 21)
    (he : a - c = -4) (hf : a - d = -5) :
    a = 1 ∧ b = 9 ∧ c = 5 ∧ d = 6 := by
  apply quadruple_eq_of_invariants a b c d 1 9 5 6
  · simpa [linearGap] using hh
  · simpa [quadraticGap] using hD
  · simpa using he
  · simpa using hf
  · omega

end GoldbachCircleToolkitExamples
