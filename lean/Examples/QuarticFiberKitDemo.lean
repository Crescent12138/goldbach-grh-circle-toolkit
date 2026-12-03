/-
Copyright (c) 2026 sceneriiii. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GoldbachCircleToolkit.QuarticFiberKit

namespace GoldbachCircleToolkitExamples

open GoldbachCircleToolkit.QuarticFiber

/-- A zero-resultant fiber with nonzero linear and quadratic differences. -/
theorem quarticResonantDivisorDemo :
    ((1 - 9 : ℤ) - (5 - 6)) * ((1 - 9 : ℤ) + (5 - 6)) = 3 * 21 := by
  have h := resonant_divisor_product 1 9 5 6
    (by norm_num [resultant, quarticGap, linearGap, quadraticGap])
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  simpa [quadraticGap] using h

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
