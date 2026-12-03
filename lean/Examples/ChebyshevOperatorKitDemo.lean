/-
Copyright (c) 2026 Flatseafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GoldbachCircleToolkit.ChebyshevOperatorKit

open scoped InnerProduct ComplexOrder
open ContinuousLinearMap
open GoldbachCircleToolkit.ChebyshevOperator

namespace GoldbachCircleToolkitExamples.ChebyshevOperator

/-- Stability at degree two and an even-moment Gram identity on complex Hilbert space. -/
theorem chebyshevOperatorKitDemo (A B : ℂ →L[ℂ] ℂ) (hA : IsSelfAdjoint A)
    (hB : IsSelfAdjoint B) (hAn : ‖A‖ ≤ 1) (hBn : ‖B‖ ≤ 1)
    (J : ℂ →L[ℂ] ℂ) :
    (‖chebOpT A ((2 : ℕ) : ℤ) - chebOpT B ((2 : ℕ) : ℤ)‖ ≤
      ((2 : ℕ) : ℝ) ^ 2 * ‖A - B‖) ∧
    (compressOp J (chebOpT A (2 * (1 : ℤ))) =
      (2 : ℝ) • ((chebOpT A 1 ∘L J)† ∘L (chebOpT A 1 ∘L J)) - J† ∘L J) := by
  exact ⟨norm_chebOpT_sub_le A B hA hB hAn hBn 2,
    compressOp_chebOpT_two_mul A hA J 1⟩

end GoldbachCircleToolkitExamples.ChebyshevOperator
