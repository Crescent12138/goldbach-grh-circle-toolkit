/-
Copyright (c) 2026 Flatseafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GoldbachCircleToolkit.ChebyshevPositiveScalarKit

open GoldbachCircleToolkit.ChebyshevPositiveScalar

namespace GoldbachCircleToolkitExamples.ChebyshevPositiveScalar

/-- Degree-two positive-part approximation attains its uniform error at zero. -/
theorem chebyshevPositiveScalarKitDemo :
    |max (0 : ℝ) 0 - qPos 1 0| = 1 / (3 * Real.pi) := by
  have h := qPos_at_zero_error 1
  refine h.trans ?_
  push_cast
  ring

end GoldbachCircleToolkitExamples.ChebyshevPositiveScalar
