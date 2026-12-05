/-
Copyright (c) 2026 YiMing-N8S. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Worked drop-in examples for `GoldbachCircleToolkit.RectangularResidueContourKit`:
1. Winding integral `2πi` around the origin inside `[-1, 1] × [-1, 1]`;
2. Exterior pole vanishing `= 0` for `(z - 3)⁻¹` outside `[-1, 1] × [-1, 1]`.
-/
import GoldbachCircleToolkit.RectangularResidueContourKit

open Complex Set GoldbachCircleToolkit.RectangularResidue

namespace GoldbachCircleToolkitExamples

theorem rectOriginWindingDemo :
    rectBoundaryIntegral (fun z : ℂ => (z - 0)⁻¹) (-1) 1 (-1) 1 = 2 * (Real.pi : ℂ) * I := by
  exact rectBoundaryIntegral_inv_sub
    (p := 0) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rectExteriorPoleZeroDemo :
    rectBoundaryIntegral (fun z : ℂ => (z - 3)⁻¹) (-1) 1 (-1) 1 = 0 := by
  refine rectBoundaryIntegral_inv_sub_outside_eq_zero (by norm_num) (by norm_num) ?_
  intro hmem
  have hre : (3 : ℝ) ≤ 1 := by simpa [mem_reProdIm] using hmem.1.2
  linarith

end GoldbachCircleToolkitExamples
