/-
Copyright (c) 2026 ll3me. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Worked examples for `GoldbachCircleToolkit.HyperbolicLaplacianKit`.
-/
import GoldbachCircleToolkit.HyperbolicLaplacianKit

namespace GoldbachCircleToolkitExamples.HyperbolicLaplacian

open GoldbachCircleToolkit.Kuznetsov.SL2

/-- The Fricke involution at level `q = 5` is an involution on the upper half-plane. -/
theorem frickeSelfDemo (τ : UpperHalfPlane) :
    frickeInvolution 5 (by norm_num) (frickeInvolution 5 (by norm_num) τ) = τ :=
  fricke_self (z := 5) (by norm_num) τ

/-- The Fricke involution preserves hyperbolic volume on the upper half-plane. -/
theorem frickeVolumeDemo :
    MeasureTheory.MeasurePreserving (frickeInvolution 3 (by norm_num))
      MeasureTheory.volume MeasureTheory.volume :=
  fricke_volume (z := 3) (by norm_num)

end GoldbachCircleToolkitExamples.HyperbolicLaplacian
