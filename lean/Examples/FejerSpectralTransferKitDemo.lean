/-
Copyright (c) 2026 Flatseafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GoldbachCircleToolkit.FejerSpectralTransferKit

open scoped InnerProduct ComplexOrder
open ContinuousLinearMap
open GoldbachCircleToolkit.FejerSpectralEnvelope
open GoldbachCircleToolkit.FejerSpectralTransfer

namespace GoldbachCircleToolkitExamples.FejerSpectralTransfer

/-- Order-three two-sided certification for an approximate self-adjoint operator. -/
theorem fejerSpectralTransferKitDemo (R ε : ℝ) (hR : 0 < R)
    (X Y : ℂ →L[ℂ] ℂ) (hX : IsSelfAdjoint X) (hY : IsSelfAdjoint Y)
    (hXR : ‖X‖ ≤ R) (hYR : ‖Y‖ ≤ R) (hXY : ‖X - Y‖ ≤ ε)
    (J : ℂ →L[ℂ] ℂ) :
    let S := filterOp 3 R Y
    let B_Y := compress J (S * Y * S)
    let G := compress J (positiveOp X)
    let Q := J.adjoint.comp J
    let D := ‖J‖ ^ 2 * ε * (1 + 4 * hFejer 3 / Real.pi)
    B_Y - D • (1 : ℂ →L[ℂ] ℂ) ≤ G ∧
      G ≤ B_Y + D • (1 : ℂ →L[ℂ] ℂ) +
        (4 * R / (Real.pi * ((3 : ℕ) : ℝ))) • Q := by
  exact fejer_two_sided_certification 3 (by decide) R hR X Y hX hY hXR hYR hXY J le_rfl

end GoldbachCircleToolkitExamples.FejerSpectralTransfer
