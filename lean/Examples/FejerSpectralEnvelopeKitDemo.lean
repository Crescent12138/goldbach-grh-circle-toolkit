/-
Copyright (c) 2026 Flatseafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GoldbachCircleToolkit.FejerSpectralEnvelopeKit

open scoped InnerProduct ComplexOrder
open ContinuousLinearMap
open GoldbachCircleToolkit.FejerSpectralEnvelope

namespace GoldbachCircleToolkitExamples.FejerSpectralEnvelope

/-- Order-three Fejér filter applied to a self-adjoint operator and compressed. -/
theorem fejerSpectralEnvelopeKitDemo (R : ℝ) (hR : 0 < R)
    (X : ℂ →L[ℂ] ℂ) (hX : IsSelfAdjoint X) (hXR : ‖X‖ ≤ R)
    (J : ℂ →L[ℂ] ℂ) :
    let P := filterOp 3 R X
    let B := compress J (P * X * P)
    let G := compress J (positiveOp X)
    let Q := J.adjoint.comp J
    B ≤ G ∧ G ≤ B + (4 * R / (Real.pi * ((3 : ℕ) : ℝ))) • Q := by
  exact operator_envelope 3 (by decide) R hR X hX hXR J

end GoldbachCircleToolkitExamples.FejerSpectralEnvelope
