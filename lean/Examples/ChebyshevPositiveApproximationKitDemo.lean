/-
Copyright (c) 2026 Flatseafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GoldbachCircleToolkit.ChebyshevPositiveApproximationKit

open scoped InnerProduct ComplexOrder
open ContinuousLinearMap
open GoldbachCircleToolkit.FejerSpectralEnvelope
open GoldbachCircleToolkit.ChebyshevPositiveApproximation

namespace GoldbachCircleToolkitExamples.ChebyshevPositiveApproximation

/-- Degree-two direct positive-part Loewner certificate using approximate even moments. -/
theorem chebyshevPositiveApproximationKitDemo (R ε : ℝ) (hR : 0 < R)
    (X Y : ℂ →L[ℂ] ℂ) (hX : IsSelfAdjoint X) (hY : IsSelfAdjoint Y)
    (hXR : ‖X‖ ≤ R) (hYR : ‖Y‖ ≤ R) (hXY : ‖X - Y‖ ≤ ε)
    (J : ℂ →L[ℂ] ℂ) :
    let G := compress J (positiveOp X)
    let H1 := chebPosApproxOp 1 R X Y J
    let E1 := R * ‖J‖ ^ 2 / (Real.pi * (2 * (1 : ℝ) + 1)) +
      8 * ‖J‖ ^ 2 * ε * (1 : ℝ) / (3 * Real.pi)
    H1 - E1 • (1 : ℂ →L[ℂ] ℂ) ≤ G ∧ G ≤ H1 + E1 • (1 : ℂ →L[ℂ] ℂ) := by
  exact loewner_positiveOp_chebPosApproxOp 1 hR X Y hX hY hXR hYR hXY J le_rfl

end GoldbachCircleToolkitExamples.ChebyshevPositiveApproximation
