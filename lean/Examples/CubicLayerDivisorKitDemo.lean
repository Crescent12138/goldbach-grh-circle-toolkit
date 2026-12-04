import GoldbachCircleToolkit.CubicLayerDivisorKit

namespace GoldbachCircleToolkitExamples

open Polynomial Finset
open GoldbachCircleToolkit.CubicLayerDivisor
open GoldbachCircleToolkit.CubicLayerDivisor.J3CDW

/-! ## End-to-end demo of the cubic-layer divisor engine

The engine's main theorems are `J3CDW.layer_identity` (the layer identity),
`J3CDW.z_dvd_G0` (the integer `z = 3 * alpha * u + 2 * beta` divides the
coordinate-free layer constant `G(0)`) and `J3CDW.fiber_card_le_3n` (a whole
layer fibre holds at most `3 * |A|` triples of `A^3`).  All three are exercised
below, so the demo really runs the new engine end to end.

The chain `layer_identity ==> z_dvd_G0` is the mechanism the fibre bounds are
built on, and it is what the first two theorems instantiate: on the integral
cubic `P = X^3` and the layer `(S, t) = (6, 36)` carried by the triple
`(a, b, c) = (1, 2, 3)`, the layer identity holds with `u = a + b = 3`,
`w = a - b = -1` and `z = 3 * 1 * 3 + 2 * 0 = 9`, and the divisibility
conclusion is the concrete statement `9 | 19440`. -/

/-- The layer identity `J3CDW.layer_identity` on the concrete data
`P = X^3`, layer `S = 6`, `t = P(1) + P(2) + P(3)`, triple `(1, 2, 3)`. -/
theorem cubicLayerDivisorLayerIdentityDemo :
    (3 * (Polynomial.X ^ 3 : ℤ[X]).coeff 3 * ((1 : ℤ) + 2)
        + 2 * (Polynomial.X ^ 3 : ℤ[X]).coeff 2) * (((1 : ℤ) + 2) ^ 2 - ((1 : ℤ) - 2) ^ 2)
      = 4 * ((Polynomial.X ^ 3 : ℤ[X]).eval ((1 : ℤ) + 2) + (Polynomial.X ^ 3 : ℤ[X]).coeff 0
          + (Polynomial.X ^ 3 : ℤ[X]).eval (6 - (1 : ℤ) - 2)
          - ((Polynomial.X ^ 3 : ℤ[X]).eval (1 : ℤ) + (Polynomial.X ^ 3 : ℤ[X]).eval (2 : ℤ)
            + (Polynomial.X ^ 3 : ℤ[X]).eval (3 : ℤ))) :=
  layer_identity (Polynomial.X ^ 3) (by simp) (S := (6 : ℤ))
    (t := (Polynomial.X ^ 3 : ℤ[X]).eval (1 : ℤ) + (Polynomial.X ^ 3 : ℤ[X]).eval (2 : ℤ)
      + (Polynomial.X ^ 3 : ℤ[X]).eval (3 : ℤ))
    (a := (1 : ℤ)) (b := (2 : ℤ)) (c := (3 : ℤ)) (by norm_num) rfl

/-- Numerically, the same identity reads `9 * 8 = 4 * (27 + 0 + 27 - 36)`, i.e.
`72 = 72`: the left factor `9` is exactly the `z` the engine divides by. -/
theorem cubicLayerDivisorLayerIdentityValueDemo :
    (9 : ℤ) * ((3 : ℤ) ^ 2 - (-1 : ℤ) ^ 2)
      = 4 * ((Polynomial.X ^ 3 : ℤ[X]).eval (3 : ℤ) + (Polynomial.X ^ 3 : ℤ[X]).coeff 0
          + (Polynomial.X ^ 3 : ℤ[X]).eval ((6 : ℤ) - 3) - 36) := by
  norm_num [Polynomial.eval_pow, Polynomial.coeff_X_pow]

/-- The divisibility output `J3CDW.z_dvd_G0` on the same data: `z = 9` divides
the layer constant `G(0) = 19440`, which is the step that turns the layer
condition into a countable divisor structure. -/
theorem cubicLayerDivisorZDvdG0Demo :
    (9 : ℤ) ∣ G0val (Polynomial.X ^ 3) (6 : ℤ) (36 : ℤ) := by
  have hz : 3 * (Polynomial.X ^ 3 : ℤ[X]).coeff 3 * (3 : ℤ)
      + 2 * (Polynomial.X ^ 3 : ℤ[X]).coeff 2 = 9 := by
    norm_num [Polynomial.coeff_X_pow]
  have hI₁ : (3 * (Polynomial.X ^ 3 : ℤ[X]).coeff 3 * (3 : ℤ)
        + 2 * (Polynomial.X ^ 3 : ℤ[X]).coeff 2) * ((3 : ℤ) ^ 2 - (-1 : ℤ) ^ 2)
      = 4 * ((Polynomial.X ^ 3 : ℤ[X]).eval (3 : ℤ) + (Polynomial.X ^ 3 : ℤ[X]).coeff 0
          + (Polynomial.X ^ 3 : ℤ[X]).eval ((6 : ℤ) - 3) - 36) := by
    norm_num [Polynomial.eval_pow, Polynomial.coeff_X_pow]
  rw [← hz]
  exact z_dvd_G0 (Polynomial.X ^ 3) (by simp) (S := (6 : ℤ)) (t := 36) (u := 3) (w := -1) hI₁

/-- The fibre bound `J3CDW.fiber_card_le_3n`: for every integral cubic `P`,
every set `A` and every layer label `(S, t)`, the whole layer fibre holds at
most `3 * |A|` triples. -/
theorem cubicLayerDivisorFiberCardDemo (P : ℤ[X]) (hdeg : P.natDegree = 3) (A : Finset ℕ)
    (S t : ℤ) : (Fiber P A (S, t)).card ≤ 3 * A.card :=
  fiber_card_le_3n P hdeg A

end GoldbachCircleToolkitExamples
