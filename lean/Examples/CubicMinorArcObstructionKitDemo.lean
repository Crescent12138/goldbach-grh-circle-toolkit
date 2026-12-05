/-
Copyright (c) 2026 ElixirTradingSystem. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GoldbachCircleToolkit.CubicMinorArcObstructionKit

/-!
# Demo: the cubic minor-arc obstruction at `8/9`

End-to-end uses of `GoldbachCircleToolkit.CubicMinorArcObstruction`:

* the main inequality on the empty set, on a singleton and on `Finset.range 1000`;
* the normalized form `‖K_A(8/9)‖ / |A| ≥ cos(2π/9)`;
* a corollary that is not a restatement of the theorem: for every nonempty `A`
  the cubic sum at `8/9` is strictly positive;
* a saturation check: a `3`-divisible point has summand value exactly `1`.
-/

open GoldbachCircleToolkit.CubicMinorArcObstruction

/-- The empty set is the degenerate case: both sides vanish. -/
theorem emptySetDemo :
    ‖∑ a ∈ (∅ : Finset ℕ), Complex.exp (2 * Real.pi * Complex.I * 8 * (a : ℂ) ^ 3 / 9)‖
      ≥ Real.cos (2 * Real.pi / 9) * ((∅ : Finset ℕ).card : ℝ) :=
  norm_cubicWeylSum_eight_ninths_ge ∅

/-- A singleton: the theorem yields the concrete bound `cos(2π/9) ≤ ‖e(8a³/9)‖`. -/
theorem singletonDemo (a : ℕ) :
    Real.cos (2 * Real.pi / 9)
      ≤ ‖∑ b ∈ ({a} : Finset ℕ),
          Complex.exp (2 * Real.pi * Complex.I * 8 * (b : ℂ) ^ 3 / 9)‖ := by
  have h := norm_cubicWeylSum_eight_ninths_ge ({a} : Finset ℕ)
  simpa using h

/-- The inequality specialized to `A = {0, 1, …, 999}`: `‖K_A(8/9)‖ ≥ 1000·cos(2π/9)`. -/
theorem rangeThousandDemo :
    ‖∑ a ∈ Finset.range 1000,
        Complex.exp (2 * Real.pi * Complex.I * 8 * (a : ℂ) ^ 3 / 9)‖
      ≥ Real.cos (2 * Real.pi / 9) * 1000 := by
  have h := norm_cubicWeylSum_eight_ninths_ge (Finset.range 1000)
  simpa using h

/-- The normalized obstruction on a concrete set: the ratio is at least `cos(2π/9)`. -/
theorem ratioDemo :
    Real.cos (2 * Real.pi / 9)
      ≤ ‖∑ a ∈ Finset.range 5,
          Complex.exp (2 * Real.pi * Complex.I * 8 * (a : ℂ) ^ 3 / 9)‖ / 5 := by
  have h := cos_two_pi_div_nine_le_ratio (Finset.range 5) ⟨0, by simp⟩
  simpa using h

/-- **Consequence used by the obstruction argument**: for every nonempty `A` the
cubic sum at `8/9` is bounded away from zero by an absolute constant times `|A|`.
This is where `cos_two_pi_div_nine_pos` enters: the constant is positive, so no
`A` whatsoever can make the value at `8/9` small. -/
theorem nonemptyNormPosDemo (A : Finset ℕ) (hA : A.Nonempty) :
    0 < ‖∑ a ∈ A, Complex.exp (2 * Real.pi * Complex.I * 8 * (a : ℂ) ^ 3 / 9)‖ := by
  have h := norm_cubicWeylSum_eight_ninths_ge A
  have hc := cos_two_pi_div_nine_pos
  have hpos : (0 : ℝ) < (A.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hA
  nlinarith [h, hc, hpos]

/-- Saturation at a `3`-divisible point: `e(8·27/9) = e(24) = 1`, so a single
summand really can equal `1`; the theorem's constant is the worst case over `A`,
not an artefact of the estimate. -/
theorem saturationAtThreeDemo :
    Complex.exp (2 * Real.pi * Complex.I * 8 * ((3 : ℕ) : ℂ) ^ 3 / 9) = 1 := by
  have h : 2 * Real.pi * Complex.I * 8 * ((3 : ℕ) : ℂ) ^ 3 / 9
      = ((24 : ℤ) : ℂ) * (2 * ((Real.pi : ℂ)) * Complex.I) := by
    push_cast
    ring
  rw [h]
  exact Complex.exp_int_mul_two_pi_mul_I 24
