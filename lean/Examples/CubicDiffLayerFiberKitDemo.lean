import GoldbachCircleToolkit.CubicDiffLayerFiberKit

namespace GoldbachCircleToolkitExamples

open GoldbachCircleToolkit.CubicDiffLayerFiber

/-- Normal form of the monic cubic used throughout the demos: `X ^ 3` is
`α = 1`, `β = γ = δ = 0`. -/
private theorem demoX3NormalForm :
    (Polynomial.X ^ 3 : Polynomial ℤ)
      = Polynomial.C (1 : ℤ) * Polynomial.X ^ 3 + Polynomial.C (0 : ℤ) * Polynomial.X ^ 2
        + Polynomial.C (0 : ℤ) * Polynomial.X + Polynomial.C (0 : ℤ) := by
  simp

/-- End-to-end use of the three-factor decomposition `cubic_factor` at the monic cubic
`P = X ^ 3` (`α = 1`, `β = γ = δ = 0`): for *all* integers `a b c d` with `a - b = c - d`,

  `P(a) - P(b) - P(c) + P(d) = (c - d) * (b - d) * 3 * (2 * d + (c - d) + (b - d))`. -/
theorem cubicDiffLayerFiberKitFactorDemo (a b c d : ℤ) (hab : a - b = c - d) :
    Polynomial.eval a (Polynomial.X ^ 3 : Polynomial ℤ)
        - Polynomial.eval b (Polynomial.X ^ 3 : Polynomial ℤ)
        - Polynomial.eval c (Polynomial.X ^ 3 : Polynomial ℤ)
        + Polynomial.eval d (Polynomial.X ^ 3 : Polynomial ℤ)
      = (c - d) * (b - d) * (3 * 1 * (2 * d + (c - d) + (b - d)) + 2 * 0) := by
  have h := cubic_factor (Polynomial.X ^ 3 : Polynomial ℤ) (α := 1) (β := 0) (γ := 0) (δ := 0)
    demoX3NormalForm a b c d hab
  simpa using h

/-- The same decomposition in fully numerical form: at `(a, b, c, d) = (5, 3, 4, 2)` (so that
`a - b = c - d = 2`) both sides equal `42`. -/
theorem cubicDiffLayerFiberKitFactorNumericDemo :
    Polynomial.eval (5 : ℤ) (Polynomial.X ^ 3 : Polynomial ℤ)
        - Polynomial.eval (3 : ℤ) (Polynomial.X ^ 3 : Polynomial ℤ)
        - Polynomial.eval (4 : ℤ) (Polynomial.X ^ 3 : Polynomial ℤ)
        + Polynomial.eval (2 : ℤ) (Polynomial.X ^ 3 : Polynomial ℤ)
      = (4 - 2) * (3 - 2) * (3 * 1 * (2 * 2 + (4 - 2) + (3 - 2)) + 2 * 0) :=
  cubicDiffLayerFiberKitFactorDemo 5 3 4 2 (by norm_num)

/-- End-to-end use of the fibre uniqueness `j_unique_on_fiber` for `P = X ^ 3`: any two
four-tuples sitting on the difference layer with the same `(u, v) = (c - d, b - d)` and the
same non-zero alternating difference coincide. -/
theorem cubicDiffLayerFiberKitFiberDemo (x y : Fin 4 → ℕ)
    (hx : (x 0 : ℤ) - (x 1 : ℤ) = (x 2 : ℤ) - (x 3 : ℤ))
    (hy : (y 0 : ℤ) - (y 1 : ℤ) = (y 2 : ℤ) - (y 3 : ℤ))
    (hu : (x 2 : ℤ) - (x 3 : ℤ) = (y 2 : ℤ) - (y 3 : ℤ))
    (hv : (x 1 : ℤ) - (x 3 : ℤ) = (y 1 : ℤ) - (y 3 : ℤ))
    (hl : Qdiff (Polynomial.X ^ 3) x = Qdiff (Polynomial.X ^ 3) y)
    (hl0 : Qdiff (Polynomial.X ^ 3) x ≠ 0) :
    x = y :=
  j_unique_on_fiber (Polynomial.X ^ 3) (α := 1) (β := 0) (γ := 0) (δ := 0) demoX3NormalForm
    (by norm_num) x y hx hy hu hv hl hl0

/-- End-to-end use of the degenerate-layer bound `qU_zero_le` at `A = {1, 2, 3}` and `U = {0}`:
`q_U(0) ≤ 27`. -/
theorem cubicDiffLayerFiberKitZeroLayerDemo :
    Qcard (Polynomial.X ^ 3) (Finset.Icc 1 3) ({0} : Finset ℤ) 0 ≤ 27 := by
  have h := qU_zero_le (Polynomial.X ^ 3) (α := 1) (β := 0) (γ := 0) (δ := 0) demoX3NormalForm
    (by norm_num) (Finset.Icc 1 3) ({0} : Finset ℤ)
  have hcard : (Finset.Icc 1 3).card = 3 := by decide
  simpa [hcard] using h

/-- End-to-end use of the generic-layer bound `qU_le_tau` at `l = 1`:
`q_U(1) ≤ 4 * τ(1) ^ 2 = 4`. -/
theorem cubicDiffLayerFiberKitTauDemo :
    Qcard (Polynomial.X ^ 3) (Finset.Icc 1 3) ({0, 1} : Finset ℤ) 1 ≤ 4 := by
  have h := qU_le_tau (Polynomial.X ^ 3) (α := 1) (β := 0) (γ := 0) (δ := 0) demoX3NormalForm
    (by norm_num) (Finset.Icc 1 3) ({0, 1} : Finset ℤ) (l := 1) (by norm_num)
  simpa using h

/-- End-to-end use of the divisor landing `qU_le_rpow` with `ε = 1 / 2` at the layer `l = 1`. -/
theorem cubicDiffLayerFiberKitRpowDemo :
    ∃ C : ℝ, 0 < C ∧
      (Qcard (Polynomial.X ^ 3) (Finset.Icc 1 3) ({0, 1} : Finset ℤ) 1 : ℝ)
        ≤ C * (1 : ℝ) ^ ((1 : ℝ) / 2) :=
  qU_le_rpow (Polynomial.X ^ 3) (α := 1) (β := 0) (γ := 0) (δ := 0) demoX3NormalForm
    (by norm_num) (Finset.Icc 1 3) ({0, 1} : Finset ℤ) (l := 1) (by norm_num)
    (ε := 1 / 2) (by norm_num)

/-- End-to-end use of the box-form landing `qU_le_M_rpow` at `η = 1`, `B = 1`, `M = 10`,
`l = 1` (indeed `|1| ≤ 4 * 1 * 10 ^ 3 = 4000`): the count is `C * 10`-bounded. -/
theorem cubicDiffLayerFiberKitBoxDemo :
    ∃ C : ℝ, 0 < C ∧
      (Qcard (Polynomial.X ^ 3) (Finset.Icc 1 3) ({0, 1} : Finset ℤ) 1 : ℝ)
        ≤ C * (10 : ℝ) ^ (1 : ℝ) :=
  qU_le_M_rpow (Polynomial.X ^ 3) (α := 1) (β := 0) (γ := 0) (δ := 0) demoX3NormalForm
    (by norm_num) (η := 1) (by norm_num) (B := 1) (M := 10) (by norm_num) (by norm_num)
    (Finset.Icc 1 3) ({0, 1} : Finset ℤ) (l := 1) (by norm_num) (by norm_num)

end GoldbachCircleToolkitExamples
