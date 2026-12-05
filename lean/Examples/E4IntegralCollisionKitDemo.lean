import GoldbachCircleToolkit.E4IntegralCollisionKit

namespace GoldbachCircleToolkitExamples

open GoldbachCircleToolkit.E4IntegralCollision

/-- End-to-end use of the bridge: for the cubic `P = X ^ 3` and `A = {1, 2, 3}`, the eighth
moment `E₄` is exactly the collision count of the `P`-sum, and the diagonal lower bound
`n ^ 4 ≤ E₄` holds. The first component is `E4_eq_card` itself, so both the integral and the
collision side of the kit are exercised. -/
theorem e4IntegralCollisionKitDemo :
    E4 (Polynomial.X ^ 3) (Finset.Icc 1 3)
        = ((E4set (Polynomial.X ^ 3) (Finset.Icc 1 3)).card : ℝ)
      ∧ (3 : ℝ) ^ 4 ≤ E4 (Polynomial.X ^ 3) (Finset.Icc 1 3) := by
  refine ⟨E4_eq_card _ _, ?_⟩
  have h := E4_ge_pow_four (Polynomial.X ^ 3) (Finset.Icc 1 3)
  simpa using h

/-- The Cauchy lower bound `n ^ 8 / ((8 H + 1) M ^ 3) ≤ E₄` at `M = 10`, again for
`P = X ^ 3` and `A = {1, 2, 3}` (so `n = 3` and the height is `H = 1`). -/
theorem e4IntegralCollisionKitCauchyDemo :
    (3 : ℝ) ^ 8 / ((8 * (coeffAbsSum (Polynomial.X ^ 3) : ℝ) + 1) * (10 : ℝ) ^ 3)
      ≤ E4 (Polynomial.X ^ 3) (Finset.Icc 1 3) := by
  have hdeg : (Polynomial.X ^ 3 : Polynomial ℤ).natDegree = 3 := by
    simp
  have hA : Finset.Icc 1 3 ⊆ Finset.Icc 1 10 := by
    intro x hx
    simp only [Finset.mem_Icc] at hx ⊢
    omega
  have h := E4_ge_cauchy (P := Polynomial.X ^ 3) hdeg (M := 10) (by norm_num) hA
  have hcard : (Finset.Icc 1 3).card = 3 := by decide
  simpa [hcard] using h

/-- The same Cauchy bound in fully numerical form: `6561 / 9000 ≤ E₄(X ^ 3, {1, 2, 3})`. -/
theorem e4IntegralCollisionKitNumericDemo :
    (6561 : ℝ) / 9000 ≤ E4 (Polynomial.X ^ 3) (Finset.Icc 1 3) := by
  have h := e4IntegralCollisionKitCauchyDemo
  have hheight : (coeffAbsSum (Polynomial.X ^ 3) : ℝ) = 1 := by
    norm_num [coeffAbsSum, Polynomial.coeff_X_pow, Finset.sum_range_succ]
  rw [hheight] at h
  norm_num at h ⊢
  exact h

/-- End-to-end use of the averaged, unconditional lower bound `B1_lower` with `M = 10`,
`n = 3` and `P = X ^ 3`. -/
theorem e4IntegralCollisionKitAveragedDemo :
    ∃ c : ℝ, 0 < c ∧
      c * ((3 : ℝ) ^ 4 + (3 : ℝ) ^ 8 / (10 : ℝ) ^ 3)
        ≤ B1avg (Polynomial.X ^ 3) 10 3 := by
  have hdeg : (Polynomial.X ^ 3 : Polynomial ℤ).natDegree = 3 := by
    simp
  exact B1_lower (Polynomial.X ^ 3) hdeg 10 3 (by norm_num) (by norm_num)

/-- The phase used by the kit is the additive character of `ContinuousParsevalTrigKit`;
this is the bridge through which the orthogonality integral is reused. -/
theorem e4IntegralCollisionKitPhaseBridgeDemo :
    ∀ k : ℤ, ∀ α : ℝ,
      efun k α = GoldbachCircleToolkit.ContinuousParseval.eChar ((k : ℝ) * α) := by
  intro k α
  exact efun_eq_eChar k α

end GoldbachCircleToolkitExamples
