import GoldbachCircleToolkit.DyadicRieszProductKit

open GoldbachCircleToolkit.DyadicRiesz

/-- `DyadicRieszProductKit`: for `c = 1/2` the coefficients are nonnegative and symmetric,
the zero-frequency coefficient and the mean over one period are both `1`. -/
theorem dyadicRieszCoeffDemo (J : ℕ) (h : ℤ) :
    coeff J (1/2) 0 = 1 ∧ 0 ≤ coeff J (1/2) h ∧
      coeff J (1/2) (-h) = coeff J (1/2) h ∧
      ∫ u in (0:ℝ)..1, P J (1/2) u = 1 :=
  ⟨coeff_zero J _, coeff_nonneg J (by norm_num) h, coeff_neg J _ h, integral_P J _⟩

/-- `DyadicRieszProductKit`: the mask majorant at `u = 0`, where every cosine equals `1`. -/
theorem dyadicRieszMaskDemo (J : ℕ) (hJ : 0 < J) :
    1 ≤ Real.exp (-(J * (3/4 * Real.log 3 - Real.log 2))) * P J (1/2) 0 := by
  apply mask_le
  simp only [mul_zero, Real.cos_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one]
  have : (0:ℝ) < J := by exact_mod_cast hJ
  linarith
