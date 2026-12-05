import GoldbachCircleToolkit.QuarticSquareMod12Kit

namespace GoldbachCircleToolkitExamples

open GoldbachCircleToolkit.QuarticSquareMod12

/-- End-to-end use of the three-term corollary on a genuine collision of fourth powers:
`2 ^ 4 + 4 ^ 4 + 7 ^ 4 = 3 ^ 4 + 6 ^ 4 + 6 ^ 4 = 2673`, so the difference of the two square
sums must be divisible by twelve. -/
theorem quarticSquareMod12KitDemo :
    (12 : ℤ) ∣ (∑ i : Fin 3, (![2, 4, 7] i) ^ 2) - ∑ i : Fin 3, (![3, 6, 6] i) ^ 2 := by
  refine sum_pow_two_sub_sum_pow_two_dvd_twelve ![2, 4, 7] ![3, 6, 6] ?_
  norm_num [Fin.sum_univ_three]

/-- The conclusion above is sharp for that collision: the difference is exactly `- 12`, i.e.
the smallest possible non-zero multiple of twelve. -/
theorem quarticSquareMod12KitSharpDemo :
    (∑ i : Fin 3, (![2, 4, 7] i) ^ 2) - ∑ i : Fin 3, (![3, 6, 6] i) ^ 2 = -12 := by
  norm_num [Fin.sum_univ_three]

/-- End-to-end use of the large-gap criterion at `M = 10 ^ 6 < 12 ^ 8`: the non-zero multiple
`12` of twelve is automatically larger than `M ^ (1 / 8)`. -/
theorem quarticSquareMod12KitGapDemo :
    ((10 ^ 6 : ℕ) : ℝ) ^ ((1 : ℝ) / 8) < (12 : ℝ) := by
  refine (rpow_eighth_lt_iff_ne_zero (M := 10 ^ 6) (h := 12) (by norm_num) ?_).mpr
    (by norm_num)
  exact ⟨1, by norm_num⟩

/-- The base congruence for a concrete integer, plus its divisibility form. -/
theorem quarticSquareMod12KitCongruenceDemo :
    (17 : ℤ) ^ 4 ≡ (17 : ℤ) ^ 2 [ZMOD 12] ∧ (12 : ℤ) ∣ (17 : ℤ) ^ 4 - 17 ^ 2 :=
  ⟨pow_four_eq_pow_two_mod_twelve 17, twelve_dvd_pow_four_sub_pow_two 17⟩

end GoldbachCircleToolkitExamples
