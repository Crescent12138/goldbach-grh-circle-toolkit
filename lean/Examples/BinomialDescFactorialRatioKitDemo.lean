import GoldbachCircleToolkit.BinomialDescFactorialRatioKit

namespace GoldbachCircleToolkitExamples

open GoldbachCircleToolkit

/-- End-to-end use of the main identity at `M = 10`, `n = 4`, `j = 3`:
`C(7, 1) * (10)_3 = C(10, 4) * (4)_3`. -/
theorem binomialDescFactorialRatioKitDemo :
    Nat.choose (10 - 3) (4 - 3) * (10 : ℕ).descFactorial 3
      = Nat.choose 10 4 * (4 : ℕ).descFactorial 3 :=
  BinomialDescFactorialRatio.choose_sub_eq_choose_mul_ratio (by decide) (by decide)

/-- Both sides of that identity are exactly `5040 = 7 * 720 = 210 * 24`. -/
theorem binomialDescFactorialRatioKitValueDemo :
    Nat.choose (10 - 3) (4 - 3) * (10 : ℕ).descFactorial 3 = 5040 := by
  have h := BinomialDescFactorialRatio.choose_sub_eq_choose_mul_ratio (M := 10) (n := 4) (j := 3)
    (by decide) (by decide)
  rw [h]
  decide

/-- Cleared-denominator ratio bound: `C(7, 1) * 10 ^ 3 = 7000 ≤ 13440 = C(10, 4) * 4 ^ 3`. -/
theorem binomialDescFactorialRatioKitNatBoundDemo :
    Nat.choose (10 - 3) (4 - 3) * 10 ^ 3 ≤ Nat.choose 10 4 * 4 ^ 3 :=
  BinomialDescFactorialRatio.choose_sub_mul_pow_le (by decide) (by decide)

/-- Real-valued ratio bound: `C(7, 1) = 7 ≤ 13.44 = C(10, 4) * (4 / 10) ^ 3`. -/
theorem binomialDescFactorialRatioKitRealBoundDemo :
    (Nat.choose (10 - 3) (4 - 3) : ℝ) ≤ (Nat.choose 10 4 : ℝ) * ((4 : ℝ) / 10) ^ 3 :=
  BinomialDescFactorialRatio.choose_sub_le_choose_mul_div_pow (by decide) (by decide)

/-- The exact ratio `ρ_2 = (5)_2 / (12)_2 = 20 / 132` is at most `(5 / 12) ^ 2`. -/
theorem binomialDescFactorialRatioKitRatioDemo :
    ((5 : ℕ).descFactorial 2 : ℝ) / ((12 : ℕ).descFactorial 2 : ℝ)
      ≤ ((5 : ℝ) / 12) ^ 2 :=
  BinomialDescFactorialRatio.descFactorial_ratio_le_pow (M := 12) (n := 5) (j := 2)
    (by decide) (by decide)

/-- Subset-count interface: of the 5-element subsets of `{0, …, 11}`, exactly
`C(10, 3)` contain `{0, 1}`, and `C(10, 3) * 12 ^ 2 = 17280 ≤ 19800 =
C(12, 5) * 5 ^ 2`. -/
theorem binomialDescFactorialRatioKitSubsetDemo :
    (((Finset.range 12).powersetCard 5).filter (fun u => ({0, 1} : Finset ℕ) ⊆ u)).card
        * 12 ^ 2 ≤ Nat.choose 12 5 * 5 ^ 2 := by
  have hst : ({0, 1} : Finset ℕ) ⊆ Finset.range 12 := by decide
  have hsn : ({0, 1} : Finset ℕ).card ≤ 5 := by decide
  have hnt : (5 : ℕ) ≤ (Finset.range 12).card := by decide
  have h := BinomialDescFactorialRatio.card_filter_powersetCard_mul_pow_le
    ({0, 1} : Finset ℕ) (Finset.range 12) 5 hst hsn hnt
  simpa using h

/-- The count in the previous example is `120 = C(10, 3)`. -/
theorem binomialDescFactorialRatioKitSubsetCountDemo :
    (((Finset.range 12).powersetCard 5).filter (fun u => ({0, 1} : Finset ℕ) ⊆ u)).card = 120 := by
  have hst : ({0, 1} : Finset ℕ) ⊆ Finset.range 12 := by decide
  have hsn : ({0, 1} : Finset ℕ).card ≤ 5 := by decide
  have hcount :=
    Finset.card_filter_powersetCard_subset ({0, 1} : Finset ℕ) (Finset.range 12) 5 hst hsn
  rw [hcount]
  decide

end GoldbachCircleToolkitExamples
