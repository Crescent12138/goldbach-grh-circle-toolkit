import GoldbachCircleToolkit.PolynomialSquareCongruenceKit

namespace GoldbachCircleToolkitExamples

/-- For integers congruent to one modulo nine, equality of the sums of their squares
makes the sums of the integers congruent modulo eighty-one. -/
theorem square_sum_mod_eighty_one_demo {ι : Type*} (s : Finset ι) (x y : ι → ℤ)
    (hx : ∀ i ∈ s, x i ≡ 1 [ZMOD 9]) (hy : ∀ i ∈ s, y i ≡ 1 [ZMOD 9])
    (hsum : (∑ i ∈ s, (x i) ^ 2) = ∑ i ∈ s, (y i) ^ 2) :
    (81 : ℤ) ∣ (∑ i ∈ s, x i) - ∑ i ∈ s, y i := by
  let P : Polynomial ℤ := Polynomial.X ^ 2
  have hderiv : IsCoprime (9 : ℤ) (P.derivative.eval 1) := by
    have h : IsCoprime (9 : ℤ) 2 := ⟨1, -4, by norm_num⟩
    simpa [P, Polynomial.derivative_X_pow] using h
  exact GoldbachCircleToolkit.PolynomialSquareCongruence.sq_dvd_sum_sub_sum_of_sum_eval_eq
    P s hx hy hderiv (by simpa [P] using hsum)

end GoldbachCircleToolkitExamples
