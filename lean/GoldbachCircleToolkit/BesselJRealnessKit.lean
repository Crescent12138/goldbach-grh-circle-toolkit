import Mathlib.Analysis.SpecialFunctions.Bessel

public section

open Complex FormalMultilinearSeries

namespace GoldbachCircleToolkit.BesselJ

/-- For a natural order, the regularized `₀F₁` factor has real coefficients. -/
private theorem regularizedHGFun_conj_nat (n : ℕ) (z : ℂ) :
    star (Complex.regularizedHGFun 0 {(n : ℂ) + 1} z) =
      Complex.regularizedHGFun 0 {(n : ℂ) + 1} (star z) := by
  unfold Complex.regularizedHGFun
  unfold FormalMultilinearSeries.sum
  rw [tsum_star]
  apply tsum_congr
  intro k
  have hΓ : star (Complex.Gamma ((n : ℂ) + 1 + k)) =
      Complex.Gamma ((n : ℂ) + 1 + k) := by
    rw [Complex.star_def]
    rw [← Complex.Gamma_conj]
    simp
  simp [Complex.regularizedHGFunSeries, FormalMultilinearSeries.ofScalars,
    Complex.regularizedHGFunCoeff, hΓ]

/-- `J_n(x)` is real for real `x` and natural order `n`. -/
private theorem conj_besselJ_nat_order (n : ℕ) (x : ℝ) :
    star (Complex.besselJ (n : ℂ) (x : ℂ)) =
      Complex.besselJ (n : ℂ) (x : ℂ) := by
  rw [Complex.besselJ_def]
  simp only [Complex.cpow_natCast]
  rw [star_mul]
  rw [regularizedHGFun_conj_nat]
  simp
  ring

/-- `J_n(x)` is real for every integral order `n` and real argument `x`. -/
theorem conj_besselJ_int_order (n : ℤ) (x : ℝ) :
    star (Complex.besselJ (n : ℂ) (x : ℂ)) =
      Complex.besselJ (n : ℂ) (x : ℂ) := by
  by_cases hn : 0 ≤ n
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hn
    exact conj_besselJ_nat_order m x
  · have hnonneg : 0 ≤ -n := by omega
    obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le hnonneg
    have hn_eq : n = -(m : ℤ) := by omega
    subst n
    simp only [Int.cast_neg]
    rw [Complex.besselJ_neg_int]
    simp [conj_besselJ_nat_order]

end GoldbachCircleToolkit.BesselJ
