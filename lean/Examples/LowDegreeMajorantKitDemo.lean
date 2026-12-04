import Mathlib
import GoldbachCircleToolkit.LowDegreeMajorantKit

open Filter Topology

namespace GoldbachCircleToolkitExamples.LowDegreeMajorant

/-- A nonvanishing basis function restores a pointwise majorant at the origin:
P(z) = z + 2 and G(z) = z + 1 have G 0 = 1 != 0. -/
theorem nonvanishingBasisDemo :
    let P : ℝ → ℂ := fun z => (z : ℂ) + 2
    let G : ℝ → ℂ := fun z => (z : ℂ) + 1
    ∃ c : ℝ, 0 ≤ c ∧ ∀ᶠ z in 𝓝 (0 : ℝ), ‖P z‖ ≤ c * ‖G z‖ ^ 2 := by
  dsimp only
  apply GoldbachCircleToolkit.LowDegreeMajorant.nonvanishing_basis_majorant
  · fun_prop
  · fun_prop
  · norm_num

/-- The degree-split majorant with explicit constants on the unit disc, for
p = X^2 + X^3, which vanishes to order 2. -/
theorem polyDegreeSplitDemo (z : ℝ) (hz : ‖z‖ ≤ 1) :
    ‖((Polynomial.X ^ 2 + Polynomial.X ^ 3 : Polynomial ℝ).eval z)‖ ≤
      (∑ i ∈ (Finset.range ((Polynomial.X ^ 2 + Polynomial.X ^ 3 : Polynomial ℝ).natDegree + 1)).filter
          (fun i => 2 ≤ i ∧ i < 4), ‖(Polynomial.X ^ 2 + Polynomial.X ^ 3 : Polynomial ℝ).coeff i‖) * ‖z‖ ^ 2 +
      (∑ i ∈ (Finset.range ((Polynomial.X ^ 2 + Polynomial.X ^ 3 : Polynomial ℝ).natDegree + 1)).filter
          (fun i => 4 ≤ i), ‖(Polynomial.X ^ 2 + Polynomial.X ^ 3 : Polynomial ℝ).coeff i‖) * ‖z‖ ^ 4 := by
  exact GoldbachCircleToolkit.LowDegreeMajorant.poly_degree_split_majorant
    (p := Polynomial.X ^ 2 + Polynomial.X ^ 3) (a := 2) (b := 4)
    (by
      intro i hi
      rw [Polynomial.coeff_add]
      rw [Polynomial.coeff_X_pow, Polynomial.coeff_X_pow]
      simp [show i ≠ 2 by omega, show i ≠ 3 by omega])
    z hz

end GoldbachCircleToolkitExamples.LowDegreeMajorant
