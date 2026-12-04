
import GoldbachCircleToolkit.BesselKOdeKit
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# The modified Bessel function of pure imaginary order

The real integral representation `K_{iτ}(x) = ∫₀^∞ exp (-x cosh t) cos (τt) dt`
is already defined in `ModifiedBesselK`.  This file differentiates that
representation with respect to `x` and proves its modified Bessel equation.
The proof includes the domination and endpoint limits used in the improper
integrations by parts.
-/

public section

open MeasureTheory
open Filter Metric Set
open scoped Topology

namespace GoldbachCircleToolkit
namespace BesselK

private noncomputable def imaginaryKernel (x t : ℝ) : ℝ :=
  Real.exp (-x * Real.cosh t)

private noncomputable def imaginaryBoundaryFactor (τ x t : ℝ) : ℝ :=
  x * Real.sinh t * Real.cos (τ * t) - τ * Real.sin (τ * t)

private noncomputable def imaginaryBoundaryFactorDeriv (τ x t : ℝ) : ℝ :=
  x * Real.cosh t * Real.cos (τ * t) -
    x * τ * Real.sinh t * Real.sin (τ * t) - τ ^ 2 * Real.cos (τ * t)

private theorem imaginaryKernel_continuous (x : ℝ) : Continuous (imaginaryKernel x) := by
  fun_prop [imaginaryKernel]

private theorem imaginaryIntegrand_continuous (τ x : ℝ) :
    Continuous (imaginaryOrderIntegrand τ x) := by
  fun_prop [imaginaryOrderIntegrand]

private theorem hasDerivAt_imaginaryOrderIntegrand_argument (τ t x : ℝ) :
    HasDerivAt (fun y : ℝ => imaginaryOrderIntegrand τ y t)
      (-Real.cosh t * imaginaryOrderIntegrand τ x t) x := by
  have harg : HasDerivAt (fun y : ℝ => -Real.cosh t * y) (-Real.cosh t) x := by
    simpa using (hasDerivAt_id x).const_mul (-Real.cosh t)
  have hexp : HasDerivAt (fun y : ℝ => Real.exp (-Real.cosh t * y))
      (Real.exp (-Real.cosh t * x) * (-Real.cosh t)) x := by
    simpa [Function.comp_def] using (Real.hasDerivAt_exp _).comp x harg
  have h := hexp.mul_const (Real.cos (τ * t))
  convert h using 1
  · funext y
    change Real.exp (-y * Real.cosh t) * Real.cos (τ * t) =
      Real.exp (-Real.cosh t * y) * Real.cos (τ * t)
    rw [show -y * Real.cosh t = -Real.cosh t * y by ring]
  · change -Real.cosh t *
      (Real.exp (-x * Real.cosh t) * Real.cos (τ * t)) =
        Real.exp (-Real.cosh t * x) * (-Real.cosh t) * Real.cos (τ * t)
    rw [show -x * Real.cosh t = -Real.cosh t * x by ring]
    ring

private theorem norm_imaginary_derivative_le (τ x t : ℝ) :
    ‖-Real.cosh t * imaginaryOrderIntegrand τ x t‖ ≤
      Real.cosh t * imaginaryKernel x t := by
  calc
    ‖-Real.cosh t * imaginaryOrderIntegrand τ x t‖ =
        Real.cosh t * imaginaryKernel x t * |Real.cos (τ * t)| := by
      simp [imaginaryOrderIntegrand, imaginaryKernel, Real.norm_eq_abs,
        abs_of_nonneg (Real.cosh_pos t).le, abs_of_pos (Real.exp_pos _)]
      ring
    _ ≤ Real.cosh t * imaginaryKernel x t * 1 :=
      mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _)
        (mul_nonneg (Real.cosh_pos t).le (Real.exp_pos _).le)
    _ = Real.cosh t * imaginaryKernel x t := by ring

private theorem norm_imaginary_second_derivative_le (τ x t : ℝ) :
    ‖Real.cosh t ^ 2 * imaginaryOrderIntegrand τ x t‖ ≤
      Real.cosh t ^ 2 * imaginaryKernel x t := by
  calc
    ‖Real.cosh t ^ 2 * imaginaryOrderIntegrand τ x t‖ =
        Real.cosh t ^ 2 * imaginaryKernel x t * |Real.cos (τ * t)| := by
      simp [imaginaryOrderIntegrand, imaginaryKernel, Real.norm_eq_abs,
        abs_of_pos (Real.exp_pos _)]
      ring
    _ ≤ Real.cosh t ^ 2 * imaginaryKernel x t * 1 :=
      mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _)
        (mul_nonneg (sq_nonneg (Real.cosh t)) (Real.exp_pos _).le)
    _ = Real.cosh t ^ 2 * imaginaryKernel x t := by ring

private theorem integrableOn_cosh_sq_imaginaryKernel {x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun t : ℝ => Real.cosh t ^ 2 * imaginaryKernel x t) (Ioi 0) := by
  let C : ℝ := Real.exp (-x + 4 / x)
  let g : ℝ → ℝ := fun t => Real.exp (-(x / 4) * t ^ 2)
  have hg : IntegrableOn g (Ioi (0 : ℝ)) := by
    dsimp [g]
    exact (integrable_exp_neg_mul_sq (by positivity : 0 < x / 4)).integrableOn
  have hmajor : IntegrableOn (fun t : ℝ => C * g t) (Ioi 0) := by
    exact hg.const_mul C
  apply hmajor.mono'
  · exact (by fun_prop [imaginaryKernel] :
      Continuous (fun t : ℝ => Real.cosh t ^ 2 * imaginaryKernel x t)).aestronglyMeasurable.restrict
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have h := integrand_mul_cosh_sq_le_gaussian (ν := 0) (x := x) (δ := x)
      hx le_rfl (le_of_lt ht)
    convert h using 1 <;> norm_num [C, g, imaginaryKernel, integrand]

private theorem integrableOn_cosh_imaginaryKernel {x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun t : ℝ => Real.cosh t * imaginaryKernel x t) (Ioi 0) := by
  have hsq := integrableOn_cosh_sq_imaginaryKernel hx
  apply hsq.mono'
  · exact (by fun_prop [imaginaryKernel] :
      Continuous (fun t : ℝ => Real.cosh t * imaginaryKernel x t)).aestronglyMeasurable.restrict
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hnonneg : 0 ≤ Real.cosh t * imaginaryKernel x t := by
      exact mul_nonneg (Real.cosh_pos t).le (Real.exp_pos _).le
    rw [Real.norm_eq_abs, abs_of_nonneg hnonneg]
    have hcosh : Real.cosh t ≤ Real.cosh t ^ 2 := by
      nlinarith [Real.one_le_cosh t, Real.cosh_pos t]
    exact mul_le_mul_of_nonneg_right hcosh (Real.exp_pos _).le

/-- Differentiating the real integral representation under the integral sign. -/
theorem hasDerivAt_imaginaryOrderValue {τ x : ℝ} (hx : 0 < x) :
    HasDerivAt (imaginaryOrderValue τ)
      (∫ t in Ioi (0 : ℝ), -Real.cosh t * imaginaryOrderIntegrand τ x t) x := by
  let δ : ℝ := x / 2
  let s : Set ℝ := Metric.ball x (x / 2)
  let μ : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  let F : ℝ → ℝ → ℝ := fun y t => imaginaryOrderIntegrand τ y t
  let F' : ℝ → ℝ → ℝ := fun y t => -Real.cosh t * imaginaryOrderIntegrand τ y t
  let C : ℝ := Real.exp (-δ + 1 / δ)
  let g : ℝ → ℝ := fun t => Real.exp (-(δ / 4) * t ^ 2)
  let b : ℝ → ℝ := fun t => C * g t
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hs : s ∈ 𝓝 x := by
    dsimp [s]
    exact Metric.ball_mem_nhds _ (by linarith)
  have hF_int : Integrable (F x) μ := by
    dsimp [F, μ]
    exact imaginaryOrder_integrable hx
  have hF_meas : ∀ᶠ y in 𝓝 x, AEStronglyMeasurable (F y) μ := by
    filter_upwards with y
    dsimp [F, μ]
    exact (imaginaryIntegrand_continuous τ y).aestronglyMeasurable.restrict
  have hF'_meas : AEStronglyMeasurable (F' x) μ := by
    have hcont : Continuous (fun t : ℝ => -Real.cosh t * imaginaryOrderIntegrand τ x t) :=
      Real.continuous_cosh.neg.mul (imaginaryIntegrand_continuous τ x)
    dsimp [F', μ]
    exact hcont.aestronglyMeasurable.restrict
  have hgauss : IntegrableOn g (Ioi (0 : ℝ)) := by
    dsimp [g]
    exact (integrable_exp_neg_mul_sq (by positivity : 0 < δ / 4)).integrableOn
  have hb_int : Integrable b μ := by
    change IntegrableOn b (Ioi (0 : ℝ))
    dsimp [b, C]
    exact hgauss.const_mul _
  have h_bound : ∀ᵐ t ∂μ, ∀ y ∈ s, ‖F' y t‖ ≤ b t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    intro y hy
    have hty : 0 ≤ t := le_of_lt ht
    have hyδ : δ ≤ y := by
      have hdist : dist y x < x / 2 := Metric.mem_ball.mp hy
      rw [Real.dist_eq] at hdist
      dsimp [δ]
      rcases abs_lt.mp hdist with ⟨hlo, hhi⟩
      linarith
    have hgauss := integrand_mul_cosh_le_gaussian
      (ν := 0) (x := y) (δ := δ) hδ hyδ hty
    calc
      ‖F' y t‖ ≤ Real.cosh t * imaginaryKernel y t := norm_imaginary_derivative_le τ y t
      _ ≤ b t := by
        simpa [F', b, C, g, imaginaryKernel, integrand] using hgauss
  have h_diff : ∀ᵐ t ∂μ, ∀ y ∈ s, HasDerivAt (F · t) (F' y t) y := by
    filter_upwards with t
    intro y hy
    simpa [F, F'] using hasDerivAt_imaginaryOrderIntegrand_argument τ t y
  have hresult := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (x₀ := x) (s := s) (bound := b) hs hF_meas hF_int hF'_meas
    h_bound hb_int h_diff
  change HasDerivAt (fun y => ∫ t in Ioi (0 : ℝ), imaginaryOrderIntegrand τ y t)
    (∫ t in Ioi (0 : ℝ), -Real.cosh t * imaginaryOrderIntegrand τ x t) x
  exact hresult.2

private theorem hasDerivAt_first_imaginary_derivative_integral {τ x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun y : ℝ =>
      ∫ t in Ioi (0 : ℝ), -Real.cosh t * imaginaryOrderIntegrand τ y t)
      (∫ t in Ioi (0 : ℝ), Real.cosh t ^ 2 * imaginaryOrderIntegrand τ x t) x := by
  let δ : ℝ := x / 2
  let s : Set ℝ := Metric.ball x (x / 2)
  let μ : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  let F : ℝ → ℝ → ℝ := fun y t => -Real.cosh t * imaginaryOrderIntegrand τ y t
  let F' : ℝ → ℝ → ℝ := fun y t => Real.cosh t ^ 2 * imaginaryOrderIntegrand τ y t
  let C : ℝ := Real.exp (-δ + 4 / δ)
  let g : ℝ → ℝ := fun t => Real.exp (-(δ / 4) * t ^ 2)
  let b : ℝ → ℝ := fun t => C * g t
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hs : s ∈ 𝓝 x := by
    dsimp [s]
    exact Metric.ball_mem_nhds _ (by linarith)
  have hF_meas : ∀ᶠ y in 𝓝 x, AEStronglyMeasurable (F y) μ := by
    filter_upwards with y
    have hcont : Continuous (fun t : ℝ =>
        -Real.cosh t * imaginaryOrderIntegrand τ y t) :=
      Real.continuous_cosh.neg.mul (imaginaryIntegrand_continuous τ y)
    dsimp [F, μ]
    exact hcont.aestronglyMeasurable.restrict
  have hF'_meas : AEStronglyMeasurable (F' x) μ := by
    have hcont : Continuous (fun t : ℝ =>
        Real.cosh t ^ 2 * imaginaryOrderIntegrand τ x t) :=
      Real.continuous_cosh.pow 2 |>.mul (imaginaryIntegrand_continuous τ x)
    dsimp [F', μ]
    exact hcont.aestronglyMeasurable.restrict
  have hgauss : IntegrableOn g (Ioi (0 : ℝ)) := by
    dsimp [g]
    exact (integrable_exp_neg_mul_sq (by positivity : 0 < δ / 4)).integrableOn
  have hb_int : Integrable b μ := by
    change IntegrableOn b (Ioi (0 : ℝ))
    dsimp [b, C]
    exact hgauss.const_mul _
  have hF_int : Integrable (F x) μ := by
    apply hb_int.mono' (hF_meas.self_of_nhds)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hty : 0 ≤ t := le_of_lt ht
    have hsq : Real.cosh t ≤ Real.cosh t ^ 2 := by
      nlinarith [Real.one_le_cosh t, Real.cosh_pos t]
    have hkernel :
        Real.cosh t ^ 2 * imaginaryKernel x t ≤ b t := by
      have h := integrand_mul_cosh_sq_le_gaussian
        (ν := 0) (x := x) (δ := δ) hδ (by dsimp [δ]; linarith) hty
      convert h using 1 <;> norm_num [b, C, g, imaginaryKernel, integrand]
    calc
      ‖F x t‖ ≤ Real.cosh t * imaginaryKernel x t := norm_imaginary_derivative_le τ x t
      _ ≤ Real.cosh t ^ 2 * imaginaryKernel x t := by
        exact mul_le_mul_of_nonneg_right hsq (Real.exp_pos _).le
      _ ≤ b t := hkernel
  have h_bound : ∀ᵐ t ∂μ, ∀ y ∈ s, ‖F' y t‖ ≤ b t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    intro y hy
    have hty : 0 ≤ t := le_of_lt ht
    have hyδ : δ ≤ y := by
      have hdist : dist y x < x / 2 := Metric.mem_ball.mp hy
      rw [Real.dist_eq] at hdist
      dsimp [δ]
      rcases abs_lt.mp hdist with ⟨hlo, hhi⟩
      linarith
    have h := integrand_mul_cosh_sq_le_gaussian
      (ν := 0) (x := y) (δ := δ) hδ hyδ hty
    calc
      ‖F' y t‖ ≤ Real.cosh t ^ 2 * imaginaryKernel y t :=
        norm_imaginary_second_derivative_le τ y t
      _ ≤ b t := by
        convert h using 1 <;> norm_num [F', b, C, g, imaginaryKernel, integrand]
  have h_diff : ∀ᵐ t ∂μ, ∀ y ∈ s, HasDerivAt (F · t) (F' y t) y := by
    filter_upwards with t
    intro y hy
    have h := hasDerivAt_imaginaryOrderIntegrand_argument τ t y
    have hd := h.const_mul (-Real.cosh t)
    convert hd using 1
    simp [F']
    ring
  have hresult := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (x₀ := x) (s := s) (bound := b) hs hF_meas hF_int hF'_meas
    h_bound hb_int h_diff
  change HasDerivAt (fun y =>
    ∫ t in Ioi (0 : ℝ), -Real.cosh t * imaginaryOrderIntegrand τ y t)
    (∫ t in Ioi (0 : ℝ), Real.cosh t ^ 2 * imaginaryOrderIntegrand τ x t) x
  exact hresult.2

private theorem abs_sinh_le_cosh_local (z : ℝ) : |Real.sinh z| ≤ Real.cosh z := by
  have hc : 0 ≤ Real.cosh z := (Real.cosh_pos z).le
  have hs : 0 ≤ |Real.sinh z| := abs_nonneg _
  have hsq : Real.cosh z ^ 2 - |Real.sinh z| ^ 2 = 1 := by
    simp [sq_abs, Real.cosh_sq_sub_sinh_sq]
  nlinarith [sq_nonneg (Real.cosh z - |Real.sinh z|)]

private theorem abs_imaginaryBoundaryFactor_le {τ x : ℝ} (hx : 0 < x) (t : ℝ) :
    |imaginaryBoundaryFactor τ x t| ≤ (x + |τ|) * Real.cosh t := by
  have hA : |x * Real.sinh t * Real.cos (τ * t)| ≤ x * Real.cosh t := by
    rw [abs_mul, abs_mul, abs_of_pos hx]
    calc
      x * |Real.sinh t| * |Real.cos (τ * t)| =
          x * (|Real.sinh t| * |Real.cos (τ * t)|) := by ring
      _ ≤ x * (Real.cosh t * 1) := by
        apply mul_le_mul_of_nonneg_left _ hx.le
        exact mul_le_mul (abs_sinh_le_cosh_local t) (Real.abs_cos_le_one _)
          (abs_nonneg _) (Real.cosh_pos t).le
      _ = x * Real.cosh t := by ring
  have hB : |τ * Real.sin (τ * t)| ≤ |τ| := by
    rw [abs_mul]
    calc
      |τ| * |Real.sin (τ * t)| ≤ |τ| * 1 :=
        mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (abs_nonneg _)
      _ = |τ| := by ring
  have htriangle :
      |x * Real.sinh t * Real.cos (τ * t) - τ * Real.sin (τ * t)| ≤
        x * Real.cosh t + |τ| := by
    calc
      |x * Real.sinh t * Real.cos (τ * t) - τ * Real.sin (τ * t)| ≤
          |x * Real.sinh t * Real.cos (τ * t)| + |τ * Real.sin (τ * t)| := by
        calc
          _ ≤ |x * Real.sinh t * Real.cos (τ * t) - 0| +
              |0 - τ * Real.sin (τ * t)| := abs_sub_le _ _ _
          _ = _ := by simp
      _ ≤ x * Real.cosh t + |τ| := add_le_add hA hB
  have hcosh : 1 ≤ Real.cosh t := Real.one_le_cosh t
  have hτ : 0 ≤ |τ| := abs_nonneg _
  calc
    |imaginaryBoundaryFactor τ x t| ≤ x * Real.cosh t + |τ| := by
      simpa [imaginaryBoundaryFactor] using htriangle
    _ = x * Real.cosh t + |τ| * 1 := by ring
    _ ≤ x * Real.cosh t + |τ| * Real.cosh t := by
      have hscaled := mul_le_mul_of_nonneg_left hcosh hτ
      nlinarith [hscaled]
    _ = (x + |τ|) * Real.cosh t := by ring

private theorem abs_imaginaryBoundaryFactorDeriv_le {τ x : ℝ} (hx : 0 < x) (t : ℝ) :
    |imaginaryBoundaryFactorDeriv τ x t| ≤
      (x + x * |τ| + τ ^ 2) * Real.cosh t ^ 2 := by
  have hA : |x * Real.cosh t * Real.cos (τ * t)| ≤ x * Real.cosh t := by
    rw [abs_mul, abs_mul, abs_of_pos hx, abs_of_pos (Real.cosh_pos t)]
    calc
      x * Real.cosh t * |Real.cos (τ * t)| ≤ x * Real.cosh t * 1 :=
        mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (by positivity)
      _ = x * Real.cosh t := by ring
  have hB : |x * τ * Real.sinh t * Real.sin (τ * t)| ≤
      x * |τ| * Real.cosh t := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos hx]
    calc
      x * |τ| * |Real.sinh t| * |Real.sin (τ * t)| =
          x * |τ| * (|Real.sinh t| * |Real.sin (τ * t)|) := by ring
      _ ≤ x * |τ| * (Real.cosh t * 1) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact mul_le_mul (abs_sinh_le_cosh_local t) (Real.abs_sin_le_one _)
          (abs_nonneg _) (Real.cosh_pos t).le
      _ = x * |τ| * Real.cosh t := by ring
  have hC : |τ ^ 2 * Real.cos (τ * t)| ≤ τ ^ 2 := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg τ)]
    calc
      τ ^ 2 * |Real.cos (τ * t)| ≤ τ ^ 2 * 1 :=
        mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (sq_nonneg τ)
      _ = τ ^ 2 := by ring
  have htriangle :
      |x * Real.cosh t * Real.cos (τ * t) -
        x * τ * Real.sinh t * Real.sin (τ * t) - τ ^ 2 * Real.cos (τ * t)| ≤
        x * Real.cosh t + x * |τ| * Real.cosh t + τ ^ 2 := by
    calc
      |x * Real.cosh t * Real.cos (τ * t) -
          x * τ * Real.sinh t * Real.sin (τ * t) - τ ^ 2 * Real.cos (τ * t)| ≤
          |x * Real.cosh t * Real.cos (τ * t) -
            x * τ * Real.sinh t * Real.sin (τ * t)| +
              |τ ^ 2 * Real.cos (τ * t)| := by
        calc
          _ ≤ |x * Real.cosh t * Real.cos (τ * t) -
              x * τ * Real.sinh t * Real.sin (τ * t) - 0| +
                |0 - τ ^ 2 * Real.cos (τ * t)| := abs_sub_le _ _ _
          _ = _ := by simp
      _ ≤ x * Real.cosh t + x * |τ| * Real.cosh t + τ ^ 2 := by
        exact add_le_add (by
          calc
            |x * Real.cosh t * Real.cos (τ * t) -
                x * τ * Real.sinh t * Real.sin (τ * t)| ≤
                |x * Real.cosh t * Real.cos (τ * t)| +
                  |x * τ * Real.sinh t * Real.sin (τ * t)| := by
                    calc
                      _ ≤ |x * Real.cosh t * Real.cos (τ * t) - 0| +
                          |0 - x * τ * Real.sinh t * Real.sin (τ * t)| := abs_sub_le _ _ _
                      _ = _ := by simp
            _ ≤ x * Real.cosh t + x * |τ| * Real.cosh t := add_le_add hA hB) hC
  have hcosh : Real.cosh t ≤ Real.cosh t ^ 2 := by
    nlinarith [Real.one_le_cosh t, Real.cosh_pos t]
  have hcoshOne : 1 ≤ Real.cosh t ^ 2 := by nlinarith [Real.one_le_cosh t]
  calc
    |imaginaryBoundaryFactorDeriv τ x t| ≤
        x * Real.cosh t + x * |τ| * Real.cosh t + τ ^ 2 := by
      simpa [imaginaryBoundaryFactorDeriv] using htriangle
    _ ≤ x * Real.cosh t ^ 2 + (x * |τ|) * Real.cosh t ^ 2 +
        τ ^ 2 * Real.cosh t ^ 2 := by
      apply add_le_add
      · apply add_le_add
        · exact mul_le_mul_of_nonneg_left hcosh hx.le
        · exact mul_le_mul_of_nonneg_left hcosh (mul_nonneg hx.le (abs_nonneg _))
      · simpa using mul_le_mul_of_nonneg_left hcoshOne (sq_nonneg τ)
    _ = (x + x * |τ| + τ ^ 2) * Real.cosh t ^ 2 := by ring

private noncomputable def imaginaryBoundaryProduct (τ x t : ℝ) : ℝ :=
  imaginaryBoundaryFactor τ x t * imaginaryKernel x t

private noncomputable def imaginaryBoundaryProductDeriv (τ x t : ℝ) : ℝ :=
  (imaginaryBoundaryFactorDeriv τ x t -
    x * Real.sinh t * imaginaryBoundaryFactor τ x t) * imaginaryKernel x t

private noncomputable def imaginaryOdeKernel (τ x t : ℝ) : ℝ :=
  (x ^ 2 * Real.sinh t ^ 2 - x * Real.cosh t + τ ^ 2) *
    Real.cos (τ * t) * imaginaryKernel x t

private theorem hasDerivAt_imaginaryBoundaryFactor (τ x t : ℝ) :
    HasDerivAt (imaginaryBoundaryFactor τ x)
      (imaginaryBoundaryFactorDeriv τ x t) t := by
  change HasDerivAt
    (fun s : ℝ => x * Real.sinh s * Real.cos (τ * s) - τ * Real.sin (τ * s))
    (x * Real.cosh t * Real.cos (τ * t) -
      x * τ * Real.sinh t * Real.sin (τ * t) - τ ^ 2 * Real.cos (τ * t)) t
  have harg : HasDerivAt (fun s : ℝ => τ * s) τ t := by
    simpa using (hasDerivAt_id t).const_mul τ
  have hsinh := (Real.hasDerivAt_sinh t).const_mul x
  have hcos := (Real.hasDerivAt_cos (τ * t)).comp t harg
  have hsin := (Real.hasDerivAt_sin (τ * t)).comp t harg
  have hprod := hsinh.mul hcos
  have hscale := hsin.const_mul τ
  convert hprod.sub hscale using 1
  · ext s
    simp [Function.comp_def]
  · simp
    ring_nf

private theorem hasDerivAt_imaginaryKernel (x t : ℝ) :
    HasDerivAt (imaginaryKernel x) (-x * Real.sinh t * imaginaryKernel x t) t := by
  change HasDerivAt (fun s : ℝ => Real.exp (-x * Real.cosh s))
    (-x * Real.sinh t * Real.exp (-x * Real.cosh t)) t
  have harg : HasDerivAt (fun s : ℝ => -x * Real.cosh s)
      (-x * Real.sinh t) t := (Real.hasDerivAt_cosh t).const_mul (-x)
  convert (Real.hasDerivAt_exp _).comp t harg using 1
  · ext s
    rfl
  · ring

private theorem hasDerivAt_imaginaryBoundaryProduct (τ x t : ℝ) :
    HasDerivAt (imaginaryBoundaryProduct τ x)
      (imaginaryBoundaryProductDeriv τ x t) t := by
  change HasDerivAt
    (fun s : ℝ => imaginaryBoundaryFactor τ x s * imaginaryKernel x s) _ t
  have h := (hasDerivAt_imaginaryBoundaryFactor τ x t).mul
    (hasDerivAt_imaginaryKernel x t)
  convert h using 1
  · dsimp [imaginaryBoundaryProductDeriv]
    ring

private theorem imaginaryBoundaryProductDeriv_eq_neg_odeKernel (τ x t : ℝ) :
    imaginaryBoundaryProductDeriv τ x t = -imaginaryOdeKernel τ x t := by
  simp [imaginaryBoundaryProductDeriv, imaginaryOdeKernel,
    imaginaryBoundaryFactorDeriv, imaginaryBoundaryFactor]
  ring

private theorem norm_imaginaryOdeKernel_le {τ x : ℝ} (hx : 0 < x) (t : ℝ) :
    ‖imaginaryOdeKernel τ x t‖ ≤
      (x ^ 2 + x + τ ^ 2) * (Real.cosh t ^ 2 * imaginaryKernel x t) := by
  have hcosh : 1 ≤ Real.cosh t ^ 2 := by nlinarith [Real.one_le_cosh t]
  have hsinh : Real.sinh t ^ 2 ≤ Real.cosh t ^ 2 := by
    nlinarith [Real.cosh_sq_sub_sinh_sq t]
  have hcosh' : Real.cosh t ≤ Real.cosh t ^ 2 := by
    nlinarith [Real.one_le_cosh t, Real.cosh_pos t]
  have hA : 0 ≤ x ^ 2 * Real.sinh t ^ 2 :=
    mul_nonneg (sq_nonneg x) (sq_nonneg (Real.sinh t))
  have hB : 0 ≤ x * Real.cosh t := mul_nonneg hx.le (Real.cosh_pos t).le
  have hC : 0 ≤ τ ^ 2 := sq_nonneg τ
  have hcoeff :
      |x ^ 2 * Real.sinh t ^ 2 - x * Real.cosh t + τ ^ 2| ≤
        (x ^ 2 + x + τ ^ 2) * Real.cosh t ^ 2 := by
    calc
      |x ^ 2 * Real.sinh t ^ 2 - x * Real.cosh t + τ ^ 2| ≤
          |x ^ 2 * Real.sinh t ^ 2 - x * Real.cosh t| + |τ ^ 2| := abs_add_le _ _
      _ ≤ |x ^ 2 * Real.sinh t ^ 2| + |x * Real.cosh t| + |τ ^ 2| := by
        calc
          |x ^ 2 * Real.sinh t ^ 2 - x * Real.cosh t| + |τ ^ 2| ≤
              (|x ^ 2 * Real.sinh t ^ 2 - 0| + |0 - x * Real.cosh t|) +
                |τ ^ 2| := by
            rw [add_le_add_iff_right]
            exact abs_sub_le (x ^ 2 * Real.sinh t ^ 2) 0 (x * Real.cosh t)
          _ = _ := by simp
      _ = x ^ 2 * Real.sinh t ^ 2 + x * Real.cosh t + τ ^ 2 := by
        rw [abs_of_nonneg hA, abs_of_nonneg hB, abs_of_nonneg hC]
      _ ≤ (x ^ 2 + x + τ ^ 2) * Real.cosh t ^ 2 := by
        nlinarith [hsinh, hcosh']
  have hcos : |Real.cos (τ * t)| ≤ 1 := Real.abs_cos_le_one _
  have hkernel : 0 ≤ imaginaryKernel x t := (Real.exp_pos _).le
  calc
    ‖imaginaryOdeKernel τ x t‖ =
        |x ^ 2 * Real.sinh t ^ 2 - x * Real.cosh t + τ ^ 2| *
          |Real.cos (τ * t)| * imaginaryKernel x t := by
      simp [imaginaryOdeKernel, imaginaryKernel, Real.norm_eq_abs]
    _ ≤ (x ^ 2 + x + τ ^ 2) * (Real.cosh t ^ 2 * imaginaryKernel x t) := by
      calc
        _ ≤ |x ^ 2 * Real.sinh t ^ 2 - x * Real.cosh t + τ ^ 2| *
              1 * imaginaryKernel x t := by
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hcos (abs_nonneg _)) hkernel
        _ = |x ^ 2 * Real.sinh t ^ 2 - x * Real.cosh t + τ ^ 2| *
              imaginaryKernel x t := by ring
        _ ≤ ((x ^ 2 + x + τ ^ 2) * Real.cosh t ^ 2) * imaginaryKernel x t := by
          exact mul_le_mul_of_nonneg_right hcoeff hkernel
        _ = (x ^ 2 + x + τ ^ 2) * (Real.cosh t ^ 2 * imaginaryKernel x t) := by ring

private theorem integrableOn_imaginaryOdeKernel {τ x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun t : ℝ => imaginaryOdeKernel τ x t) (Ioi 0) := by
  let C : ℝ := x ^ 2 + x + τ ^ 2
  have hC : 0 ≤ C := by positivity
  have hweight : IntegrableOn (fun t : ℝ => C *
      (Real.cosh t ^ 2 * imaginaryKernel x t)) (Ioi 0) := by
    exact (integrableOn_cosh_sq_imaginaryKernel hx).const_mul C
  apply hweight.mono'
  · exact (by fun_prop [imaginaryOdeKernel, imaginaryKernel] :
      Continuous (fun t : ℝ => imaginaryOdeKernel τ x t)).aestronglyMeasurable.restrict
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have h := norm_imaginaryOdeKernel_le (τ := τ) hx t
    simpa [C] using h

private theorem imaginary_gaussian_tendsto_zero_atTop {a : ℝ} (ha : 0 < a) :
    Tendsto (fun t : ℝ => Real.exp (-a * t ^ 2)) atTop (𝓝 0) := by
  have h := tendsto_rpow_abs_mul_exp_neg_mul_sq_cocompact ha (0 : ℝ)
  have h' := h.mono_left atTop_le_cocompact
  simpa using h'

private theorem imaginary_tendsto_zero_of_norm_le_gaussian {F : ℝ → ℝ} {C a : ℝ}
    (_hC : 0 ≤ C) (ha : 0 < a)
    (hbound : ∀ᶠ t in atTop, ‖F t‖ ≤ C * Real.exp (-a * t ^ 2)) :
    Tendsto F atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) hbound
  simpa using (imaginary_gaussian_tendsto_zero_atTop ha).const_mul C

private theorem imaginaryBoundaryProduct_tendsto_atTop {τ x : ℝ} (hx : 0 < x) :
    Tendsto (imaginaryBoundaryProduct τ x) atTop (𝓝 0) := by
  let C : ℝ := (x + |τ|) * Real.exp (-x + 1 / x)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hbound : ∀ᶠ t in atTop,
      ‖imaginaryBoundaryProduct τ x t‖ ≤ C * Real.exp (-(x / 4) * t ^ 2) := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    have hkernel : 0 ≤ imaginaryKernel x t := (Real.exp_pos _).le
    have hnorm : ‖imaginaryBoundaryProduct τ x t‖ =
        |imaginaryBoundaryFactor τ x t| * imaginaryKernel x t := by
      simp [imaginaryBoundaryProduct, imaginaryKernel, Real.norm_eq_abs,
        abs_of_pos (Real.exp_pos _)]
    have hfactor := abs_imaginaryBoundaryFactor_le (τ := τ) hx t
    have hgaussian := integrand_mul_cosh_le_gaussian
      (ν := 0) (x := x) (δ := x) hx le_rfl ht
    have hgaussian' : Real.cosh t * imaginaryKernel x t ≤
        Real.exp (-x + 1 / x) * Real.exp (-(x / 4) * t ^ 2) := by
      simpa [integrand, imaginaryKernel, Real.cosh_zero] using hgaussian
    rw [hnorm]
    calc
      |imaginaryBoundaryFactor τ x t| * imaginaryKernel x t ≤
          ((x + |τ|) * Real.cosh t) * imaginaryKernel x t :=
        mul_le_mul_of_nonneg_right hfactor hkernel
      _ = (x + |τ|) * (Real.cosh t * imaginaryKernel x t) := by ring
      _ ≤ (x + |τ|) *
          (Real.exp (-x + 1 / x) * Real.exp (-(x / 4) * t ^ 2)) :=
        mul_le_mul_of_nonneg_left hgaussian' (by positivity)
      _ = C * Real.exp (-(x / 4) * t ^ 2) := by dsimp [C]; ring
  exact imaginary_tendsto_zero_of_norm_le_gaussian hC (by positivity) hbound

private theorem imaginaryBoundaryProduct_tendsto_zero_at_zero (τ x : ℝ) :
    Tendsto (imaginaryBoundaryProduct τ x) (𝓝[>] 0) (𝓝 0) := by
  have hcont : ContinuousAt (imaginaryBoundaryProduct τ x) 0 := by
    fun_prop [imaginaryBoundaryProduct, imaginaryBoundaryFactor, imaginaryKernel]
  have h := hcont.tendsto.mono_left
    (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  simpa [imaginaryBoundaryProduct, imaginaryBoundaryFactor, imaginaryKernel,
    Real.sinh_zero, Real.sin_zero] using h

private theorem integral_imaginaryOdeKernel_eq_zero {τ x : ℝ} (hx : 0 < x) :
    (∫ t in Ioi (0 : ℝ), imaginaryOdeKernel τ x t) = 0 := by
  have hu'v : IntegrableOn
      (fun t : ℝ => imaginaryBoundaryProductDeriv τ x t * (1 : ℝ)) (Ioi 0) := by
    simpa [imaginaryBoundaryProductDeriv_eq_neg_odeKernel, Pi.mul_apply] using
      (integrableOn_imaginaryOdeKernel (τ := τ) hx).neg
  have hzero : IntegrableOn
      (fun t : ℝ => imaginaryBoundaryProduct τ x t * (0 : ℝ)) (Ioi 0) := by
    simp
  have hboundary_zero : Tendsto (imaginaryBoundaryProduct τ x * (fun _ : ℝ => (1 : ℝ)))
      (𝓝[>] 0) (𝓝 0) := by
    change Tendsto (fun t : ℝ => imaginaryBoundaryProduct τ x t * 1) (𝓝[>] 0) (𝓝 0)
    simpa using imaginaryBoundaryProduct_tendsto_zero_at_zero τ x
  have hboundary_infty : Tendsto (imaginaryBoundaryProduct τ x * (fun _ : ℝ => (1 : ℝ)))
      atTop (𝓝 0) := by
    change Tendsto (fun t : ℝ => imaginaryBoundaryProduct τ x t * 1) atTop (𝓝 0)
    simpa using imaginaryBoundaryProduct_tendsto_atTop (τ := τ) hx
  have hparts := integral_Ioi_mul_deriv_eq_deriv_mul (a := (0 : ℝ))
    (u := imaginaryBoundaryProduct τ x)
    (u' := imaginaryBoundaryProductDeriv τ x)
    (v := fun _ : ℝ => (1 : ℝ)) (v' := fun _ : ℝ => (0 : ℝ))
    (fun t _ => hasDerivAt_imaginaryBoundaryProduct τ x t)
    (fun t _ => hasDerivAt_const t 1)
    hzero hu'v hboundary_zero hboundary_infty
  have hderiv_zero :
      (∫ t in Ioi (0 : ℝ), imaginaryBoundaryProductDeriv τ x t) = 0 := by
    have h : (0 : ℝ) = 0 - 0 -
        (∫ t in Ioi (0 : ℝ), imaginaryBoundaryProductDeriv τ x t) := by
      simpa [Pi.mul_apply] using hparts
    linarith
  calc
    (∫ t in Ioi (0 : ℝ), imaginaryOdeKernel τ x t) =
        ∫ t in Ioi (0 : ℝ), -imaginaryBoundaryProductDeriv τ x t := by
          apply integral_congr_ae
          filter_upwards with t
          rw [imaginaryBoundaryProductDeriv_eq_neg_odeKernel]
          simp
    _ = -(∫ t in Ioi (0 : ℝ), imaginaryBoundaryProductDeriv τ x t) := by
      rw [integral_neg]
    _ = 0 := by rw [hderiv_zero]; simp

theorem deriv_imaginaryOrderValue_eq_integral {τ x : ℝ} (hx : 0 < x) :
    deriv (imaginaryOrderValue τ) x =
      ∫ t in Ioi (0 : ℝ), -Real.cosh t * imaginaryOrderIntegrand τ x t :=
  (hasDerivAt_imaginaryOrderValue (τ := τ) hx).deriv

theorem hasDerivAt_deriv_imaginaryOrderValue {τ x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun y : ℝ => deriv (imaginaryOrderValue τ) y)
      (∫ t in Ioi (0 : ℝ), Real.cosh t ^ 2 * imaginaryOrderIntegrand τ x t) x := by
  have h := hasDerivAt_first_imaginary_derivative_integral (τ := τ) hx
  have heq : (fun y : ℝ => deriv (imaginaryOrderValue τ) y) =ᶠ[𝓝 x]
      (fun y => ∫ t in Ioi (0 : ℝ), -Real.cosh t * imaginaryOrderIntegrand τ y t) := by
    filter_upwards [Ioi_mem_nhds hx] with y hy
    exact deriv_imaginaryOrderValue_eq_integral (τ := τ) hy
  exact h.congr_of_eventuallyEq heq

private theorem integrableOn_imaginaryFirstDerivativeIntegrand {τ x : ℝ}
    (hx : 0 < x) :
    IntegrableOn
      (fun t : ℝ => -Real.cosh t * imaginaryOrderIntegrand τ x t) (Ioi 0) := by
  have hweight := integrableOn_cosh_sq_imaginaryKernel hx
  apply hweight.mono'
  · exact ((Real.continuous_cosh.neg.mul (imaginaryIntegrand_continuous τ x)).aestronglyMeasurable).restrict
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hcosh : Real.cosh t ≤ Real.cosh t ^ 2 := by
      nlinarith [Real.one_le_cosh t, Real.cosh_pos t]
    have hkernel : 0 ≤ imaginaryKernel x t := (Real.exp_pos _).le
    calc
      ‖-Real.cosh t * imaginaryOrderIntegrand τ x t‖ ≤
          Real.cosh t * imaginaryKernel x t := norm_imaginary_derivative_le τ x t
      _ ≤ Real.cosh t ^ 2 * imaginaryKernel x t :=
        mul_le_mul_of_nonneg_right hcosh hkernel

private theorem integrableOn_imaginarySecondDerivativeIntegrand {τ x : ℝ}
    (hx : 0 < x) :
    IntegrableOn
      (fun t : ℝ => Real.cosh t ^ 2 * imaginaryOrderIntegrand τ x t) (Ioi 0) := by
  have hweight := integrableOn_cosh_sq_imaginaryKernel hx
  apply hweight.mono'
  · exact (((Real.continuous_cosh.pow 2).mul
      (imaginaryIntegrand_continuous τ x)).aestronglyMeasurable).restrict
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact norm_imaginary_second_derivative_le τ x t

/-- The real integral representation of `K_{iτ}` satisfies its modified
Bessel differential equation on the positive real axis. -/
theorem imaginaryOrder_differential_equation {τ x : ℝ} (hx : 0 < x) :
    x ^ 2 * deriv (fun y : ℝ => deriv (imaginaryOrderValue τ) y) x +
        x * deriv (imaginaryOrderValue τ) x =
      (x ^ 2 - τ ^ 2) * imaginaryOrderValue τ x := by
  let f₀ : ℝ → ℝ := fun t => imaginaryOrderIntegrand τ x t
  let f₁ : ℝ → ℝ := fun t => -Real.cosh t * imaginaryOrderIntegrand τ x t
  let f₂ : ℝ → ℝ := fun t => Real.cosh t ^ 2 * imaginaryOrderIntegrand τ x t
  have h₀ : IntegrableOn f₀ (Ioi 0) := imaginaryOrder_integrable (τ := τ) hx
  have h₁ : IntegrableOn f₁ (Ioi 0) := by
    simpa [f₁] using integrableOn_imaginaryFirstDerivativeIntegrand (τ := τ) hx
  have h₂ : IntegrableOn f₂ (Ioi 0) := by
    simpa [f₂] using integrableOn_imaginarySecondDerivativeIntegrand (τ := τ) hx
  have hpoint : ∀ t : ℝ,
      imaginaryOdeKernel τ x t =
        (x ^ 2 * f₂ t + x * f₁ t) + (τ ^ 2 - x ^ 2) * f₀ t := by
    intro t
    simp [imaginaryOdeKernel, imaginaryKernel, imaginaryOrderIntegrand,
      f₀, f₁, f₂, Real.sinh_sq]
    ring
  have hpoint_integral :
      (∫ t in Ioi (0 : ℝ), imaginaryOdeKernel τ x t) =
        ∫ t in Ioi (0 : ℝ),
          (x ^ 2 * f₂ t + x * f₁ t) + (τ ^ 2 - x ^ 2) * f₀ t := by
    apply integral_congr_ae
    filter_upwards with t
    exact hpoint t
  have hlinear :
      (∫ t in Ioi (0 : ℝ),
        (x ^ 2 * f₂ t + x * f₁ t) + (τ ^ 2 - x ^ 2) * f₀ t) =
        x ^ 2 * (∫ t in Ioi (0 : ℝ), f₂ t) +
          x * (∫ t in Ioi (0 : ℝ), f₁ t) +
            (τ ^ 2 - x ^ 2) * (∫ t in Ioi (0 : ℝ), f₀ t) := by
    calc
      _ = (∫ t in Ioi (0 : ℝ), x ^ 2 * f₂ t + x * f₁ t) +
          ∫ t in Ioi (0 : ℝ), (τ ^ 2 - x ^ 2) * f₀ t :=
        integral_add ((h₂.const_mul (x ^ 2)).add (h₁.const_mul x))
          (h₀.const_mul (τ ^ 2 - x ^ 2))
      _ = _ := by
        rw [integral_add (h₂.const_mul (x ^ 2)) (h₁.const_mul x)]
        simp only [integral_const_mul]
  have hcombo_zero :
      (∫ t in Ioi (0 : ℝ),
        (x ^ 2 * f₂ t + x * f₁ t) + (τ ^ 2 - x ^ 2) * f₀ t) = 0 := by
    rw [← hpoint_integral]
    exact integral_imaginaryOdeKernel_eq_zero (τ := τ) hx
  have hrelation :
      x ^ 2 * (∫ t in Ioi (0 : ℝ), f₂ t) +
        x * (∫ t in Ioi (0 : ℝ), f₁ t) =
          (x ^ 2 - τ ^ 2) * (∫ t in Ioi (0 : ℝ), f₀ t) := by
    rw [hlinear] at hcombo_zero
    nlinarith [hcombo_zero]
  have hfirst := deriv_imaginaryOrderValue_eq_integral (τ := τ) hx
  have hsecond := (hasDerivAt_deriv_imaginaryOrderValue (τ := τ) hx).deriv
  have hvalue : (∫ t in Ioi (0 : ℝ), f₀ t) = imaginaryOrderValue τ x := rfl
  rw [← hsecond, ← hfirst, hvalue] at hrelation
  exact hrelation

end BesselK
end GoldbachCircleToolkit
