
import GoldbachCircleToolkit.ModifiedBesselKKit
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Differentiating the modified Bessel `K` integral

This file proves the first derivative formula directly from the integral
definition.  The key analytic input is a Gaussian majorant for the derivative
kernel, uniform on a neighborhood of every positive argument.  No Bessel
differential equation is asserted here; its proof also needs the second
derivative and an improper integration-by-parts argument.
-/

public section

open MeasureTheory
open Filter Metric Set
open scoped Topology

namespace GoldbachCircleToolkit
namespace BesselK

theorem integrand_hasDerivAt_argument (ν t x : ℝ) :
    HasDerivAt (fun y : ℝ => integrand ν y t)
      (-Real.cosh t * integrand ν x t) x := by
  have harg : HasDerivAt (fun y : ℝ => -Real.cosh t * y) (-Real.cosh t) x := by
    simpa using (hasDerivAt_id x).const_mul (-Real.cosh t)
  have hexp : HasDerivAt (fun y : ℝ => Real.exp (-Real.cosh t * y))
      (Real.exp (-Real.cosh t * x) * (-Real.cosh t)) x := by
    simpa [Function.comp_def] using (Real.hasDerivAt_exp _).comp x harg
  have h := hexp.mul_const (Real.cosh (ν * t))
  convert h using 1
  · funext y
    calc
      integrand ν y t = Real.exp (-y * Real.cosh t) * Real.cosh (ν * t) := rfl
      _ = Real.exp (-Real.cosh t * y) * Real.cosh (ν * t) := by
        rw [show -y * Real.cosh t = -Real.cosh t * y by ring]
  · change -Real.cosh t *
      (Real.exp (-x * Real.cosh t) * Real.cosh (ν * t)) =
        Real.exp (-Real.cosh t * x) * (-Real.cosh t) * Real.cosh (ν * t)
    rw [show -x * Real.cosh t = -Real.cosh t * x by ring]
    ring

/-- The derivative of `K_ν(x)` is obtained by differentiating its defining
integral under the integral sign. -/
theorem hasDerivAt_value {ν x : ℝ} (hx : 0 < x) :
    HasDerivAt (value ν)
      (∫ t in Set.Ioi (0 : ℝ), -Real.cosh t * integrand ν x t) x := by
  let δ : ℝ := x / 2
  let s : Set ℝ := Metric.ball x (x / 2)
  let μ : Measure ℝ := volume.restrict (Set.Ioi (0 : ℝ))
  let F : ℝ → ℝ → ℝ := fun y t => integrand ν y t
  let F' : ℝ → ℝ → ℝ := fun y t => -Real.cosh t * integrand ν y t
  let C : ℝ := Real.exp (-δ + (|ν| + 1) ^ 2 / δ)
  let g : ℝ → ℝ := fun t => Real.exp (-(δ / 4) * t ^ 2)
  let b : ℝ → ℝ := fun t => C * g t
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hs : s ∈ 𝓝 x := by
    dsimp [s]
    exact Metric.ball_mem_nhds _ (by linarith)
  have hF_int : Integrable (F x) μ := by
    dsimp [F, μ]
    exact convergent_of_pos hx
  have hF_meas : ∀ᶠ y in 𝓝 x, AEStronglyMeasurable (F y) μ := by
    filter_upwards with y
    dsimp [F, μ]
    exact (integrand_continuous ν y).aestronglyMeasurable.restrict
  have hF'_meas : AEStronglyMeasurable (F' x) μ := by
    have hcont : Continuous (fun t : ℝ => -Real.cosh t * integrand ν x t) :=
      Real.continuous_cosh.neg.mul (integrand_continuous ν x)
    dsimp [F', μ]
    exact hcont.aestronglyMeasurable.restrict
  have hgauss : IntegrableOn g (Set.Ioi (0 : ℝ)) := by
    dsimp [g]
    exact (integrable_exp_neg_mul_sq (by positivity : 0 < δ / 4)).integrableOn
  have hb_int : Integrable b μ := by
    change IntegrableOn b (Set.Ioi (0 : ℝ))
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
    have hnorm : ‖F' y t‖ = Real.cosh t * integrand ν y t := by
      dsimp [F']
      rw [abs_mul, abs_neg, abs_of_nonneg (Real.cosh_pos t).le,
        abs_of_nonneg (integrand_nonneg ν y t)]
    rw [hnorm]
    simpa [F', b, C, g] using
      integrand_mul_cosh_le_gaussian (ν := ν) (x := y) (δ := δ) hδ hyδ hty
  have h_diff : ∀ᵐ t ∂μ, ∀ y ∈ s, HasDerivAt (F · t) (F' y t) y := by
    filter_upwards with t
    intro y hy
    simpa [F, F'] using integrand_hasDerivAt_argument ν t y
  have hresult := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (x₀ := x) (s := s) (bound := b) hs hF_meas hF_int hF'_meas
    h_bound hb_int h_diff
  change HasDerivAt (fun y => ∫ t in Set.Ioi (0 : ℝ), integrand ν y t)
    (∫ t in Set.Ioi (0 : ℝ), -Real.cosh t * integrand ν x t) x
  exact hresult.2

/-- The integral representing the first derivative is itself differentiable;
the second derivative kernel contributes the square of `cosh t`. -/
theorem hasDerivAt_first_derivative_integral {ν x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun y : ℝ =>
      ∫ t in Set.Ioi (0 : ℝ), -Real.cosh t * integrand ν y t)
      (∫ t in Set.Ioi (0 : ℝ), Real.cosh t ^ 2 * integrand ν x t) x := by
  let δ : ℝ := x / 2
  let s : Set ℝ := Metric.ball x (x / 2)
  let μ : Measure ℝ := volume.restrict (Set.Ioi (0 : ℝ))
  let F : ℝ → ℝ → ℝ := fun y t => -Real.cosh t * integrand ν y t
  let F' : ℝ → ℝ → ℝ := fun y t => Real.cosh t ^ 2 * integrand ν y t
  let C : ℝ := Real.exp (-δ + (|ν| + 2) ^ 2 / δ)
  let g : ℝ → ℝ := fun t => Real.exp (-(δ / 4) * t ^ 2)
  let b : ℝ → ℝ := fun t => C * g t
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hs : s ∈ 𝓝 x := by
    dsimp [s]
    exact Metric.ball_mem_nhds _ (by linarith)
  have hgauss : IntegrableOn g (Set.Ioi (0 : ℝ)) := by
    dsimp [g]
    exact (integrable_exp_neg_mul_sq (by positivity : 0 < δ / 4)).integrableOn
  have hb_int : Integrable b μ := by
    change IntegrableOn b (Set.Ioi (0 : ℝ))
    dsimp [b, C]
    exact hgauss.const_mul _
  have hF_meas : ∀ᶠ y in 𝓝 x, AEStronglyMeasurable (F y) μ := by
    filter_upwards with y
    have hcont : Continuous (fun t : ℝ => -Real.cosh t * integrand ν y t) :=
      Real.continuous_cosh.neg.mul (integrand_continuous ν y)
    dsimp [F, μ]
    exact hcont.aestronglyMeasurable.restrict
  have hF'_meas : AEStronglyMeasurable (F' x) μ := by
    have hcont : Continuous (fun t : ℝ => Real.cosh t ^ 2 * integrand ν x t) :=
      Real.continuous_cosh.pow 2 |>.mul (integrand_continuous ν x)
    dsimp [F', μ]
    exact hcont.aestronglyMeasurable.restrict
  have hF_int : Integrable (F x) μ := by
    apply hb_int.mono' (hF_meas.self_of_nhds)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hnorm : ‖F x t‖ = Real.cosh t * integrand ν x t := by
      simp [F, abs_of_nonneg (Real.cosh_pos t).le,
        abs_of_nonneg (integrand_nonneg ν x t)]
    rw [hnorm]
    have hcosh1 : 1 ≤ Real.cosh t := by
      have h := one_add_half_sq_le_cosh t
      nlinarith [sq_nonneg t]
    have hstep : Real.cosh t * integrand ν x t ≤
        Real.cosh t ^ 2 * integrand ν x t := by
      apply mul_le_mul_of_nonneg_right _ (integrand_nonneg ν x t)
      nlinarith [Real.cosh_pos t]
    exact hstep.trans (by
      simpa [b, C, g] using integrand_mul_cosh_sq_le_gaussian
        (ν := ν) (x := x) (δ := δ) hδ (by dsimp [δ]; linarith) (le_of_lt ht))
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
    have hnorm : ‖F' y t‖ = Real.cosh t ^ 2 * integrand ν y t := by
      simp [F',
        abs_of_nonneg (integrand_nonneg ν y t)]
    rw [hnorm]
    simpa [b, C, g] using
      integrand_mul_cosh_sq_le_gaussian (ν := ν) (x := y) (δ := δ) hδ hyδ hty
  have h_diff : ∀ᵐ t ∂μ, ∀ y ∈ s, HasDerivAt (F · t) (F' y t) y := by
    filter_upwards with t
    intro y hy
    have h := integrand_hasDerivAt_argument ν t y
    simpa [F, F', pow_two, mul_assoc, mul_comm, mul_left_comm] using
      h.const_mul (-Real.cosh t)
  have hresult := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (x₀ := x) (s := s) (bound := b) hs hF_meas hF_int hF'_meas
    h_bound hb_int h_diff
  change HasDerivAt (fun y => ∫ t in Set.Ioi (0 : ℝ), -Real.cosh t * integrand ν y t)
    (∫ t in Set.Ioi (0 : ℝ), Real.cosh t ^ 2 * integrand ν x t) x
  exact hresult.2

/-- On positive arguments, the ordinary derivative of `K_ν` is represented
by the first differentiated integral. -/
theorem deriv_value_eq_integral {ν x : ℝ} (hx : 0 < x) :
    deriv (value ν) x = ∫ t in Set.Ioi (0 : ℝ), -Real.cosh t * integrand ν x t := by
  exact (hasDerivAt_value hx).deriv

/-- The second derivative formula for the integral-defined modified Bessel
function `K`. -/
theorem hasDerivAt_deriv_value {ν x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun y : ℝ => deriv (value ν) y)
      (∫ t in Set.Ioi (0 : ℝ), Real.cosh t ^ 2 * integrand ν x t) x := by
  have h := hasDerivAt_first_derivative_integral (ν := ν) hx
  have heq : (fun y : ℝ => deriv (value ν) y) =ᶠ[𝓝 x]
      (fun y => ∫ t in Set.Ioi (0 : ℝ), -Real.cosh t * integrand ν y t) := by
    filter_upwards [Ioi_mem_nhds hx] with y hy
    exact deriv_value_eq_integral hy
  exact h.congr_of_eventuallyEq heq

end BesselK
end GoldbachCircleToolkit
