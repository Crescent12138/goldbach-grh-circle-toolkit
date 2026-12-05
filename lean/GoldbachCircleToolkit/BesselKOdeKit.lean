
import GoldbachCircleToolkit.BesselKDerivativesKit
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# The modified Bessel `K` differential equation

This module derives the differential equation from the integral definition of
`K`.  The proof uses two improper integrations by parts; the endpoint terms
and all integrability obligations are proved explicitly.
-/

public section

open MeasureTheory
open Filter Set
open scoped Topology

namespace GoldbachCircleToolkit
namespace BesselK

private theorem gaussian_tendsto_zero_atTop {a : ℝ} (ha : 0 < a) :
    Tendsto (fun t : ℝ => Real.exp (-a * t ^ 2)) atTop (𝓝 0) := by
  have h := tendsto_rpow_abs_mul_exp_neg_mul_sq_cocompact ha (0 : ℝ)
  have h' := h.mono_left atTop_le_cocompact
  simpa using h'

private theorem integrableOn_cosh_sq_mul_integrand {ν x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun t : ℝ => Real.cosh t ^ 2 * integrand ν x t) (Ioi 0) := by
  let δ : ℝ := x / 2
  let C : ℝ := Real.exp (-δ + (|ν| + 2) ^ 2 / δ)
  let g : ℝ → ℝ := fun t => Real.exp (-(δ / 4) * t ^ 2)
  let f : ℝ → ℝ := fun t => Real.cosh t ^ 2 * integrand ν x t
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hg : IntegrableOn g (Ioi (0 : ℝ)) := by
    dsimp [g]
    exact (integrable_exp_neg_mul_sq (by positivity : 0 < δ / 4)).integrableOn
  have hmajor : IntegrableOn (fun t : ℝ => C * g t) (Ioi 0) := by
    exact hg.const_mul C
  apply hmajor.mono'
  · exact (Real.continuous_cosh.pow 2 |>.mul (integrand_continuous ν x)).aestronglyMeasurable.restrict
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hnorm : ‖f t‖ = Real.cosh t ^ 2 * integrand ν x t := by
      simp [f, abs_of_nonneg (integrand_nonneg ν x t)]
    rw [hnorm]
    simpa [f, C, g, δ] using
      integrand_mul_cosh_sq_le_gaussian (ν := ν) (x := x) (δ := δ) hδ
        (by dsimp [δ]; linarith) (le_of_lt ht)

private theorem abs_sinh_le_cosh (z : ℝ) : |Real.sinh z| ≤ Real.cosh z := by
  have hc : 0 ≤ Real.cosh z := (Real.cosh_pos z).le
  have hs : 0 ≤ |Real.sinh z| := abs_nonneg _
  have hsq : Real.cosh z ^ 2 - |Real.sinh z| ^ 2 = 1 := by
    simp [sq_abs, Real.cosh_sq_sub_sinh_sq]
  nlinarith [sq_nonneg (Real.cosh z - |Real.sinh z|)]

private theorem tendsto_zero_of_norm_le_gaussian {F : ℝ → ℝ} {C a : ℝ}
    (_hC : 0 ≤ C) (ha : 0 < a)
    (hbound : ∀ᶠ t in atTop, ‖F t‖ ≤ C * Real.exp (-a * t ^ 2)) :
    Tendsto F atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) hbound
  simpa using (gaussian_tendsto_zero_atTop ha).const_mul C

private theorem integrableOn_of_norm_le_weight {ν x c : ℝ} (hx : 0 < x)
    {f : ℝ → ℝ} (hf : Continuous f)
    (hbound : ∀ t ∈ Ioi (0 : ℝ),
      ‖f t‖ ≤ c * (Real.cosh t ^ 2 * integrand ν x t)) :
    IntegrableOn f (Ioi 0) := by
  have hdom : IntegrableOn (fun t : ℝ => c * (Real.cosh t ^ 2 * integrand ν x t))
      (Ioi 0) := by
    change Integrable (fun t : ℝ => c * (Real.cosh t ^ 2 * integrand ν x t))
      (volume.restrict (Ioi 0))
    exact (integrableOn_cosh_sq_mul_integrand (ν := ν) hx).const_mul c
  apply hdom.mono' (hf.aestronglyMeasurable.restrict)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact hbound t ht

private noncomputable def kernel (x t : ℝ) : ℝ := Real.exp (-x * Real.cosh t)

private noncomputable def kernel₁ (x t : ℝ) : ℝ :=
  -x * Real.sinh t * kernel x t

private noncomputable def kernel₂ (x t : ℝ) : ℝ :=
  (x ^ 2 * Real.sinh t ^ 2 - x * Real.cosh t) * kernel x t

private noncomputable def orderKernel (ν t : ℝ) : ℝ := Real.cosh (ν * t)

private noncomputable def orderKernel₁ (ν t : ℝ) : ℝ := ν * Real.sinh (ν * t)

private noncomputable def orderKernel₂ (ν t : ℝ) : ℝ := ν ^ 2 * Real.cosh (ν * t)

private theorem hasDerivAt_kernel (x t : ℝ) :
    HasDerivAt (kernel x) (kernel₁ x t) t := by
  change HasDerivAt (fun s : ℝ => Real.exp (-x * Real.cosh s))
    (-x * Real.sinh t * Real.exp (-x * Real.cosh t)) t
  have harg : HasDerivAt (fun s : ℝ => -x * Real.cosh s) (-x * Real.sinh t) t :=
    (Real.hasDerivAt_cosh t).const_mul (-x)
  convert (Real.hasDerivAt_exp _).comp t harg using 1
  · ext s
    rfl
  · ring

private theorem hasDerivAt_kernel₁ (x t : ℝ) :
    HasDerivAt (kernel₁ x) (kernel₂ x t) t := by
  change HasDerivAt (fun s : ℝ => -x * Real.sinh s * Real.exp (-x * Real.cosh s))
    ((x ^ 2 * Real.sinh t ^ 2 - x * Real.cosh t) * Real.exp (-x * Real.cosh t)) t
  have harg : HasDerivAt (fun s : ℝ => -x * Real.cosh s) (-x * Real.sinh t) t :=
    (Real.hasDerivAt_cosh t).const_mul (-x)
  have h₁ : HasDerivAt (fun s : ℝ => -x * Real.sinh s) (-x * Real.cosh t) t :=
    (Real.hasDerivAt_sinh t).const_mul (-x)
  have h₂ := (Real.hasDerivAt_exp _).comp t harg
  convert h₁.mul h₂ using 1
  · ext s
    rfl
  · simp only [Function.comp_apply]
    ring

private theorem hasDerivAt_orderKernel (ν t : ℝ) :
    HasDerivAt (orderKernel ν) (orderKernel₁ ν t) t := by
  change HasDerivAt (fun s : ℝ => Real.cosh (ν * s))
    (ν * Real.sinh (ν * t)) t
  have harg : HasDerivAt (fun s : ℝ => ν * s) ν t := by
    simpa using (hasDerivAt_id t).const_mul ν
  convert (Real.hasDerivAt_cosh (ν * t)).comp t harg using 1
  · ext s
    rfl
  · ring

private theorem hasDerivAt_orderKernel₁ (ν t : ℝ) :
    HasDerivAt (orderKernel₁ ν) (orderKernel₂ ν t) t := by
  change HasDerivAt (fun s : ℝ => ν * Real.sinh (ν * s))
    (ν ^ 2 * Real.cosh (ν * t)) t
  have harg : HasDerivAt (fun s : ℝ => ν * s) ν t := by
    simpa using (hasDerivAt_id t).const_mul ν
  have h := ((Real.hasDerivAt_sinh (ν * t)).comp t harg).const_mul ν
  convert h using 1
  · ext s
    rfl
  · ring

private theorem kernel_order_product (ν x t : ℝ) :
    kernel x t * orderKernel ν t = integrand ν x t := rfl

private theorem cosh_le_cosh_sq (t : ℝ) : Real.cosh t ≤ Real.cosh t ^ 2 := by
  have hc := Real.one_le_cosh t
  have hp := Real.cosh_pos t
  nlinarith

private theorem sinh_sq_le_cosh_sq (t : ℝ) :
    Real.sinh t ^ 2 ≤ Real.cosh t ^ 2 := by
  have h := abs_sinh_le_cosh t
  have ha : 0 ≤ |Real.sinh t| := abs_nonneg _
  have hc : 0 ≤ Real.cosh t := (Real.cosh_pos _).le
  calc
    Real.sinh t ^ 2 = |Real.sinh t| ^ 2 := by rw [sq_abs]
    _ ≤ Real.cosh t ^ 2 := by
      nlinarith [sq_nonneg (Real.cosh t - |Real.sinh t|)]

private theorem norm_kernel₁_mul_orderKernel₁_le {x ν t : ℝ} :
    ‖kernel₁ x t * orderKernel₁ ν t‖ ≤
      |x| * |ν| * (Real.cosh t ^ 2 * integrand ν x t) := by
  simp only [Real.norm_eq_abs, kernel₁, kernel, orderKernel₁,
    abs_mul, abs_neg, abs_of_pos (Real.exp_pos _), neg_mul]
  have hprod : |Real.sinh t| * |Real.sinh (ν * t)| ≤
      Real.cosh t ^ 2 * Real.cosh (ν * t) := by
    calc
      |Real.sinh t| * |Real.sinh (ν * t)| ≤
          Real.cosh t * Real.cosh (ν * t) :=
        mul_le_mul (abs_sinh_le_cosh t) (abs_sinh_le_cosh (ν * t))
          (abs_nonneg _) (Real.cosh_pos _).le
      _ ≤ Real.cosh t ^ 2 * Real.cosh (ν * t) :=
        mul_le_mul_of_nonneg_right (cosh_le_cosh_sq t) (Real.cosh_pos _).le
  calc
    |x| * |Real.sinh t| * Real.exp (-(x * Real.cosh t)) *
        (|ν| * |Real.sinh (ν * t)|) ≤
        (|x| * Real.exp (-(x * Real.cosh t)) * |ν|) *
          (Real.cosh t ^ 2 * Real.cosh (ν * t)) := by
            calc
              _ = (|x| * Real.exp (-(x * Real.cosh t)) * |ν|) *
                  (|Real.sinh t| * |Real.sinh (ν * t)|) := by ring
              _ ≤ _ := mul_le_mul_of_nonneg_left hprod (by positivity)
    _ = |x| * |ν| *
        (Real.cosh t ^ 2 * (Real.exp (-(x * Real.cosh t)) * Real.cosh (ν * t))) := by ring
    _ = |x| * |ν| * (Real.cosh t ^ 2 * integrand ν x t) := by
      rw [show -(x * Real.cosh t) = -x * Real.cosh t by ring, integrand]

private theorem norm_kernel₁_mul_orderKernel_le {x ν t : ℝ} :
    ‖kernel₁ x t * orderKernel ν t‖ ≤
      |x| * (Real.cosh t ^ 2 * integrand ν x t) := by
  simp only [Real.norm_eq_abs, kernel₁, kernel, orderKernel,
    abs_mul, abs_neg, abs_of_pos (Real.exp_pos _), abs_of_nonneg (Real.cosh_pos _).le,
    neg_mul]
  have hprod : |Real.sinh t| * Real.cosh (ν * t) ≤
      Real.cosh t ^ 2 * Real.cosh (ν * t) := by
    exact mul_le_mul_of_nonneg_right
      ((abs_sinh_le_cosh t).trans (cosh_le_cosh_sq t)) (Real.cosh_pos _).le
  calc
    |x| * |Real.sinh t| * Real.exp (-(x * Real.cosh t)) * Real.cosh (ν * t) ≤
        (|x| * Real.exp (-(x * Real.cosh t))) *
          (Real.cosh t ^ 2 * Real.cosh (ν * t)) := by
            calc
              _ = (|x| * Real.exp (-(x * Real.cosh t))) *
                  (|Real.sinh t| * Real.cosh (ν * t)) := by ring
              _ ≤ _ := mul_le_mul_of_nonneg_left hprod (by positivity)
    _ = |x| * (Real.cosh t ^ 2 *
        (Real.exp (-(x * Real.cosh t)) * Real.cosh (ν * t))) := by ring
    _ = |x| * (Real.cosh t ^ 2 * integrand ν x t) := by
      rw [show -(x * Real.cosh t) = -x * Real.cosh t by ring, integrand]

private theorem norm_kernel_mul_orderKernel₁_le {x ν t : ℝ} :
    ‖kernel x t * orderKernel₁ ν t‖ ≤
      |ν| * (Real.cosh t ^ 2 * integrand ν x t) := by
  simp only [Real.norm_eq_abs, kernel, orderKernel₁, abs_mul,
    abs_of_pos (Real.exp_pos _), neg_mul]
  have hprod : |Real.sinh (ν * t)| ≤
      Real.cosh t ^ 2 * Real.cosh (ν * t) := by
    calc
      |Real.sinh (ν * t)| ≤ Real.cosh (ν * t) := abs_sinh_le_cosh _
      _ = 1 * Real.cosh (ν * t) := by ring
      _ ≤ Real.cosh t ^ 2 * Real.cosh (ν * t) :=
        mul_le_mul_of_nonneg_right (by nlinarith [Real.one_le_cosh t])
          (Real.cosh_pos _).le
  calc
    Real.exp (-(x * Real.cosh t)) * (|ν| * |Real.sinh (ν * t)|) ≤
        |ν| * Real.exp (-(x * Real.cosh t)) *
          (Real.cosh t ^ 2 * Real.cosh (ν * t)) := by
            calc
              _ = |ν| * Real.exp (-(x * Real.cosh t)) *
                  |Real.sinh (ν * t)| := by ring
              _ ≤ _ := mul_le_mul_of_nonneg_left hprod (by positivity)
    _ = |ν| * (Real.cosh t ^ 2 *
        (Real.exp (-(x * Real.cosh t)) * Real.cosh (ν * t))) := by ring
    _ = |ν| * (Real.cosh t ^ 2 * integrand ν x t) := by
      rw [show -(x * Real.cosh t) = -x * Real.cosh t by ring, integrand]

private theorem norm_kernel_mul_orderKernel₂_le {x ν t : ℝ} :
    ‖kernel x t * orderKernel₂ ν t‖ ≤
      ν ^ 2 * (Real.cosh t ^ 2 * integrand ν x t) := by
  simp only [Real.norm_eq_abs, kernel, orderKernel₂, abs_mul,
    abs_of_pos (Real.exp_pos _), abs_of_nonneg (Real.cosh_pos _).le,
    abs_of_nonneg (sq_nonneg ν), neg_mul]
  have hcosh : 1 ≤ Real.cosh t ^ 2 := by nlinarith [Real.one_le_cosh t]
  calc
    Real.exp (-(x * Real.cosh t)) * (ν ^ 2 * Real.cosh (ν * t)) ≤
        ν ^ 2 * (Real.cosh t ^ 2 *
          (Real.exp (-(x * Real.cosh t)) * Real.cosh (ν * t))) := by
          calc
            _ = ν ^ 2 * (Real.exp (-(x * Real.cosh t)) * Real.cosh (ν * t)) := by ring
            _ ≤ _ := by
              calc
                _ = (ν ^ 2 * 1) *
                    (Real.exp (-(x * Real.cosh t)) * Real.cosh (ν * t)) := by ring
                _ ≤ (ν ^ 2 * Real.cosh t ^ 2) *
                    (Real.exp (-(x * Real.cosh t)) * Real.cosh (ν * t)) :=
                      mul_le_mul_of_nonneg_right
                        (mul_le_mul_of_nonneg_left hcosh (sq_nonneg ν))
                        (mul_nonneg (Real.exp_pos _).le (Real.cosh_pos _).le)
                _ = _ := by ring
    _ = ν ^ 2 * (Real.cosh t ^ 2 * integrand ν x t) := by
      rw [show -(x * Real.cosh t) = -x * Real.cosh t by ring, integrand]

private theorem norm_kernel₂_mul_orderKernel_le {x ν t : ℝ} (hx : 0 < x) :
    ‖kernel₂ x t * orderKernel ν t‖ ≤
      (x ^ 2 + x) * (Real.cosh t ^ 2 * integrand ν x t) := by
  have hsinh : Real.sinh t ^ 2 ≤ Real.cosh t ^ 2 := sinh_sq_le_cosh_sq t
  have hcosh : Real.cosh t ≤ Real.cosh t ^ 2 := cosh_le_cosh_sq t
  simp only [Real.norm_eq_abs, kernel₂, kernel, orderKernel,
    abs_mul, abs_of_pos (Real.exp_pos _), abs_of_nonneg (Real.cosh_pos _).le,
    neg_mul]
  have hcoeff : |x ^ 2 * Real.sinh t ^ 2 - x * Real.cosh t| ≤
      (x ^ 2 + x) * Real.cosh t ^ 2 := by
    have hA : 0 ≤ x ^ 2 * Real.sinh t ^ 2 :=
      mul_nonneg (sq_nonneg x) (sq_nonneg (Real.sinh t))
    have hB : 0 ≤ x * Real.cosh t := mul_nonneg hx.le (Real.cosh_pos _).le
    calc
      |x ^ 2 * Real.sinh t ^ 2 - x * Real.cosh t| ≤
          |x ^ 2 * Real.sinh t ^ 2| + |x * Real.cosh t| := by
            calc
              _ ≤ |x ^ 2 * Real.sinh t ^ 2 - 0| + |0 - x * Real.cosh t| :=
                abs_sub_le _ _ _
              _ = _ := by simp
      _ = x ^ 2 * Real.sinh t ^ 2 + x * Real.cosh t := by
          rw [abs_of_nonneg hA, abs_of_nonneg hB]
      _ ≤ (x ^ 2 + x) * Real.cosh t ^ 2 := by
          nlinarith [sq_nonneg x, Real.one_le_cosh t, hsinh, hcosh]
  calc
    |x ^ 2 * Real.sinh t ^ 2 - x * Real.cosh t| *
        Real.exp (-(x * Real.cosh t)) * Real.cosh (ν * t) =
        |x ^ 2 * Real.sinh t ^ 2 - x * Real.cosh t| *
          (Real.exp (-(x * Real.cosh t)) * Real.cosh (ν * t)) := by ring
    _ ≤ (x ^ 2 + x) *
        (Real.cosh t ^ 2 *
          (Real.exp (-(x * Real.cosh t)) * Real.cosh (ν * t))) := by
          calc
            _ ≤ ((x ^ 2 + x) * Real.cosh t ^ 2) *
                (Real.exp (-(x * Real.cosh t)) * Real.cosh (ν * t)) :=
              mul_le_mul_of_nonneg_right hcoeff
                (mul_nonneg (Real.exp_pos _).le (Real.cosh_pos _).le)
            _ = _ := by ring
    _ = (x ^ 2 + x) * (Real.cosh t ^ 2 * integrand ν x t) := by
      rw [show -(x * Real.cosh t) = -x * Real.cosh t by ring, integrand]

private theorem integrable_cross {ν x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun t : ℝ => kernel₁ x t * orderKernel₁ ν t) (Ioi 0) := by
  apply integrableOn_of_norm_le_weight (ν := ν) (x := x) (c := |x| * |ν|) hx
    (f := fun t => kernel₁ x t * orderKernel₁ ν t)
    (by fun_prop [kernel₁, kernel, orderKernel₁])
  intro t ht
  exact norm_kernel₁_mul_orderKernel₁_le

private theorem integrable_kernel₁_orderKernel {ν x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun t : ℝ => kernel₁ x t * orderKernel ν t) (Ioi 0) := by
  apply integrableOn_of_norm_le_weight (ν := ν) (x := x) (c := |x|) hx
    (f := fun t => kernel₁ x t * orderKernel ν t)
    (by fun_prop [kernel₁, kernel, orderKernel])
  intro t ht
  exact norm_kernel₁_mul_orderKernel_le

private theorem integrable_kernel_orderKernel₁ {ν x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun t : ℝ => kernel x t * orderKernel₁ ν t) (Ioi 0) := by
  apply integrableOn_of_norm_le_weight (ν := ν) (x := x) (c := |ν|) hx
    (f := fun t => kernel x t * orderKernel₁ ν t)
    (by fun_prop [kernel, orderKernel₁])
  intro t ht
  exact norm_kernel_mul_orderKernel₁_le

private theorem integrable_kernel_orderKernel₂ {ν x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun t : ℝ => kernel x t * orderKernel₂ ν t) (Ioi 0) := by
  apply integrableOn_of_norm_le_weight (ν := ν) (x := x) (c := ν ^ 2) hx
    (f := fun t => kernel x t * orderKernel₂ ν t)
    (by fun_prop [kernel, orderKernel₂])
  intro t ht
  exact norm_kernel_mul_orderKernel₂_le

private theorem integrable_kernel₂_orderKernel {ν x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun t : ℝ => kernel₂ x t * orderKernel ν t) (Ioi 0) := by
  apply integrableOn_of_norm_le_weight (ν := ν) (x := x) (c := x ^ 2 + x) hx
    (f := fun t => kernel₂ x t * orderKernel ν t)
    (by fun_prop [kernel₂, kernel, orderKernel])
  intro t ht
  exact norm_kernel₂_mul_orderKernel_le hx

private theorem tendsto_bessel_weight_to_zero {ν x c : ℝ} (hx : 0 < x) (hc : 0 ≤ c)
    {f : ℝ → ℝ} (hbound : ∀ t, 0 ≤ t →
      ‖f t‖ ≤ c * (Real.cosh t ^ 2 * integrand ν x t)) :
    Tendsto f atTop (𝓝 0) := by
  let D : ℝ := Real.exp (-x + (|ν| + 2) ^ 2 / x)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hcontrol : ∀ᶠ t in atTop,
      ‖f t‖ ≤ (c * D) * Real.exp (-(x / 4) * t ^ 2) := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    calc
      ‖f t‖ ≤ c * (Real.cosh t ^ 2 * integrand ν x t) := hbound t ht
      _ ≤ c * (D * Real.exp (-(x / 4) * t ^ 2)) := by
        apply mul_le_mul_of_nonneg_left _ hc
        simpa [D, div_eq_mul_inv, mul_assoc] using
          integrand_mul_cosh_sq_le_gaussian (ν := ν) (x := x) (δ := x) hx le_rfl ht
      _ = (c * D) * Real.exp (-(x / 4) * t ^ 2) := by ring
  apply tendsto_zero_of_norm_le_gaussian (mul_nonneg hc hD) (by positivity) hcontrol

private theorem tendsto_kernel₁_orderKernel_atTop {ν x : ℝ} (hx : 0 < x) :
    Tendsto (fun t : ℝ => kernel₁ x t * orderKernel ν t) atTop (𝓝 0) := by
  apply tendsto_bessel_weight_to_zero hx (abs_nonneg x)
  intro t ht
  exact norm_kernel₁_mul_orderKernel_le

private theorem tendsto_kernel_orderKernel₁_atTop {ν x : ℝ} (hx : 0 < x) :
    Tendsto (fun t : ℝ => kernel x t * orderKernel₁ ν t) atTop (𝓝 0) := by
  apply tendsto_bessel_weight_to_zero hx (abs_nonneg ν)
  intro t ht
  exact norm_kernel_mul_orderKernel₁_le

private theorem continuous_boundary₁ (ν x : ℝ) :
    ContinuousAt (fun t : ℝ => kernel₁ x t * orderKernel ν t) 0 := by
  fun_prop [kernel₁, kernel, orderKernel]

private theorem continuous_boundary₂ (ν x : ℝ) :
    ContinuousAt (fun t : ℝ => kernel x t * orderKernel₁ ν t) 0 := by
  fun_prop [kernel, orderKernel₁]

private theorem boundary₁_tendsto_zero (ν x : ℝ) :
    Tendsto (fun t : ℝ => kernel₁ x t * orderKernel ν t) (𝓝[>] 0) (𝓝 0) := by
  have h := (continuous_boundary₁ ν x).tendsto.mono_left
    (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  simpa [kernel₁, kernel, orderKernel] using h

private theorem boundary₂_tendsto_zero (ν x : ℝ) :
    Tendsto (fun t : ℝ => kernel x t * orderKernel₁ ν t) (𝓝[>] 0) (𝓝 0) := by
  have h := (continuous_boundary₂ ν x).tendsto.mono_left
    (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  simpa [kernel, orderKernel₁] using h

/-- Two integrations by parts transfer the second derivative from the kernel
to the hyperbolic cosine order factor. -/
private theorem kernel_second_derivative_integral_eq {ν x : ℝ} (hx : 0 < x) :
    (∫ t in Ioi (0 : ℝ), kernel₂ x t * orderKernel ν t) =
      ∫ t in Ioi (0 : ℝ), kernel x t * orderKernel₂ ν t := by
  have h₁ := integral_Ioi_mul_deriv_eq_deriv_mul (a := (0 : ℝ))
    (u := kernel₁ x) (u' := kernel₂ x) (v := orderKernel ν)
    (v' := orderKernel₁ ν)
    (fun t ht => hasDerivAt_kernel₁ x t)
    (fun t ht => hasDerivAt_orderKernel ν t)
    (integrable_cross hx) (integrable_kernel₂_orderKernel hx)
    (boundary₁_tendsto_zero ν x) (tendsto_kernel₁_orderKernel_atTop hx)
  have h₂ := integral_Ioi_mul_deriv_eq_deriv_mul (a := (0 : ℝ))
    (u := kernel x) (u' := kernel₁ x) (v := orderKernel₁ ν)
    (v' := orderKernel₂ ν)
    (fun t ht => hasDerivAt_kernel x t)
    (fun t ht => hasDerivAt_orderKernel₁ ν t)
    (integrable_kernel_orderKernel₂ hx) (integrable_cross hx)
    (boundary₂_tendsto_zero ν x) (tendsto_kernel_orderKernel₁_atTop hx)
  linarith

private theorem integrable_cosh_mul_integrand {ν x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun t : ℝ => Real.cosh t * integrand ν x t) (Ioi 0) := by
  have hweight := integrableOn_cosh_sq_mul_integrand (ν := ν) hx
  apply hweight.mono'
  · exact (Real.continuous_cosh.mul (integrand_continuous ν x)).aestronglyMeasurable.restrict
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hi : 0 ≤ integrand ν x t := integrand_nonneg ν x t
    have hc : 0 ≤ Real.cosh t := (Real.cosh_pos _).le
    have hnorm : ‖Real.cosh t * integrand ν x t‖ =
        Real.cosh t * integrand ν x t := abs_of_nonneg (mul_nonneg hc hi)
    rw [hnorm]
    exact mul_le_mul_of_nonneg_right (cosh_le_cosh_sq t) hi

/-- The integral-defined `K` satisfies the modified Bessel differential equation
for every real order and every positive argument. -/
theorem modifiedBessel_differential_equation {ν x : ℝ} (hx : 0 < x) :
    x ^ 2 * deriv (fun y : ℝ => deriv (value ν) y) x +
        x * deriv (value ν) x = (x ^ 2 + ν ^ 2) * value ν x := by
  let f₀ : ℝ → ℝ := fun t => integrand ν x t
  let f₁ : ℝ → ℝ := fun t => -Real.cosh t * integrand ν x t
  let f₂ : ℝ → ℝ := fun t => Real.cosh t ^ 2 * integrand ν x t
  have h₀ : IntegrableOn f₀ (Ioi 0) := convergent_of_pos hx
  have h₁ : IntegrableOn f₁ (Ioi 0) := by
    simpa [f₁, neg_mul] using (integrable_cosh_mul_integrand (ν := ν) hx).neg
  have h₂ : IntegrableOn f₂ (Ioi 0) := by
    simpa [f₂] using integrableOn_cosh_sq_mul_integrand (ν := ν) hx
  have hkernel :
      (∫ t in Ioi (0 : ℝ), kernel₂ x t * orderKernel ν t) =
        x ^ 2 * (∫ t in Ioi (0 : ℝ), f₂ t) -
          x ^ 2 * (∫ t in Ioi (0 : ℝ), f₀ t) +
            x * (∫ t in Ioi (0 : ℝ), f₁ t) := by
    calc
      _ = ∫ t in Ioi (0 : ℝ),
          (x ^ 2 * f₂ t - x ^ 2 * f₀ t + x * f₁ t) := by
            apply integral_congr_ae
            filter_upwards with t
            dsimp [f₀, f₁, f₂]
            calc
              kernel₂ x t * orderKernel ν t =
                  (x ^ 2 * Real.sinh t ^ 2 - x * Real.cosh t) * integrand ν x t := by
                    simp [kernel₂, kernel, orderKernel, integrand, neg_mul]
                    ring
              _ = x ^ 2 * (Real.cosh t ^ 2 * integrand ν x t) -
                  x ^ 2 * integrand ν x t +
                    x * (-Real.cosh t * integrand ν x t) := by
                    rw [Real.sinh_sq]
                    ring
      _ = x ^ 2 * (∫ t in Ioi (0 : ℝ), f₂ t) -
          x ^ 2 * (∫ t in Ioi (0 : ℝ), f₀ t) +
            x * (∫ t in Ioi (0 : ℝ), f₁ t) := by
              calc
                _ = (∫ t in Ioi (0 : ℝ), x ^ 2 * f₂ t - x ^ 2 * f₀ t) +
                    ∫ t in Ioi (0 : ℝ), x * f₁ t :=
                      integral_add ((h₂.const_mul (x ^ 2)).sub (h₀.const_mul (x ^ 2)))
                        (h₁.const_mul x)
                _ = _ := by
                  rw [integral_sub (h₂.const_mul (x ^ 2)) (h₀.const_mul (x ^ 2))]
                  simp only [integral_const_mul]
  have hparts := kernel_second_derivative_integral_eq (ν := ν) hx
  have hright :
      (∫ t in Ioi (0 : ℝ), kernel x t * orderKernel₂ ν t) =
        ν ^ 2 * value ν x := by
    calc
      _ = ∫ t in Ioi (0 : ℝ), ν ^ 2 * integrand ν x t := by
        apply integral_congr_ae
        filter_upwards with t
        simp [kernel, orderKernel₂, integrand, neg_mul]
        ring
      _ = ν ^ 2 * (∫ t in Ioi (0 : ℝ), integrand ν x t) := by
        rw [integral_const_mul]
      _ = ν ^ 2 * value ν x := rfl
  rw [hparts, hright] at hkernel
  have hfirst := deriv_value_eq_integral (ν := ν) hx
  have hsecond := (hasDerivAt_deriv_value (ν := ν) hx).deriv
  change deriv (fun y : ℝ => deriv (value ν) y) x =
    ∫ t in Ioi (0 : ℝ), Real.cosh t ^ 2 * integrand ν x t at hsecond
  rw [← hsecond, ← hfirst] at hkernel
  change x ^ 2 * deriv (fun y : ℝ => deriv (value ν) y) x +
      x * deriv (value ν) x = (x ^ 2 + ν ^ 2) * value ν x
  dsimp [f₀] at hkernel
  have hval : (∫ t in Ioi (0 : ℝ), integrand ν x t) = value ν x := rfl
  rw [hval] at hkernel
  linarith

/-- The order recurrence for `K` follows from the hyperbolic cosine addition
identity and the differentiated integral. -/
theorem deriv_value_eq_neighbor_average {ν x : ℝ} (hx : 0 < x) :
    deriv (value ν) x = -((value (ν - 1) x + value (ν + 1) x) / 2) := by
  have hleft : Convergent (ν - 1) x := convergent_of_pos (ν := ν - 1) hx
  have hright : Convergent (ν + 1) x := convergent_of_pos (ν := ν + 1) hx
  have hmiddle : IntegrableOn (fun t : ℝ =>
      2 * (Real.cosh t * integrand ν x t)) (Ioi 0) := by
    exact (integrable_cosh_mul_integrand (ν := ν) hx).const_mul 2
  have hsum : value (ν - 1) x + value (ν + 1) x =
      2 * (∫ t in Ioi (0 : ℝ), Real.cosh t * integrand ν x t) := by
    unfold value
    rw [← integral_add hleft hright]
    calc
      (∫ t in Ioi (0 : ℝ), integrand (ν - 1) x t + integrand (ν + 1) x t) =
          ∫ t in Ioi (0 : ℝ), 2 * (Real.cosh t * integrand ν x t) := by
            apply integral_congr_ae
            filter_upwards with t
            simp only [integrand]
            rw [show (ν - 1) * t = ν * t - t by ring,
              show (ν + 1) * t = ν * t + t by ring,
              Real.cosh_sub, Real.cosh_add]
            ring
      _ = 2 * (∫ t in Ioi (0 : ℝ), Real.cosh t * integrand ν x t) := by
        rw [integral_const_mul]
  have hderiv := deriv_value_eq_integral (ν := ν) hx
  rw [hderiv]
  rw [hsum]
  have hneg : (∫ t in Ioi (0 : ℝ), -Real.cosh t * integrand ν x t) =
      -(∫ t in Ioi (0 : ℝ), Real.cosh t * integrand ν x t) := by
    rw [show (fun t : ℝ => -Real.cosh t * integrand ν x t) =
        fun t => -(Real.cosh t * integrand ν x t) by ext t; ring, integral_neg]
  rw [hneg]
  ring

private noncomputable def orderSinh (ν t : ℝ) : ℝ := Real.sinh (ν * t)

private noncomputable def orderSinh₁ (ν t : ℝ) : ℝ := ν * Real.cosh (ν * t)

private theorem hasDerivAt_orderSinh (ν t : ℝ) :
    HasDerivAt (orderSinh ν) (orderSinh₁ ν t) t := by
  change HasDerivAt (fun s : ℝ => Real.sinh (ν * s))
    (ν * Real.cosh (ν * t)) t
  have harg : HasDerivAt (fun s : ℝ => ν * s) ν t := by
    simpa using (hasDerivAt_id t).const_mul ν
  convert (Real.hasDerivAt_sinh (ν * t)).comp t harg using 1
  · ext s
    rfl
  · ring

private theorem norm_kernel_mul_orderSinh₁_le {x ν t : ℝ} :
    ‖kernel x t * orderSinh₁ ν t‖ ≤
      |ν| * (Real.cosh t ^ 2 * integrand ν x t) := by
  simp only [Real.norm_eq_abs, kernel, orderSinh₁, abs_mul,
    abs_of_pos (Real.exp_pos _), abs_of_nonneg (Real.cosh_pos _).le, neg_mul]
  have hcosh : 1 ≤ Real.cosh t ^ 2 := by nlinarith [Real.one_le_cosh t]
  calc
    Real.exp (-(x * Real.cosh t)) * (|ν| * Real.cosh (ν * t)) =
        |ν| * (Real.exp (-(x * Real.cosh t)) * Real.cosh (ν * t)) := by ring
    _ ≤ |ν| * (Real.cosh t ^ 2 *
        (Real.exp (-(x * Real.cosh t)) * Real.cosh (ν * t))) :=
          mul_le_mul_of_nonneg_left
            (by
              have h := mul_le_mul_of_nonneg_right hcosh
                (mul_nonneg (Real.exp_pos (-(x * Real.cosh t))).le
                  (Real.cosh_pos (ν * t)).le)
              simpa using h)
            (abs_nonneg ν)
    _ = |ν| * (Real.cosh t ^ 2 * integrand ν x t) := by
      rw [show -(x * Real.cosh t) = -x * Real.cosh t by ring, integrand]

private theorem norm_kernel₁_mul_orderSinh_le {x ν t : ℝ} :
    ‖kernel₁ x t * orderSinh ν t‖ ≤
      |x| * (Real.cosh t ^ 2 * integrand ν x t) := by
  simp only [Real.norm_eq_abs, kernel₁, kernel, orderSinh,
    abs_mul, abs_neg, abs_of_pos (Real.exp_pos _), neg_mul]
  have hprod : |Real.sinh t| * |Real.sinh (ν * t)| ≤
      Real.cosh t ^ 2 * Real.cosh (ν * t) := by
    calc
      |Real.sinh t| * |Real.sinh (ν * t)| ≤
          Real.cosh t * Real.cosh (ν * t) :=
        mul_le_mul (abs_sinh_le_cosh t) (abs_sinh_le_cosh (ν * t))
          (abs_nonneg _) (Real.cosh_pos _).le
      _ ≤ Real.cosh t ^ 2 * Real.cosh (ν * t) :=
        mul_le_mul_of_nonneg_right (cosh_le_cosh_sq t) (Real.cosh_pos _).le
  calc
    |x| * |Real.sinh t| * Real.exp (-(x * Real.cosh t)) *
        |Real.sinh (ν * t)| =
        (|x| * Real.exp (-(x * Real.cosh t))) *
          (|Real.sinh t| * |Real.sinh (ν * t)|) := by ring
    _ ≤ (|x| * Real.exp (-(x * Real.cosh t))) *
        (Real.cosh t ^ 2 * Real.cosh (ν * t)) :=
          mul_le_mul_of_nonneg_left hprod (by positivity)
    _ = |x| * (Real.cosh t ^ 2 *
        (Real.exp (-(x * Real.cosh t)) * Real.cosh (ν * t))) := by ring
    _ = |x| * (Real.cosh t ^ 2 * integrand ν x t) := by
      rw [show -(x * Real.cosh t) = -x * Real.cosh t by ring, integrand]

private theorem norm_kernel_mul_sinh_product_le {x ν t : ℝ} :
    ‖kernel x t * (Real.sinh t * orderSinh ν t)‖ ≤
      Real.cosh t ^ 2 * integrand ν x t := by
  simp only [Real.norm_eq_abs, kernel, orderSinh, abs_mul,
    abs_of_pos (Real.exp_pos _), neg_mul]
  have hprod : |Real.sinh t| * |Real.sinh (ν * t)| ≤
      Real.cosh t ^ 2 * Real.cosh (ν * t) := by
    calc
      |Real.sinh t| * |Real.sinh (ν * t)| ≤
          Real.cosh t * Real.cosh (ν * t) :=
        mul_le_mul (abs_sinh_le_cosh t) (abs_sinh_le_cosh (ν * t))
          (abs_nonneg _) (Real.cosh_pos _).le
      _ ≤ Real.cosh t ^ 2 * Real.cosh (ν * t) :=
        mul_le_mul_of_nonneg_right (cosh_le_cosh_sq t) (Real.cosh_pos _).le
  calc
    Real.exp (-(x * Real.cosh t)) *
        (|Real.sinh t| * |Real.sinh (ν * t)|) ≤
        Real.exp (-(x * Real.cosh t)) *
          (Real.cosh t ^ 2 * Real.cosh (ν * t)) :=
            mul_le_mul_of_nonneg_left hprod (Real.exp_pos _).le
    _ = Real.cosh t ^ 2 *
        (Real.exp (-(x * Real.cosh t)) * Real.cosh (ν * t)) := by ring
    _ = Real.cosh t ^ 2 * integrand ν x t := by
      rw [show -(x * Real.cosh t) = -x * Real.cosh t by ring, integrand]

private theorem integrable_kernel_mul_orderSinh₁ {ν x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun t : ℝ => kernel x t * orderSinh₁ ν t) (Ioi 0) := by
  apply integrableOn_of_norm_le_weight (ν := ν) (x := x) (c := |ν|) hx
    (f := fun t => kernel x t * orderSinh₁ ν t)
    (by fun_prop [kernel, orderSinh₁])
  intro t ht
  exact norm_kernel_mul_orderSinh₁_le

private theorem integrable_kernel₁_mul_orderSinh {ν x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun t : ℝ => kernel₁ x t * orderSinh ν t) (Ioi 0) := by
  apply integrableOn_of_norm_le_weight (ν := ν) (x := x) (c := |x|) hx
    (f := fun t => kernel₁ x t * orderSinh ν t)
    (by fun_prop [kernel₁, kernel, orderSinh])
  intro t ht
  exact norm_kernel₁_mul_orderSinh_le

private theorem integrable_kernel_mul_sinh_product {ν x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun t : ℝ => kernel x t * (Real.sinh t * orderSinh ν t)) (Ioi 0) := by
  apply integrableOn_of_norm_le_weight (ν := ν) (x := x) (c := 1) hx
    (f := fun t => kernel x t * (Real.sinh t * orderSinh ν t))
    (by fun_prop [kernel, orderSinh])
  intro t ht
  simpa using norm_kernel_mul_sinh_product_le (x := x) (ν := ν) (t := t)

private theorem order_boundary_tendsto_zero {ν x : ℝ} (hx : 0 < x) :
    Tendsto (fun t : ℝ => kernel x t * orderSinh ν t) atTop (𝓝 0) := by
  apply tendsto_bessel_weight_to_zero (ν := ν) (x := x) (c := 1) hx (by norm_num)
    (f := fun t : ℝ => kernel x t * orderSinh ν t)
  intro t ht
  have h : |Real.sinh (ν * t)| ≤ Real.cosh (ν * t) := abs_sinh_le_cosh _
  have hcosh : 1 ≤ Real.cosh t ^ 2 := by nlinarith [Real.one_le_cosh t]
  have hcoshν : 0 ≤ Real.cosh (ν * t) := (Real.cosh_pos _).le
  have hmul : Real.cosh (ν * t) ≤ Real.cosh t ^ 2 * Real.cosh (ν * t) := by
    calc
      Real.cosh (ν * t) = 1 * Real.cosh (ν * t) := by ring
      _ ≤ Real.cosh t ^ 2 * Real.cosh (ν * t) :=
        mul_le_mul_of_nonneg_right hcosh hcoshν
  simp only [Real.norm_eq_abs, kernel, orderSinh, abs_mul,
    abs_of_pos (Real.exp_pos _), neg_mul]
  calc
    Real.exp (-(x * Real.cosh t)) * |Real.sinh (ν * t)| ≤
        Real.exp (-(x * Real.cosh t)) *
          (Real.cosh t ^ 2 * Real.cosh (ν * t)) := by
            apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
            exact h.trans hmul
    _ = Real.cosh t ^ 2 * integrand ν x t := by
      rw [show -(x * Real.cosh t) = -x * Real.cosh t by ring, integrand]
      ring
    _ = 1 * (Real.cosh t ^ 2 * integrand ν x t) := by ring

private theorem order_boundary_tendsto_zero_at_zero (ν x : ℝ) :
    Tendsto (fun t : ℝ => kernel x t * orderSinh ν t) (𝓝[>] 0) (𝓝 0) := by
  have hcont : ContinuousAt (fun t : ℝ => kernel x t * orderSinh ν t) 0 := by
    fun_prop [kernel, orderSinh]
  have h := hcont.tendsto.mono_left
    (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  simpa [kernel, orderSinh] using h

private theorem kernel_sinh_integration_by_parts {ν x : ℝ} (hx : 0 < x) :
    (∫ t in Ioi (0 : ℝ), kernel x t * orderSinh₁ ν t) =
      -(∫ t in Ioi (0 : ℝ), kernel₁ x t * orderSinh ν t) := by
  have h := integral_Ioi_mul_deriv_eq_deriv_mul (a := (0 : ℝ))
    (u := kernel x) (u' := kernel₁ x) (v := orderSinh ν) (v' := orderSinh₁ ν)
    (fun t ht => hasDerivAt_kernel x t)
    (fun t ht => hasDerivAt_orderSinh ν t)
    (integrable_kernel_mul_orderSinh₁ hx) (integrable_kernel₁_mul_orderSinh hx)
    (order_boundary_tendsto_zero_at_zero ν x) (order_boundary_tendsto_zero hx)
  simpa using h

/-- The adjacent-order recurrence, with an explicit factor of the positive
argument so no division-by-order case split is needed. -/
theorem order_recurrence {ν x : ℝ} (hx : 0 < x) :
    x * (value (ν + 1) x - value (ν - 1) x) = 2 * ν * value ν x := by
  have hparts := kernel_sinh_integration_by_parts (ν := ν) hx
  have hleft :
      (∫ t in Ioi (0 : ℝ), kernel x t * orderSinh₁ ν t) =
        ν * value ν x := by
    calc
      _ = ∫ t in Ioi (0 : ℝ), ν * integrand ν x t := by
        apply integral_congr_ae
        filter_upwards with t
        simp [kernel, orderSinh₁, integrand, neg_mul]
        ring
      _ = ν * value ν x := by
        rw [integral_const_mul]
        rfl

  have hright :
      -(∫ t in Ioi (0 : ℝ), kernel₁ x t * orderSinh ν t) =
        x * (∫ t in Ioi (0 : ℝ), kernel x t * (Real.sinh t * orderSinh ν t)) := by
    rw [← integral_neg]
    calc
      (∫ t in Ioi (0 : ℝ), -(kernel₁ x t * orderSinh ν t)) =
          ∫ t in Ioi (0 : ℝ),
            x * (kernel x t * (Real.sinh t * orderSinh ν t)) := by
              apply integral_congr_ae
              filter_upwards with t
              simp [kernel₁, kernel, orderSinh]
              ring
      _ = _ := by rw [integral_const_mul]
  have hmoment :
      value (ν + 1) x - value (ν - 1) x =
        2 * (∫ t in Ioi (0 : ℝ), kernel x t * (Real.sinh t * orderSinh ν t)) := by
    have hplus : Convergent (ν + 1) x := convergent_of_pos (ν := ν + 1) hx
    have hminus : Convergent (ν - 1) x := convergent_of_pos (ν := ν - 1) hx
    unfold value
    rw [← integral_sub hplus hminus]
    calc
      (∫ t in Ioi (0 : ℝ), integrand (ν + 1) x t - integrand (ν - 1) x t) =
          ∫ t in Ioi (0 : ℝ), 2 * (kernel x t * (Real.sinh t * orderSinh ν t)) := by
            apply integral_congr_ae
            filter_upwards with t
            simp only [integrand, kernel, orderSinh]
            rw [show (ν + 1) * t = ν * t + t by ring,
              show (ν - 1) * t = ν * t - t by ring,
              Real.cosh_add, Real.cosh_sub]
            ring
      _ = 2 * (∫ t in Ioi (0 : ℝ), kernel x t * (Real.sinh t * orderSinh ν t)) := by
        rw [integral_const_mul]
  have hmain : ν * value ν x =
      x * (∫ t in Ioi (0 : ℝ), kernel x t * (Real.sinh t * orderSinh ν t)) := by
    calc
      ν * value ν x = ∫ t in Ioi (0 : ℝ), kernel x t * orderSinh₁ ν t := hleft.symm
      _ = -(∫ t in Ioi (0 : ℝ), kernel₁ x t * orderSinh ν t) := hparts
      _ = x * (∫ t in Ioi (0 : ℝ), kernel x t * (Real.sinh t * orderSinh ν t)) := hright
  calc
    x * (value (ν + 1) x - value (ν - 1) x) =
        x * (2 * (∫ t in Ioi (0 : ℝ), kernel x t *
          (Real.sinh t * orderSinh ν t))) := by rw [hmoment]
    _ = 2 * (x * (∫ t in Ioi (0 : ℝ), kernel x t *
          (Real.sinh t * orderSinh ν t))) := by ring
    _ = 2 * (ν * value ν x) := by rw [hmain]
    _ = 2 * ν * value ν x := by ring

end BesselK
end GoldbachCircleToolkit
