
import Mathlib

/-!
# The modified Bessel `K` integral

Mathlib currently provides the first-kind function `Complex.besselJ`, but not
the modified second-kind function used for the Maass contribution to the
Kuznetsov formula.  This file records the standard real integral

\[
  K_ν(x) = \int_0^\infty e^{-x\cosh t}\cosh(νt)\,dt
\]

as a genuine Lebesgue integral. The elementary sign, strict positivity,
order-symmetry, and convergence facts for `x > 0` are proved here. A later
analytic file must still prove the sharper decay estimates needed by
Kuznetsov; the differential equation and adjacent-order recurrence are proved
in `BesselKOde`. These obligations are intentionally visible in the API; the
definition does not smuggle them in as axioms.
-/

public section

open MeasureTheory
open Set Filter Asymptotics
open scoped BigOperators

namespace GoldbachCircleToolkit
namespace BesselK

noncomputable def integrand (ν x t : ℝ) : ℝ :=
  Real.exp (-x * Real.cosh t) * Real.cosh (ν * t)

noncomputable def value (ν x : ℝ) : ℝ :=
  ∫ t in Set.Ioi (0 : ℝ), integrand ν x t

/-- The real integral representation for the modified Bessel function of pure
imaginary order, `K_{iτ}(x) = ∫₀^∞ exp (-x cosh t) cos (τ t) dt` for `x > 0`.
This is the specialization of the standard integral representation (DLMF
10.32.9); defining it as a real integral makes its reality explicit. -/
noncomputable def imaginaryOrderIntegrand (τ x t : ℝ) : ℝ :=
  Real.exp (-x * Real.cosh t) * Real.cos (τ * t)

/-- Real integral representation of `K_{iτ}(x)` for positive `x`. -/
noncomputable def imaginaryOrderValue (τ x : ℝ) : ℝ :=
  ∫ t in Set.Ioi (0 : ℝ), imaginaryOrderIntegrand τ x t

/-- The convergence obligation for the improper Bessel `K` integral. -/
def Convergent (ν x : ℝ) : Prop :=
  IntegrableOn (integrand ν x) (Set.Ioi (0 : ℝ))

theorem integrand_continuous (ν x : ℝ) : Continuous (integrand ν x) := by
  unfold integrand
  fun_prop

theorem integrand_hasDerivAt (ν x t : ℝ) :
    HasDerivAt (integrand ν x)
      (Real.exp (-x * Real.cosh t) * (-x * Real.sinh t) * Real.cosh (ν * t) +
        Real.exp (-x * Real.cosh t) * (Real.sinh (ν * t) * ν)) t := by
  have harg₁ : HasDerivAt (fun u : ℝ => -x * Real.cosh u) (-x * Real.sinh t) t :=
    (Real.hasDerivAt_cosh t).const_mul (-x)
  have hexp : HasDerivAt (fun u : ℝ => Real.exp (-x * Real.cosh u))
      (Real.exp (-x * Real.cosh t) * (-x * Real.sinh t)) t := by
    simpa [Function.comp_def] using (Real.hasDerivAt_exp _).comp t harg₁
  have harg₂ : HasDerivAt (fun u : ℝ => ν * u) ν t := by
    simpa using (hasDerivAt_id t).const_mul ν
  have hcosh : HasDerivAt (fun u : ℝ => Real.cosh (ν * u))
      (Real.sinh (ν * t) * ν) t := by
    simpa [Function.comp_def] using (Real.hasDerivAt_cosh (ν * t)).comp t harg₂
  have h := hexp.mul hcosh
  have hfun : ((fun u : ℝ => Real.exp (-x * Real.cosh u)) *
      (fun u : ℝ => Real.cosh (ν * u))) = integrand ν x := by
    funext u
    rfl
  rw [hfun] at h
  simpa using h

theorem integrand_intervalIntegrable (ν x a b : ℝ) :
    IntervalIntegrable (integrand ν x) volume a b := by
  exact (integrand_continuous ν x).intervalIntegrable a b

theorem cosh_le_exp_abs (z : ℝ) : Real.cosh z ≤ Real.exp |z| := by
  rw [Real.cosh_eq]
  have hz₁ : z ≤ |z| := le_abs_self z
  have hz₂ : -z ≤ |z| := neg_le_abs z
  have h₁ : Real.exp z ≤ Real.exp |z| := Real.exp_le_exp.mpr hz₁
  have h₂ : Real.exp (-z) ≤ Real.exp |z| := Real.exp_le_exp.mpr hz₂
  have hp : 0 ≤ Real.exp |z| := (Real.exp_pos _).le
  nlinarith

theorem integrand_le_exp_add_abs (ν x t : ℝ) :
    integrand ν x t ≤ Real.exp (-x * Real.cosh t + |ν * t|) := by
  unfold integrand
  calc
    Real.exp (-x * Real.cosh t) * Real.cosh (ν * t) ≤
        Real.exp (-x * Real.cosh t) * Real.exp |ν * t| :=
      mul_le_mul_of_nonneg_left (cosh_le_exp_abs (ν * t)) (Real.exp_pos _).le
    _ = Real.exp (-x * Real.cosh t + |ν * t|) := by
      rw [← Real.exp_add]

/-- The first two nonnegative terms of the power series give a quadratic lower bound for `cosh`. -/
theorem one_add_half_sq_le_cosh (t : ℝ) : 1 + t ^ 2 / 2 ≤ Real.cosh t := by
  rw [Real.cosh_eq_tsum]
  let f : ℕ → ℝ := fun n => t ^ (2 * n) / ↑(Nat.factorial (2 * n))
  have hs : Summable f := by
    exact (Real.hasSum_cosh t).summable.congr fun n => by simp [f]
  have h := hs.sum_le_tsum (Finset.range 2) (fun n hn => by
    dsimp [f]
    have hp : 0 ≤ t ^ (2 * n) := by
      rw [show 2 * n = n * 2 by omega, pow_mul]
      exact sq_nonneg _
    exact div_nonneg hp (Nat.cast_nonneg _))
  have hsum : ∑ n ∈ Finset.range 2, f n = 1 + t ^ 2 / 2 := by
    rw [Finset.sum_range_succ]
    simp [f]
  rw [← hsum]
  exact h

/-- A Gaussian majorant for the integral kernel when the argument is at least one. -/
theorem integrand_le_gaussian {ν x t : ℝ} (hx : 1 ≤ x) (ht : 0 ≤ t) :
    integrand ν x t ≤ Real.exp (-x + ν ^ 2) * Real.exp (-(1 / 4 : ℝ) * t ^ 2) := by
  have hxpos : 0 < x := by linarith
  have hcosh := one_add_half_sq_le_cosh t
  have hscale : x * (1 + t ^ 2 / 2) ≤ x * Real.cosh t :=
    mul_le_mul_of_nonneg_left hcosh hxpos.le
  have habs : |ν * t| = |ν| * t := by
    rw [abs_mul, abs_of_nonneg ht]
  have hyoung : |ν| * t ≤ (x ^ 2 / 4 * t ^ 2 + ν ^ 2) / x := by
    apply (le_div_iff₀ hxpos).2
    nlinarith [sq_nonneg (x * t - 2 * |ν|), sq_abs ν]
  have hyoung' : |ν| * t ≤ x / 4 * t ^ 2 + ν ^ 2 / x := by
    calc
      |ν| * t ≤ (x ^ 2 / 4 * t ^ 2 + ν ^ 2) / x := hyoung
      _ = x / 4 * t ^ 2 + ν ^ 2 / x := by field_simp
  have hdiv : ν ^ 2 / x ≤ ν ^ 2 := by
    apply (div_le_iff₀ hxpos).2
    nlinarith [sq_nonneg ν]
  have hexp : -x * Real.cosh t + |ν * t| ≤ -x + ν ^ 2 - (1 / 4 : ℝ) * t ^ 2 := by
    rw [habs]
    nlinarith
  calc
    integrand ν x t ≤ Real.exp (-x * Real.cosh t + |ν * t|) :=
      integrand_le_exp_add_abs ν x t
    _ ≤ Real.exp (-x + ν ^ 2 - (1 / 4 : ℝ) * t ^ 2) := Real.exp_le_exp.mpr hexp
    _ = Real.exp (-x + ν ^ 2) * Real.exp (-(1 / 4 : ℝ) * t ^ 2) := by
      rw [← Real.exp_add]
      congr 1
      ring

/-- A scale-sensitive Gaussian majorant, valid for every positive argument. -/
theorem integrand_le_gaussian_scaled {ν x t : ℝ} (hx : 0 < x) (ht : 0 ≤ t) :
    integrand ν x t ≤
      Real.exp (-x + ν ^ 2 / x) * Real.exp (-(x / 4) * t ^ 2) := by
  have hcosh := one_add_half_sq_le_cosh t
  have hscale : x * (1 + t ^ 2 / 2) ≤ x * Real.cosh t :=
    mul_le_mul_of_nonneg_left hcosh hx.le
  have habs : |ν * t| = |ν| * t := by
    rw [abs_mul, abs_of_nonneg ht]
  have hyoung : |ν| * t ≤ x / 4 * t ^ 2 + ν ^ 2 / x := by
    have hsq : 0 ≤ (x * t - 2 * |ν|) ^ 2 := sq_nonneg _
    calc
      |ν| * t ≤ (x ^ 2 / 4 * t ^ 2 + ν ^ 2) / x := by
        apply (le_div_iff₀ hx).2
        nlinarith [sq_abs ν, hsq]
      _ = x / 4 * t ^ 2 + ν ^ 2 / x := by field_simp
  have hexp : -x * Real.cosh t + |ν * t| ≤
      -x + ν ^ 2 / x - (x / 4) * t ^ 2 := by
    rw [habs]
    nlinarith
  calc
    integrand ν x t ≤ Real.exp (-x * Real.cosh t + |ν * t|) :=
      integrand_le_exp_add_abs ν x t
    _ ≤ Real.exp (-x + ν ^ 2 / x - (x / 4) * t ^ 2) := Real.exp_le_exp.mpr hexp
    _ = Real.exp (-x + ν ^ 2 / x) * Real.exp (-(x / 4) * t ^ 2) := by
      rw [← Real.exp_add]
      congr 1
      ring

/-- Multiplication by `cosh t` still leaves an integrable Gaussian majorant,
uniformly when the argument `x` is bounded below by a positive constant. -/
theorem integrand_mul_cosh_le_gaussian {ν x δ t : ℝ} (hδ : 0 < δ) (hx : δ ≤ x)
    (ht : 0 ≤ t) :
    Real.cosh t * integrand ν x t ≤
      Real.exp (-δ + (|ν| + 1) ^ 2 / δ) * Real.exp (-(δ / 4) * t ^ 2) := by
  have hcosh_t : Real.cosh t ≤ Real.exp t := by
    calc
      Real.cosh t ≤ Real.exp |t| := cosh_le_exp_abs t
      _ = Real.exp t := by rw [abs_of_nonneg ht]
  have hcosh_ν : Real.cosh (ν * t) ≤ Real.exp (|ν| * t) := by
    calc
      Real.cosh (ν * t) ≤ Real.exp |ν * t| := cosh_le_exp_abs (ν * t)
      _ = Real.exp (|ν| * t) := by rw [abs_mul, abs_of_nonneg ht]
  have hcosh_nn : 0 ≤ Real.cosh t := (Real.cosh_pos t).le
  have hprod : δ * (1 + t ^ 2 / 2) ≤ x * Real.cosh t := by
    calc
      δ * (1 + t ^ 2 / 2) ≤ δ * Real.cosh t :=
        mul_le_mul_of_nonneg_left (one_add_half_sq_le_cosh t) hδ.le
      _ ≤ x * Real.cosh t :=
        mul_le_mul_of_nonneg_right hx hcosh_nn
  have hyoung : (|ν| + 1) * t ≤ δ / 4 * t ^ 2 + (|ν| + 1) ^ 2 / δ := by
    calc
      (|ν| + 1) * t ≤ (δ ^ 2 / 4 * t ^ 2 + (|ν| + 1) ^ 2) / δ := by
        apply (le_div_iff₀ hδ).2
        nlinarith [sq_nonneg (δ * t - 2 * (|ν| + 1))]
      _ = δ / 4 * t ^ 2 + (|ν| + 1) ^ 2 / δ := by field_simp
  have hexp : -x * Real.cosh t + (|ν| + 1) * t ≤
      -δ + (|ν| + 1) ^ 2 / δ - (δ / 4) * t ^ 2 := by
    nlinarith
  calc
    Real.cosh t * integrand ν x t ≤
        Real.exp t * (Real.exp (-x * Real.cosh t) * Real.exp (|ν| * t)) := by
      unfold integrand
      calc
        Real.cosh t * (Real.exp (-x * Real.cosh t) * Real.cosh (ν * t)) ≤
            Real.exp t * (Real.exp (-x * Real.cosh t) * Real.cosh (ν * t)) :=
          mul_le_mul_of_nonneg_right hcosh_t (by positivity)
        _ ≤ Real.exp t * (Real.exp (-x * Real.cosh t) * Real.exp (|ν| * t)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hcosh_ν (Real.exp_pos _).le) (Real.exp_pos _).le
    _ = Real.exp (-x * Real.cosh t + (|ν| + 1) * t) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    _ ≤ Real.exp (-δ + (|ν| + 1) ^ 2 / δ - (δ / 4) * t ^ 2) :=
      Real.exp_le_exp.mpr hexp
    _ = Real.exp (-δ + (|ν| + 1) ^ 2 / δ) * Real.exp (-(δ / 4) * t ^ 2) := by
      rw [← Real.exp_add]
      congr 1
      ring

/-- A second factor of `cosh t` is still dominated by a Gaussian on every
positive half-line of arguments. -/
theorem integrand_mul_cosh_sq_le_gaussian {ν x δ t : ℝ} (hδ : 0 < δ) (hx : δ ≤ x)
    (ht : 0 ≤ t) :
    Real.cosh t ^ 2 * integrand ν x t ≤
      Real.exp (-δ + (|ν| + 2) ^ 2 / δ) * Real.exp (-(δ / 4) * t ^ 2) := by
  have hcosh_t : Real.cosh t ≤ Real.exp t := by
    calc
      Real.cosh t ≤ Real.exp |t| := cosh_le_exp_abs t
      _ = Real.exp t := by rw [abs_of_nonneg ht]
  have hcosh_sq : Real.cosh t ^ 2 ≤ Real.exp (2 * t) := by
    calc
      Real.cosh t ^ 2 ≤ Real.exp t ^ 2 := by gcongr
      _ = Real.exp (2 * t) := by
        rw [pow_two, ← Real.exp_add]
        congr 1
        ring
  have hcosh_ν : Real.cosh (ν * t) ≤ Real.exp (|ν| * t) := by
    calc
      Real.cosh (ν * t) ≤ Real.exp |ν * t| := cosh_le_exp_abs (ν * t)
      _ = Real.exp (|ν| * t) := by rw [abs_mul, abs_of_nonneg ht]
  have hcosh_nn : 0 ≤ Real.cosh t := (Real.cosh_pos t).le
  have hprod : δ * (1 + t ^ 2 / 2) ≤ x * Real.cosh t := by
    calc
      δ * (1 + t ^ 2 / 2) ≤ δ * Real.cosh t :=
        mul_le_mul_of_nonneg_left (one_add_half_sq_le_cosh t) hδ.le
      _ ≤ x * Real.cosh t :=
        mul_le_mul_of_nonneg_right hx hcosh_nn
  have hyoung : (|ν| + 2) * t ≤ δ / 4 * t ^ 2 + (|ν| + 2) ^ 2 / δ := by
    calc
      (|ν| + 2) * t ≤ (δ ^ 2 / 4 * t ^ 2 + (|ν| + 2) ^ 2) / δ := by
        apply (le_div_iff₀ hδ).2
        nlinarith [sq_nonneg (δ * t - 2 * (|ν| + 2))]
      _ = δ / 4 * t ^ 2 + (|ν| + 2) ^ 2 / δ := by field_simp
  have hexp : -x * Real.cosh t + (|ν| + 2) * t ≤
      -δ + (|ν| + 2) ^ 2 / δ - (δ / 4) * t ^ 2 := by
    nlinarith
  calc
    Real.cosh t ^ 2 * integrand ν x t ≤
        Real.exp (2 * t) * (Real.exp (-x * Real.cosh t) * Real.exp (|ν| * t)) := by
      unfold integrand
      calc
        Real.cosh t ^ 2 * (Real.exp (-x * Real.cosh t) * Real.cosh (ν * t)) ≤
            Real.exp (2 * t) * (Real.exp (-x * Real.cosh t) * Real.cosh (ν * t)) :=
          mul_le_mul_of_nonneg_right hcosh_sq (by positivity)
        _ ≤ Real.exp (2 * t) * (Real.exp (-x * Real.cosh t) * Real.exp (|ν| * t)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hcosh_ν (Real.exp_pos _).le) (Real.exp_pos _).le
    _ = Real.exp (-x * Real.cosh t + (|ν| + 2) * t) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    _ ≤ Real.exp (-δ + (|ν| + 2) ^ 2 / δ - (δ / 4) * t ^ 2) :=
      Real.exp_le_exp.mpr hexp
    _ = Real.exp (-δ + (|ν| + 2) ^ 2 / δ) * Real.exp (-(δ / 4) * t ^ 2) := by
      rw [← Real.exp_add]
      congr 1
      ring

/-- The finite Gaussian tail constant used in the large-argument bound for `K_ν`. -/
noncomputable def gaussianTailQuarter : ℝ :=
  ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(1 / 4 : ℝ) * t ^ 2)

theorem gaussianTailQuarter_nonneg : 0 ≤ gaussianTailQuarter := by
  unfold gaussianTailQuarter
  exact integral_nonneg (fun t => (Real.exp_pos _).le)

theorem integrable_gaussianTailQuarter :
    IntegrableOn (fun t : ℝ => Real.exp (-(1 / 4 : ℝ) * t ^ 2)) (Set.Ioi 0) := by
  exact (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 4)).integrableOn

theorem gaussianTailQuarter_eq_sqrt_pi :
    gaussianTailQuarter = Real.sqrt Real.pi := by
  rw [gaussianTailQuarter, integral_gaussian_Ioi]
  norm_num
  ring

theorem convergent_iff_integrableOn (ν x : ℝ) :
    Convergent ν x ↔ IntegrableOn (integrand ν x) (Set.Ioi (0 : ℝ)) := Iff.rfl

/-!
The improper integral converges for every real order when `x` is positive.
The tail estimate is proved from the defining exponential formula for `cosh`:
on an eventual tail, `e^t / t` dominates the fixed coefficient
`2 * (|ν| + x / 4) / x`, hence `cosh t` dominates
`((|ν| + x / 4) / x) * t`.  This leaves the integrable majorant
`exp (-(x / 4) * t)`.
-/
theorem convergent_of_pos {ν x : ℝ} (hx : 0 < x) : Convergent ν x := by
  have hb : 0 < x / 4 := by linarith
  have hratio : Tendsto (fun t : ℝ => Real.exp t / t) atTop atTop := by
    simpa using Real.tendsto_exp_div_pow_atTop 1
  have hlarge : ∀ᶠ t : ℝ in atTop,
      2 * ((|ν| + x / 4) / x) ≤ Real.exp t / t := by
    apply hratio.eventually_ge_atTop
  have hpos : ∀ᶠ t : ℝ in atTop, 0 < t := eventually_gt_atTop 0
  have hbound : ∀ᶠ t : ℝ in atTop,
      integrand ν x t ≤ Real.exp (-(x / 4) * t) := by
    filter_upwards [hlarge, hpos] with t ht htpos
    have hcosh : ((|ν| + x / 4) / x) * t ≤ Real.cosh t := by
      rw [Real.cosh_eq]
      have hexp : 2 * ((|ν| + x / 4) / x) * t ≤ Real.exp t := by
        exact (le_div_iff₀ htpos).mp ht
      have hneg : 0 ≤ Real.exp (-t) := (Real.exp_pos _).le
      have hpos_exp : 0 ≤ Real.exp t := (Real.exp_pos _).le
      nlinarith
    calc
      integrand ν x t ≤ Real.exp (-x * Real.cosh t + |ν * t|) :=
        integrand_le_exp_add_abs ν x t
      _ ≤ Real.exp (-(x / 4) * t) := by
        have habs : |ν * t| = |ν| * t := by
          rw [abs_mul, abs_of_pos htpos]
        rw [habs]
        apply Real.exp_le_exp.mpr
        have hcx : x * (((|ν| + x / 4) / x) * t) ≤ x * Real.cosh t :=
          mul_le_mul_of_nonneg_left hcosh hx.le
        have hcancel : x * ((|ν| + x / 4) / x) = |ν| + x / 4 := by
          field_simp
        rw [← mul_assoc, hcancel] at hcx
        nlinarith
  have hbig : (fun t : ℝ => integrand ν x t) =O[atTop]
      (fun t : ℝ => Real.exp (-(x / 4) * t)) := by
    exact (hbound.mono (fun t ht => by
      have hnonneg : 0 ≤ integrand ν x t := by
        unfold integrand
        positivity
      rw [Real.norm_eq_abs, abs_of_nonneg hnonneg]
      exact ht)).isBigO
  exact integrable_of_isBigO_exp_neg hb (integrand_continuous ν x).continuousOn hbig

/-- The oscillatory kernel for pure imaginary order is pointwise dominated by
the order-zero kernel. -/
theorem abs_imaginaryOrderIntegrand_le (τ x t : ℝ) :
    |imaginaryOrderIntegrand τ x t| ≤ Real.exp (-x * Real.cosh t) := by
  rw [imaginaryOrderIntegrand, abs_mul, abs_of_pos (Real.exp_pos _)]
  calc
    Real.exp (-x * Real.cosh t) * |Real.cos (τ * t)| ≤
        Real.exp (-x * Real.cosh t) * 1 :=
      mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (Real.exp_pos _).le
    _ = Real.exp (-x * Real.cosh t) := by ring

private theorem orderZeroKernel_integrable {x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun t : ℝ => Real.exp (-x * Real.cosh t)) (Set.Ioi (0 : ℝ)) := by
  have hzero : IntegrableOn (integrand 0 x) (Set.Ioi (0 : ℝ)) :=
    convergent_of_pos (ν := 0) hx
  have heq : integrand 0 x = fun t : ℝ => Real.exp (-x * Real.cosh t) := by
    funext t
    simp [integrand]
  rw [heq] at hzero
  exact hzero

/-- The pure-imaginary-order integral is absolutely integrable for `x > 0`. -/
theorem imaginaryOrder_integrable {τ x : ℝ} (hx : 0 < x) :
    IntegrableOn (imaginaryOrderIntegrand τ x) (Set.Ioi (0 : ℝ)) := by
  have hbase := orderZeroKernel_integrable hx
  refine hbase.mono' ?_ ?_
  · change AEStronglyMeasurable
      (fun t : ℝ => Real.exp (-x * Real.cosh t) * Real.cos (τ * t)) _
    fun_prop
  · filter_upwards with t
    simpa only [Real.norm_eq_abs] using abs_imaginaryOrderIntegrand_le τ x t

@[simp]
theorem imaginaryOrderValue_zero (x : ℝ) : imaginaryOrderValue 0 x = value 0 x := by
  simp [imaginaryOrderValue, imaginaryOrderIntegrand, value, integrand]

/-- Taking absolute values inside the standard pure-imaginary-order integral
gives the order-zero majorant. -/
theorem abs_imaginaryOrderValue_le_order_zero {τ x : ℝ} (hx : 0 < x) :
    |imaginaryOrderValue τ x| ≤ value 0 x := by
  have himag := imaginaryOrder_integrable (τ := τ) hx
  have hbase := orderZeroKernel_integrable hx
  calc
    |imaginaryOrderValue τ x| ≤
        ∫ t in Set.Ioi (0 : ℝ), |imaginaryOrderIntegrand τ x t| :=
      abs_integral_le_integral_abs
    _ ≤ ∫ t in Set.Ioi (0 : ℝ), Real.exp (-x * Real.cosh t) := by
      apply integral_mono_ae himag.abs hbase
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact abs_imaginaryOrderIntegrand_le τ x t
    _ = value 0 x := by
      simp [value, integrand]

/-- The pure-imaginary-order value is even in its real order parameter. -/
theorem imaginaryOrderValue_neg_order (τ x : ℝ) :
    imaginaryOrderValue (-τ) x = imaginaryOrderValue τ x := by
  simp only [imaginaryOrderValue]
  apply integral_congr_ae
  filter_upwards with t
  simp [imaginaryOrderIntegrand, Real.cos_neg]

/-- Exponential decay in `x`, up to a Gaussian integral independent of `x`. -/
theorem value_le_gaussian_tail {ν x : ℝ} (hx : 1 ≤ x) :
    value ν x ≤ Real.exp (-x + ν ^ 2) * gaussianTailQuarter := by
  let C : ℝ := Real.exp (-x + ν ^ 2)
  have hkernel : IntegrableOn (fun t : ℝ => C * Real.exp (-(1 / 4 : ℝ) * t ^ 2))
      (Set.Ioi 0) := by
    exact integrable_gaussianTailQuarter.const_mul C
  calc
    value ν x = ∫ t in Set.Ioi (0 : ℝ), integrand ν x t := rfl
    _ ≤ ∫ t in Set.Ioi (0 : ℝ), C * Real.exp (-(1 / 4 : ℝ) * t ^ 2) := by
      apply integral_mono_ae (convergent_of_pos (ν := ν) (by linarith [hx])) hkernel
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      simpa [C] using integrand_le_gaussian hx ht.le
    _ = C * gaussianTailQuarter := by
      rw [gaussianTailQuarter, integral_const_mul]
    _ = Real.exp (-x + ν ^ 2) * gaussianTailQuarter := rfl

theorem value_le_sqrt_pi_mul_exp {ν x : ℝ} (hx : 1 ≤ x) :
    value ν x ≤ Real.sqrt Real.pi * Real.exp (-x + ν ^ 2) := by
  calc
    value ν x ≤ Real.exp (-x + ν ^ 2) * gaussianTailQuarter := value_le_gaussian_tail hx
    _ = Real.sqrt Real.pi * Real.exp (-x + ν ^ 2) := by
      rw [gaussianTailQuarter_eq_sqrt_pi]
      ring

/-- A sharper fixed-order large-argument bound with the natural `x⁻¹ᐟ²`
factor. The scale in the Gaussian is retained in the integral evaluation. -/
theorem value_le_scaled_gaussian_tail {ν x : ℝ} (hx : 0 < x) :
    value ν x ≤
      Real.exp (-x + ν ^ 2 / x) * (Real.sqrt (Real.pi / (x / 4)) / 2) := by
  let C : ℝ := Real.exp (-x + ν ^ 2 / x)
  have hgauss : IntegrableOn (fun t : ℝ => Real.exp (-(x / 4) * t ^ 2))
      (Set.Ioi 0) := by
    exact (integrable_exp_neg_mul_sq (by positivity : 0 < x / 4)).integrableOn
  have hmajor : IntegrableOn
      (fun t : ℝ => C * Real.exp (-(x / 4) * t ^ 2)) (Set.Ioi 0) :=
    hgauss.const_mul C
  calc
    value ν x = ∫ t in Set.Ioi (0 : ℝ), integrand ν x t := rfl
    _ ≤ ∫ t in Set.Ioi (0 : ℝ), C * Real.exp (-(x / 4) * t ^ 2) := by
      apply integral_mono_ae (convergent_of_pos (ν := ν) hx) hmajor
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      simpa [C] using integrand_le_gaussian_scaled (ν := ν) hx ht.le
    _ = C * (∫ t in Set.Ioi (0 : ℝ), Real.exp (-(x / 4) * t ^ 2)) := by
      rw [integral_const_mul]
    _ = C * (Real.sqrt (Real.pi / (x / 4)) / 2) := by
      rw [integral_gaussian_Ioi]
    _ = Real.exp (-x + ν ^ 2 / x) * (Real.sqrt (Real.pi / (x / 4)) / 2) := rfl

/-- The oscillatory Bessel `K` integral inherits the order-zero Gaussian tail,
with its sharp `x⁻¹ᐟ²` scale, by absolute domination. -/
theorem abs_imaginaryOrderValue_le_scaled_gaussian_tail {τ x : ℝ} (hx : 0 < x) :
    |imaginaryOrderValue τ x| ≤
      Real.exp (-x) * (Real.sqrt (Real.pi / (x / 4)) / 2) := by
  calc
    |imaginaryOrderValue τ x| ≤ value 0 x := abs_imaginaryOrderValue_le_order_zero hx
    _ ≤ Real.exp (-x) * (Real.sqrt (Real.pi / (x / 4)) / 2) := by
      simpa using (value_le_scaled_gaussian_tail (ν := 0) hx)

theorem integrand_nonneg (ν x t : ℝ) : 0 ≤ integrand ν x t := by
  unfold integrand
  positivity

theorem convergent_of_majorant {ν x : ℝ} {g : ℝ → ℝ}
    (hg : IntegrableOn g (Set.Ioi (0 : ℝ)))
    (hmajorant : ∀ᵐ t ∂(volume.restrict (Set.Ioi (0 : ℝ))),
      integrand ν x t ≤ g t) :
    Convergent ν x := by
  exact hg.mono_nonneg (integrand_continuous ν x).aestronglyMeasurable
    (Filter.Eventually.of_forall (fun t ↦ integrand_nonneg ν x t)) hmajorant

theorem nonneg (ν x : ℝ) : 0 ≤ value ν x := by
  unfold value
  exact integral_nonneg (fun t ↦ integrand_nonneg ν x t)

/-- The defining integral is strictly positive at every positive argument. -/
theorem value_pos_of_pos {ν x : ℝ} (hx : 0 < x) : 0 < value ν x := by
  have hlocal : 0 < ∫ t in (1 : ℝ)..2, integrand ν x t := by
    apply intervalIntegral.integral_pos (by norm_num)
      (integrand_continuous ν x).continuousOn
      (fun t ht ↦ integrand_nonneg ν x t)
    refine ⟨1, ⟨by norm_num, by norm_num⟩, ?_⟩
    unfold integrand
    positivity
  have hlocal' : 0 < ∫ t in Set.Ioc (1 : ℝ) 2, integrand ν x t := by
    rw [← intervalIntegral.integral_of_le (μ := volume) (by norm_num : (1 : ℝ) ≤ 2)]
    exact hlocal
  have hsubset : Set.Ioc (1 : ℝ) 2 ≤ᵐ[volume] Set.Ioi (0 : ℝ) :=
    Filter.Eventually.of_forall fun t ht ↦ Set.mem_Ioi.mpr (by linarith [ht.1])
  have hnonneg : 0 ≤ᵐ[volume.restrict (Set.Ioi (0 : ℝ))] (integrand ν x) :=
    Filter.Eventually.of_forall fun t ↦ integrand_nonneg ν x t
  have hmono : (∫ t in Set.Ioc (1 : ℝ) 2, integrand ν x t) ≤ value ν x := by
    unfold value
    exact setIntegral_mono_set (convergent_of_pos hx) hnonneg hsubset
  exact lt_of_lt_of_le hlocal' hmono

theorem antitone_in_x {ν x y : ℝ} (hxy : x ≤ y)
    (hx : Convergent ν x) (hy : Convergent ν y) :
    value ν y ≤ value ν x := by
  unfold value at *
  apply integral_mono_ae hy hx
  filter_upwards with t
  unfold integrand
  apply mul_le_mul_of_nonneg_right _ (Real.cosh_pos _).le
  exact Real.exp_le_exp.mpr (by
    have ht : 0 ≤ Real.cosh t := (Real.cosh_pos t).le
    nlinarith)

theorem monotone_in_abs_order {ν μ x : ℝ} (hνμ : |ν| ≤ |μ|)
    (hν : Convergent ν x) (hμ : Convergent μ x) : value ν x ≤ value μ x := by
  unfold value
  apply integral_mono_ae hν hμ
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  unfold integrand
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  apply (Real.cosh_le_cosh).2
  have ht_nonneg : 0 ≤ t := le_of_lt (Set.mem_Ioi.mp ht)
  simpa [abs_mul, abs_of_nonneg ht_nonneg] using
    mul_le_mul_of_nonneg_right hνμ ht_nonneg

theorem value_antitone_in_x_of_pos {ν x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    value ν y ≤ value ν x :=
  antitone_in_x hxy (convergent_of_pos hx)
    (convergent_of_pos (lt_of_lt_of_le hx hxy))

theorem monotone_in_abs_order_of_pos {ν μ x : ℝ} (hνμ : |ν| ≤ |μ|) (hx : 0 < x) :
    value ν x ≤ value μ x :=
  monotone_in_abs_order hνμ (convergent_of_pos hx) (convergent_of_pos hx)

theorem integrand_neg_order (ν x t : ℝ) :
    integrand (-ν) x t = integrand ν x t := by
  unfold integrand
  simp only [neg_mul, Real.cosh_neg]

theorem even_order (ν x : ℝ) : value (-ν) x = value ν x := by
  unfold value
  apply integral_congr_ae
  filter_upwards with t
  exact integrand_neg_order ν x t

end BesselK
end GoldbachCircleToolkit
