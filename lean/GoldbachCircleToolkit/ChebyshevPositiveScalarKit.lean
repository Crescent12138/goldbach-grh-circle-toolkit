/-
Copyright (c) 2026 Flatseafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GoldbachCircleToolkit.ChebyshevOperatorKit

/-!
# Chebyshev Positive-Part Scalar Approximation Kit

Formalizes:
1. Finite and infinite tail sums `∑_{i=0}^{∞} 1 / (4(d+i+1)^2 - 1) = 1 / (2(2d+1))`.
2. Reuses `GoldbachCircleToolkit.ChebyshevOperator.abs_chebyshevT_eval_le_one` from `ChebyshevOperatorKit` to prove
   absolute summability and uniform truncation error for the defining series.
3. Full Fourier identification of `|cos θ|` on `AddCircle (2 * π)`:
   computes `fourierCoeff` for all `n : ℤ`, proves `Summable (fourierCoeff f)`
   and `∑' n : ℤ, ‖fourierCoeff f n‖ = 4 / π`, and invokes
   `has_pointwise_sum_fourier_series_of_summable` to prove
   `|cos θ| = 2 / π + (4 / π) * ∑' i, (-1)^i / (4(i+1)^2 - 1) * cos(2(i+1)θ)`.
4. Full unconditional scalar positive-part approximation:
   `max y 0 = y / 2 + 1 / π + (2 / π) * ∑' i, (-1)^i / (4(i+1)^2 - 1) * T_{2(i+1)}(y)`,
   uniform truncation `|max y 0 - q d y| ≤ 1 / (π * (2d + 1))` for `|y| ≤ 1`,
   exactness at `y = 0`, scaled approximation on `|x| ≤ R`, and stability weight budget.
-/

noncomputable section
open scoped BigOperators Topology
open Filter Set MeasureTheory

namespace GoldbachCircleToolkit.ChebyshevPositiveScalar

section TailAndSeries

/-- Telescoping finite tail sum for `1 / (4(d+i+1)^2 - 1)`. -/
theorem finiteTail (d n : ℕ) :
    (∑ i ∈ Finset.range n, (1 : ℝ) / (4 * ((d : ℝ) + (i : ℝ) + 1) ^ 2 - 1)) =
      (1 / 2 : ℝ) * (1 / (2 * (d : ℝ) + 1) - 1 / (2 * ((d : ℝ) + (n : ℝ)) + 1)) := by
  have key : ∀ i : ℕ,
      (1 : ℝ) / (4 * ((d : ℝ) + (i : ℝ) + 1) ^ 2 - 1) =
        (1 / 2 : ℝ) * (1 / (2 * ((d : ℝ) + (i : ℝ)) + 1) -
          1 / (2 * ((d : ℝ) + ((i : ℝ) + 1)) + 1)) := by
    intro i
    have h1 : (2 * ((d : ℝ) + (i : ℝ)) + 1) ≠ 0 := by positivity
    have h2 : (2 * ((d : ℝ) + ((i : ℝ) + 1)) + 1) ≠ 0 := by positivity
    have h3 : 4 * ((d : ℝ) + (i : ℝ) + 1) ^ 2 - 1 ≠ 0 := by
      have hd : (0 : ℝ) ≤ (d : ℝ) := by positivity
      have hi : (0 : ℝ) ≤ (i : ℝ) := by positivity
      have ht : (1 : ℝ) ≤ (d : ℝ) + (i : ℝ) + 1 := by linarith
      nlinarith
    field_simp [h1, h2, h3]
    ring
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, key n, Nat.cast_succ]
    ring

/-- Index `i=0` corresponds to `k=1`; shifted index `d+i` corresponds to `k=d+i+1`. -/
def tailCoeff (d i : ℕ) : ℝ :=
  1 / (4 * ((d : ℝ) + (i : ℝ) + 1) ^ 2 - 1)

theorem denom_pos (d i : ℕ) : 0 < 4 * ((d : ℝ) + (i : ℝ) + 1) ^ 2 - 1 := by
  have hd : (0 : ℝ) ≤ (d : ℝ) := by positivity
  have hi : (0 : ℝ) ≤ (i : ℝ) := by positivity
  nlinarith [sq_nonneg ((d : ℝ) + (i : ℝ))]

theorem tailCoeff_nonneg (d i : ℕ) : 0 ≤ tailCoeff d i :=
  div_nonneg (by norm_num) (denom_pos d i).le

theorem tailCoeff_partial (d n : ℕ) :
    (∑ i ∈ Finset.range n, tailCoeff d i) =
      (1 / 2 : ℝ) * (1 / (2 * (d : ℝ) + 1) - 1 / (2 * ((d : ℝ) + (n : ℝ)) + 1)) :=
  finiteTail d n

theorem tailCoeff_summable (d : ℕ) : Summable (tailCoeff d) := by
  apply summable_of_sum_range_le (tailCoeff_nonneg d) (c := 1 / (2 * (2 * (d : ℝ) + 1)))
  intro n
  rw [tailCoeff_partial]
  have h : 0 ≤ (1 : ℝ) / (2 * ((d : ℝ) + (n : ℝ)) + 1) := by positivity
  calc
    _ ≤ (1 / 2 : ℝ) * (1 / (2 * (d : ℝ) + 1)) := by linarith
    _ = _ := by field_simp

theorem reciprocal_tendsto (d : ℕ) :
    Tendsto (fun n : ℕ => 1 / (2 * ((d : ℝ) + (n : ℝ)) + 1)) atTop (𝓝 0) := by
  have h := (tendsto_mul_add_inv_atTop_nhds_zero 2 (2 * (d : ℝ) + 1)
    (by norm_num)).comp (show Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop from
      tendsto_natCast_atTop_atTop)
  refine h.congr (fun n => ?_)
  simp only [Function.comp_apply, one_div]
  congr 1
  ring

theorem tailCoeff_hasSum (d : ℕ) :
    HasSum (tailCoeff d) (1 / (2 * (2 * (d : ℝ) + 1))) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (tailCoeff_nonneg d)]
  simp_rw [tailCoeff_partial]
  have h : Tendsto (fun n : ℕ =>
      (1 / 2 : ℝ) * (1 / (2 * (d : ℝ) + 1) - 1 / (2 * ((d : ℝ) + (n : ℝ)) + 1))) atTop
      (𝓝 ((1 / 2 : ℝ) * (1 / (2 * (d : ℝ) + 1) - 0))) :=
    tendsto_const_nhds.mul (tendsto_const_nhds.sub (reciprocal_tendsto d))
  convert h using 2
  field_simp
  ring

theorem tailCoeff_tsum (d : ℕ) :
    (∑' i, tailCoeff d i) = 1 / (2 * (2 * (d : ℝ) + 1)) :=
  (tailCoeff_hasSum d).tsum_eq

/-- Standard Mathlib first-kind Chebyshev polynomial evaluated at a real number. -/
def cheb (n : ℕ) (y : ℝ) : ℝ := (Polynomial.Chebyshev.T ℝ (n : ℤ)).eval y

theorem cheb_cos (n : ℕ) (θ : ℝ) : cheb n (Real.cos θ) = Real.cos ((n : ℝ) * θ) := by
  unfold cheb
  rw [Polynomial.Chebyshev.T_real_cos]
  push_cast
  rfl

theorem cheb_abs_le_one (n : ℕ) (y : ℝ) (hy : |y| ≤ 1) : |cheb n y| ≤ 1 :=
  GoldbachCircleToolkit.ChebyshevOperator.abs_chebyshevT_eval_le_one (n : ℤ) hy

theorem cheb_even_zero (i : ℕ) : cheb (2 * (i + 1)) 0 = (-1 : ℝ) ^ (i + 1) := by
  rw [← Real.cos_pi_div_two, cheb_cos]
  rw [show ((2 * (i + 1) : ℕ) : ℝ) * (Real.pi / 2) =
      ((i + 1 : ℕ) : ℝ) * Real.pi by push_cast; ring]
  exact Real.cos_nat_mul_pi (i + 1)

/-- The coefficient for `T_{2(i+1)}` before multiplication by `2 / π`. -/
def posTerm (i : ℕ) (y : ℝ) : ℝ :=
  (-1 : ℝ) ^ i * tailCoeff 0 i * cheb (2 * (i + 1)) y

theorem shifted_term_bound (d i : ℕ) (y : ℝ) (hy : |y| ≤ 1) :
    ‖posTerm (i + d) y‖ ≤ tailCoeff d i := by
  have hc : tailCoeff 0 (i + d) = tailCoeff d i := by
    unfold tailCoeff
    push_cast
    congr 1
    ring
  rw [Real.norm_eq_abs, posTerm, hc, abs_mul, abs_mul, abs_pow, abs_neg, abs_one,
    one_pow, one_mul, abs_of_nonneg (tailCoeff_nonneg d i)]
  simpa using mul_le_mul_of_nonneg_left (cheb_abs_le_one (2 * (i + d + 1)) y hy)
    (tailCoeff_nonneg d i)

theorem summable_shifted_term (d : ℕ) (y : ℝ) (hy : |y| ≤ 1) :
    Summable (fun i : ℕ => posTerm (i + d) y) :=
  (tailCoeff_summable d).of_norm_bounded (fun i => shifted_term_bound d i y hy)

theorem shifted_term_tsum_bound (d : ℕ) (y : ℝ) (hy : |y| ≤ 1) :
    |∑' i : ℕ, posTerm (i + d) y| ≤ 1 / (2 * (2 * (d : ℝ) + 1)) := by
  rw [← Real.norm_eq_abs]
  exact tsum_of_norm_bounded (tailCoeff_hasSum d) (fun i => shifted_term_bound d i y hy)

/-- The direct positive-part polynomial `q_d(y)` on `[-1, 1]`. -/
def qPos (d : ℕ) (y : ℝ) : ℝ :=
  y / 2 + 1 / Real.pi + (2 / Real.pi) * ∑ i ∈ Finset.range d, posTerm i y

/-- Scaled direct positive-part polynomial `q_{d,R}(x) = R * q_d(x / R)`. -/
def qPosScaled (d : ℕ) (R x : ℝ) : ℝ := R * qPos d (x / R)

/-- Defining infinite series limit. -/
def posSeriesLimit (y : ℝ) : ℝ :=
  y / 2 + 1 / Real.pi + (2 / Real.pi) * ∑' i : ℕ, posTerm i y

theorem seriesLimit_truncation (d : ℕ) (y : ℝ) (hy : |y| ≤ 1) :
    |posSeriesLimit y - qPos d y| ≤ 1 / (Real.pi * (2 * (d : ℝ) + 1)) := by
  have hs : Summable (fun i => posTerm i y) := by
    simpa using summable_shifted_term 0 y hy
  have hsplit := Summable.sum_add_tsum_nat_add d hs
  have hdiff : posSeriesLimit y - qPos d y =
      (2 / Real.pi) * ∑' i : ℕ, posTerm (i + d) y := by
    unfold posSeriesLimit qPos
    rw [← hsplit]
    ring
  rw [hdiff, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (2 / Real.pi : ℝ))]
  calc
    _ ≤ (2 / Real.pi) * (1 / (2 * (2 * (d : ℝ) + 1))) :=
      mul_le_mul_of_nonneg_left (shifted_term_tsum_bound d y hy) (by positivity)
    _ = _ := by field_simp

theorem posTerm_at_zero (i : ℕ) : posTerm i 0 = -tailCoeff 0 i := by
  rw [posTerm, cheb_even_zero, pow_succ]
  have h : (-1 : ℝ) ^ i * (-1 : ℝ) ^ i = 1 := by
    rw [← mul_pow]
    norm_num
  calc
    _ = ((-1 : ℝ) ^ i * (-1 : ℝ) ^ i) * (-tailCoeff 0 i) := by ring
    _ = _ := by rw [h, one_mul]

theorem qPos_at_zero (d : ℕ) : qPos d 0 = 1 / (Real.pi * (2 * (d : ℝ) + 1)) := by
  have hsum : (∑ i ∈ Finset.range d, posTerm i 0) = -(∑ i ∈ Finset.range d, tailCoeff 0 i) := by
    simp_rw [posTerm_at_zero, Finset.sum_neg_distrib]
  rw [qPos, hsum, tailCoeff_partial]
  simp only [Nat.cast_zero, zero_div, zero_add, mul_zero, div_one]
  field_simp [Real.pi_ne_zero]
  ring

theorem qPos_at_zero_error (d : ℕ) :
    |max (0 : ℝ) 0 - qPos d 0| = 1 / (Real.pi * (2 * (d : ℝ) + 1)) := by
  rw [max_self, qPos_at_zero, zero_sub, abs_neg, abs_of_nonneg (by positivity)]

theorem qPos_regression_zero (y : ℝ) : qPos 0 y = y / 2 + 1 / Real.pi := by simp [qPos]

theorem qPos_regression_one (y : ℝ) :
    qPos 1 y = y / 2 + 1 / Real.pi + (2 / (3 * Real.pi)) * (2 * y ^ 2 - 1) := by
  simp [qPos, posTerm, tailCoeff, cheb, Polynomial.Chebyshev.T_two]
  ring

theorem stability_weight_sum (d : ℕ) :
    (∑ i ∈ Finset.range d, 4 * ((i : ℝ) + 1) ^ 2 * tailCoeff 0 i) =
      (d : ℝ) + 1 / 2 - 1 / (2 * (2 * (d : ℝ) + 1)) := by
  have hterm (i : ℕ) : 4 * ((i : ℝ) + 1) ^ 2 * tailCoeff 0 i = 1 + tailCoeff 0 i := by
    unfold tailCoeff
    simp only [Nat.cast_zero, zero_add]
    have h := denom_pos 0 i
    simp only [Nat.cast_zero, zero_add] at h
    field_simp [h.ne']
    ring
  simp_rw [hterm, Finset.sum_add_distrib]
  rw [tailCoeff_partial]
  simp
  ring

theorem stability_weight_le (d : ℕ) :
    (∑ i ∈ Finset.range d, 4 * ((i : ℝ) + 1) ^ 2 * tailCoeff 0 i) ≤ 4 * (d : ℝ) / 3 := by
  calc
    _ ≤ ∑ _i ∈ Finset.range d, (4 / 3 : ℝ) := by
      apply Finset.sum_le_sum
      intro i _
      unfold tailCoeff
      simp only [Nat.cast_zero, zero_add, mul_one_div]
      have hp := denom_pos 0 i
      simp only [Nat.cast_zero, zero_add] at hp
      apply (div_le_iff₀ hp).2
      have hi' : (0 : ℝ) ≤ (i : ℝ) := by positivity
      nlinarith [sq_nonneg (i : ℝ)]
    _ = _ := by simp; ring

private theorem integral_cos_freq (c a b : ℝ) (hc : c ≠ 0) :
    (∫ t in a..b, Real.cos (c * t)) = (Real.sin (c * b) - Real.sin (c * a)) / c := by
  have h (t : ℝ) : HasDerivAt (fun u : ℝ => Real.sin (c * u) / c) (Real.cos (c * t)) t := by
    have hlin : HasDerivAt (fun u : ℝ => c * u) c t := by
      simpa using (hasDerivAt_id t).const_mul c
    have hd := ((Real.hasDerivAt_sin (c * t)).comp t hlin).div_const c
    have he : Real.cos (c * t) * c / c = Real.cos (c * t) := by field_simp [hc]
    rw [he] at hd
    exact hd
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => h t)
    ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable a b)]
  ring

theorem halfPeriod_cos_product (i : ℕ) :
    (∫ θ in (0 : ℝ)..Real.pi / 2, Real.cos θ * Real.cos (2 * ((i : ℝ) + 1) * θ)) =
      (-1 : ℝ) ^ i * tailCoeff 0 i := by
  let a : ℝ := 2 * (i : ℝ) + 1
  let b : ℝ := 2 * (i : ℝ) + 3
  have ha : 0 < a := by dsimp [a]; positivity
  have hb : 0 < b := by dsimp [b]; positivity
  have hprod (θ : ℝ) : Real.cos θ * Real.cos (2 * ((i : ℝ) + 1) * θ) =
      (1 / 2 : ℝ) * (Real.cos (a * θ) + Real.cos (b * θ)) := by
    dsimp [a, b]
    rw [show (2 * (i : ℝ) + 1) * θ = 2 * ((i : ℝ) + 1) * θ - θ by ring,
      show (2 * (i : ℝ) + 3) * θ = 2 * ((i : ℝ) + 1) * θ + θ by ring,
      Real.cos_sub, Real.cos_add]
    ring
  simp_rw [hprod]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add
      (f := fun t : ℝ => Real.cos (a * t)) (g := fun t : ℝ => Real.cos (b * t))
      ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _)
      ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _),
    integral_cos_freq a _ _ ha.ne', integral_cos_freq b _ _ hb.ne']
  have hsa : Real.sin (a * (Real.pi / 2)) = (-1 : ℝ) ^ i := by
    rw [show a * (Real.pi / 2) = Real.pi / 2 + (i : ℝ) * Real.pi by dsimp [a]; ring,
      Real.sin_add_nat_mul_pi, Real.sin_pi_div_two, mul_one]
  have hsb : Real.sin (b * (Real.pi / 2)) = (-1 : ℝ) ^ (i + 1) := by
    rw [show b * (Real.pi / 2) = Real.pi / 2 + ((i + 1 : ℕ) : ℝ) * Real.pi by
        dsimp [b]; push_cast; ring,
      Real.sin_add_nat_mul_pi, Real.sin_pi_div_two, mul_one]
  rw [hsa, hsb, pow_succ]
  simp only [mul_zero, Real.sin_zero, sub_zero, tailCoeff, Nat.cast_zero, zero_add]
  have hp := denom_pos 0 i
  simp only [Nat.cast_zero, zero_add] at hp
  dsimp [a, b] at ha hb ⊢
  field_simp [ha.ne', hb.ne', hp.ne']
  ring

end TailAndSeries

section FourierIdentification

instance instFactTwoPiPos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

private def absCosFun (θ : ℝ) : ℂ := (|Real.cos θ| : ℝ)

private theorem absCosFun_periodic : Function.Periodic absCosFun (2 * Real.pi) := by
  intro θ
  simp [absCosFun, Real.cos_add_two_pi]

/-- Continuous `2π`-periodic function `|cos θ|` on `AddCircle (2 * π)`. -/
def absCosPeriodic : C(AddCircle (2 * Real.pi), ℂ) where
  toFun := absCosFun_periodic.lift
  continuous_toFun :=
    continuous_coinduced_dom.mpr (Complex.continuous_ofReal.comp Real.continuous_cos.abs)

@[simp] theorem absCosPeriodic_coe (θ : ℝ) :
    absCosPeriodic (θ : AddCircle (2 * Real.pi)) = ((|Real.cos θ| : ℝ) : ℂ) :=
  rfl

private theorem fourierCoeff_absCos_eq_real (n : ℤ) :
    fourierCoeff absCosPeriodic n =
      (((1 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi, |Real.cos θ| * Real.cos ((n : ℝ) * θ) : ℝ) : ℂ) := by
  rw [fourierCoeff_eq_intervalIntegral absCosPeriodic n (-Real.pi)]
  rw [show -Real.pi + 2 * Real.pi = Real.pi by ring]
  have hf : ∀ θ : ℝ,
      fourier (-n) (θ : AddCircle (2 * Real.pi)) • absCosPeriodic (θ : AddCircle (2 * Real.pi)) =
        ((|Real.cos θ| : ℝ) : ℂ) * Complex.exp (-Complex.I * (n : ℂ) * (θ : ℂ)) := by
    intro θ
    rw [absCosPeriodic_coe, fourier_coe_apply, smul_eq_mul, mul_comm]
    congr 2
    have h2pi : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
    push_cast
    field_simp [h2pi]
  simp_rw [hf]
  have hcont_neg : Continuous (fun θ : ℝ => ((|Real.cos θ| : ℝ) : ℂ) * Complex.exp (-Complex.I * (n : ℂ) * (θ : ℂ))) :=
    (Complex.continuous_ofReal.comp Real.continuous_cos.abs).mul
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))
  have hcont_pos : Continuous (fun θ : ℝ => ((|Real.cos θ| : ℝ) : ℂ) * Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ))) :=
    (Complex.continuous_ofReal.comp Real.continuous_cos.abs).mul
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hcont_neg.intervalIntegrable (-Real.pi) 0)
    (hcont_neg.intervalIntegrable 0 Real.pi)]
  have hneg :
      (∫ θ in (-Real.pi)..0, ((|Real.cos θ| : ℝ) : ℂ) * Complex.exp (-Complex.I * (n : ℂ) * (θ : ℂ))) =
      ∫ θ in (0 : ℝ)..Real.pi, ((|Real.cos θ| : ℝ) : ℂ) * Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ)) := by
    rw [show (-Real.pi : ℝ) = -Real.pi from rfl, show (0 : ℝ) = -0 from neg_zero.symm]
    rw [← intervalIntegral.integral_comp_neg (a := 0) (b := Real.pi)
      (fun θ : ℝ => ((|Real.cos θ| : ℝ) : ℂ) * Complex.exp (-Complex.I * (n : ℂ) * (θ : ℂ)))]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    simp [Real.cos_neg]
  rw [hneg, add_comm]
  have hint_add :
      (∫ θ in (0 : ℝ)..Real.pi, ((|Real.cos θ| : ℝ) : ℂ) * Complex.exp (-Complex.I * (n : ℂ) * (θ : ℂ))) +
        (∫ θ in (0 : ℝ)..Real.pi, ((|Real.cos θ| : ℝ) : ℂ) * Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ))) =
      ∫ θ in (0 : ℝ)..Real.pi, ((2 : ℝ) * (|Real.cos θ| * Real.cos ((n : ℝ) * θ)) : ℂ) := by
    rw [← intervalIntegral.integral_add
      (hcont_neg.intervalIntegrable 0 Real.pi) (hcont_pos.intervalIntegrable 0 Real.pi)]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    have hexp : Complex.exp (-Complex.I * (n : ℂ) * (θ : ℂ)) +
        Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ)) =
        2 * Complex.cos ((n : ℂ) * (θ : ℂ)) := by
      rw [Complex.cos]
      ring_nf
    rw [← mul_add, hexp, show (n : ℂ) * (θ : ℂ) = (((n : ℝ) * θ : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_cos]
    push_cast
    ring
  rw [hint_add]
  simp_rw [← Complex.ofReal_mul]
  rw [intervalIntegral.integral_ofReal, intervalIntegral.integral_const_mul,
    Complex.real_smul]
  push_cast
  have h2pi : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
  field_simp [h2pi]


private theorem half_period_fold (n : ℤ) :
    (∫ θ in (0 : ℝ)..Real.pi, |Real.cos θ| * Real.cos ((n : ℝ) * θ)) =
      (1 + (-1 : ℝ) ^ n) * ∫ θ in (0 : ℝ)..Real.pi / 2, Real.cos θ * Real.cos ((n : ℝ) * θ) := by
  have hcont : Continuous (fun θ : ℝ => |Real.cos θ| * Real.cos ((n : ℝ) * θ)) :=
    Real.continuous_cos.abs.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable 0 (Real.pi / 2))
    (hcont.intervalIntegrable (Real.pi / 2) Real.pi)]
  have hleft :
      (∫ θ in (0 : ℝ)..Real.pi / 2, |Real.cos θ| * Real.cos ((n : ℝ) * θ)) =
      ∫ θ in (0 : ℝ)..Real.pi / 2, Real.cos θ * Real.cos ((n : ℝ) * θ) := by
    refine intervalIntegral.integral_congr fun θ hθ => ?_
    rw [Set.uIcc_of_le (by positivity)] at hθ
    rw [abs_of_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos, hθ.1], hθ.2⟩)]
  have hright :
      (∫ θ in Real.pi / 2..Real.pi, |Real.cos θ| * Real.cos ((n : ℝ) * θ)) =
      (-1 : ℝ) ^ n * ∫ θ in (0 : ℝ)..Real.pi / 2, Real.cos θ * Real.cos ((n : ℝ) * θ) := by
    have hcomp := intervalIntegral.integral_comp_sub_left
      (a := 0) (b := Real.pi / 2) (fun θ : ℝ => |Real.cos θ| * Real.cos ((n : ℝ) * θ)) Real.pi
    rw [sub_zero, show Real.pi - Real.pi / 2 = Real.pi / 2 by ring] at hcomp
    rw [← hcomp, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ hθ => ?_
    rw [Set.uIcc_of_le (by positivity)] at hθ
    rw [Real.cos_pi_sub, abs_neg,
      abs_of_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos, hθ.1], hθ.2⟩)]
    have hcos_n : Real.cos ((n : ℝ) * (Real.pi - θ)) = (-1 : ℝ) ^ n * Real.cos ((n : ℝ) * θ) := by
      rw [mul_sub, Real.cos_sub, Real.cos_int_mul_pi, Real.sin_int_mul_pi, zero_mul, add_zero]
    rw [hcos_n]
    ring
  rw [hleft, hright]
  ring

theorem fourierCoeff_absCos_zero :
    fourierCoeff absCosPeriodic 0 = ((2 / Real.pi : ℝ) : ℂ) := by
  rw [fourierCoeff_absCos_eq_real, half_period_fold]
  simp only [Int.cast_zero, zpow_zero, zero_mul, Real.cos_zero, mul_one]
  have hint : (∫ θ in (0 : ℝ)..Real.pi / 2, Real.cos θ) = 1 := by
    rw [integral_cos, Real.sin_pi_div_two, Real.sin_zero, sub_zero]
  rw [hint]
  push_cast
  ring

theorem fourierCoeff_absCos_odd (n : ℤ) (hn : ¬ Even n) :
    fourierCoeff absCosPeriodic n = 0 := by
  rw [fourierCoeff_absCos_eq_real, half_period_fold]
  have h1 : (-1 : ℝ) ^ n = -1 := Odd.neg_one_zpow (Int.not_even_iff_odd.mp hn)
  rw [h1]
  simp

theorem fourierCoeff_absCos_two_mul_succ (i : ℕ) :
    fourierCoeff absCosPeriodic (2 * ((i + 1 : ℕ) : ℤ)) =
      (((2 / Real.pi) * ((-1 : ℝ) ^ i * tailCoeff 0 i) : ℝ) : ℂ) := by
  rw [fourierCoeff_absCos_eq_real, half_period_fold]
  have hev : Even (2 * ((i + 1 : ℕ) : ℤ)) := ⟨((i + 1 : ℕ) : ℤ), by ring⟩
  rw [hev.neg_one_zpow]
  have hcast : (((2 * ((i + 1 : ℕ) : ℤ) : ℤ) : ℝ)) = 2 * ((i : ℝ) + 1) := by push_cast; ring
  rw [hcast, halfPeriod_cos_product i]
  push_cast
  ring

theorem fourierCoeff_absCos_neg_two_mul_succ (i : ℕ) :
    fourierCoeff absCosPeriodic (-(2 * ((i + 1 : ℕ) : ℤ))) =
      (((2 / Real.pi) * ((-1 : ℝ) ^ i * tailCoeff 0 i) : ℝ) : ℂ) := by
  rw [fourierCoeff_absCos_eq_real, half_period_fold]
  have hev : Even (-(2 * ((i + 1 : ℕ) : ℤ))) := ⟨-((i + 1 : ℕ) : ℤ), by ring⟩
  rw [hev.neg_one_zpow]
  have hcast : (((-(2 * ((i + 1 : ℕ) : ℤ)) : ℤ) : ℝ)) = -(2 * ((i : ℝ) + 1)) := by
    push_cast; ring
  rw [hcast]
  have hcos_neg : ∀ θ : ℝ, Real.cos (-(2 * ((i : ℝ) + 1)) * θ) = Real.cos (2 * ((i : ℝ) + 1) * θ) := by
    intro θ
    rw [neg_mul, Real.cos_neg]
  simp_rw [hcos_neg]
  rw [halfPeriod_cos_product i]
  push_cast
  ring

private theorem sum_range_norm_le_even_cover (g : ℤ → ℂ)
    (hodd : ∀ n : ℤ, ¬ Even n → g n = 0) (N : ℕ) :
    (∑ n ∈ Finset.range N, ‖g (n : ℤ)‖) ≤
      ‖g 0‖ + ∑ i ∈ Finset.range N, ‖g (2 * ((i + 1 : ℕ) : ℤ))‖ := by
  have hodd_nat : ∀ k : ℕ, ‖g ((2 * k + 1 : ℕ) : ℤ)‖ = 0 := by
    intro k
    have hne : ¬ Even ((2 * k + 1 : ℕ) : ℤ) := by intro ⟨t, ht⟩; omega
    rw [hodd _ hne, norm_zero]
  have heq : ∀ k : ℕ,
      (∑ n ∈ Finset.range (2 * k + 1), ‖g (n : ℤ)‖) =
        ‖g 0‖ + ∑ i ∈ Finset.range k, ‖g (2 * ((i + 1 : ℕ) : ℤ))‖ := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 1 + 1 by ring,
        Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ]
      rw [hodd_nat k, add_zero]
      have h2k2 : ((2 * k + 1 + 1 : ℕ) : ℤ) = 2 * ((k + 1 : ℕ) : ℤ) := by omega
      rw [h2k2]
      ring
  calc (∑ n ∈ Finset.range N, ‖g (n : ℤ)‖)
      ≤ ∑ n ∈ Finset.range (2 * N + 1), ‖g (n : ℤ)‖ :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) (fun _ _ _ => norm_nonneg _)
    _ = ‖g 0‖ + ∑ i ∈ Finset.range N, ‖g (2 * ((i + 1 : ℕ) : ℤ))‖ := heq N

theorem fourierCoeff_absCos_summable : Summable (fourierCoeff absCosPeriodic) := by
  rw [summable_int_iff_summable_nat_and_neg]
  constructor
  · refine Summable.of_norm ?_
    refine summable_of_sum_range_le (fun _ => norm_nonneg _)
      (c := 2 / Real.pi + (2 / Real.pi) * (1 / 2)) fun N => ?_
    have hcov := sum_range_norm_le_even_cover (fourierCoeff absCosPeriodic)
      fourierCoeff_absCos_odd N
    refine hcov.trans ?_
    rw [fourierCoeff_absCos_zero, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by positivity : 0 ≤ 2 / Real.pi)]
    gcongr
    have hsum : (∑ i ∈ Finset.range N, ‖fourierCoeff absCosPeriodic (2 * ((i + 1 : ℕ) : ℤ))‖) =
        (2 / Real.pi) * ∑ i ∈ Finset.range N, tailCoeff 0 i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [fourierCoeff_absCos_two_mul_succ, Complex.norm_real, Real.norm_eq_abs,
        abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 / Real.pi),
        abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_of_nonneg (tailCoeff_nonneg 0 i)]
    rw [hsum]
    have hle : ∑ i ∈ Finset.range N, tailCoeff 0 i ≤ 1 / 2 := by
      rw [tailCoeff_partial]
      have hnn : 0 ≤ (1 : ℝ) / (2 * ((0 : ℝ) + (N : ℝ)) + 1) := by positivity
      linarith
    exact mul_le_mul_of_nonneg_left hle (by positivity)
  · refine Summable.of_norm ?_
    refine summable_of_sum_range_le (fun _ => norm_nonneg _)
      (c := 2 / Real.pi + (2 / Real.pi) * (1 / 2)) fun N => ?_
    have hcov := sum_range_norm_le_even_cover (fun n => fourierCoeff absCosPeriodic (-n))
      (fun n hn => fourierCoeff_absCos_odd (-n) (fun ⟨t, ht⟩ => hn ⟨-t, by omega⟩)) N
    refine hcov.trans ?_
    simp only [neg_zero, fourierCoeff_absCos_zero, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by positivity : 0 ≤ 2 / Real.pi)]
    gcongr
    have hsum : (∑ i ∈ Finset.range N, ‖fourierCoeff absCosPeriodic (-(2 * ((i + 1 : ℕ) : ℤ)))‖) =
        (2 / Real.pi) * ∑ i ∈ Finset.range N, tailCoeff 0 i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [fourierCoeff_absCos_neg_two_mul_succ, Complex.norm_real, Real.norm_eq_abs,
        abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 / Real.pi),
        abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_of_nonneg (tailCoeff_nonneg 0 i)]
    rw [hsum]
    have hle : ∑ i ∈ Finset.range N, tailCoeff 0 i ≤ 1 / 2 := by
      rw [tailCoeff_partial]
      have hnn : 0 ≤ (1 : ℝ) / (2 * ((0 : ℝ) + (N : ℝ)) + 1) := by positivity
      linarith
    exact mul_le_mul_of_nonneg_left hle (by positivity)

private theorem int_tsum_split (f : ℤ → ℝ) (hf : Summable f) :
    (∑' n : ℤ, f n) = f 0 + ∑' n : ℕ, (f (n + 1 : ℤ) + f (-(n + 1 : ℤ))) := by
  have h1 : Summable (fun n : ℕ => f (n : ℤ)) :=
    (summable_int_iff_summable_nat_and_neg.mp hf).1
  have h1' : Summable (fun n : ℕ => f ((n + 1 : ℕ) : ℤ)) :=
    h1.comp_injective Nat.succ_injective
  have h2 : Summable (fun n : ℕ => f (-((n + 1 : ℕ) : ℤ))) :=
    (summable_int_iff_summable_nat_and_neg.mp hf).2.comp_injective Nat.succ_injective
  have h2' : Summable (fun n : ℕ => f (-((n : ℤ) + 1))) :=
    h2.congr fun n => by simp [Nat.cast_add, Nat.cast_one]
  rw [tsum_of_nat_of_neg_add_one h1 h2', h1.tsum_eq_zero_add, add_assoc]
  congr 1
  rw [← h1'.tsum_add h2']
  refine tsum_congr fun n => ?_
  simp [Nat.cast_add, Nat.cast_one]

theorem fourierCoeff_absCos_tsum_norm :
    (∑' n : ℤ, ‖fourierCoeff absCosPeriodic n‖) = 4 / Real.pi := by
  have hs : Summable (fun n : ℤ => ‖fourierCoeff absCosPeriodic n‖) :=
    fourierCoeff_absCos_summable.norm
  rw [int_tsum_split _ hs]
  have hpos_sum : HasSum (fun n : ℕ => ‖fourierCoeff absCosPeriodic (n + 1 : ℤ)‖) (1 / Real.pi) := by
    have hmul : HasSum (fun i : ℕ => (2 / Real.pi) * tailCoeff 0 i) (1 / Real.pi) := by
      have h := (tailCoeff_hasSum 0).mul_left (2 / Real.pi)
      convert h using 1
      field_simp [Real.pi_ne_zero]
      ring
    -- Use the fact that odd terms are 0 and even terms match (2/π) * tailCoeff 0 i
    rw [hasSum_iff_tendsto_nat_of_nonneg (fun _ => norm_nonneg _)]
    have ht := hmul.tendsto_sum_nat
    have heq_sub : ∀ k : ℕ,
        (∑ n ∈ Finset.range (2 * k), ‖fourierCoeff absCosPeriodic (n + 1 : ℤ)‖) =
          ∑ i ∈ Finset.range k, (2 / Real.pi) * tailCoeff 0 i := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring,
          Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ]
        have hodd : ¬ Even (((2 * k : ℕ) : ℤ) + 1) := by intro ⟨t, ht⟩; omega
        have hev : ((2 * k + 1 : ℕ) + 1 : ℤ) = 2 * (((k + 1 : ℕ) : ℤ)) := by omega
        rw [fourierCoeff_absCos_odd _ hodd, norm_zero, add_zero,
          hev, fourierCoeff_absCos_two_mul_succ k, Complex.norm_real, Real.norm_eq_abs,
          abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 / Real.pi),
          abs_pow, abs_neg, abs_one, one_pow, one_mul,
          abs_of_nonneg (tailCoeff_nonneg 0 k)]
    have heq_odd : ∀ k : ℕ,
        (∑ n ∈ Finset.range (2 * k + 1), ‖fourierCoeff absCosPeriodic (n + 1 : ℤ)‖) =
          ∑ i ∈ Finset.range k, (2 / Real.pi) * tailCoeff 0 i := by
      intro k
      rw [Finset.sum_range_succ, heq_sub k]
      have hodd : ¬ Even ((2 * k : ℕ) + 1 : ℤ) := by intro ⟨t, ht⟩; omega
      rw [fourierCoeff_absCos_odd _ hodd, norm_zero, add_zero]
    rw [Metric.tendsto_atTop] at ht ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := ht ε hε
    refine ⟨2 * N, fun n hn => ?_⟩
    rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · rw [← two_mul, heq_sub k]
      exact hN k (by omega)
    · rw [heq_odd k]
      exact hN k (by omega)
  have hneg_sum : HasSum (fun n : ℕ => ‖fourierCoeff absCosPeriodic (-(n + 1 : ℤ))‖) (1 / Real.pi) := by
    have heq : ∀ n : ℕ,
        ‖fourierCoeff absCosPeriodic (-(n + 1 : ℤ))‖ =
          ‖fourierCoeff absCosPeriodic (n + 1 : ℤ)‖ := by
      intro n
      rcases Nat.even_or_odd (n + 1) with ⟨t, ht⟩ | ⟨t, ht⟩
      · have htpos : 1 ≤ t := by omega
        have hp : (n + 1 : ℤ) = 2 * (((t - 1 + 1 : ℕ) : ℤ)) := by omega
        have hn' : -(n + 1 : ℤ) = -(2 * (((t - 1 + 1 : ℕ) : ℤ))) := by omega
        rw [hn', hp, fourierCoeff_absCos_two_mul_succ, fourierCoeff_absCos_neg_two_mul_succ]
      · have hodd1 : ¬ Even (n + 1 : ℤ) := by intro ⟨s, hs⟩; omega
        have hodd2 : ¬ Even (-(n + 1 : ℤ)) := by intro ⟨s, hs⟩; omega
        rw [fourierCoeff_absCos_odd _ hodd1, fourierCoeff_absCos_odd _ hodd2]
    simp_rw [heq]
    exact hpos_sum
  have htsum_add : (∑' n : ℕ, (‖fourierCoeff absCosPeriodic (n + 1 : ℤ)‖ +
      ‖fourierCoeff absCosPeriodic (-(n + 1 : ℤ))‖)) = 2 / Real.pi := by
    rw [(hpos_sum.add hneg_sum).tsum_eq]
    ring
  rw [fourierCoeff_absCos_zero, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by positivity : 0 ≤ 2 / Real.pi), htsum_add]
  ring

/-- Uniform convergence in `C(AddCircle (2 * Real.pi), ℂ)` of the Fourier series of `|cos θ|`,
directly from Mathlib's `hasSum_fourier_series_of_summable`. -/
theorem absCosPeriodic_hasSum_fourier_series :
    HasSum (fun i : ℤ => fourierCoeff absCosPeriodic i • fourier i) absCosPeriodic :=
  hasSum_fourier_series_of_summable fourierCoeff_absCos_summable

/-- Pointwise Fourier expansion of `|cos θ|` from Mathlib's `has_pointwise_sum_fourier_series_of_summable`. -/
theorem abs_cos_eq_tsum (θ : ℝ) :
    |Real.cos θ| = 2 / Real.pi + (4 / Real.pi) *
      ∑' i : ℕ, (-1 : ℝ) ^ i * tailCoeff 0 i * Real.cos (2 * ((i : ℝ) + 1) * θ) := by
  have hpt := has_pointwise_sum_fourier_series_of_summable fourierCoeff_absCos_summable
    (θ : AddCircle (2 * Real.pi))
  have hre := Complex.reCLM.hasSum hpt
  rw [absCosPeriodic_coe, Complex.reCLM_apply, Complex.ofReal_re] at hre
  have hterm : ∀ n : ℤ,
      Complex.reCLM (fourierCoeff absCosPeriodic n • fourier n (θ : AddCircle (2 * Real.pi))) =
        (fourierCoeff absCosPeriodic n).re * Real.cos ((n : ℝ) * θ) -
          (fourierCoeff absCosPeriodic n).im * Real.sin ((n : ℝ) * θ) := by
    intro n
    rw [Complex.reCLM_apply, smul_eq_mul, fourier_coe_apply]
    have h2pi : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
    have hexp : 2 * ↑Real.pi * Complex.I * ↑n * ↑θ / ↑(2 * Real.pi) =
        (((n : ℝ) * θ : ℝ) : ℂ) * Complex.I := by
      push_cast
      field_simp [h2pi]
    rw [hexp, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [Complex.mul_re, Complex.add_re, Complex.add_im, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      mul_zero, mul_one, sub_zero, add_zero, zero_add]
  simp_rw [hterm] at hre
  have hsummable_re : Summable (fun n : ℤ =>
      (fourierCoeff absCosPeriodic n).re * Real.cos ((n : ℝ) * θ) -
        (fourierCoeff absCosPeriodic n).im * Real.sin ((n : ℝ) * θ)) := hre.summable
  have htsum := hre.tsum_eq.symm
  rw [int_tsum_split _ hsummable_re] at htsum
  have h0 : (fourierCoeff absCosPeriodic 0).re * Real.cos ((0 : ℤ) * θ) -
      (fourierCoeff absCosPeriodic 0).im * Real.sin ((0 : ℤ) * θ) = 2 / Real.pi := by
    rw [fourierCoeff_absCos_zero]
    simp
  rw [h0] at htsum
  have hpair : ∀ n : ℕ,
      ((fourierCoeff absCosPeriodic (n + 1 : ℤ)).re * Real.cos (((n + 1 : ℤ) : ℝ) * θ) -
        (fourierCoeff absCosPeriodic (n + 1 : ℤ)).im * Real.sin (((n + 1 : ℤ) : ℝ) * θ)) +
      ((fourierCoeff absCosPeriodic (-(n + 1 : ℤ))).re * Real.cos (((-(n + 1 : ℤ) : ℤ) : ℝ) * θ) -
        (fourierCoeff absCosPeriodic (-(n + 1 : ℤ))).im * Real.sin (((-(n + 1 : ℤ) : ℤ) : ℝ) * θ)) =
      if n % 2 = 1 then
        (4 / Real.pi) * ((-1 : ℝ) ^ (n / 2) * tailCoeff 0 (n / 2) *
          Real.cos (2 * (((n / 2 : ℕ) : ℝ) + 1) * θ))
      else 0 := by
    intro n
    rcases Nat.mod_two_eq_zero_or_one n with hn0 | hn1
    · have hodd1 : ¬ Even (n + 1 : ℤ) := by intro ⟨t, ht⟩; omega
      have hodd2 : ¬ Even (-(n + 1 : ℤ)) := by intro ⟨t, ht⟩; omega
      simp only [show ¬ n % 2 = 1 by omega, ↓reduceIte]; rw [fourierCoeff_absCos_odd _ hodd1, fourierCoeff_absCos_odd _ hodd2]
      simp
    · have hp : (n + 1 : ℤ) = 2 * (((n / 2 + 1 : ℕ) : ℤ)) := by omega
      have hn' : -(n + 1 : ℤ) = -(2 * (((n / 2 + 1 : ℕ) : ℤ))) := by omega
      simp only [hn1, ↓reduceIte]; rw [hn', hp, fourierCoeff_absCos_two_mul_succ,
        fourierCoeff_absCos_neg_two_mul_succ]
      simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Int.cast_neg,
        Int.cast_mul, Int.cast_natCast, neg_mul, Real.cos_neg]
      push_cast
      ring
  simp_rw [hpair] at htsum
  have hs_rhs : HasSum (fun i : ℕ =>
      (4 / Real.pi) * ((-1 : ℝ) ^ i * tailCoeff 0 i * Real.cos (2 * ((i : ℝ) + 1) * θ)))
      ((4 / Real.pi) * ∑' i : ℕ, (-1 : ℝ) ^ i * tailCoeff 0 i * Real.cos (2 * ((i : ℝ) + 1) * θ)) := by
    have hs_cos : Summable (fun i : ℕ =>
        (-1 : ℝ) ^ i * tailCoeff 0 i * Real.cos (2 * ((i : ℝ) + 1) * θ)) := by
      refine (tailCoeff_summable 0).of_norm_bounded fun i => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_of_nonneg (tailCoeff_nonneg 0 i)]
      simpa using mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (tailCoeff_nonneg 0 i)
    exact (hs_cos.hasSum.mul_left (4 / Real.pi))
  have htsum_eq_even :
      (∑' n : ℕ, if n % 2 = 1 then
        (4 / Real.pi) * ((-1 : ℝ) ^ (n / 2) * tailCoeff 0 (n / 2) *
          Real.cos (2 * (((n / 2 : ℕ) : ℝ) + 1) * θ)) else 0) =
      (4 / Real.pi) * ∑' i : ℕ, (-1 : ℝ) ^ i * tailCoeff 0 i * Real.cos (2 * ((i : ℝ) + 1) * θ) := by
    refine HasSum.tsum_eq ?_
    rw [hasSum_iff_tendsto_nat_of_summable_norm]
    · have ht := hs_rhs.tendsto_sum_nat
      have hev : ∀ k : ℕ,
          (∑ n ∈ Finset.range (2 * k),
            if n % 2 = 1 then (4 / Real.pi) * ((-1 : ℝ) ^ (n / 2) * tailCoeff 0 (n / 2) *
              Real.cos (2 * (((n / 2 : ℕ) : ℝ) + 1) * θ)) else 0) =
          ∑ i ∈ Finset.range k, (4 / Real.pi) * ((-1 : ℝ) ^ i * tailCoeff 0 i *
            Real.cos (2 * ((i : ℝ) + 1) * θ)) := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
          rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring,
            Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ]
          have hm0 : (2 * k) % 2 = 0 := by omega
          have hm1 : (2 * k + 1) % 2 = 1 := by omega
          have hdiv : (2 * k + 1) / 2 = k := by omega
          simp [hm0, hm1, hdiv]
      have hodd : ∀ k : ℕ,
          (∑ n ∈ Finset.range (2 * k + 1),
            if n % 2 = 1 then (4 / Real.pi) * ((-1 : ℝ) ^ (n / 2) * tailCoeff 0 (n / 2) *
              Real.cos (2 * (((n / 2 : ℕ) : ℝ) + 1) * θ)) else 0) =
          ∑ i ∈ Finset.range k, (4 / Real.pi) * ((-1 : ℝ) ^ i * tailCoeff 0 i *
            Real.cos (2 * ((i : ℝ) + 1) * θ)) := by
        intro k
        rw [Finset.sum_range_succ, hev k]
        have hm0 : (2 * k) % 2 = 0 := by omega
        simp [hm0]
      rw [Metric.tendsto_atTop] at ht ⊢
      intro ε hε
      obtain ⟨N, hN⟩ := ht ε hε
      refine ⟨2 * N, fun n hn => ?_⟩
      rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · rw [← two_mul, hev k]
        exact hN k (by omega)
      · rw [hodd k]
        exact hN k (by omega)
    · have hnat1 : Summable (fun n : ℕ =>
          (fourierCoeff absCosPeriodic (n + 1 : ℤ)).re * Real.cos (((n + 1 : ℤ) : ℝ) * θ) -
            (fourierCoeff absCosPeriodic (n + 1 : ℤ)).im * Real.sin (((n + 1 : ℤ) : ℝ) * θ)) :=
        (summable_int_iff_summable_nat_and_neg.mp hsummable_re).1.comp_injective Nat.succ_injective
      have hnat2 : Summable (fun n : ℕ =>
          (fourierCoeff absCosPeriodic (-(n + 1 : ℤ))).re * Real.cos (((-(n + 1 : ℤ) : ℤ) : ℝ) * θ) -
            (fourierCoeff absCosPeriodic (-(n + 1 : ℤ))).im * Real.sin (((-(n + 1 : ℤ) : ℤ) : ℝ) * θ)) :=
        (summable_int_iff_summable_nat_and_neg.mp hsummable_re).2.comp_injective Nat.succ_injective
      have hsum_pair := (hnat1.add hnat2).norm
      exact hsum_pair.congr fun n => by rw [hpair n]
  rw [htsum, htsum_eq_even]

end FourierIdentification


section PositivePartApproximation

/-- Unconditional Chebyshev expansion of `|y|` on `|y| ≤ 1`. -/
theorem abs_eq_cheb_tsum {y : ℝ} (hy : |y| ≤ 1) :
    |y| = 2 / Real.pi + (4 / Real.pi) * ∑' i : ℕ, posTerm i y := by
  have hy' := abs_le.mp hy
  have hcos : Real.cos (Real.arccos y) = y := Real.cos_arccos hy'.1 hy'.2
  have h := abs_cos_eq_tsum (Real.arccos y)
  rw [hcos] at h
  have hterm : ∀ i : ℕ,
      (-1 : ℝ) ^ i * tailCoeff 0 i * Real.cos (2 * ((i : ℝ) + 1) * Real.arccos y) = posTerm i y := by
    intro i
    unfold posTerm
    have h2 : 2 * ((i : ℝ) + 1) = ((2 * (i + 1) : ℕ) : ℝ) := by push_cast; ring
    rw [h2, ← cheb_cos (2 * (i + 1)) (Real.arccos y), hcos]
  rwa [tsum_congr hterm] at h

/-- Unconditional Chebyshev positive-part expansion on `|y| ≤ 1`:
`max y 0 = y / 2 + 1 / π + (2 / π) ∑_{i=0}^{∞} (-1)^i / (4(i+1)^2 - 1) T_{2(i+1)}(y)`. -/
theorem max_zero_eq_posSeriesLimit {y : ℝ} (hy : |y| ≤ 1) :
    max y 0 = posSeriesLimit y := by
  have hmax : max y 0 = (y + |y|) / 2 := by
    rcases le_total y 0 with hy0 | hy0
    · rw [max_eq_right hy0, abs_of_nonpos hy0]
      ring
    · rw [max_eq_left hy0, abs_of_nonneg hy0]
      ring
  rw [hmax, abs_eq_cheb_tsum hy, posSeriesLimit]
  ring

/-- Sharp uniform truncation bound for all `d : ℕ` (including `d = 0`) on `|y| ≤ 1`:
`|max y 0 - qPos d y| ≤ 1 / (π * (2d + 1))`. -/
theorem abs_max_sub_qPos_le (d : ℕ) {y : ℝ} (hy : |y| ≤ 1) :
    |max y 0 - qPos d y| ≤ 1 / (Real.pi * (2 * (d : ℝ) + 1)) := by
  rw [max_zero_eq_posSeriesLimit hy]
  exact seriesLimit_truncation d y hy

/-- Scaled positive-part approximation bound for any `R > 0` and `|x| ≤ R`:
`|max x 0 - qPosScaled d R x| ≤ R / (π * (2d + 1))`. -/
theorem abs_max_sub_qPosScaled_le (d : ℕ) {R : ℝ} (hR : 0 < R) {x : ℝ} (hx : |x| ≤ R) :
    |max x 0 - qPosScaled d R x| ≤ R / (Real.pi * (2 * (d : ℝ) + 1)) := by
  have hdiv : |x / R| ≤ 1 := by
    rw [abs_div, abs_of_pos hR]
    exact (div_le_one hR).mpr hx
  have hbase := abs_max_sub_qPos_le d hdiv
  have hmax_scale : max x 0 = R * max (x / R) 0 := by
    rcases le_total x 0 with hx0 | hx0
    · have hxr : x / R ≤ 0 := div_nonpos_of_nonpos_of_nonneg hx0 hR.le
      rw [max_eq_right hx0, max_eq_right hxr, mul_zero]
    · have hxr : 0 ≤ x / R := div_nonneg hx0 hR.le
      rw [max_eq_left hx0, max_eq_left hxr]
      field_simp [hR.ne']
  rw [hmax_scale, qPosScaled, ← mul_sub, abs_mul, abs_of_pos hR]
  calc R * |max (x / R) 0 - qPos d (x / R)|
      ≤ R * (1 / (Real.pi * (2 * (d : ℝ) + 1))) :=
        mul_le_mul_of_nonneg_left hbase hR.le
    _ = R / (Real.pi * (2 * (d : ℝ) + 1)) := by ring

end PositivePartApproximation

end GoldbachCircleToolkit.ChebyshevPositiveScalar
