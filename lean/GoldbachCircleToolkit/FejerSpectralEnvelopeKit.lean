/-
Copyright (c) 2026 Flatseafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib

/-!
# Fejér Spectral Envelope Kit

Engineering-adapted from the verified baseline Fejér spectral envelope formalization.
Provides the unnormalized Fejér kernel `kernel m t`, the Chebyshev-Fejér filter
polynomial `p m R x`, the scalar envelope `scalar_envelope`, and the cross-space
Loewner operator envelope `operator_envelope` with exact `Q = J† ∘L J`.
-/
noncomputable section
open Real Set MeasureTheory
open scoped BigOperators
namespace GoldbachCircleToolkit.FejerSpectralEnvelope

private def D (n : ℕ) (t : ℝ) : ℝ :=
  1 + 2 * ∑ k ∈ Finset.range n, Real.cos (((k : ℝ) + 1) * t)

/-- Unnormalized Fejer kernel, including its values at removable singularities. -/
def kernel (m : ℕ) (t : ℝ) : ℝ :=
  (m : ℝ) + 2 * ∑ k ∈ Finset.range m,
    ((m : ℝ) - ((k : ℝ) + 1)) * Real.cos (((k : ℝ) + 1) * t)

private theorem D_succ (n : ℕ) (t : ℝ) :
    D (n + 1) t = D n t + 2 * Real.cos (((n : ℝ) + 1) * t) := by
  simp only [D, Finset.sum_range_succ]
  ring

private theorem kernel_succ (n : ℕ) (t : ℝ) :
    kernel (n + 1) t = kernel n t + D n t := by
  have hs : (∑ k ∈ Finset.range n,
      ((n : ℝ) + 1 - ((k : ℝ) + 1)) * Real.cos (((k : ℝ) + 1) * t)) =
      (∑ k ∈ Finset.range n,
        ((n : ℝ) - ((k : ℝ) + 1)) * Real.cos (((k : ℝ) + 1) * t)) +
      ∑ k ∈ Finset.range n, Real.cos (((k : ℝ) + 1) * t) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k hk
    ring
  simp only [kernel, D, Nat.cast_succ, Finset.sum_range_succ, sub_self, zero_mul, add_zero]
  rw [hs]
  ring

private theorem cos_step (n : ℕ) (t : ℝ) :
    Real.cos (((n : ℝ) + 2) * t) + Real.cos ((n : ℝ) * t) =
      2 * Real.cos (((n : ℝ) + 1) * t) * Real.cos t := by
  rw [show ((n : ℝ) + 2) * t = ((n : ℝ) + 1) * t + t by ring,
      show (n : ℝ) * t = ((n : ℝ) + 1) * t - t by ring,
      Real.cos_add, Real.cos_sub]
  ring

private theorem D_telescopes (n : ℕ) (t : ℝ) :
    (1 - Real.cos t) * D n t =
      Real.cos ((n : ℝ) * t) - Real.cos (((n : ℝ) + 1) * t) := by
  induction n with
  | zero => simp [D]
  | succ n ih =>
    rw [D_succ, mul_add, ih]
    push_cast
    rw [show ((n : ℝ) + 1 + 1) * t = ((n : ℝ) + 2) * t by ring]
    linarith [cos_step n t]

/-- The elementary Fejer identity, valid also at the singular points. -/
theorem kernel_identity (m : ℕ) (t : ℝ) :
    (1 - Real.cos t) * kernel m t = 1 - Real.cos ((m : ℝ) * t) := by
  induction m with
  | zero => simp [kernel]
  | succ n ih =>
    rw [kernel_succ, mul_add, ih, D_telescopes, Nat.cast_succ]
    ring

private theorem cos_nat_eq_one (t : ℝ) (ht : Real.cos t = 1) (n : ℕ) :
    Real.cos ((n : ℝ) * t) = 1 := by
  have hs : Real.sin t = 0 := by
    have h := Real.sin_sq_add_cos_sq t
    rw [ht] at h
    have hz : Real.sin t ^ 2 = 0 := by linarith
    by_contra hne
    exact (pow_ne_zero 2 hne) hz
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, one_mul, Real.cos_add, ht, hs, ih]
    ring

/-- Nonnegativity of the actual kernel, without an exceptional endpoint assumption. -/
theorem kernel_nonneg (m : ℕ) (t : ℝ) : 0 ≤ kernel m t := by
  by_cases ht : Real.cos t = 1
  · unfold kernel
    apply add_nonneg (Nat.cast_nonneg m)
    apply mul_nonneg (by norm_num)
    apply Finset.sum_nonneg
    intro k hk
    have hk' : k + 1 ≤ m := by
      have := Finset.mem_range.mp hk
      omega
    rw [show (k : ℝ) + 1 = ((k + 1 : ℕ) : ℝ) by simp, cos_nat_eq_one t ht]
    rw [mul_one]
    exact sub_nonneg.mpr (by exact_mod_cast hk')
  · have hp : 0 < 1 - Real.cos t := sub_pos.mpr (lt_of_le_of_ne (Real.cos_le_one t) ht)
    have hi := kernel_identity m t
    by_contra! hn
    have hneg := mul_neg_of_pos_of_neg hp hn
    linarith [Real.cos_le_one ((m : ℝ) * t)]

/-- Away from the removable singularities the kernel is the usual sine quotient. -/
theorem kernel_sine_ratio (m : ℕ) (t : ℝ) (ht : Real.sin (t / 2) ≠ 0) :
    kernel m t = (Real.sin ((m : ℝ) * t / 2) / Real.sin (t / 2)) ^ 2 := by
  have hdouble (u : ℝ) : 1 - Real.cos u = 2 * Real.sin (u / 2) ^ 2 := by
    have h := Real.cos_two_mul (u / 2)
    rw [show 2 * (u / 2) = u by ring] at h
    nlinarith [Real.sin_sq_add_cos_sq (u / 2)]
  have hi := kernel_identity m t
  rw [hdouble t, hdouble ((m : ℝ) * t)] at hi
  -- Explicit cancellation avoids evaluating the sine quotient at zero.
  rw [div_pow]
  apply (eq_div_iff (pow_ne_zero 2 ht)).2
  nlinarith [hi]

theorem continuous_kernel (m : ℕ) : Continuous (kernel m) := by
  unfold kernel
  fun_prop

private theorem integral_cos_nat (k : ℕ) (a b : ℝ) :
    (∫ t in a..b, Real.cos (((k : ℝ) + 1) * t)) =
      (Real.sin (((k : ℝ) + 1) * b) - Real.sin (((k : ℝ) + 1) * a)) /
      ((k : ℝ) + 1) := by
  have hk : (k : ℝ) + 1 ≠ 0 := by positivity
  have h (t : ℝ) : HasDerivAt
      (fun u : ℝ => Real.sin (((k : ℝ) + 1) * u) / ((k : ℝ) + 1))
      (Real.cos (((k : ℝ) + 1) * t)) t := by
    have hlin : HasDerivAt (fun u : ℝ => ((k : ℝ) + 1) * u) ((k : ℝ) + 1) t := by
      simpa using (hasDerivAt_id t).const_mul ((k : ℝ) + 1)
    have hd : HasDerivAt
        (fun u : ℝ => Real.sin (((k : ℝ) + 1) * u) / ((k : ℝ) + 1))
        (Real.cos (((k : ℝ) + 1) * t) * ((k : ℝ) + 1) / ((k : ℝ) + 1)) t :=
      ((Real.hasDerivAt_sin (((k : ℝ) + 1) * t)).comp t hlin).div_const ((k : ℝ) + 1)
    have he : Real.cos (((k : ℝ) + 1) * t) * ((k : ℝ) + 1) / ((k : ℝ) + 1) =
        Real.cos (((k : ℝ) + 1) * t) := by field_simp [hk]
    rw [he] at hd
    exact hd
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => h t)
    ((by fun_prop : Continuous (fun t : ℝ => Real.cos (((k : ℝ) + 1) * t))).intervalIntegrable a b)]
  ring

/-- Finite Fourier expansion integrated over an arbitrary interval. -/
theorem kernel_integral (m : ℕ) (a b : ℝ) :
    (∫ t in a..b, kernel m t) = (m : ℝ) * (b - a) +
      2 * ∑ k ∈ Finset.range m, ((m : ℝ) - ((k : ℝ) + 1)) *
        ((Real.sin (((k : ℝ) + 1) * b) - Real.sin (((k : ℝ) + 1) * a)) /
        ((k : ℝ) + 1)) := by
  unfold kernel
  rw [intervalIntegral.integral_add
    (continuous_const.intervalIntegrable a b)
    ((by fun_prop : Continuous (fun t : ℝ => 2 * ∑ k ∈ Finset.range m,
      ((m : ℝ) - ((k : ℝ) + 1)) * Real.cos (((k : ℝ) + 1) * t))).intervalIntegrable a b)]
  rw [intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_finsetSum (s := Finset.range m)
      (f := fun (k : ℕ) (t : ℝ) => ((m : ℝ) - ((k : ℝ) + 1)) *
        Real.cos (((k : ℝ) + 1) * t)) (μ := volume) (fun k hk =>
      (by fun_prop : Continuous (fun t : ℝ => ((m : ℝ) - ((k : ℝ) + 1)) *
        Real.cos (((k : ℝ) + 1) * t))).intervalIntegrable a b)]
  simp only [smul_eq_mul, intervalIntegral.integral_const_mul, integral_cos_nat]
  ring

/-- Normalization, over every full period (the unnormalized mass is 2*pi*m). -/
theorem kernel_mass (m : ℕ) (a : ℝ) :
    (∫ t in a..a + 2 * Real.pi, kernel m t) = 2 * Real.pi * (m : ℝ) := by
  rw [kernel_integral]
  have hs : (∑ k ∈ Finset.range m, ((m : ℝ) - ((k : ℝ) + 1)) *
        ((Real.sin (((k : ℝ) + 1) * (a + 2 * Real.pi)) -
          Real.sin (((k : ℝ) + 1) * a)) / ((k : ℝ) + 1))) = 0 := by
    apply Finset.sum_eq_zero
    intro k hk
    rw [show ((k : ℝ) + 1) * (a + 2 * Real.pi) =
      ((k : ℝ) + 1) * a + ((k + 1 : ℕ) : ℝ) * (2 * Real.pi) by push_cast; ring,
      Real.sin_add_nat_mul_two_pi, sub_self, zero_div, mul_zero]
  rw [hs]
  ring

/-- The exact prescribed polynomial, indexed by k+1; the last summand is zero. -/
def p (m : ℕ) (R x : ℝ) : ℝ :=
  1 / 2 + 2 / Real.pi * ∑ k ∈ Finset.range m,
    (1 - ((k : ℝ) + 1) / (m : ℝ)) * Real.sin (((k : ℝ) + 1) * Real.pi / 2) /
      ((k : ℝ) + 1) * (Polynomial.Chebyshev.T ℝ ((k : ℤ) + 1)).eval (x / R)

/-- Removing the zero last coefficient gives precisely the sum over 1,...,m-1. -/
theorem p_exact (m : ℕ) (hm : 0 < m) (R x : ℝ) :
    p m R x = 1 / 2 + 2 / Real.pi * ∑ k ∈ Finset.range (m - 1),
      (1 - ((k : ℝ) + 1) / (m : ℝ)) * Real.sin (((k : ℝ) + 1) * Real.pi / 2) /
        ((k : ℝ) + 1) * (Polynomial.Chebyshev.T ℝ ((k : ℤ) + 1)).eval (x / R) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm)
  have hn : ((n : ℝ) + 1) ≠ 0 := by positivity
  simp [p, Finset.sum_range_succ, Nat.cast_succ, div_self hn]

theorem continuous_p (m : ℕ) (R : ℝ) : Continuous (p m R) := by
  unfold p
  fun_prop

/-- Angular convolution identity: integrate over the positive-cosine semicircle. -/
theorem p_convolution (m : ℕ) (hm : 0 < m) (R : ℝ) (hR : 0 < R) (θ : ℝ) :
    p m R (R * Real.cos θ) =
      (∫ t in θ - Real.pi / 2..θ + Real.pi / 2, kernel m t) /
        (2 * Real.pi * (m : ℝ)) := by
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  have hp := Real.pi_pos
  rw [kernel_integral]
  unfold p
  rw [show R * Real.cos θ / R = Real.cos θ by field_simp [hR.ne']]
  apply (eq_div_iff (by positivity : 2 * Real.pi * (m : ℝ) ≠ 0)).2
  have hterm (k : ℕ) :
      2 / Real.pi * ((1 - ((k : ℝ) + 1) / (m : ℝ)) *
        Real.sin (((k : ℝ) + 1) * Real.pi / 2) / ((k : ℝ) + 1) *
        (Polynomial.Chebyshev.T ℝ ((k : ℤ) + 1)).eval (Real.cos θ)) *
        (2 * Real.pi * (m : ℝ)) =
      2 * (((m : ℝ) - ((k : ℝ) + 1)) *
        ((Real.sin (((k : ℝ) + 1) * (θ + Real.pi / 2)) -
          Real.sin (((k : ℝ) + 1) * (θ - Real.pi / 2))) / ((k : ℝ) + 1))) := by
    rw [Polynomial.Chebyshev.T_real_cos]
    push_cast
    rw [show ((k : ℝ) + 1) * (θ + Real.pi / 2) =
      ((k : ℝ) + 1) * θ + ((k : ℝ) + 1) * Real.pi / 2 by ring,
      show ((k : ℝ) + 1) * (θ - Real.pi / 2) =
      ((k : ℝ) + 1) * θ - ((k : ℝ) + 1) * Real.pi / 2 by ring,
      Real.sin_add, Real.sin_sub]
    have hk : (k : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hp.ne', hm'.ne', hk]; ring
  rw [add_mul, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
  simp_rw [hterm]
  ring

private theorem kernel_even (m : ℕ) (t : ℝ) : kernel m (-t) = kernel m t := by
  simp [kernel, mul_neg]

private theorem kernel_integral_reflect (m : ℕ) (a b : ℝ) :
    (∫ t in a..b, kernel m t) = ∫ t in -b..-a, kernel m t := by
  calc
    _ = ∫ t in a..b, kernel m (-t) := by simp only [kernel_even]
    _ = _ := by exact intervalIntegral.integral_comp_neg (kernel m)

private theorem angular_bounds (m : ℕ) (hm : 0 < m) (R : ℝ) (hR : 0 < R) (θ : ℝ) :
    0 ≤ p m R (R * Real.cos θ) ∧ p m R (R * Real.cos θ) ≤ 1 := by
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  have hp := Real.pi_pos
  rw [p_convolution m hm R hR θ]
  have h0 : 0 ≤ ∫ t in θ - Real.pi / 2..θ + Real.pi / 2, kernel m t :=
    intervalIntegral.integral_nonneg_of_forall (by linarith) (kernel_nonneg m)
  have h1 : 0 ≤ ∫ t in θ + Real.pi / 2..θ - Real.pi / 2 + 2 * Real.pi, kernel m t :=
    intervalIntegral.integral_nonneg_of_forall (by linarith) (kernel_nonneg m)
  have hsum :
      (∫ t in θ - Real.pi / 2..θ + Real.pi / 2, kernel m t) +
        (∫ t in θ + Real.pi / 2..θ - Real.pi / 2 + 2 * Real.pi, kernel m t) =
      ∫ t in θ - Real.pi / 2..θ - Real.pi / 2 + 2 * Real.pi, kernel m t :=
    intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      ((continuous_kernel m).intervalIntegrable (θ - Real.pi / 2) (θ + Real.pi / 2))
      ((continuous_kernel m).intervalIntegrable (θ + Real.pi / 2) (θ - Real.pi / 2 + 2 * Real.pi))
  rw [kernel_mass] at hsum
  constructor
  · exact div_nonneg h0 (by positivity)
  · apply (div_le_iff₀ (by positivity : 0 < 2 * Real.pi * (m : ℝ))).2
    linarith

private theorem angular_complement (m : ℕ) (hm : 0 < m) (R : ℝ) (hR : 0 < R) (d : ℝ) :
    p m R (R * Real.cos (Real.pi / 2 - d)) +
      p m R (R * Real.cos (Real.pi / 2 + d)) = 1 := by
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  rw [p_convolution m hm R hR, p_convolution m hm R hR]
  rw [show Real.pi / 2 - d - Real.pi / 2 = -d by ring,
      show Real.pi / 2 - d + Real.pi / 2 = Real.pi - d by ring,
      show Real.pi / 2 + d - Real.pi / 2 = d by ring,
      show Real.pi / 2 + d + Real.pi / 2 = d + Real.pi by ring]
  rw [kernel_integral_reflect m (-d) (Real.pi - d)]
  rw [show -(Real.pi - d) = d - Real.pi by ring, neg_neg, ← add_div]
  rw [intervalIntegral.integral_add_adjacent_intervals
    ((continuous_kernel m).intervalIntegrable (d - Real.pi) d)
    ((continuous_kernel m).intervalIntegrable d (d + Real.pi))]
  rw [show d + Real.pi = d - Real.pi + 2 * Real.pi by ring, kernel_mass]
  exact div_self (by positivity)

private theorem one_sub_cos_pos (t : ℝ) (ht : 0 < t) (ht' : t < 2 * Real.pi) :
    0 < 1 - Real.cos t := by
  have hs := Real.sin_pos_of_pos_of_lt_pi (show 0 < t / 2 by linarith)
    (show t / 2 < Real.pi by linarith)
  have hc := Real.cos_two_mul (t / 2)
  rw [show 2 * (t / 2) = t by ring] at hc
  have hsq : 0 < Real.sin (t / 2) ^ 2 := by positivity
  nlinarith [Real.sin_sq_add_cos_sq (t / 2), hsq]

private def majorant (t : ℝ) : ℝ := 2 / (1 - Real.cos t)
private def primitive (t : ℝ) : ℝ := -2 * Real.sin t / (1 - Real.cos t)

private theorem primitive_deriv (t : ℝ) (ht : 0 < 1 - Real.cos t) :
    HasDerivAt primitive (majorant t) t := by
  have hd : HasDerivAt (fun u : ℝ => 1 - Real.cos u) (Real.sin t) t := by
    convert (hasDerivAt_const t (1 : ℝ)).sub (Real.hasDerivAt_cos t) using 1; ring
  have hn := (Real.hasDerivAt_sin t).const_mul (-2 : ℝ)
  unfold primitive majorant
  convert hn.div hd ht.ne' using 1
  field_simp [ht.ne']; nlinarith [Real.sin_sq_add_cos_sq t]

/-- Integral of the cosecant-squared majorant on the wrong-side arc. -/
private theorem majorant_integral (d : ℝ) (hd : 0 < d) (hd' : d ≤ Real.pi / 2) :
    (∫ t in d..d + Real.pi, majorant t) = 4 / Real.sin d := by
  have hp := Real.pi_pos
  have hab : d ≤ d + Real.pi := by linarith
  have hpos : ∀ t ∈ Icc d (d + Real.pi), 0 < 1 - Real.cos t := by
    intro t ht
    exact one_sub_cos_pos t (lt_of_lt_of_le hd ht.1) (by linarith [ht.2])
  have hc : ContinuousOn majorant (Icc d (d + Real.pi)) := by
    unfold majorant
    have hden : Continuous (fun t : ℝ => 1 - Real.cos t) :=
      continuous_const.sub Real.continuous_cos
    exact (continuousOn_const : ContinuousOn (fun _ : ℝ => (2 : ℝ))
      (Icc d (d + Real.pi))).div hden.continuousOn (fun t ht => (hpos t ht).ne')
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht => primitive_deriv t (hpos t (by simpa [uIcc_of_le hab] using ht)))
    (hc.intervalIntegrable_of_Icc hab)]
  unfold primitive
  rw [Real.sin_add_pi, Real.cos_add_pi]
  have hsin : 0 < Real.sin d := Real.sin_pos_of_pos_of_lt_pi hd (by linarith)
  have hminus := hpos d ⟨le_rfl, hab⟩
  have hplus : 0 < 1 + Real.cos d := by
    have h := hpos (d + Real.pi) ⟨hab, le_rfl⟩
    rwa [Real.cos_add_pi, sub_neg_eq_add] at h
  field_simp [hminus.ne', hplus.ne', hsin.ne', show 1 - -Real.cos d = 1 + Real.cos d by ring]; nlinarith [Real.sin_sq_add_cos_sq d]

/-- The unnormalized kernel has wrong-side mass at most 4/sin(d). -/
theorem kernel_tail (m : ℕ) (d : ℝ) (hd : 0 < d) (hd' : d ≤ Real.pi / 2) :
    (∫ t in d..d + Real.pi, kernel m t) ≤ 4 / Real.sin d := by
  have hp := Real.pi_pos
  have hab : d ≤ d + Real.pi := by linarith
  have hpos : ∀ t ∈ Icc d (d + Real.pi), 0 < 1 - Real.cos t := by
    intro t ht
    exact one_sub_cos_pos t (lt_of_lt_of_le hd ht.1) (by linarith [ht.2])
  have hc : ContinuousOn majorant (Icc d (d + Real.pi)) := by
    unfold majorant
    have hden : Continuous (fun t : ℝ => 1 - Real.cos t) :=
      continuous_const.sub Real.continuous_cos
    exact (continuousOn_const : ContinuousOn (fun _ : ℝ => (2 : ℝ))
      (Icc d (d + Real.pi))).div hden.continuousOn (fun t ht => (hpos t ht).ne')
  rw [← majorant_integral d hd hd']
  apply intervalIntegral.integral_mono_on hab
    ((continuous_kernel m).intervalIntegrable d (d + Real.pi))
    (hc.intervalIntegrable_of_Icc hab)
  intro t ht
  unfold majorant
  apply (le_div_iff₀ (hpos t ht)).2
  rw [mul_comm, kernel_identity]
  linarith [Real.neg_one_le_cos ((m : ℝ) * t)]

/-- Normalized wrong-side mass, multiplied by sin(d) so the endpoint is harmless. -/
private theorem wrong_side (m : ℕ) (hm : 0 < m) (R : ℝ) (hR : 0 < R)
    (d : ℝ) (hd : 0 < d) (hd' : d ≤ Real.pi / 2) :
    Real.sin d * p m R (R * Real.cos (Real.pi / 2 + d)) ≤ 2 / (Real.pi * (m : ℝ)) := by
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  have hs := Real.sin_pos_of_pos_of_lt_pi hd (show d < Real.pi by linarith [Real.pi_pos])
  have h := kernel_tail m d hd hd'
  rw [p_convolution m hm R hR,
    show Real.pi / 2 + d - Real.pi / 2 = d by ring,
    show Real.pi / 2 + d + Real.pi / 2 = d + Real.pi by ring]
  have ht := (le_div_iff₀ hs).1 h
  have hden : 0 < 2 * Real.pi * (m : ℝ) := by positivity
  rw [← mul_div_assoc]
  apply (div_le_iff₀ hden).2
  have hh : 2 / (Real.pi * (m : ℝ)) * (2 * Real.pi * (m : ℝ)) = 4 := by
    field_simp [Real.pi_ne_zero, hm'.ne']; ring
  rw [hh, mul_comm]
  exact ht

/-- Complete scalar module at the prescribed radius and with the exact constant. -/
theorem scalar_envelope (m : ℕ) (hm : 0 < m) (R : ℝ) (hR : 0 < R)
    (x : ℝ) (hx : |x| ≤ R) :
    0 ≤ p m R x ∧ p m R x ≤ 1 ∧
    0 ≤ max x 0 - x * (p m R x)^2 ∧
    max x 0 - x * (p m R x)^2 ≤ 4 * R / (Real.pi * (m : ℝ)) := by
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  have hp := Real.pi_pos
  have hxlo : -1 ≤ x / R := by
    apply (le_div_iff₀ hR).2
    linarith [(abs_le.mp hx).1]
  have hxhi : x / R ≤ 1 := by
    apply (div_le_iff₀ hR).2
    linarith [(abs_le.mp hx).2]
  let θ := Real.arccos (x / R)
  have hθ0 : 0 ≤ θ := Real.arccos_nonneg _
  have hθπ : θ ≤ Real.pi := Real.arccos_le_pi _
  have hcos : Real.cos θ = x / R := Real.cos_arccos hxlo hxhi
  have hxθ : R * Real.cos θ = x := by rw [hcos]; field_simp [hR.ne']
  obtain ⟨h0, h1⟩ := angular_bounds m hm R hR θ
  rw [hxθ] at h0 h1
  refine ⟨h0, h1, ?_, ?_⟩
  · by_cases hsign : 0 ≤ x
    · rw [max_eq_left hsign]
      have hsq : (p m R x)^2 ≤ 1 := by nlinarith [mul_nonneg h0 (sub_nonneg.mpr h1)]
      nlinarith [mul_nonneg hsign (sub_nonneg.mpr hsq)]
    · rw [max_eq_right (le_of_not_ge hsign)]
      nlinarith [mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hsign) (sq_nonneg (p m R x))]
  · rcases lt_trichotomy x 0 with hneg | heq | hpositive
    · let d := θ - Real.pi / 2
      have hd : 0 < d := by
        have hθ : Real.pi / 2 ≤ θ := Real.pi_div_two_le_arccos.mpr (div_nonpos_of_nonpos_of_nonneg hneg.le hR.le)
        have hn : θ ≠ Real.pi / 2 := by
          intro h
          rw [h, Real.cos_pi_div_two, mul_zero] at hxθ
          linarith
        dsimp [d]; exact sub_pos.mpr (lt_of_le_of_ne hθ (Ne.symm hn))
      have hd' : d ≤ Real.pi / 2 := by dsimp [d]; linarith
      have hθd : Real.pi / 2 + d = θ := by dsimp [d]; ring
      have hxsin : x = -R * Real.sin d := by
        rw [← hxθ, ← hθd, add_comm (Real.pi / 2) d, Real.cos_add_pi_div_two]
        ring
      have hw := wrong_side m hm R hR d hd hd'
      rw [hθd, hxθ] at hw
      have hsq : (p m R x)^2 ≤ p m R x := by nlinarith [mul_nonneg h0 (sub_nonneg.mpr h1)]
      have hs := Real.sin_pos_of_pos_of_lt_pi hd (show d < Real.pi by linarith)
      rw [max_eq_right hneg.le, hxsin]
      calc
        0 - (-R * Real.sin d) * (p m R (-R * Real.sin d))^2 =
            R * (Real.sin d * (p m R x)^2) := by rw [hxsin]; ring
        _ ≤ R * (Real.sin d * p m R x) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsq hs.le) hR.le
        _ ≤ R * (2 / (Real.pi * (m : ℝ))) := mul_le_mul_of_nonneg_left hw hR.le
        _ = 2 * R / (Real.pi * (m : ℝ)) := by ring
        _ ≤ 4 * R / (Real.pi * (m : ℝ)) :=
          div_le_div_of_nonneg_right (by linarith) (by positivity)
    · simpa only [heq, max_self, zero_mul, sub_zero] using
        (show 0 ≤ 4 * R / (Real.pi * (m : ℝ)) by positivity)
    · let d := Real.pi / 2 - θ
      have hd : 0 < d := by
        have hθ : θ ≤ Real.pi / 2 := Real.arccos_le_pi_div_two.mpr (div_nonneg hpositive.le hR.le)
        have hn : θ ≠ Real.pi / 2 := by
          intro h
          rw [h, Real.cos_pi_div_two, mul_zero] at hxθ
          linarith
        dsimp [d]; exact sub_pos.mpr (lt_of_le_of_ne hθ hn)
      have hd' : d ≤ Real.pi / 2 := by dsimp [d]; linarith
      have hθd : Real.pi / 2 - d = θ := by dsimp [d]; ring
      have hxsin : x = R * Real.sin d := by
        rw [← hxθ, ← hθd, Real.cos_pi_div_two_sub]
      have hc := angular_complement m hm R hR d
      rw [hθd, hxθ] at hc
      have hw := wrong_side m hm R hR d hd hd'
      have hwrong : p m R (R * Real.cos (Real.pi / 2 + d)) = 1 - p m R x := by linarith
      rw [hwrong] at hw
      have hs := Real.sin_pos_of_pos_of_lt_pi hd (show d < Real.pi by linarith)
      have hsq : 1 - (p m R x)^2 ≤ 2 * (1 - p m R x) := by nlinarith [sq_nonneg (1 - p m R x)]
      rw [max_eq_left hpositive.le]
      calc
        x - x * (p m R x)^2 = R * (Real.sin d * (1 - (p m R x)^2)) := by
          calc
            _ = x * (1 - (p m R x)^2) := by ring
            _ = _ := by rw [show R * (Real.sin d * (1 - (p m R x)^2)) =
              (R * Real.sin d) * (1 - (p m R x)^2) by ring, ← hxsin]
        _ ≤ R * (Real.sin d * (2 * (1 - p m R x))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsq hs.le) hR.le
        _ = 2 * R * (Real.sin d * (1 - p m R x)) := by ring
        _ ≤ 2 * R * (2 / (Real.pi * (m : ℝ))) := mul_le_mul_of_nonneg_left hw (by positivity)
        _ = 4 * R / (Real.pi * (m : ℝ)) := by ring

section Operators
variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- Actual CFC of the specified polynomial. -/
def filterOp (m : ℕ) (R : ℝ) (X : H →L[ℂ] H) : H →L[ℂ] H := cfc (p m R) X

/-- The actual positive part via continuous functional calculus. -/
def positiveOp (X : H →L[ℂ] H) : H →L[ℂ] H := cfc (fun x : ℝ => max x 0) X

/-- Compression by an arbitrary bounded map between two Hilbert spaces. -/
def compress (J : K →L[ℂ] H) (A : H →L[ℂ] H) : K →L[ℂ] K :=
  J.adjoint.comp (A.comp J)

theorem compress_mono (J : K →L[ℂ] H) {A B : H →L[ℂ] H} (h : A ≤ B) :
    compress J A ≤ compress J B := by
  rw [ContinuousLinearMap.le_def] at h ⊢
  have hh := h.adjoint_conj J
  have he : compress J B - compress J A = compress J (B - A) := by
    ext x
    simp [compress, ContinuousLinearMap.comp_apply]
  rw [he]
  simpa [compress, ContinuousLinearMap.comp_assoc] using hh

theorem compress_add (J : K →L[ℂ] H) (A B : H →L[ℂ] H) :
    compress J (A + B) = compress J A + compress J B := by
  ext x
  simp [compress, ContinuousLinearMap.comp_apply]

theorem compress_const (J : K →L[ℂ] H) (c : ℝ) :
    compress J (algebraMap ℝ (H →L[ℂ] H) c) = c • (J.adjoint.comp J) := by
  rw [Algebra.algebraMap_eq_smul_one]
  ext x
  simp [compress, ContinuousLinearMap.comp_apply]

/-- Full CFC and cross-space Loewner transfer; exact Q = J*J. -/
theorem operator_envelope (m : ℕ) (hm : 0 < m) (R : ℝ) (hR : 0 < R)
    (X : H →L[ℂ] H) (hX : IsSelfAdjoint X) (hXR : ‖X‖ ≤ R) (J : K →L[ℂ] H) :
    let P := filterOp m R X
    let B := compress J (P * X * P)
    let G := compress J (positiveOp X)
    let Q := J.adjoint.comp J
    B ≤ G ∧ G ≤ B + (4 * R / (Real.pi * (m : ℝ))) • Q := by
  dsimp only
  rcases subsingleton_or_nontrivial H with hH | hH
  · let _ : Subsingleton H := hH
    have hj : J = 0 := by
      ext x
      exact Subsingleton.elim _ _
    subst J
    simp [compress]
  · let _ : Nontrivial H := hH
    let f : ℝ → ℝ := fun x => p m R x * x * p m R x
    let g : ℝ → ℝ := fun x => max x 0
    let c : ℝ := 4 * R / (Real.pi * (m : ℝ))
    have hf : Continuous f := by
      dsimp [f]
      exact ((continuous_p m R).mul continuous_id).mul (continuous_p m R)
    have hg : Continuous g := by
      dsimp [g]
      exact continuous_id.max continuous_const
    have hpc : Continuous (p m R) := continuous_p m R
    have hs (x : ℝ) (hx : x ∈ spectrum ℝ X) : f x ≤ g x ∧ g x ≤ f x + c := by
      have hnorm : |x| ≤ R := by
        rw [← Real.norm_eq_abs]
        exact (spectrum.norm_le_norm_of_mem hx).trans hXR
      have h := scalar_envelope m hm R hR x hnorm
      dsimp [f, g, c]
      constructor <;> linarith [h.2.2.1, h.2.2.2, show p m R x * x * p m R x = x * (p m R x)^2 by ring]
    have hlo : cfc f X ≤ cfc g X := cfc_mono (fun x hx => (hs x hx).1) hf.continuousOn hg.continuousOn
    have hhi : cfc g X ≤ cfc (fun x => f x + c) X :=
      cfc_mono (fun x hx => (hs x hx).2) hg.continuousOn (hf.add continuous_const).continuousOn
    have hmul : cfc f X = filterOp m R X * X * filterOp m R X := by
      unfold f filterOp
      rw [cfc_mul (fun x : ℝ => p m R x * x) (p m R) X
          (hpc.mul continuous_id).continuousOn hpc.continuousOn,
        cfc_mul (p m R) (fun x : ℝ => x) X hpc.continuousOn continuous_id.continuousOn,
        cfc_id' ℝ X hX]
    have hadd : cfc (fun x => f x + c) X = cfc f X + algebraMap ℝ (H →L[ℂ] H) c := by
      rw [cfc_add f (fun _ : ℝ => c) (a := X) hf.continuousOn continuous_const.continuousOn,
        cfc_const c X hX]
    rw [hadd] at hhi
    have hlow := compress_mono J hlo
    have hupp := compress_mono J hhi
    rw [compress_add, compress_const, hmul] at hupp
    rw [hmul] at hlow
    exact ⟨hlow, hupp⟩

end Operators
end GoldbachCircleToolkit.FejerSpectralEnvelope
