import Mathlib

/-!
# Junk values in Mathlib, with guarded forms

Total functions return a value where the mathematics leaves them undefined. A frozen statement
that leans on one of these values can be proved or refuted without touching its mathematics.
Each item below states the convention as a theorem, and the last sections give the exploit behind
the accepted refutation of `L-goldbach-li-liu-spectral-norm-region` (an L² bound quantified over
all functions with no square-integrability hypothesis) and the guarded forms that rule it out.

Checklist for statement authors:
* write `HasSum f a` (or add `Summable f`) instead of a bare `∑' n, f n`;
* write `HasProd f a` (or add `Multipliable f`) instead of a bare `∏' n, f n`;
* bound L² norms with `eLpNorm g 2 volume ≤ 1`, or add `MemLp g 2 volume` / `Integrable`;
* add `DifferentiableAt` before using `deriv`, and keep `logDeriv` away from zeros;
* keep `riemannZeta`, `LFunction` and `Gamma` away from their poles;
* cast before subtracting or dividing natural numbers;
* add `BddAbove` / `Set.Nonempty` before `sSup`, and a finiteness hypothesis before `toReal`.
-/

open MeasureTheory Set

namespace JunkValueKit

/-! ## Series and products -/

/-- A divergent `∑'` is `0`. -/
theorem tsum_of_divergent {f : ℕ → ℝ} (h : ¬ Summable f) : ∑' n, f n = 0 :=
  tsum_eq_zero_of_not_summable h

/-- The harmonic series has `∑'` equal to `0`. -/
theorem tsum_harmonic : ∑' n : ℕ, (1 : ℝ) / (n : ℝ) = 0 :=
  tsum_eq_zero_of_not_summable Real.not_summable_one_div_natCast

/-- A non-multipliable `∏'` is `1`. -/
theorem tprod_of_not_multipliable {f : ℕ → ℝ} (h : ¬ Multipliable f) : ∏' n, f n = 1 :=
  tprod_eq_one_of_not_multipliable h

/-- Guarded form: `HasSum f a` pins the value of `∑'`. -/
theorem tsum_of_hasSum {f : ℕ → ℝ} {a : ℝ} (h : HasSum f a) : ∑' n, f n = a := h.tsum_eq

/-- A nonzero `∑'` certifies summability. -/
theorem summable_of_tsum_ne_zero {f : ℕ → ℝ} (h : ∑' n, f n ≠ 0) : Summable f := by
  by_contra hn
  exact h (tsum_eq_zero_of_not_summable hn)

/-- A `∏'` different from `1` certifies multipliability. -/
theorem multipliable_of_tprod_ne_one {f : ℕ → ℝ} (h : ∏' n, f n ≠ 1) : Multipliable f := by
  by_contra hn
  exact h (tprod_eq_one_of_not_multipliable hn)

/-! ## Integrals -/

/-- The integral of a non-integrable function is `0`. -/
theorem integral_of_not_integrable {f : ℝ → ℝ} (h : ¬ Integrable f) : ∫ t, f t = 0 :=
  integral_undef h

/-- A nonzero integral certifies integrability (the usual benign use of `integral_undef`). -/
theorem integrable_of_integral_ne_zero {f : ℝ → ℝ} (h : ∫ t, f t ≠ 0) : Integrable f := by
  by_contra hn
  exact h (integral_undef hn)

/-- The spike `t ↦ t^(-1/2)` on `(0, δ)`: integrable, but its square is not. -/
noncomputable def spike (δ : ℝ) : ℝ → ℝ := (Ioo 0 δ).indicator fun t : ℝ => t ^ (-(1 / 2) : ℝ)

theorem spike_nonneg (δ t : ℝ) : 0 ≤ spike δ t := by
  by_cases ht : t ∈ Ioo 0 δ
  · simpa [spike, ht] using Real.rpow_nonneg ht.1.le (-(1 / 2) : ℝ)
  · simp [spike, ht]

theorem spike_integrable {δ : ℝ} (hδ : 0 < δ) : Integrable (spike δ) := by
  apply (integrable_indicator_iff measurableSet_Ioo).2
  exact (intervalIntegral.integrableOn_Ioo_rpow_iff hδ).2 (by norm_num)

theorem spike_sq_eq (δ : ℝ) :
    (fun t : ℝ => spike δ t ^ 2) = (Ioo 0 δ).indicator fun t : ℝ => t ^ (-1 : ℝ) := by
  funext t
  by_cases ht : t ∈ Ioo 0 δ
  · simp only [spike, indicator_of_mem ht]
    rw [← Real.rpow_mul_natCast ht.1.le]
    norm_num
  · simp [spike, ht]

theorem spike_sq_not_integrable {δ : ℝ} (hδ : 0 < δ) :
    ¬ Integrable (fun t : ℝ => spike δ t ^ 2) := by
  rw [spike_sq_eq, integrable_indicator_iff measurableSet_Ioo,
    intervalIntegral.integrableOn_Ioo_rpow_iff hδ]
  norm_num

theorem spike_integral_pos {δ : ℝ} (hδ : 0 < δ) : 0 < ∫ t, spike δ t := by
  have hsupp : Function.support (spike δ) = Ioo 0 δ := by
    ext t
    by_cases ht : t ∈ Ioo 0 δ
    · have hp := Real.rpow_pos_of_pos ht.1 (-(1 / 2) : ℝ)
      simp only [Function.mem_support, spike, indicator_of_mem ht, ht, iff_true]
      exact hp.ne'
    · simp [Function.mem_support, spike, ht]
  rw [integral_pos_iff_support_of_nonneg (spike_nonneg δ) (spike_integrable hδ), hsupp,
    Real.volume_Ioo]
  simpa using hδ

/-- **The exploit.** An unguarded L² hypothesis `∫ g² ≤ 1` holds for `a • spike` at every scale
`a`, because the integral of a non-integrable function is `0`. Any bound `∫ g² ≤ 1 → ‖T g‖ ≤ R`
with `T (spike) ≠ 0` and `T` linear is therefore refutable by letting `a → ∞`. -/
theorem unguarded_l2_holds_at_every_scale {δ : ℝ} (hδ : 0 < δ) (a : ℝ) :
    ∫ t, (a * spike δ t) ^ 2 = 0 := by
  have h : (fun t : ℝ => (a * spike δ t) ^ 2) = fun t => a ^ 2 * spike δ t ^ 2 := by
    funext t; ring
  rw [h, integral_const_mul, integral_undef (spike_sq_not_integrable hδ), mul_zero]

/-- Guarded form: `MemLp g 2` fails for the spike. -/
theorem spike_not_memLp {δ : ℝ} (hδ : 0 < δ) : ¬ MemLp (spike δ) 2 volume := by
  intro h
  exact spike_sq_not_integrable hδ ((memLp_two_iff_integrable_sq
    (spike_integrable hδ).aestronglyMeasurable).1 h)

/-- Guarded form: the spike has infinite `eLpNorm` of order `2`, so the hypothesis
`eLpNorm g 2 volume ≤ 1` excludes it at every scale. -/
theorem spike_eLpNorm_two {δ : ℝ} (hδ : 0 < δ) : eLpNorm (spike δ) 2 volume = ⊤ := by
  by_contra hne
  exact spike_not_memLp hδ (memLp_iff.mpr (lt_top_iff_ne_top.2 hne))

/-! ## Derivatives -/

/-- `deriv` of a function that is not differentiable at the point is `0`. -/
theorem deriv_abs_at_zero : deriv (fun x : ℝ => |x|) 0 = 0 :=
  deriv_zero_of_not_differentiableAt not_differentiableAt_abs_zero

/-- A nonzero derivative certifies differentiability. -/
theorem differentiableAt_of_deriv_ne_zero {f : ℝ → ℝ} {x : ℝ} (h : deriv f x ≠ 0) :
    DifferentiableAt ℝ f x := by
  by_contra hn
  exact h (deriv_zero_of_not_differentiableAt hn)

/-- `logDeriv f = f' / f` is `0` at a zero of `f`. -/
theorem logDeriv_at_zero {f : ℝ → ℝ} {x : ℝ} (h : f x = 0) : logDeriv f x = 0 := by
  simp [logDeriv_apply, h]

/-! ## Division, logarithms, square roots, powers -/

theorem div_by_zero : (1 : ℝ) / 0 = 0 := div_zero 1

theorem inv_of_zero : (0 : ℝ)⁻¹ = 0 := inv_zero

theorem log_at_zero : Real.log 0 = 0 := Real.log_zero

theorem log_of_negative : Real.log (-2) = Real.log 2 := Real.log_neg_eq_log 2

theorem sqrt_of_negative : Real.sqrt (-1) = 0 := Real.sqrt_eq_zero_of_nonpos (by norm_num)

theorem rpow_zero_zero : (0 : ℝ) ^ (0 : ℝ) = 1 := Real.rpow_zero 0

/-! ## Natural numbers and integers -/

theorem nat_sub_truncates : (3 : ℕ) - 5 = 0 := by norm_num

theorem nat_sub_cast_ne : ((3 - 5 : ℕ) : ℝ) ≠ (3 : ℝ) - 5 := by norm_num

theorem nat_div_floors : (7 : ℕ) / 2 = 3 := by norm_num

theorem nat_div_zero : (7 : ℕ) / 0 = 0 := Nat.div_zero 7

theorem int_toNat_negative : (-3 : ℤ).toNat = 0 := by decide

/-! ## Suprema and extended reals -/

theorem sSup_unbounded : sSup (Ici (0 : ℝ)) = 0 := Real.sSup_of_not_bddAbove (not_bddAbove_Ici 0)

theorem sSup_of_empty : sSup (∅ : Set ℝ) = 0 := Real.sSup_empty

theorem toReal_of_top : (⊤ : ENNReal).toReal = 0 := ENNReal.toReal_top

/-! ## Poles -/

/-- Mathlib gives `ζ(1)` a finite value. -/
theorem zeta_at_one :
    riemannZeta 1 = (Real.eulerMascheroniConstant - Complex.log (4 * Real.pi)) / 2 :=
  riemannZeta_one

/-- `Γ(0) = 0`; likewise `Γ(-n) = 0` for natural `n`. -/
theorem gamma_at_zero : Complex.Gamma 0 = 0 := Complex.Gamma_zero

theorem gamma_at_neg_nat (n : ℕ) : Complex.Gamma (-n) = 0 := Complex.Gamma_neg_nat_eq_zero n

end JunkValueKit
