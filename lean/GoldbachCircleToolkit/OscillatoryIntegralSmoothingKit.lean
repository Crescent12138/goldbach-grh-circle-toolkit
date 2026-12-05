/-
Copyright (c) 2026 Goldbach Circle Toolkit Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Standalone pure-Mathlib oscillatory integral tests (van der Corput first and
second derivative bounds), triangular (Bartlett) smoothing kernel complex Mellin
transform & quadratic vertical decay, and Type-II close-pair divisor mass &
weighted bilinear bounds.

Standalone pure-Mathlib module (`import Mathlib` only, zero external axioms,
zero `sorry`).

Upstream Provenance & Problems Solved:
1. Section 1 (`oscIntegral_ibp`, `vdc_first_deriv_bound`,
   `vdc_second_deriv_bound`, `vdc_second_deriv_neg_bound`,
   `vdc_second_deriv_abs_bound`, `vdc_cos_first_deriv_bound`,
   `vdc_cos_second_deriv_bound`):
   Distilled and refactored into standalone pure Mathlib (decoupled from GRH
   explicit-formula scaffolding) from `@JasperHuwww` (toolkit PR #3 /
   `lean-goldbach-proofs` Discussion #7167, `TwistedPrimeSumGRH`).
   Solves quantitative oscillatory integral cancellation bounds for
   `int_a^b A(s) exp(i phi(s)) ds` (and real cosine projections) with explicit
   constants `(4 MA + VA) / lam` (1st derivative) and `(10 MA + 2 VA) / sqrt mu`
   (2nd derivative).
2. Section 2 (`triSmoothKernel`, `triSmoothMellin`,
   `integral_triSmoothKernel_eq_one`, `triSmoothMellin_eq_closed_form`,
   `triSmoothMellin_eq_cosh_form`, `triSmoothMellin_norm_le_exp`,
   `triSmoothMellin_norm_le_inv_sq`, `triSmoothMellin_norm_le_min`,
   `triSmoothMellin_imag_axis_bound`):
   Distilled and refactored into standalone pure Mathlib from
   `Conjectures.Goldbach.GmSmoothingKernelMellin` in `lean-goldbach-proofs`
   (`3f0615adc`).
   Solves explicit-formula smoothing with a compactly supported unit-mass
   triangular kernel whose complex Mellin transform admits an exact closed form
   and quadratic vertical decay `<= 4 exp(delta |Re s|) / (delta^2 ||s||^2)`.
3. Section 3 (`prodFiber`, `closePairNeighbors`, `closePairSet`,
   `nearDiagPairSet`, `card_prodFiber_le_divisors`,
   `card_closePairNeighbors_le_divisor_window`,
   `card_closePairNeighbors_le_two_mul_D_mul_T`, `card_closePairSet_le`,
   `weighted_closePair_mass_le`, `bilinear_closePair_mass_le`,
   `bilinear_nearDiag_mass_le`):
   Distilled and generalized into standalone pure Mathlib from
   `Type2ClosePairDivisorMass` (`@houmy555809`, `lean-goldbach-proofs` PR #7187).
   Solves off-diagonal close-pair (`0 < |m1 n1 - m2 n2| <= D`) and full
   near-diagonal (`|m1 n1 - m2 n2| <= D`) bilinear Type-II divisor mass bounds
   in terms of the divisor function and L2 norms of the coefficient sequences.
-/
import Mathlib

namespace GoldbachCircleToolkit

open Finset MeasureTheory Set Filter
open scoped BigOperators Interval Topology

noncomputable section

/-! ## Section 1: Pure-Mathlib Van der Corput 1st & 2nd Derivative Tests -/

private theorem norm_cexp_ofReal_mul_I (t : ℝ) :
    ‖Complex.exp ((t : ℂ) * Complex.I)‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I t

private theorem oscIntegral_ibp_local {A φ g A' g' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hA : ∀ s ∈ Set.uIcc a b, HasDerivAt A (A' s) s)
    (hφ : ∀ s, HasDerivAt φ (g s) s)
    (hg : ∀ s, HasDerivAt g (g' s) s)
    (hA'c : ContinuousOn A' (Set.uIcc a b)) (hg'c : Continuous g')
    (hg0 : ∀ s ∈ Set.Icc a b, g s ≠ 0) :
    ∫ s in a..b, (A s : ℂ) * Complex.exp ((φ s : ℂ) * Complex.I) =
      ((A b / g b : ℝ) : ℂ) * (-Complex.I) * Complex.exp ((φ b : ℂ) * Complex.I) -
      ((A a / g a : ℝ) : ℂ) * (-Complex.I) * Complex.exp ((φ a : ℂ) * Complex.I) -
      ∫ s in a..b, (((A' s * g s - A s * g' s) / g s ^ 2 : ℝ) : ℂ) * (-Complex.I) *
        Complex.exp ((φ s : ℂ) * Complex.I) := by
  have hgc : Continuous g := continuous_iff_continuousAt.mpr fun s ↦ (hg s).continuousAt
  have hφc : Continuous φ := continuous_iff_continuousAt.mpr fun s ↦ (hφ s).continuousAt
  have hAc : ContinuousOn A (Set.uIcc a b) := fun s hs ↦ (hA s hs).continuousAt.continuousWithinAt
  have hud : ∀ s ∈ Set.uIcc a b,
      HasDerivAt (fun t ↦ ((A t / g t : ℝ) : ℂ) * (-Complex.I))
        ((((A' s * g s - A s * g' s) / g s ^ 2 : ℝ) : ℂ) * (-Complex.I)) s := by
    intro s hs
    have hn := hg0 s (by simpa only [Set.uIcc_of_le hab] using hs)
    exact (((hA s hs).div (hg s) hn).ofReal_comp).mul_const (-Complex.I)
  have hvd : ∀ s ∈ Set.uIcc a b,
      HasDerivAt (fun t ↦ Complex.exp ((φ t : ℂ) * Complex.I))
        (Complex.exp ((φ s : ℂ) * Complex.I) * ((g s : ℂ) * Complex.I)) s := by
    intro s _
    exact (((hφ s).ofReal_comp).mul_const Complex.I).cexp
  have hnum : ContinuousOn (fun s ↦ A' s * g s - A s * g' s) (Set.uIcc a b) :=
    (hA'c.mul hgc.continuousOn).sub (hAc.mul hg'c.continuousOn)
  have hden : Continuous (fun s ↦ g s ^ 2) := hgc.pow 2
  have hcr : ContinuousOn (fun s ↦ (A' s * g s - A s * g' s) / g s ^ 2) (Set.uIcc a b) := by
    exact hnum.div hden.continuousOn (fun s hs =>
      pow_ne_zero 2 (hg0 s (by simpa only [Set.uIcc_of_le hab] using hs)))
  have hu'i : IntervalIntegrable
      (fun s ↦ (((A' s * g s - A s * g' s) / g s ^ 2 : ℝ) : ℂ) * (-Complex.I)) volume a b :=
    ((Complex.continuous_ofReal.comp_continuousOn hcr).mul continuousOn_const).intervalIntegrable
  have hv'i : IntervalIntegrable
      (fun s ↦ Complex.exp ((φ s : ℂ) * Complex.I) * ((g s : ℂ) * Complex.I)) volume a b :=
    (by fun_prop : Continuous fun s ↦ Complex.exp ((φ s : ℂ) * Complex.I) *
      ((g s : ℂ) * Complex.I)).intervalIntegrable a b
  have hparts := intervalIntegral.integral_mul_deriv_eq_deriv_mul hud hvd hu'i hv'i
  have heq : Set.EqOn
      (fun s ↦ ((A s / g s : ℝ) : ℂ) * (-Complex.I) *
        (Complex.exp ((φ s : ℂ) * Complex.I) * ((g s : ℂ) * Complex.I)))
      (fun s ↦ (A s : ℂ) * Complex.exp ((φ s : ℂ) * Complex.I)) (Set.uIcc a b) := by
    intro s hs
    rw [Set.uIcc_of_le hab] at hs
    have hgs : (g s : ℂ) ≠ 0 := by exact_mod_cast hg0 s hs
    simp only
    push_cast
    field_simp [hgs]
    ring_nf
    rw [Complex.I_sq]
    ring
  rw [intervalIntegral.integral_congr heq] at hparts
  exact hparts

/-- Integration by parts for a smooth oscillatory integral `int_a^b A(s) exp(i phi(s)) ds`
whose phase derivative `g = phi'` does not vanish on `[a, b]`. -/
theorem oscIntegral_ibp {A φ g A' g' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hA : ∀ s, HasDerivAt A (A' s) s)
    (hφ : ∀ s, HasDerivAt φ (g s) s)
    (hg : ∀ s, HasDerivAt g (g' s) s)
    (hA'c : Continuous A') (hg'c : Continuous g')
    (hg0 : ∀ s ∈ Set.Icc a b, g s ≠ 0) :
    ∫ s in a..b, (A s : ℂ) * Complex.exp ((φ s : ℂ) * Complex.I) =
      ((A b / g b : ℝ) : ℂ) * (-Complex.I) * Complex.exp ((φ b : ℂ) * Complex.I) -
      ((A a / g a : ℝ) : ℂ) * (-Complex.I) * Complex.exp ((φ a : ℂ) * Complex.I) -
      ∫ s in a..b, (((A' s * g s - A s * g' s) / g s ^ 2 : ℝ) : ℂ) * (-Complex.I) *
        Complex.exp ((φ s : ℂ) * Complex.I) :=
  oscIntegral_ibp_local hab (fun s _ ↦ hA s) hφ hg hA'c.continuousOn hg'c hg0

/-- Two nonstationary integrations by parts with the amplitude flat at the endpoints. -/
private theorem oscIntegral_ibp_twice {A A' A'' φ g g' g'' : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b)
    (hA : ∀ s, HasDerivAt A (A' s) s) (hA' : ∀ s, HasDerivAt A' (A'' s) s)
    (hφ : ∀ s, HasDerivAt φ (g s) s)
    (hg : ∀ s, HasDerivAt g (g' s) s) (hg' : ∀ s, HasDerivAt g' (g'' s) s)
    (hA''c : Continuous A'') (hg''c : Continuous g'')
    (hg0 : ∀ s ∈ Set.Icc a b, g s ≠ 0)
    (hAa : A a = 0) (hAb : A b = 0) (hA'a : A' a = 0) (hA'b : A' b = 0) :
    ∫ s in a..b, (A s : ℂ) * Complex.exp ((φ s : ℂ) * Complex.I) =
      -(∫ s in a..b,
        ((A'' s / g s ^ 2 - 3 * A' s * g' s / g s ^ 3 -
          A s * g'' s / g s ^ 3 + 3 * A s * (g' s)^2 / g s ^ 4 : ℝ) : ℂ) *
          Complex.exp ((φ s : ℂ) * Complex.I)) := by
  let B : ℝ → ℝ := fun s ↦ (A' s * g s - A s * g' s) / g s ^ 2
  let B' : ℝ → ℝ := fun s =>
    ((A'' s * g s - A s * g'' s) * g s ^ 2 -
      (A' s * g s - A s * g' s) * (2 * g s * g' s)) / (g s ^ 2)^2
  have hAc : Continuous A := continuous_iff_continuousAt.mpr fun s ↦ (hA s).continuousAt
  have hA'c : Continuous A' := continuous_iff_continuousAt.mpr fun s ↦ (hA' s).continuousAt
  have hgc : Continuous g := continuous_iff_continuousAt.mpr fun s ↦ (hg s).continuousAt
  have hg'c : Continuous g' := continuous_iff_continuousAt.mpr fun s ↦ (hg' s).continuousAt
  have hz : ∀ s ∈ Set.uIcc a b, g s ≠ 0 := by
    simpa only [Set.uIcc_of_le hab] using hg0
  have hB : ∀ s ∈ Set.uIcc a b, HasDerivAt B (B' s) s := by
    intro s hs
    have H := (((hA' s).mul (hg s)).sub ((hA s).mul (hg' s))).div
      ((hg s).pow 2) (pow_ne_zero 2 (hz s hs))
    convert H using 1
    dsimp [B']
    ring
  have hB'c : ContinuousOn B' (Set.uIcc a b) := by
    unfold B'
    apply ContinuousOn.div
    · apply Continuous.continuousOn
      exact (((hA''c.mul hgc).sub (hAc.mul hg''c)).mul (hgc.pow 2)).sub
        (((hA'c.mul hgc).sub (hAc.mul hg'c)).mul ((continuous_const.mul hgc).mul hg'c))
    · exact ((hgc.pow 2).pow 2).continuousOn
    · exact fun s hs ↦ pow_ne_zero 2 (pow_ne_zero 2 (hz s hs))
  have h1 := oscIntegral_ibp_local hab (fun s _ ↦ hA s) hφ hg hA'c.continuousOn
    hg'c hg0
  have h2 := oscIntegral_ibp_local hab hB hφ hg hB'c hg'c hg0
  have hBa : B a = 0 := by simp [B, hAa, hA'a]
  have hBb : B b = 0 := by simp [B, hAb, hA'b]
  simp only [hAa, hAb, zero_div, Complex.ofReal_zero, zero_mul, sub_self, zero_sub] at h1
  simp only [hBa, hBb, zero_div, Complex.ofReal_zero, zero_mul, sub_self, zero_sub] at h2
  change _ = -(∫ s in a..b, (B s : ℂ) * (-Complex.I) *
    Complex.exp ((φ s : ℂ) * Complex.I)) at h1
  let C : ℝ → ℝ := fun s ↦ (B' s * g s - B s * g' s) / g s ^ 2
  change _ = -(∫ s in a..b, (C s : ℂ) * (-Complex.I) *
    Complex.exp ((φ s : ℂ) * Complex.I)) at h2
  rw [h1]
  simp_rw [mul_right_comm _ (-Complex.I) (Complex.exp _),
    intervalIntegral.integral_mul_const, h2, neg_mul, neg_neg]
  have heq : Set.EqOn (fun s ↦ (C s : ℂ) * (-Complex.I) *
      Complex.exp ((φ s : ℂ) * Complex.I))
      (fun s ↦ ((A'' s / g s ^ 2 - 3 * A' s * g' s / g s ^ 3 -
          A s * g'' s / g s ^ 3 + 3 * A s * (g' s)^2 / g s ^ 4 : ℝ) : ℂ) *
            Complex.exp ((φ s : ℂ) * Complex.I) * (-Complex.I)) (Set.uIcc a b) := by
    intro s hs
    have hf : C s = A'' s / g s ^ 2 - 3 * A' s * g' s / g s ^ 3 -
          A s * g'' s / g s ^ 3 + 3 * A s * (g' s)^2 / g s ^ 4 := by
      dsimp [C, B, B']
      field_simp [hz s hs]; ring
    dsimp only
    rw [hf, mul_right_comm]
  rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_mul_const,
    mul_assoc]
  have hi : (-Complex.I) * (-Complex.I) = -1 := by
    rw [neg_mul_neg, ← pow_two, Complex.I_sq]
  rw [hi, mul_neg_one]


private theorem fraction_bound {x y D E : ℝ} (hx : x ≤ y) (hy : 0 ≤ y)
    (hE : 0 < E) (hDE : E ≤ D) : x / D ≤ y / E :=
  (div_le_div_of_nonneg_right hx (hE.le.trans hDE)).trans
    (div_le_div_of_nonneg_left hy hE hDE)

private theorem abs_ibpTwice_amplitude_le {A₀ A₁ A₂ g₀ g₁ g₂ p M₀ M₁ M₂ : ℝ}
    (hp : 0 < p) (hg₀ : p ≤ |g₀|) (hg₁ : |g₁| ≤ p) (hg₂ : |g₂| ≤ p)
    (hA₀ : |A₀| ≤ M₀) (hA₁ : |A₁| ≤ M₁) (hA₂ : |A₂| ≤ M₂) :
    |A₂ / g₀ ^ 2 - 3 * A₁ * g₁ / g₀ ^ 3 -
      A₀ * g₂ / g₀ ^ 3 + 3 * A₀ * g₁ ^ 2 / g₀ ^ 4| ≤
        (M₂ + 3 * M₁ + 4 * M₀) / p ^ 2 := by
  have hM₀ : 0 ≤ M₀ := (abs_nonneg _).trans hA₀
  have hM₁ : 0 ≤ M₁ := (abs_nonneg _).trans hA₁
  have hM₂ : 0 ≤ M₂ := (abs_nonneg _).trans hA₂
  have hden (n : ℕ) : p ^ n ≤ |g₀| ^ n := pow_le_pow_left₀ hp.le hg₀ n
  have hnum₁ : 3 * |A₁| * |g₁| ≤ 3 * M₁ * p := by gcongr
  have hnum₀ : |A₀| * |g₂| ≤ M₀ * p := by gcongr
  have hnum₀' : 3 * |A₀| * |g₁| ^ 2 ≤ 3 * M₀ * p ^ 2 := by gcongr
  have hterm₂ : |A₂ / g₀ ^ 2| ≤ M₂ / p ^ 2 := by
    rw [abs_div, abs_pow]
    exact fraction_bound hA₂ hM₂ (pow_pos hp 2) (hden 2)
  have hcancel (y : ℝ) (n : ℕ) :
      y * p ^ n / p ^ (2 + n) = y / p ^ 2 := by
    rw [pow_add]
    field_simp [hp.ne']
  have hterm₁ : |3 * A₁ * g₁ / g₀ ^ 3| ≤ (3 * M₁) / p ^ 2 := by
    rw [abs_div, abs_mul, abs_mul, abs_pow, abs_of_nonneg (by norm_num : 0 ≤ (3 : ℝ))]
    have hb : 3 * |A₁| * |g₁| / |g₀| ^ 3 ≤ 3 * M₁ * p / p ^ 3 :=
      fraction_bound hnum₁ (by positivity) (pow_pos hp 3) (hden 3)
    rw [show (3 * M₁ * p) / p ^ 3 = (3 * M₁) / p ^ 2 by simpa only [pow_one] using hcancel (3 * M₁) 1] at hb
    exact hb
  have hterm₀ : |A₀ * g₂ / g₀ ^ 3| ≤ M₀ / p ^ 2 := by
    rw [abs_div, abs_mul, abs_pow]
    have hb : |A₀| * |g₂| / |g₀| ^ 3 ≤ M₀ * p / p ^ 3 :=
      fraction_bound hnum₀ (by positivity) (pow_pos hp 3) (hden 3)
    rw [show (M₀ * p) / p ^ 3 = M₀ / p ^ 2 by simpa only [pow_one] using hcancel M₀ 1] at hb
    exact hb
  have hterm₀' : |3 * A₀ * g₁ ^ 2 / g₀ ^ 4| ≤ (3 * M₀) / p ^ 2 := by
    rw [abs_div, abs_mul, abs_mul, abs_pow, abs_pow,
      abs_of_nonneg (by norm_num : 0 ≤ (3 : ℝ))]
    have hb : 3 * |A₀| * |g₁| ^ 2 / |g₀| ^ 4 ≤ 3 * M₀ * p ^ 2 / p ^ 4 :=
      fraction_bound hnum₀' (by positivity) (pow_pos hp 4) (hden 4)
    have hc : 3 * M₀ * p ^ 2 / p ^ 4 = 3 * M₀ / p ^ 2 := hcancel (3 * M₀) 2
    rw [hc] at hb
    exact hb
  have triangle_sub (x y : ℝ) : |x - y| ≤ |x| + |y| := by
    simpa only [sub_eq_add_neg, abs_neg] using (abs_add_le x (-y))
  let W := A₂ / g₀ ^ 2
  let X := 3 * A₁ * g₁ / g₀ ^ 3
  let Y := A₀ * g₂ / g₀ ^ 3
  let Z := 3 * A₀ * g₁ ^ 2 / g₀ ^ 4
  have htri₁ : |W - X - Y + Z| ≤ |W - X - Y| + |Z| := abs_add_le _ _
  have htri₂ : |W - X - Y| + |Z| ≤ |W - X| + |Y| + |Z| :=
    add_le_add (triangle_sub (W - X) Y) le_rfl
  have htri₃ : |W - X| + |Y| + |Z| ≤ |W| + |X| + |Y| + |Z| :=
    add_le_add (add_le_add (triangle_sub W X) le_rfl) le_rfl
  have htri₄ : |W| + |X| + |Y| + |Z| ≤
      M₂ / p ^ 2 + (3 * M₁) / p ^ 2 + M₀ / p ^ 2 + (3 * M₀) / p ^ 2 :=
    add_le_add (add_le_add (add_le_add hterm₂ hterm₁) hterm₀) hterm₀'
  have hEq : M₂ / p ^ 2 + (3 * M₁) / p ^ 2 + M₀ / p ^ 2 + (3 * M₀) / p ^ 2 =
      (M₂ + 3 * M₁ + 4 * M₀) / p ^ 2 := by
    simp only [← add_div]
    congr 1
    ring
  change |W - X - Y + Z| ≤ _
  rw [← hEq]
  exact htri₁.trans (htri₂.trans (htri₃.trans htri₄))

/-- Two integrations by parts give an inverse-square bound when the amplitude
and its derivative vanish at the endpoints and the phase is nonstationary. -/
theorem norm_oscIntegral_le_ibp_twice {A A' A'' φ g g' g'' : ℝ → ℝ}
    {a b p M₀ M₁ M₂ : ℝ} (hab : a ≤ b) (hp : 0 < p)
    (hA : ∀ s, HasDerivAt A (A' s) s) (hA' : ∀ s, HasDerivAt A' (A'' s) s)
    (hφ : ∀ s, HasDerivAt φ (g s) s)
    (hg : ∀ s, HasDerivAt g (g' s) s) (hg' : ∀ s, HasDerivAt g' (g'' s) s)
    (hA''c : Continuous A'') (hg''c : Continuous g'')
    (hAa : A a = 0) (hAb : A b = 0) (hA'a : A' a = 0) (hA'b : A' b = 0)
    (hbounds : ∀ s ∈ Icc a b,
      p ≤ |g s| ∧ |g' s| ≤ p ∧ |g'' s| ≤ p ∧ |A s| ≤ M₀ ∧ |A' s| ≤ M₁ ∧ |A'' s| ≤ M₂) :
    ‖∫ s in a..b, (A s : ℂ) * Complex.exp ((φ s : ℂ) * Complex.I)‖ ≤
      (M₂ + 3 * M₁ + 4 * M₀) / p ^ 2 * (b - a) := by
  have hg0 : ∀ s ∈ Icc a b, g s ≠ 0 := fun s hs =>
    abs_pos.mp (hp.trans_le (hbounds s hs).1)
  rw [oscIntegral_ibp_twice hab hA hA' hφ hg hg' hA''c hg''c hg0 hAa hAb hA'a hA'b,
    norm_neg, ← abs_of_nonneg (sub_nonneg.mpr hab)]
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro s hs
  have hs' : s ∈ Icc a b := by
    rw [uIoc_of_le hab] at hs
    exact Ioc_subset_Icc_self hs
  rcases hbounds s hs' with ⟨h₀, h₁, h₂, ha₀, ha₁, ha₂⟩
  simp only [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
    Real.norm_eq_abs]
  exact abs_ibpTwice_amplitude_le hp h₀ h₁ h₂ ha₀ ha₁ ha₂

private theorem int_abs_deriv_div_sq_le_two_div {g g' : ℝ → ℝ} {a b lam : ℝ}
    (hab : a ≤ b) (hlam : 0 < lam)
    (hg : ∀ s, HasDerivAt g (g' s) s) (hg'c : Continuous g')
    (hsign : (∀ s ∈ Set.Icc a b, 0 ≤ g' s) ∨ (∀ s ∈ Set.Icc a b, g' s ≤ 0))
    (hgl : ∀ s ∈ Set.Icc a b, lam ≤ |g s|) :
    ∫ s in a..b, |g' s| / g s ^ 2 ≤ 2 / lam := by
  have hg0 : ∀ s ∈ Set.Icc a b, g s ≠ 0 := fun s hs h => by
    have h1 := hgl s hs
    rw [h, abs_zero] at h1
    linarith
  have hgc : Continuous g := continuous_iff_continuousAt.mpr fun s => (hg s).continuousAt
  have hrecip : ∀ s ∈ Set.uIcc a b, HasDerivAt (fun t => -(g t)⁻¹) (g' s / g s ^ 2) s := by
    intro s hs
    rw [Set.uIcc_of_le hab] at hs
    have h1 := ((hg s).inv (hg0 s hs)).neg
    convert h1 using 1
    ring
  have hrc : ContinuousOn (fun s => g' s / g s ^ 2) (Set.uIcc a b) := by
    rw [Set.uIcc_of_le hab]
    exact hg'c.continuousOn.div (hgc.pow 2).continuousOn (fun s hs => pow_ne_zero 2 (hg0 s hs))
  have hFTC : ∫ s in a..b, g' s / g s ^ 2 = -(g b)⁻¹ - -(g a)⁻¹ :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hrecip hrc.intervalIntegrable
  have hinv : ∀ s ∈ Set.Icc a b, |(g s)⁻¹| ≤ 1 / lam := by
    intro s hs
    rw [abs_inv, ← one_div]
    exact div_le_div_of_nonneg_left zero_le_one hlam (hgl s hs)
  obtain ⟨hb1, hb2⟩ := abs_le.mp (hinv b ⟨hab, le_rfl⟩)
  obtain ⟨ha1, ha2⟩ := abs_le.mp (hinv a ⟨le_rfl, hab⟩)
  have h2 : 2 / lam = 1 / lam + 1 / lam := by ring
  rcases hsign with hpos | hneg
  · have hEq : ∫ s in a..b, |g' s| / g s ^ 2 = ∫ s in a..b, g' s / g s ^ 2 := by
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [Set.uIcc_of_le hab] at hs
      simp only [abs_of_nonneg (hpos s hs)]
    rw [hEq, hFTC]
    linarith
  · have hEq : ∫ s in a..b, |g' s| / g s ^ 2 = -∫ s in a..b, g' s / g s ^ 2 := by
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [Set.uIcc_of_le hab] at hs
      simp only [abs_of_nonpos (hneg s hs), neg_div]
    rw [hEq, hFTC]
    linarith

/-- Van der Corput first-derivative test:
if `phi' = g` has monotone sign (`0 <= g'` or `g' <= 0`) and `|g| >= lam > 0` on `[a, b]`,
with `|A| <= MA` and `int_a^b |A'| <= VA`, then
`||int_a^b A(s) exp(i phi(s)) ds|| <= (4 * MA + VA) / lam`. -/
theorem vdc_first_deriv_bound {A φ g A' g' : ℝ → ℝ} {a b lam MA VA : ℝ} (hab : a ≤ b)
    (hA : ∀ s, HasDerivAt A (A' s) s)
    (hφ : ∀ s, HasDerivAt φ (g s) s)
    (hg : ∀ s, HasDerivAt g (g' s) s)
    (hA'c : Continuous A') (hg'c : Continuous g')
    (hlam : 0 < lam)
    (hsign : (∀ s ∈ Set.Icc a b, 0 ≤ g' s) ∨ (∀ s ∈ Set.Icc a b, g' s ≤ 0))
    (hgl : ∀ s ∈ Set.Icc a b, lam ≤ |g s|)
    (hMA : ∀ s ∈ Set.Icc a b, |A s| ≤ MA)
    (hVA : ∫ s in a..b, |A' s| ≤ VA) :
    ‖∫ s in a..b, (A s : ℂ) * Complex.exp ((φ s : ℂ) * Complex.I)‖ ≤
      (4 * MA + VA) / lam := by
  have hg0 : ∀ s ∈ Set.Icc a b, g s ≠ 0 := fun s hs h => by
    have h1 := hgl s hs
    rw [h, abs_zero] at h1
    linarith
  have hgc : Continuous g := continuous_iff_continuousAt.mpr fun s => (hg s).continuousAt
  have hφc : Continuous φ := continuous_iff_continuousAt.mpr fun s => (hφ s).continuousAt
  have hAc : Continuous A := continuous_iff_continuousAt.mpr fun s => (hA s).continuousAt
  have hMA0 : 0 ≤ MA := (abs_nonneg _).trans (hMA a ⟨le_rfl, hab⟩)
  rw [oscIntegral_ibp hab hA hφ hg hA'c hg'c hg0]
  have hnu : ∀ s ∈ Set.Icc a b,
      ‖((A s / g s : ℝ) : ℂ) * (-Complex.I) * Complex.exp ((φ s : ℂ) * Complex.I)‖ ≤
        MA / lam := by
    intro s hs
    rw [norm_mul, norm_cexp_ofReal_mul_I, mul_one, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, norm_neg, Complex.norm_I, mul_one, abs_div]
    rw [div_le_div_iff₀ (abs_pos.mpr (hg0 s hs)) hlam]
    exact mul_le_mul (hMA s hs) (hgl s hs) hlam.le hMA0
  have hpt : ∀ s ∈ Set.Icc a b,
      ‖(((A' s * g s - A s * g' s) / g s ^ 2 : ℝ) : ℂ) * (-Complex.I) *
        Complex.exp ((φ s : ℂ) * Complex.I)‖ ≤
        |A' s| / lam + MA * (|g' s| / g s ^ 2) := by
    intro s hs
    have hgs := hg0 s hs
    have hga : 0 < |g s| := abs_pos.mpr hgs
    rw [norm_mul, norm_cexp_ofReal_mul_I, mul_one, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, norm_neg, Complex.norm_I, mul_one]
    have hsq : 0 < g s ^ 2 := by positivity
    rw [abs_div, abs_of_pos hsq]
    have h1 : |A' s * g s - A s * g' s| ≤ |A' s| * |g s| + |A s| * |g' s| := by
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_mul]
    have h2 : |A' s| * |g s| / g s ^ 2 = |A' s| / |g s| := by
      rw [← sq_abs (g s)]
      field_simp [hga.ne']
    have h3 : |A' s| / |g s| ≤ |A' s| / lam :=
      div_le_div_of_nonneg_left (abs_nonneg _) hlam (hgl s hs)
    have h4 : |A s| * |g' s| / g s ^ 2 ≤ MA * (|g' s| / g s ^ 2) := by
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_right (hMA s hs) (by positivity)
    calc |A' s * g s - A s * g' s| / g s ^ 2
        ≤ (|A' s| * |g s| + |A s| * |g' s|) / g s ^ 2 := div_le_div_of_nonneg_right h1 hsq.le
      _ = |A' s| * |g s| / g s ^ 2 + |A s| * |g' s| / g s ^ 2 := by rw [add_div]
      _ ≤ |A' s| / lam + MA * (|g' s| / g s ^ 2) := by rw [h2]; linarith
  have habsint := int_abs_deriv_div_sq_le_two_div hab hlam hg hg'c hsign hgl
  have hi1 : IntervalIntegrable (fun s => |A' s| / lam) volume a b :=
    (hA'c.abs.div_const lam).intervalIntegrable a b
  have hi2 : IntervalIntegrable (fun s => MA * (|g' s| / g s ^ 2)) volume a b := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hab]
    exact continuousOn_const.mul (hg'c.abs.continuousOn.div (hgc.pow 2).continuousOn
      (fun s hs => pow_ne_zero 2 (hg0 s hs)))
  have hnum : Continuous (fun s => A' s * g s - A s * g' s) :=
    (hA'c.mul hgc).sub (hAc.mul hg'c)
  have hden : Continuous (fun s => g s ^ 2) := hgc.pow 2
  have hcr : ContinuousOn (fun s => (A' s * g s - A s * g' s) / g s ^ 2) (Set.uIcc a b) := by
    rw [Set.uIcc_of_le hab]
    exact hnum.continuousOn.div hden.continuousOn (fun s hs => pow_ne_zero 2 (hg0 s hs))
  have hint :
      ‖∫ s in a..b, (((A' s * g s - A s * g' s) / g s ^ 2 : ℝ) : ℂ) * (-Complex.I) *
        Complex.exp ((φ s : ℂ) * Complex.I)‖ ≤ VA / lam + MA * (2 / lam) := by
    calc _ ≤ ∫ s in a..b,
          ‖(((A' s * g s - A s * g' s) / g s ^ 2 : ℝ) : ℂ) * (-Complex.I) *
            Complex.exp ((φ s : ℂ) * Complex.I)‖ :=
          intervalIntegral.norm_integral_le_integral_norm hab
      _ ≤ ∫ s in a..b, (|A' s| / lam + MA * (|g' s| / g s ^ 2)) := by
          refine intervalIntegral.integral_mono_on hab ?_ (hi1.add hi2) hpt
          refine ContinuousOn.intervalIntegrable ?_
          refine ContinuousOn.norm ?_
          exact ((Complex.continuous_ofReal.comp_continuousOn hcr).mul continuousOn_const).mul
            (by fun_prop)
      _ = (∫ s in a..b, |A' s|) / lam + MA * ∫ s in a..b, |g' s| / g s ^ 2 := by
          rw [intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_div,
            intervalIntegral.integral_const_mul]
      _ ≤ VA / lam + MA * (2 / lam) := by gcongr
  calc _ ≤ ‖((A b / g b : ℝ) : ℂ) * (-Complex.I) * Complex.exp ((φ b : ℂ) * Complex.I)‖ +
        ‖((A a / g a : ℝ) : ℂ) * (-Complex.I) * Complex.exp ((φ a : ℂ) * Complex.I)‖ +
        ‖∫ s in a..b, (((A' s * g s - A s * g' s) / g s ^ 2 : ℝ) : ℂ) * (-Complex.I) *
          Complex.exp ((φ s : ℂ) * Complex.I)‖ := by
        refine (norm_sub_le _ _).trans ?_
        gcongr
        exact norm_sub_le _ _
    _ ≤ MA / lam + MA / lam + (VA / lam + MA * (2 / lam)) := by
        gcongr
        · exact hnu b ⟨hab, le_rfl⟩
        · exact hnu a ⟨le_rfl, hab⟩
    _ = (4 * MA + VA) / lam := by ring

private theorem exists_monotone_crossing {g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hgc : Continuous g) (hmono : MonotoneOn g (Set.Icc a b)) (L : ℝ) :
    ∃ c ∈ Set.Icc a b,
      (c = a ∨ ∀ s ∈ Set.Icc a c, g s ≤ L) ∧ (c = b ∨ ∀ s ∈ Set.Icc c b, L ≤ g s) := by
  by_cases h1 : L ≤ g a
  · refine ⟨a, ⟨le_rfl, hab⟩, Or.inl rfl,
      Or.inr fun s hs => h1.trans (hmono ⟨le_rfl, hab⟩ hs hs.1)⟩
  by_cases h2 : g b ≤ L
  · refine ⟨b, ⟨hab, le_rfl⟩,
      Or.inr fun s hs => (hmono hs ⟨hab, le_rfl⟩ hs.2).trans h2, Or.inl rfl⟩
  push Not at h1 h2
  obtain ⟨c, hc, hgc'⟩ := intermediate_value_Icc hab hgc.continuousOn ⟨h1.le, h2.le⟩
  refine ⟨c, hc, Or.inr fun s hs => ?_, Or.inr fun s hs => ?_⟩
  · rw [← hgc']; exact hmono ⟨hs.1, hs.2.trans hc.2⟩ hc hs.2
  · rw [← hgc']; exact hmono hc ⟨hc.1.trans hs.1, hs.2⟩ hs.1

/-- Van der Corput second-derivative test (`phi'' >= mu > 0`):
if `g' = phi'' >= mu > 0` on `[a, b]`, `|A| <= MA`, and `int_a^b |A'| <= VA`, then
`||int_a^b A(s) exp(i phi(s)) ds|| <= (10 * MA + 2 * VA) / sqrt mu`. -/
theorem vdc_second_deriv_bound {A φ g A' g' : ℝ → ℝ} {a b mu MA VA : ℝ} (hab : a ≤ b)
    (hA : ∀ s, HasDerivAt A (A' s) s)
    (hφ : ∀ s, HasDerivAt φ (g s) s)
    (hg : ∀ s, HasDerivAt g (g' s) s)
    (hA'c : Continuous A') (hg'c : Continuous g')
    (hmu : 0 < mu) (hg2 : ∀ s ∈ Set.Icc a b, mu ≤ g' s)
    (hMA : ∀ s ∈ Set.Icc a b, |A s| ≤ MA)
    (hVA : ∫ s in a..b, |A' s| ≤ VA) :
    ‖∫ s in a..b, (A s : ℂ) * Complex.exp ((φ s : ℂ) * Complex.I)‖ ≤
      (10 * MA + 2 * VA) / Real.sqrt mu := by
  have hgc : Continuous g := continuous_iff_continuousAt.mpr fun s => (hg s).continuousAt
  have hφc : Continuous φ := continuous_iff_continuousAt.mpr fun s => (hφ s).continuousAt
  have hAc : Continuous A := continuous_iff_continuousAt.mpr fun s => (hA s).continuousAt
  have hMA0 : 0 ≤ MA := (abs_nonneg _).trans (hMA a ⟨le_rfl, hab⟩)
  set ε := Real.sqrt mu with hε
  have hε0 : 0 < ε := Real.sqrt_pos.mpr hmu
  have hdg : ∀ s, HasDerivAt (fun t => g t - mu * t) (g' s - mu) s := by
    intro s
    have h1 : HasDerivAt (fun t => g t - mu * t) (g' s - mu * 1) s :=
      (hg s).sub ((hasDerivAt_id' s).const_mul mu)
    rwa [mul_one] at h1
  have hmono2 : MonotoneOn (fun s => g s - mu * s) (Set.Icc a b) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc a b)
      (hgc.sub (continuous_const.mul continuous_id)).continuousOn ?_ ?_
    · intro s _
      exact (hdg s).differentiableAt.differentiableWithinAt
    · intro s hs
      rw [interior_Icc] at hs
      rw [(hdg s).deriv]
      linarith [hg2 s ⟨hs.1.le, hs.2.le⟩]
  have hmono : MonotoneOn g (Set.Icc a b) := by
    intro x hx y hy hxy
    have h1 := hmono2 hx hy hxy
    simp only at h1
    nlinarith
  have hVA0 : 0 ≤ ∫ s in a..b, |A' s| :=
    intervalIntegral.integral_nonneg hab (fun _ _ => abs_nonneg _)
  have hsub : ∀ c d, a ≤ c → c ≤ d → d ≤ b → ∫ s in c..d, |A' s| ≤ VA := by
    intro c d hac hcd hdb
    refine le_trans ?_ hVA
    exact intervalIntegral.integral_mono_interval hac hcd hdb
      (Filter.Eventually.of_forall fun _ => abs_nonneg _) (hA'c.abs.intervalIntegrable a b)
  set F : ℝ → ℂ := fun s => (A s : ℂ) * Complex.exp ((φ s : ℂ) * Complex.I) with hF
  have hFc : Continuous F := by simp only [hF]; fun_prop
  have hFi : ∀ c d, IntervalIntegrable F volume c d := fun c d => hFc.intervalIntegrable c d
  have hnF : ∀ s ∈ Set.Icc a b, ‖F s‖ ≤ MA := by
    intro s hs
    simp only [hF, norm_mul, norm_cexp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
    exact hMA s hs
  have hpiece : ∀ c d, a ≤ c → c ≤ d → d ≤ b → (∀ s ∈ Set.Icc c d, ε ≤ |g s|) →
      ‖∫ s in c..d, F s‖ ≤ (4 * MA + VA) / ε := by
    intro c d hac hcd hdb hgl
    exact vdc_first_deriv_bound hcd hA hφ hg hA'c hg'c hε0
      (Or.inl fun s hs => hmu.le.trans (hg2 s ⟨hac.trans hs.1, hs.2.trans hdb⟩))
      hgl (fun s hs => hMA s ⟨hac.trans hs.1, hs.2.trans hdb⟩) (hsub c d hac hcd hdb)
  have hbound0 : 0 ≤ (4 * MA + VA) / ε := by
    have hVA_nonneg : 0 ≤ VA := hVA0.trans hVA
    positivity
  obtain ⟨c1, hc1, hL1, hR1⟩ := exists_monotone_crossing hab hgc hmono (-ε)
  obtain ⟨c2, hc2, hL2, hR2⟩ :=
    exists_monotone_crossing hc1.2 hgc (hmono.mono (Set.Icc_subset_Icc hc1.1 le_rfl)) ε
  have hleft : ‖∫ s in a..c1, F s‖ ≤ (4 * MA + VA) / ε := by
    rcases hL1 with h | h
    · rw [h, intervalIntegral.integral_same, norm_zero]; exact hbound0
    · refine hpiece a c1 le_rfl hc1.1 hc1.2 fun s hs => ?_
      have hs' := h s hs
      rw [abs_of_neg (by linarith)]
      linarith
  have hright : ‖∫ s in c2..b, F s‖ ≤ (4 * MA + VA) / ε := by
    rcases hR2 with h | h
    · rw [h, intervalIntegral.integral_same, norm_zero]; exact hbound0
    · refine hpiece c2 b (hc1.1.trans hc2.1) hc2.2 le_rfl fun s hs => ?_
      have hs' := h s hs
      rw [abs_of_pos (by linarith)]
      exact hs'
  have hlen : c2 - c1 ≤ 2 / ε := by
    rcases eq_or_lt_of_le hc2.1 with heq | hlt
    · rw [← heq, sub_self]; positivity
    · have hg1 : -ε ≤ g c1 := by
        rcases hR1 with h | h
        · exfalso; have := hc2.2; rw [h] at hlt; linarith
        · exact h c1 ⟨le_rfl, hc1.2⟩
      have hg2' : g c2 ≤ ε := by
        rcases hL2 with h | h
        · exfalso; rw [h] at hlt; exact lt_irrefl _ hlt
        · exact h c2 ⟨hc2.1, le_rfl⟩
      have hm := hmono2 ⟨hc1.1, hc1.2⟩ ⟨hc1.1.trans hc2.1, hc2.2⟩ hc2.1
      simp only at hm
      have hmu_eq : mu = ε * ε := by rw [hε, Real.mul_self_sqrt hmu.le]
      rw [le_div_iff₀ hε0]
      nlinarith
  have hmid : ‖∫ s in c1..c2, F s‖ ≤ MA * (2 / ε) := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := c1) (b := c2) (C := MA)
      (f := F) (fun s hs => by
        rw [Set.uIoc_of_le hc2.1] at hs
        exact hnF s ⟨hc1.1.trans hs.1.le, hs.2.trans hc2.2⟩)
    rw [abs_of_nonneg (by linarith [hc2.1])] at h
    exact h.trans (mul_le_mul_of_nonneg_left hlen hMA0)
  have hsplit : ∫ s in a..b, F s =
      (∫ s in a..c1, F s) + (∫ s in c1..c2, F s) + ∫ s in c2..b, F s := by
    rw [intervalIntegral.integral_add_adjacent_intervals (hFi a c1) (hFi c1 c2),
      intervalIntegral.integral_add_adjacent_intervals (hFi a c2) (hFi c2 b)]
  calc ‖∫ s in a..b, F s‖
      ≤ ‖∫ s in a..c1, F s‖ + ‖∫ s in c1..c2, F s‖ + ‖∫ s in c2..b, F s‖ := by
        rw [hsplit]
        refine (norm_add_le _ _).trans ?_
        gcongr
        exact norm_add_le _ _
    _ ≤ (4 * MA + VA) / ε + MA * (2 / ε) + (4 * MA + VA) / ε := by gcongr
    _ = (10 * MA + 2 * VA) / ε := by ring

/-- Van der Corput second-derivative test for negative curvature (`phi'' <= -mu < 0`),
obtained by complex conjugation from `vdc_second_deriv_bound`. -/
theorem vdc_second_deriv_neg_bound {A φ g A' g' : ℝ → ℝ} {a b mu MA VA : ℝ} (hab : a ≤ b)
    (hA : ∀ s, HasDerivAt A (A' s) s)
    (hφ : ∀ s, HasDerivAt φ (g s) s)
    (hg : ∀ s, HasDerivAt g (g' s) s)
    (hA'c : Continuous A') (hg'c : Continuous g')
    (hmu : 0 < mu) (hg2 : ∀ s ∈ Set.Icc a b, g' s ≤ -mu)
    (hMA : ∀ s ∈ Set.Icc a b, |A s| ≤ MA)
    (hVA : ∫ s in a..b, |A' s| ≤ VA) :
    ‖∫ s in a..b, (A s : ℂ) * Complex.exp ((φ s : ℂ) * Complex.I)‖ ≤
      (10 * MA + 2 * VA) / Real.sqrt mu := by
  have h := vdc_second_deriv_bound (φ := fun s => -φ s) (g := fun s => -g s) (g' := fun s => -g' s)
    hab hA (fun s => (hφ s).neg) (fun s => (hg s).neg) hA'c hg'c.neg hmu
    (fun s hs => by linarith [hg2 s hs]) hMA hVA
  have heq :
      ∫ s in a..b, (A s : ℂ) * Complex.exp ((φ s : ℂ) * Complex.I) =
        (starRingEnd ℂ) (∫ s in a..b, (A s : ℂ) * Complex.exp (((-φ s : ℝ) : ℂ) * Complex.I)) := by
    rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab, ← integral_conj]
    congr 1
    funext s
    rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_ofReal,
      Complex.conj_I]
    push_cast
    ring_nf
  rw [heq, Complex.norm_conj]
  exact h

/-- Unified signed van der Corput second-derivative test (`phi'' >= mu` or `phi'' <= -mu`). -/
theorem vdc_second_deriv_abs_bound {A φ g A' g' : ℝ → ℝ} {a b mu MA VA : ℝ} (hab : a ≤ b)
    (hA : ∀ s, HasDerivAt A (A' s) s)
    (hφ : ∀ s, HasDerivAt φ (g s) s)
    (hg : ∀ s, HasDerivAt g (g' s) s)
    (hA'c : Continuous A') (hg'c : Continuous g')
    (hmu : 0 < mu)
    (hg2 : (∀ s ∈ Set.Icc a b, mu ≤ g' s) ∨ (∀ s ∈ Set.Icc a b, g' s ≤ -mu))
    (hMA : ∀ s ∈ Set.Icc a b, |A s| ≤ MA)
    (hVA : ∫ s in a..b, |A' s| ≤ VA) :
    ‖∫ s in a..b, (A s : ℂ) * Complex.exp ((φ s : ℂ) * Complex.I)‖ ≤
      (10 * MA + 2 * VA) / Real.sqrt mu := by
  rcases hg2 with hpos | hneg
  · exact vdc_second_deriv_bound hab hA hφ hg hA'c hg'c hmu hpos hMA hVA
  · exact vdc_second_deriv_neg_bound hab hA hφ hg hA'c hg'c hmu hneg hMA hVA

private theorem abs_integral_mul_cos_le_norm_exp {A φ : ℝ → ℝ} {a b : ℝ}
    (hAc : Continuous A) (hφc : Continuous φ) :
    |∫ s in a..b, A s * Real.cos (φ s)| ≤
      ‖∫ s in a..b, (A s : ℂ) * Complex.exp ((φ s : ℂ) * Complex.I)‖ := by
  have hInt : IntervalIntegrable
      (fun s => (A s : ℂ) * Complex.exp ((φ s : ℂ) * Complex.I)) volume a b :=
    (by fun_prop : Continuous fun s => (A s : ℂ) * Complex.exp ((φ s : ℂ) * Complex.I)).intervalIntegrable a b
  have hRe :
      (∫ s in a..b, A s * Real.cos (φ s)) =
        (∫ s in a..b, (A s : ℂ) * Complex.exp ((φ s : ℂ) * Complex.I)).re := by
    have hre_map := Complex.reCLM.intervalIntegral_comp_comm hInt
    change (∫ s in a..b, A s * Real.cos (φ s)) =
      Complex.reCLM (∫ s in a..b, (A s : ℂ) * Complex.exp ((φ s : ℂ) * Complex.I))
    rw [← hre_map]
    refine intervalIntegral.integral_congr fun s _ => ?_
    change A s * Real.cos (φ s) = ((A s : ℂ) * Complex.exp ((φ s : ℂ) * Complex.I)).re
    rw [Complex.exp_mul_I, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.add_re, Complex.cos_ofReal_re, Complex.mul_re, Complex.sin_ofReal_re,
      Complex.I_re, Complex.sin_ofReal_im, Complex.I_im]
    ring
  rw [hRe]
  exact Complex.abs_re_le_norm _

/-- Real cosine oscillatory integral bound via the van der Corput first-derivative test. -/
theorem vdc_cos_first_deriv_bound {A φ g A' g' : ℝ → ℝ} {a b lam MA VA : ℝ} (hab : a ≤ b)
    (hA : ∀ s, HasDerivAt A (A' s) s)
    (hφ : ∀ s, HasDerivAt φ (g s) s)
    (hg : ∀ s, HasDerivAt g (g' s) s)
    (hA'c : Continuous A') (hg'c : Continuous g')
    (hlam : 0 < lam)
    (hsign : (∀ s ∈ Set.Icc a b, 0 ≤ g' s) ∨ (∀ s ∈ Set.Icc a b, g' s ≤ 0))
    (hgl : ∀ s ∈ Set.Icc a b, lam ≤ |g s|)
    (hMA : ∀ s ∈ Set.Icc a b, |A s| ≤ MA)
    (hVA : ∫ s in a..b, |A' s| ≤ VA) :
    |∫ s in a..b, A s * Real.cos (φ s)| ≤ (4 * MA + VA) / lam := by
  have hAc : Continuous A := continuous_iff_continuousAt.mpr fun s => (hA s).continuousAt
  have hφc : Continuous φ := continuous_iff_continuousAt.mpr fun s => (hφ s).continuousAt
  exact (abs_integral_mul_cos_le_norm_exp hAc hφc).trans
    (vdc_first_deriv_bound hab hA hφ hg hA'c hg'c hlam hsign hgl hMA hVA)

/-- Real cosine oscillatory integral bound via the signed van der Corput second-derivative test. -/
theorem vdc_cos_second_deriv_bound {A φ g A' g' : ℝ → ℝ} {a b mu MA VA : ℝ} (hab : a ≤ b)
    (hA : ∀ s, HasDerivAt A (A' s) s)
    (hφ : ∀ s, HasDerivAt φ (g s) s)
    (hg : ∀ s, HasDerivAt g (g' s) s)
    (hA'c : Continuous A') (hg'c : Continuous g')
    (hmu : 0 < mu)
    (hg2 : (∀ s ∈ Set.Icc a b, mu ≤ g' s) ∨ (∀ s ∈ Set.Icc a b, g' s ≤ -mu))
    (hMA : ∀ s ∈ Set.Icc a b, |A s| ≤ MA)
    (hVA : ∫ s in a..b, |A' s| ≤ VA) :
    |∫ s in a..b, A s * Real.cos (φ s)| ≤ (10 * MA + 2 * VA) / Real.sqrt mu := by
  have hAc : Continuous A := continuous_iff_continuousAt.mpr fun s => (hA s).continuousAt
  have hφc : Continuous φ := continuous_iff_continuousAt.mpr fun s => (hφ s).continuousAt
  exact (abs_integral_mul_cos_le_norm_exp hAc hφc).trans
    (vdc_second_deriv_abs_bound hab hA hφ hg hA'c hg'c hmu hg2 hMA hVA)

/-! ## Section 2: Triangular (Bartlett) Smoothing Kernel & Complex Mellin Transform -/

/-- Normalized triangular (Bartlett) smoothing kernel supported on `[-delta, delta]`:
`K_delta(v) = (1 / delta) * (1 - |v| / delta)`. -/
def triSmoothKernel (δ v : ℝ) : ℝ :=
  (1 / δ) * (1 - |v| / δ)

/-- Complex Mellin/Laplace transform of the triangular smoothing kernel on `[-delta, delta]`:
`M_delta(s) = int_{-delta}^{delta} K_delta(v) * exp(s * v) dv`. -/
def triSmoothMellin (δ : ℝ) (s : ℂ) : ℂ :=
  ∫ v in (-δ)..δ, (triSmoothKernel δ v : ℂ) * Complex.exp (s * (v : ℂ))

/-- Nonnegativity of `triSmoothKernel` on `[-delta, delta]`. -/
theorem triSmoothKernel_nonneg {δ v : ℝ} (hδ : 0 < δ) (hv : |v| ≤ δ) :
    0 ≤ triSmoothKernel δ v := by
  unfold triSmoothKernel
  refine mul_nonneg (by positivity) ?_
  have hdiv : |v| / δ ≤ 1 := (div_le_one hδ).mpr hv
  linarith

private theorem integral_affine_real (a b lo hi : ℝ) :
    ∫ v in lo..hi, (a + b * v) = (a * hi + b * hi ^ 2 / 2) - (a * lo + b * lo ^ 2 / 2) := by
  have hF : ∀ v ∈ Set.uIcc lo hi,
      HasDerivAt (fun t : ℝ => a * t + (b / 2) * (t * t)) (a + b * v) v := by
    intro v _
    have h := ((hasDerivAt_id' v).const_mul a).add
      (((hasDerivAt_id' v).mul (hasDerivAt_id' v)).const_mul (b / 2))
    exact h.congr_deriv (by ring)
  have hint : IntervalIntegrable (fun v : ℝ => a + b * v) volume lo hi :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint]
  ring

private theorem integral_affine_cexp (a b s : ℂ) (hs : s ≠ 0) (lo hi : ℝ) :
    ∫ v in lo..hi, (a + b * (v : ℂ)) * Complex.exp (s * (v : ℂ)) =
      Complex.exp (s * (hi : ℂ)) * ((a + b * (hi : ℂ)) / s - b / s ^ 2) -
      Complex.exp (s * (lo : ℂ)) * ((a + b * (lo : ℂ)) / s - b / s ^ 2) := by
  have hcoe : ∀ v : ℝ, HasDerivAt (fun t : ℝ => (t : ℂ)) 1 v :=
    fun _ => Complex.ofRealCLM.hasDerivAt
  have hE : ∀ v : ℝ,
      HasDerivAt (fun t : ℝ => Complex.exp (s * (t : ℂ)))
        (s * Complex.exp (s * (v : ℂ))) v := by
    intro v
    have h0 : HasDerivAt (fun t : ℝ => s * (t : ℂ)) s v := by
      simpa only [mul_one] using (hcoe v).const_mul s
    simpa only [mul_comm] using h0.cexp
  have hA : ∀ v : ℝ, HasDerivAt (fun t : ℝ => a + b * (t : ℂ)) b v := by
    intro v
    simpa only [mul_one] using ((hcoe v).const_mul b).const_add a
  have hF : ∀ v ∈ Set.uIcc lo hi,
      HasDerivAt
        (fun t : ℝ => Complex.exp (s * (t : ℂ)) * ((a + b * (t : ℂ)) / s - b / s ^ 2))
        ((a + b * (v : ℂ)) * Complex.exp (s * (v : ℂ))) v := by
    intro v _
    have h := (hE v).mul (((hA v).div_const s).sub_const (b / s ^ 2))
    convert h using 1
    field_simp [hs]
    ring
  have hint : IntervalIntegrable
      (fun v : ℝ => (a + b * (v : ℂ)) * Complex.exp (s * (v : ℂ))) volume lo hi :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint

/-- Unit mass normalization: `int_{-delta}^{delta} triSmoothKernel delta v dv = 1`. -/
theorem integral_triSmoothKernel_eq_one {δ : ℝ} (hδ : 0 < δ) :
    ∫ v in (-δ)..δ, triSmoothKernel δ v = 1 := by
  have hc : Continuous (fun v : ℝ => triSmoothKernel δ v) :=
    continuous_const.mul (continuous_const.sub (continuous_abs.div_const δ))
  have hsplit : ∫ v in (-δ)..δ, triSmoothKernel δ v =
      (∫ v in (-δ)..(0 : ℝ), triSmoothKernel δ v) + ∫ v in (0 : ℝ)..δ, triSmoothKernel δ v :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)).symm
  have hr : ∫ v in (0 : ℝ)..δ, triSmoothKernel δ v =
      ∫ v in (0 : ℝ)..δ, (1 / δ + (-(1 / δ ^ 2)) * v) := by
    refine intervalIntegral.integral_congr fun v hv => ?_
    rw [Set.uIcc_of_le hδ.le] at hv
    unfold triSmoothKernel
    rw [abs_of_nonneg hv.1]
    field_simp [hδ.ne']
    ring
  have hl : ∫ v in (-δ)..(0 : ℝ), triSmoothKernel δ v =
      ∫ v in (-δ)..(0 : ℝ), (1 / δ + (1 / δ ^ 2) * v) := by
    refine intervalIntegral.integral_congr fun v hv => ?_
    rw [Set.uIcc_of_le (by linarith : -δ ≤ 0)] at hv
    unfold triSmoothKernel
    rw [abs_of_nonpos hv.2]
    field_simp [hδ.ne']
    ring
  rw [hsplit, hr, hl, integral_affine_real, integral_affine_real]
  field_simp [hδ.ne']
  ring

/-- Value at `s = 0`: `triSmoothMellin delta 0 = 1`. -/
theorem triSmoothMellin_zero {δ : ℝ} (hδ : 0 < δ) : triSmoothMellin δ 0 = 1 := by
  unfold triSmoothMellin
  simp only [zero_mul, Complex.exp_zero, mul_one]
  rw [intervalIntegral.integral_ofReal, integral_triSmoothKernel_eq_one hδ, Complex.ofReal_one]

/-- Exact closed form of the complex Mellin transform of `triSmoothKernel`:
`M_delta(s) = ((exp(delta s / 2) - exp(-delta s / 2)) / (delta s))^2`. -/
theorem triSmoothMellin_eq_closed_form {δ : ℝ} (hδ : 0 < δ) {s : ℂ} (hs : s ≠ 0) :
    triSmoothMellin δ s =
      ((Complex.exp (((δ / 2 : ℝ) : ℂ) * s) - Complex.exp (((-(δ / 2) : ℝ) : ℂ) * s)) /
        ((δ : ℂ) * s)) ^ 2 := by
  have hδ0 : (δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hδ.ne'
  let g : ℝ → ℂ := fun v => (triSmoothKernel δ v : ℂ) * Complex.exp (s * (v : ℂ))
  have hg : Continuous g := by
    refine Continuous.mul ?_ ?_
    · exact Complex.continuous_ofReal.comp
        (continuous_const.mul (continuous_const.sub (continuous_abs.div_const δ)))
    · exact Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
  change ∫ v in (-δ)..δ, g v = _
  have hsplit : ∫ v in (-δ)..δ, g v =
      (∫ v in (-δ)..(0 : ℝ), g v) + ∫ v in (0 : ℝ)..δ, g v :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hg.intervalIntegrable _ _) (hg.intervalIntegrable _ _)).symm
  have hright : ∫ v in (0 : ℝ)..δ, g v =
      ∫ v in (0 : ℝ)..δ, ((1 / (δ : ℂ)) + (-(1 / (δ : ℂ) ^ 2)) * (v : ℂ)) *
        Complex.exp (s * (v : ℂ)) := by
    refine intervalIntegral.integral_congr fun v hv => ?_
    rw [Set.uIcc_of_le hδ.le] at hv
    dsimp [g, triSmoothKernel]
    congr 1
    rw [abs_of_nonneg hv.1]
    push_cast
    field_simp [hδ0]
    ring
  have hleft : ∫ v in (-δ)..(0 : ℝ), g v =
      ∫ v in (-δ)..(0 : ℝ), ((1 / (δ : ℂ)) + (1 / (δ : ℂ) ^ 2) * (v : ℂ)) *
        Complex.exp (s * (v : ℂ)) := by
    refine intervalIntegral.integral_congr fun v hv => ?_
    rw [Set.uIcc_of_le (by linarith : -δ ≤ 0)] at hv
    dsimp [g, triSmoothKernel]
    congr 1
    rw [abs_of_nonpos hv.2]
    push_cast
    field_simp [hδ0]
    ring
  rw [hsplit, hright, hleft,
    integral_affine_cexp (1 / (δ : ℂ)) (-(1 / (δ : ℂ) ^ 2)) s hs 0 δ,
    integral_affine_cexp (1 / (δ : ℂ)) (1 / (δ : ℂ) ^ 2) s hs (-δ) 0]
  have hA2 : Complex.exp (((δ / 2 : ℝ) : ℂ) * s) ^ 2 = Complex.exp (s * (δ : ℂ)) := by
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hB2 : Complex.exp (((-(δ / 2) : ℝ) : ℂ) * s) ^ 2 = Complex.exp (s * ((-δ : ℝ) : ℂ)) := by
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hAB :
      Complex.exp (((δ / 2 : ℝ) : ℂ) * s) * Complex.exp (((-(δ / 2) : ℝ) : ℂ) * s) = 1 := by
    rw [← Complex.exp_add]
    have h0 : (((δ / 2 : ℝ) : ℂ) * s) + (((-(δ / 2) : ℝ) : ℂ) * s) = 0 := by
      push_cast
      ring
    rw [h0, Complex.exp_zero]
  have hsq :
      (Complex.exp (((δ / 2 : ℝ) : ℂ) * s) - Complex.exp (((-(δ / 2) : ℝ) : ℂ) * s)) ^ 2 =
        Complex.exp (s * (δ : ℂ)) + Complex.exp (s * ((-δ : ℝ) : ℂ)) - 2 := by
    calc _ = Complex.exp (((δ / 2 : ℝ) : ℂ) * s) ^ 2 -
            2 * (Complex.exp (((δ / 2 : ℝ) : ℂ) * s) * Complex.exp (((-(δ / 2) : ℝ) : ℂ) * s)) +
            Complex.exp (((-(δ / 2) : ℝ) : ℂ) * s) ^ 2 := by ring
      _ = _ := by rw [hA2, hAB, hB2]; ring
  rw [div_pow, hsq]
  simp only [Complex.ofReal_zero, mul_zero, add_zero, Complex.exp_zero, one_mul, Complex.ofReal_neg]
  field_simp [hδ0, hs]
  ring

/-- Expanded exponential form of `triSmoothMellin`:
`M_delta(s) = (exp(delta s) + exp(-delta s) - 2) / (delta s)^2`. -/
theorem triSmoothMellin_eq_cosh_form {δ : ℝ} (hδ : 0 < δ) {s : ℂ} (hs : s ≠ 0) :
    triSmoothMellin δ s =
      (Complex.exp (s * (δ : ℂ)) + Complex.exp (s * ((-δ : ℝ) : ℂ)) - 2) /
        ((δ : ℂ) * s) ^ 2 := by
  rw [triSmoothMellin_eq_closed_form hδ hs, div_pow]
  congr 1
  have hA2 : Complex.exp (((δ / 2 : ℝ) : ℂ) * s) ^ 2 = Complex.exp (s * (δ : ℂ)) := by
    rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have hB2 : Complex.exp (((-(δ / 2) : ℝ) : ℂ) * s) ^ 2 = Complex.exp (s * ((-δ : ℝ) : ℂ)) := by
    rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have hAB :
      Complex.exp (((δ / 2 : ℝ) : ℂ) * s) * Complex.exp (((-(δ / 2) : ℝ) : ℂ) * s) = 1 := by
    rw [← Complex.exp_add]
    have h0 : (((δ / 2 : ℝ) : ℂ) * s) + (((-(δ / 2) : ℝ) : ℂ) * s) = 0 := by
      push_cast; ring
    rw [h0, Complex.exp_zero]
  calc (Complex.exp (((δ / 2 : ℝ) : ℂ) * s) - Complex.exp (((-(δ / 2) : ℝ) : ℂ) * s)) ^ 2
      = Complex.exp (((δ / 2 : ℝ) : ℂ) * s) ^ 2 -
          2 * (Complex.exp (((δ / 2 : ℝ) : ℂ) * s) * Complex.exp (((-(δ / 2) : ℝ) : ℂ) * s)) +
          Complex.exp (((-(δ / 2) : ℝ) : ℂ) * s) ^ 2 := by ring
    _ = Complex.exp (s * (δ : ℂ)) + Complex.exp (s * ((-δ : ℝ) : ℂ)) - 2 := by
        rw [hA2, hAB, hB2]; ring

/-- Small-`|s|` strip bound: `||triSmoothMellin delta s|| <= exp(delta * |Re s|)`. -/
theorem triSmoothMellin_norm_le_exp {δ : ℝ} (hδ : 0 < δ) (s : ℂ) :
    ‖triSmoothMellin δ s‖ ≤ Real.exp (δ * |s.re|) := by
  let g : ℝ → ℂ := fun v => (triSmoothKernel δ v : ℂ) * Complex.exp (s * (v : ℂ))
  have hg : Continuous g := by
    refine Continuous.mul ?_ ?_
    · exact Complex.continuous_ofReal.comp
        (continuous_const.mul (continuous_const.sub (continuous_abs.div_const δ)))
    · exact Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
  have hk : Continuous (fun v : ℝ => triSmoothKernel δ v) :=
    continuous_const.mul (continuous_const.sub (continuous_abs.div_const δ))
  change ‖∫ v in (-δ)..δ, g v‖ ≤ Real.exp (δ * |s.re|)
  calc ‖∫ v in (-δ)..δ, g v‖
      ≤ ∫ v in (-δ)..δ, ‖g v‖ := intervalIntegral.norm_integral_le_integral_norm (by linarith)
    _ ≤ ∫ v in (-δ)..δ, triSmoothKernel δ v * Real.exp (δ * |s.re|) := by
        refine intervalIntegral.integral_mono_on (by linarith)
          ((continuous_norm.comp hg).intervalIntegrable _ _)
          ((hk.mul continuous_const).intervalIntegrable _ _) fun v hv => ?_
        have habs : |v| ≤ δ := abs_le.mpr ⟨hv.1, hv.2⟩
        have hker : 0 ≤ triSmoothKernel δ v := triSmoothKernel_nonneg hδ habs
        have hgn : ‖g v‖ = triSmoothKernel δ v * Real.exp (s.re * v) := by
          dsimp [g]
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hker, Complex.norm_exp]
          have hre : (s * (v : ℂ)).re = s.re * v := by simp [Complex.mul_re]
          rw [hre]
        have hexp : Real.exp (s.re * v) ≤ Real.exp (δ * |s.re|) := by
          refine Real.exp_le_exp.mpr ?_
          calc s.re * v ≤ |s.re * v| := le_abs_self _
            _ = |s.re| * |v| := abs_mul _ _
            _ ≤ |s.re| * δ := mul_le_mul_of_nonneg_left habs (abs_nonneg _)
            _ = δ * |s.re| := mul_comm _ _
        rw [hgn]
        exact mul_le_mul_of_nonneg_left hexp hker
    _ = Real.exp (δ * |s.re|) * ∫ v in (-δ)..δ, triSmoothKernel δ v := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun _ _ => by ring
    _ = Real.exp (δ * |s.re|) := by rw [integral_triSmoothKernel_eq_one hδ, mul_one]

/-- Large-`|s|` quadratic vertical decay bound:
`||triSmoothMellin delta s|| <= 4 * exp(delta * |Re s|) / (delta^2 * ||s||^2)`. -/
theorem triSmoothMellin_norm_le_inv_sq {δ : ℝ} (hδ : 0 < δ) {s : ℂ} (hs : s ≠ 0) :
    ‖triSmoothMellin δ s‖ ≤ 4 * Real.exp (δ * |s.re|) / (δ ^ 2 * ‖s‖ ^ 2) := by
  rw [triSmoothMellin_eq_closed_form hδ hs]
  have hnorm :
      ‖((Complex.exp (((δ / 2 : ℝ) : ℂ) * s) - Complex.exp (((-(δ / 2) : ℝ) : ℂ) * s)) /
          ((δ : ℂ) * s)) ^ 2‖ =
        ‖Complex.exp (((δ / 2 : ℝ) : ℂ) * s) - Complex.exp (((-(δ / 2) : ℝ) : ℂ) * s)‖ ^ 2 /
          (δ ^ 2 * ‖s‖ ^ 2) := by
    rw [norm_pow, norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg hδ.le, div_pow, mul_pow]
  rw [hnorm]
  have hA : ‖Complex.exp (((δ / 2 : ℝ) : ℂ) * s)‖ = Real.exp (δ / 2 * s.re) := by
    rw [Complex.norm_exp]
    have hre : ((((δ / 2 : ℝ) : ℂ) * s)).re = δ / 2 * s.re := by simp [Complex.mul_re]
    rw [hre]
  have hB : ‖Complex.exp (((-(δ / 2) : ℝ) : ℂ) * s)‖ = Real.exp (-(δ / 2) * s.re) := by
    rw [Complex.norm_exp]
    have hre : (((( -(δ / 2) : ℝ) : ℂ) * s)).re = -(δ / 2) * s.re := by simp [Complex.mul_re]
    rw [hre]
  have hsub :
      ‖Complex.exp (((δ / 2 : ℝ) : ℂ) * s) - Complex.exp (((-(δ / 2) : ℝ) : ℂ) * s)‖ ≤
        2 * Real.exp (δ * |s.re| / 2) := by
    calc _ ≤ ‖Complex.exp (((δ / 2 : ℝ) : ℂ) * s)‖ + ‖Complex.exp (((-(δ / 2) : ℝ) : ℂ) * s)‖ :=
          norm_sub_le _ _
      _ = Real.exp (δ / 2 * s.re) + Real.exp (-(δ / 2) * s.re) := by rw [hA, hB]
      _ ≤ 2 * Real.exp (δ * |s.re| / 2) := by
          have h1 : δ / 2 * s.re ≤ δ * |s.re| / 2 := by
            calc δ / 2 * s.re ≤ δ / 2 * |s.re| :=
                  mul_le_mul_of_nonneg_left (le_abs_self s.re) (by positivity)
              _ = δ * |s.re| / 2 := by ring
          have h2 : -(δ / 2) * s.re ≤ δ * |s.re| / 2 := by
            calc -(δ / 2) * s.re = δ / 2 * (-s.re) := by ring
              _ ≤ δ / 2 * |s.re| :=
                  mul_le_mul_of_nonneg_left (neg_le_abs s.re) (by positivity)
              _ = δ * |s.re| / 2 := by ring
          linarith [Real.exp_le_exp.mpr h1, Real.exp_le_exp.mpr h2]
  have hsq :
      ‖Complex.exp (((δ / 2 : ℝ) : ℂ) * s) - Complex.exp (((-(δ / 2) : ℝ) : ℂ) * s)‖ ^ 2 ≤
        (2 * Real.exp (δ * |s.re| / 2)) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hsub 2
  have hexp2 : (2 * Real.exp (δ * |s.re| / 2)) ^ 2 = 4 * Real.exp (δ * |s.re|) := by
    have h : Real.exp (δ * |s.re| / 2) ^ 2 = Real.exp (δ * |s.re|) := by
      rw [← Real.exp_nat_mul]
      congr 1
      push_cast
      ring
    rw [mul_pow, h]
    ring
  rw [hexp2] at hsq
  exact div_le_div_of_nonneg_right hsq (by positivity)

/-- Combined min bound on the Mellin transform of `triSmoothKernel`. -/
theorem triSmoothMellin_norm_le_min {δ : ℝ} (hδ : 0 < δ) {s : ℂ} (hs : s ≠ 0) :
    ‖triSmoothMellin δ s‖ ≤
      min (Real.exp (δ * |s.re|)) (4 * Real.exp (δ * |s.re|) / (δ ^ 2 * ‖s‖ ^ 2)) :=
  le_min (triSmoothMellin_norm_le_exp hδ s) (triSmoothMellin_norm_le_inv_sq hδ hs)

/-- Imaginary-axis (pure Fourier) specialization: for `t != 0`,
`||triSmoothMellin delta (i * t)|| <= min 1 (4 / (delta^2 * t^2))`. -/
theorem triSmoothMellin_imag_axis_bound {δ t : ℝ} (hδ : 0 < δ) (ht : t ≠ 0) :
    ‖triSmoothMellin δ ((t : ℂ) * Complex.I)‖ ≤ min 1 (4 / (δ ^ 2 * t ^ 2)) := by
  have hs : (t : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr ht) Complex.I_ne_zero
  have hre : ((t : ℂ) * Complex.I).re = 0 := by simp
  have hnorm : ‖(t : ℂ) * Complex.I‖ ^ 2 = t ^ 2 := by
    rw [norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs, sq_abs]
  have h := triSmoothMellin_norm_le_min hδ hs
  simpa only [hre, abs_zero, mul_zero, Real.exp_zero, mul_one, hnorm] using h

/-! ## Section 3: Type-II Close-Pair Divisor Mass & Weighted Bilinear Bounds -/

/-- Product fiber `{(m, n) in M x N | m * n = k}`. -/
def prodFiber (M N : Finset ℕ) (k : ℕ) : Finset (ℕ × ℕ) :=
  (M ×ˢ N).filter (fun p => p.1 * p.2 = k)

/-- Off-diagonal close-pair neighbors of `u` within product gap `D`:
`{v in M x N | v.1 * v.2 != u.1 * u.2 and |v.1 * v.2 - u.1 * u.2| <= D}`. -/
def closePairNeighbors (M N : Finset ℕ) (D : ℕ) (u : ℕ × ℕ) : Finset (ℕ × ℕ) :=
  (M ×ˢ N).filter (fun v =>
    v.1 * v.2 ≠ u.1 * u.2 ∧ Int.natAbs ((v.1 * v.2 : ℤ) - (u.1 * u.2 : ℤ)) ≤ D)

/-- Off-diagonal close pairs `((m1, n1), (m2, n2))` in `(M x N)^2` with
`0 < |m2 n2 - m1 n1| <= D`. -/
def closePairSet (M N : Finset ℕ) (D : ℕ) : Finset ((ℕ × ℕ) × (ℕ × ℕ)) :=
  ((M ×ˢ N) ×ˢ (M ×ˢ N)).filter (fun uv =>
    uv.2.1 * uv.2.2 ≠ uv.1.1 * uv.1.2 ∧
      Int.natAbs ((uv.2.1 * uv.2.2 : ℤ) - (uv.1.1 * uv.1.2 : ℤ)) ≤ D)

/-- Near-diagonal pairs `((m1, n1), (m2, n2))` in `(M x N)^2` with
`|m2 n2 - m1 n1| <= D` (including the diagonal `m2 n2 = m1 n1`). -/
def nearDiagPairSet (M N : Finset ℕ) (D : ℕ) : Finset ((ℕ × ℕ) × (ℕ × ℕ)) :=
  ((M ×ˢ N) ×ˢ (M ×ˢ N)).filter (fun uv =>
    Int.natAbs ((uv.2.1 * uv.2.2 : ℤ) - (uv.1.1 * uv.1.2 : ℤ)) ≤ D)

/-- Every product fiber `{(m, n) in M x N | m * n = k}` (`k >= 1`) has cardinality
at most the divisor count `k.divisors.card`. -/
theorem card_prodFiber_le_divisors (M N : Finset ℕ) {k : ℕ} (hk : 1 ≤ k) :
    (prodFiber M N k).card ≤ k.divisors.card := by
  refine Finset.card_le_card_of_injOn Prod.fst ?_ ?_
  · intro p hp
    have hmul : p.1 * p.2 = k := (Finset.mem_filter.mp hp).2
    exact Nat.mem_divisors.mpr ⟨⟨p.2, hmul.symm⟩, by omega⟩
  · intro p hp q hq hfst
    have hp_mul : p.1 * p.2 = k := (Finset.mem_filter.mp hp).2
    have hq_mul : q.1 * q.2 = k := (Finset.mem_filter.mp hq).2
    have hp1_pos : 0 < p.1 := by
      by_contra h0
      have hp1z : p.1 = 0 := by omega
      rw [hp1z, zero_mul] at hp_mul
      omega
    have hmul_eq : p.1 * p.2 = p.1 * q.2 := by
      rw [hp_mul, ← hq_mul, ← hfst]
    have hsnd : p.2 = q.2 := Nat.eq_of_mul_eq_mul_left hp1_pos hmul_eq
    exact Prod.ext hfst hsnd

/-- Divisor-window upper bound on the number of close-pair neighbors of `u`:
every close-pair neighbor `v` has product `k = v.1 * v.2` in `[u.1*u.2 - D, u.1*u.2 + D] \ {u.1*u.2}`,
contributing at most `k.divisors.card` pairs. -/
theorem card_closePairNeighbors_le_divisor_window
    (M N : Finset ℕ) (hM : ∀ m ∈ M, 1 ≤ m) (hN : ∀ n ∈ N, 1 ≤ n)
    (D : ℕ) (u : ℕ × ℕ) :
    (closePairNeighbors M N D u).card ≤
      ∑ k ∈ (Finset.Icc (u.1 * u.2 - D) (u.1 * u.2 + D)).filter
          (fun k => 1 ≤ k ∧ k ≠ u.1 * u.2),
        k.divisors.card := by
  let W : Finset ℕ := (Finset.Icc (u.1 * u.2 - D) (u.1 * u.2 + D)).filter
    (fun k => 1 ≤ k ∧ k ≠ u.1 * u.2)
  have hmaps : ∀ v ∈ closePairNeighbors M N D u, v.1 * v.2 ∈ W := by
    intro v hv
    obtain ⟨hvMN, hne, habs⟩ := Finset.mem_filter.mp hv
    obtain ⟨hv1, hv2⟩ := Finset.mem_product.mp hvMN
    have h1 : 1 ≤ v.1 * v.2 := Nat.mul_pos (hM v.1 hv1) (hN v.2 hv2)
    have hle : u.1 * u.2 - D ≤ v.1 * v.2 ∧ v.1 * v.2 ≤ u.1 * u.2 + D := by
      omega
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr hle, h1, hne⟩
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  refine Finset.sum_le_sum fun k hk => ?_
  have hk1 : 1 ≤ k := (Finset.mem_filter.mp hk).2.1
  have hsub :
      (closePairNeighbors M N D u).filter (fun v => v.1 * v.2 = k) ⊆ prodFiber M N k := by
    intro v hv
    obtain ⟨hvN, hvk⟩ := Finset.mem_filter.mp hv
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hvN).1, hvk⟩
  exact (Finset.card_le_card hsub).trans (card_prodFiber_le_divisors M N hk1)

/-- Uniform divisor-cap bound on off-diagonal close-pair neighbors:
if `d(k) <= T` for all `1 <= k <= K_max + D` and `u.1 * u.2 <= K_max`, then
`(closePairNeighbors M N D u).card <= 2 * D * T`. -/
theorem card_closePairNeighbors_le_two_mul_D_mul_T
    (M N : Finset ℕ) (hM : ∀ m ∈ M, 1 ≤ m) (hN : ∀ n ∈ N, 1 ≤ n)
    (D K_max T : ℕ)
    (hT : ∀ k ∈ Finset.Icc 1 (K_max + D), k.divisors.card ≤ T)
    {u : ℕ × ℕ} (hu : u.1 * u.2 ≤ K_max) :
    (closePairNeighbors M N D u).card ≤ 2 * D * T := by
  let W : Finset ℕ := (Finset.Icc (u.1 * u.2 - D) (u.1 * u.2 + D)).filter
    (fun k => 1 ≤ k ∧ k ≠ u.1 * u.2)
  have hstep := card_closePairNeighbors_le_divisor_window M N hM hN D u
  have hsum_le : (∑ k ∈ W, k.divisors.card) ≤ W.card * T := by
    calc ∑ k ∈ W, k.divisors.card
        ≤ ∑ _k ∈ W, T := by
          refine Finset.sum_le_sum fun k hk => ?_
          obtain ⟨hkIcc, hk1, _⟩ := Finset.mem_filter.mp hk
          have hk_hi : k ≤ K_max + D := (Finset.mem_Icc.mp hkIcc).2.trans (by omega)
          exact hT k (Finset.mem_Icc.mpr ⟨hk1, hk_hi⟩)
      _ = W.card * T := by simp [Finset.sum_const, smul_eq_mul]
  have hWcard : W.card ≤ 2 * D := by
    have hsub : W ⊆ (Finset.Icc (u.1 * u.2 - D) (u.1 * u.2 + D)).erase (u.1 * u.2) := by
      intro k hk
      obtain ⟨hkIcc, _, hne⟩ := Finset.mem_filter.mp hk
      exact Finset.mem_erase.mpr ⟨hne, hkIcc⟩
    have hmem : u.1 * u.2 ∈ Finset.Icc (u.1 * u.2 - D) (u.1 * u.2 + D) :=
      Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have herase : ((Finset.Icc (u.1 * u.2 - D) (u.1 * u.2 + D)).erase (u.1 * u.2)).card =
        (Finset.Icc (u.1 * u.2 - D) (u.1 * u.2 + D)).card - 1 :=
      Finset.card_erase_of_mem hmem
    have hIcc_card : (Finset.Icc (u.1 * u.2 - D) (u.1 * u.2 + D)).card ≤ 2 * D + 1 := by
      rw [Nat.card_Icc]
      omega
    exact (Finset.card_le_card hsub).trans (by omega)
  exact hstep.trans (hsum_le.trans (Nat.mul_le_mul_right T hWcard))

/-- Total cardinality bound on the off-diagonal close-pair set `closePairSet M N D`:
at most `|M| * |N| * (2 * D * T)` pairs under divisor cap `T` on `[1, K_max + D]`. -/
theorem card_closePairSet_le
    (M N : Finset ℕ) (hM : ∀ m ∈ M, 1 ≤ m) (hN : ∀ n ∈ N, 1 ≤ n)
    (D K_max T : ℕ)
    (hK : ∀ m ∈ M, ∀ n ∈ N, m * n ≤ K_max)
    (hT : ∀ k ∈ Finset.Icc 1 (K_max + D), k.divisors.card ≤ T) :
    (closePairSet M N D).card ≤ M.card * N.card * (2 * D * T) := by
  have hfib :
      (closePairSet M N D).card = ∑ u ∈ M ×ˢ N, (closePairNeighbors M N D u).card := by
    have hmaps : ∀ uv ∈ closePairSet M N D, uv.1 ∈ M ×ˢ N :=
      fun uv huv => (Finset.mem_product.mp (Finset.mem_filter.mp huv).1).1
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    refine Finset.sum_congr rfl fun u hu => ?_
    refine Finset.card_bij (fun uv _ => uv.2) ?_ ?_ ?_
    · intro uv huv
      obtain ⟨huvC, huv1⟩ := Finset.mem_filter.mp huv
      obtain ⟨huvP, hne, habs⟩ := Finset.mem_filter.mp huvC
      subst huv1
      exact Finset.mem_filter.mpr ⟨(Finset.mem_product.mp huvP).2, hne, habs⟩
    · intro uv1 huv1 uv2 huv2 h2
      have h1a := (Finset.mem_filter.mp huv1).2
      have h1b := (Finset.mem_filter.mp huv2).2
      exact Prod.ext (h1a.trans h1b.symm) h2
    · intro v hv
      obtain ⟨hvMN, hne, habs⟩ := Finset.mem_filter.mp hv
      refine ⟨(u, v), ?_, rfl⟩
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hu, hvMN⟩, hne, habs⟩, rfl⟩
  rw [hfib]
  calc ∑ u ∈ M ×ˢ N, (closePairNeighbors M N D u).card
      ≤ ∑ _u ∈ M ×ˢ N, (2 * D * T) := by
        refine Finset.sum_le_sum fun u hu => ?_
        obtain ⟨hu1, hu2⟩ := Finset.mem_product.mp hu
        exact card_closePairNeighbors_le_two_mul_D_mul_T M N hM hN D K_max T hT (hK u.1 hu1 u.2 hu2)
    _ = M.card * N.card * (2 * D * T) := by
        rw [Finset.sum_const, Finset.card_product, smul_eq_mul]

/-- Weighted close-pair mass inequality via AM-GM and symmetry:
for any complex weight `w : Nat x Nat -> Complex`,
`sum_{(u, v) in closePairSet M N D} ||w u|| * ||w v|| <=
  sum_{u in M x N} ||w u||^2 * (closePairNeighbors M N D u).card`. -/
theorem weighted_closePair_mass_le
    (M N : Finset ℕ) (D : ℕ) (w : ℕ × ℕ → ℂ) :
    (∑ uv ∈ closePairSet M N D, ‖w uv.1‖ * ‖w uv.2‖) ≤
      ∑ u ∈ M ×ˢ N, ‖w u‖ ^ 2 * ((closePairNeighbors M N D u).card : ℝ) := by
  have hsymm : ∀ uv, uv ∈ closePairSet M N D ↔ (uv.2, uv.1) ∈ closePairSet M N D := by
    intro uv
    simp only [closePairSet, Finset.mem_filter, Finset.mem_product]
    constructor
    · rintro ⟨⟨h1, h2⟩, hne, habs⟩
      refine ⟨⟨h2, h1⟩, hne.symm, ?_⟩
      rw [show ((uv.1.1 : ℤ) * (uv.1.2 : ℤ) - (uv.2.1 : ℤ) * (uv.2.2 : ℤ)) =
          -((uv.2.1 : ℤ) * (uv.2.2 : ℤ) - (uv.1.1 : ℤ) * (uv.1.2 : ℤ)) by ring, Int.natAbs_neg]
      exact habs
    · rintro ⟨⟨h2, h1⟩, hne, habs⟩
      refine ⟨⟨h1, h2⟩, hne.symm, ?_⟩
      rw [show ((uv.2.1 : ℤ) * (uv.2.2 : ℤ) - (uv.1.1 : ℤ) * (uv.1.2 : ℤ)) =
          -((uv.1.1 : ℤ) * (uv.1.2 : ℤ) - (uv.2.1 : ℤ) * (uv.2.2 : ℤ)) by ring, Int.natAbs_neg]
      exact habs
  have hswap :
      (∑ uv ∈ closePairSet M N D, ‖w uv.2‖ ^ 2) =
        ∑ uv ∈ closePairSet M N D, ‖w uv.1‖ ^ 2 := by
    refine Finset.sum_bij (fun uv _ => (uv.2, uv.1)) ?_ ?_ ?_ ?_
    · intro uv huv; exact (hsymm uv).mp huv
    · intro uv1 _ uv2 _ hEq
      have h1 : uv1.2 = uv2.2 := congrArg Prod.fst hEq
      have h2 : uv1.1 = uv2.1 := congrArg Prod.snd hEq
      exact Prod.ext h2 h1
    · intro uv huv
      exact ⟨(uv.2, uv.1), (hsymm uv).mp huv, Prod.ext rfl rfl⟩
    · intro _ _; rfl
  have hamgm :
      2 * (∑ uv ∈ closePairSet M N D, ‖w uv.1‖ * ‖w uv.2‖) ≤
        (∑ uv ∈ closePairSet M N D, ‖w uv.1‖ ^ 2) +
          (∑ uv ∈ closePairSet M N D, ‖w uv.2‖ ^ 2) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun uv _ => ?_
    have hsq : 0 ≤ (‖w uv.1‖ - ‖w uv.2‖) ^ 2 := sq_nonneg _
    nlinarith
  have hfst :
      (∑ uv ∈ closePairSet M N D, ‖w uv.1‖ ^ 2) =
        ∑ u ∈ M ×ˢ N, ‖w u‖ ^ 2 * ((closePairNeighbors M N D u).card : ℝ) := by
    have hprod_sum :
        (∑ uv ∈ closePairSet M N D, ‖w uv.1‖ ^ 2) =
          ∑ u ∈ M ×ˢ N, ∑ v ∈ closePairNeighbors M N D u, ‖w u‖ ^ 2 := by
      simp only [closePairSet, closePairNeighbors, Finset.sum_filter, Finset.sum_product]
    rw [hprod_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  linarith [hamgm, hswap, hfst]

/-- Weighted bilinear Type-II close-pair bound (`0 < |m1 n1 - m2 n2| <= D`):
for factorized weights `a : Nat -> Complex`, `b : Nat -> Complex`,
under divisor cap `d(k) <= T` on `[1, K_max + D]`,
`sum_{(u, v) in closePairSet M N D} ||a u.1 * b u.2|| * ||a v.1 * b v.2|| <=
  (2 * D * T) * (sum_{m in M} ||a m||^2) * (sum_{n in N} ||b n||^2)`. -/
theorem bilinear_closePair_mass_le
    (M N : Finset ℕ) (hM : ∀ m ∈ M, 1 ≤ m) (hN : ∀ n ∈ N, 1 ≤ n)
    (D K_max T : ℕ)
    (hK : ∀ m ∈ M, ∀ n ∈ N, m * n ≤ K_max)
    (hT : ∀ k ∈ Finset.Icc 1 (K_max + D), k.divisors.card ≤ T)
    (a b : ℕ → ℂ) :
    (∑ uv ∈ closePairSet M N D, ‖a uv.1.1 * b uv.1.2‖ * ‖a uv.2.1 * b uv.2.2‖) ≤
      (2 * (D : ℝ) * (T : ℝ)) * (∑ m ∈ M, ‖a m‖ ^ 2) * (∑ n ∈ N, ‖b n‖ ^ 2) := by
  let w : ℕ × ℕ → ℂ := fun p => a p.1 * b p.2
  have h1 := weighted_closePair_mass_le M N D w
  have h2 :
      (∑ u ∈ M ×ˢ N, ‖w u‖ ^ 2 * ((closePairNeighbors M N D u).card : ℝ)) ≤
        (2 * (D : ℝ) * (T : ℝ)) * (∑ u ∈ M ×ˢ N, ‖w u‖ ^ 2) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun u hu => ?_
    obtain ⟨hu1, hu2⟩ := Finset.mem_product.mp hu
    have hcard : ((closePairNeighbors M N D u).card : ℝ) ≤ 2 * (D : ℝ) * (T : ℝ) := by
      exact_mod_cast card_closePairNeighbors_le_two_mul_D_mul_T M N hM hN D K_max T hT
        (hK u.1 hu1 u.2 hu2)
    have hsq : 0 ≤ ‖w u‖ ^ 2 := sq_nonneg _
    nlinarith
  have hfac :
      (∑ u ∈ M ×ˢ N, ‖w u‖ ^ 2) = (∑ m ∈ M, ‖a m‖ ^ 2) * (∑ n ∈ N, ‖b n‖ ^ 2) := by
    rw [Finset.sum_product, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    simp only [w, norm_mul, mul_pow]
  calc (∑ uv ∈ closePairSet M N D, ‖a uv.1.1 * b uv.1.2‖ * ‖a uv.2.1 * b uv.2.2‖)
      ≤ ∑ u ∈ M ×ˢ N, ‖w u‖ ^ 2 * ((closePairNeighbors M N D u).card : ℝ) := h1
    _ ≤ (2 * (D : ℝ) * (T : ℝ)) * (∑ u ∈ M ×ˢ N, ‖w u‖ ^ 2) := h2
    _ = (2 * (D : ℝ) * (T : ℝ)) * (∑ m ∈ M, ‖a m‖ ^ 2) * (∑ n ∈ N, ‖b n‖ ^ 2) := by
        rw [hfac]; ring

/-- Full near-diagonal Type-II bilinear mass bound (`|m1 n1 - m2 n2| <= D`, including diagonal):
`sum_{(u, v) in nearDiagPairSet M N D} ||a u.1 * b u.2|| * ||a v.1 * b v.2|| <=
  ((2 * D + 1) * T) * (sum_{m in M} ||a m||^2) * (sum_{n in N} ||b n||^2)`. -/
theorem bilinear_nearDiag_mass_le
    (M N : Finset ℕ) (hM : ∀ m ∈ M, 1 ≤ m) (hN : ∀ n ∈ N, 1 ≤ n)
    (D K_max T : ℕ)
    (hK : ∀ m ∈ M, ∀ n ∈ N, m * n ≤ K_max)
    (hT : ∀ k ∈ Finset.Icc 1 (K_max + D), k.divisors.card ≤ T)
    (a b : ℕ → ℂ) :
    (∑ uv ∈ nearDiagPairSet M N D, ‖a uv.1.1 * b uv.1.2‖ * ‖a uv.2.1 * b uv.2.2‖) ≤
      ((2 * (D : ℝ) + 1) * (T : ℝ)) * (∑ m ∈ M, ‖a m‖ ^ 2) * (∑ n ∈ N, ‖b n‖ ^ 2) := by
  let diagSet : Finset ((ℕ × ℕ) × (ℕ × ℕ)) :=
    ((M ×ˢ N) ×ˢ (M ×ˢ N)).filter (fun uv => uv.2.1 * uv.2.2 = uv.1.1 * uv.1.2)
  have hunion : nearDiagPairSet M N D = diagSet ∪ closePairSet M N D := by
    ext uv
    simp only [nearDiagPairSet, diagSet, closePairSet, Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨hMN, habs⟩
      by_cases heq : uv.2.1 * uv.2.2 = uv.1.1 * uv.1.2
      · exact Or.inl ⟨hMN, heq⟩
      · exact Or.inr ⟨hMN, heq, habs⟩
    · rintro (⟨hMN, heq⟩ | ⟨hMN, _, habs⟩)
      · refine ⟨hMN, ?_⟩
        have heqZ : (uv.2.1 : ℤ) * (uv.2.2 : ℤ) = (uv.1.1 : ℤ) * (uv.1.2 : ℤ) := by
          exact_mod_cast heq
        rw [heqZ, sub_self, Int.natAbs_zero]
        exact Nat.zero_le D
      · exact ⟨hMN, habs⟩
  have hdisj : Disjoint diagSet (closePairSet M N D) := by
    rw [Finset.disjoint_left]
    intro uv h1 h2
    exact (Finset.mem_filter.mp h2).2.1 (Finset.mem_filter.mp h1).2
  rw [hunion, Finset.sum_union hdisj]
  let w : ℕ × ℕ → ℂ := fun p => a p.1 * b p.2
  have hdiag :
      (∑ uv ∈ diagSet, ‖w uv.1‖ * ‖w uv.2‖) ≤
        (T : ℝ) * (∑ m ∈ M, ‖a m‖ ^ 2) * (∑ n ∈ N, ‖b n‖ ^ 2) := by
    have hsymm : ∀ uv, uv ∈ diagSet ↔ (uv.2, uv.1) ∈ diagSet := by
      intro uv
      simp only [diagSet, Finset.mem_filter, Finset.mem_product]
      exact ⟨fun ⟨⟨h1, h2⟩, heq⟩ => ⟨⟨h2, h1⟩, heq.symm⟩,
        fun ⟨⟨h2, h1⟩, heq⟩ => ⟨⟨h1, h2⟩, heq.symm⟩⟩
    have hswap : (∑ uv ∈ diagSet, ‖w uv.2‖ ^ 2) = ∑ uv ∈ diagSet, ‖w uv.1‖ ^ 2 := by
      refine Finset.sum_bij (fun uv _ => (uv.2, uv.1))
        (fun uv huv => (hsymm uv).mp huv) ?_ ?_ (fun _ _ => rfl)
      · intro uv1 _ uv2 _ hEq
        exact Prod.ext (congrArg Prod.snd hEq) (congrArg Prod.fst hEq)
      · intro uv huv
        exact ⟨(uv.2, uv.1), (hsymm uv).mp huv, Prod.ext rfl rfl⟩
    have hamgm :
        2 * (∑ uv ∈ diagSet, ‖w uv.1‖ * ‖w uv.2‖) ≤
          (∑ uv ∈ diagSet, ‖w uv.1‖ ^ 2) + (∑ uv ∈ diagSet, ‖w uv.2‖ ^ 2) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun uv _ => ?_
      nlinarith [sq_nonneg (‖w uv.1‖ - ‖w uv.2‖)]
    have hfst :
        (∑ uv ∈ diagSet, ‖w uv.1‖ ^ 2) =
          ∑ u ∈ M ×ˢ N, ‖w u‖ ^ 2 * ((prodFiber M N (u.1 * u.2)).card : ℝ) := by
      have h1 : (∑ uv ∈ diagSet, ‖w uv.1‖ ^ 2) =
          ∑ u ∈ M ×ˢ N, ∑ v ∈ prodFiber M N (u.1 * u.2), ‖w u‖ ^ 2 := by
        simp only [diagSet, prodFiber, Finset.sum_filter, Finset.sum_product]
      rw [h1]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    have hleT :
        (∑ u ∈ M ×ˢ N, ‖w u‖ ^ 2 * ((prodFiber M N (u.1 * u.2)).card : ℝ)) ≤
          (T : ℝ) * (∑ u ∈ M ×ˢ N, ‖w u‖ ^ 2) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun u hu => ?_
      obtain ⟨hu1, hu2⟩ := Finset.mem_product.mp hu
      have hk1 : 1 ≤ u.1 * u.2 := Nat.mul_pos (hM u.1 hu1) (hN u.2 hu2)
      have hkle : u.1 * u.2 ≤ K_max + D := (hK u.1 hu1 u.2 hu2).trans (Nat.le_add_right _ _)
      have hcard : ((prodFiber M N (u.1 * u.2)).card : ℝ) ≤ (T : ℝ) := by
        exact_mod_cast (card_prodFiber_le_divisors M N hk1).trans
          (hT (u.1 * u.2) (Finset.mem_Icc.mpr ⟨hk1, hkle⟩))
      have hsq : 0 ≤ ‖w u‖ ^ 2 := sq_nonneg _
      nlinarith
    have hfac :
        (∑ u ∈ M ×ˢ N, ‖w u‖ ^ 2) = (∑ m ∈ M, ‖a m‖ ^ 2) * (∑ n ∈ N, ‖b n‖ ^ 2) := by
      rw [Finset.sum_product, Finset.sum_mul]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      simp only [w, norm_mul, mul_pow]
    nlinarith [hamgm, hswap, hfst, hleT, hfac]
  have hoff := bilinear_closePair_mass_le M N hM hN D K_max T hK hT a b
  have hsum_le :
      (∑ uv ∈ diagSet, ‖w uv.1‖ * ‖w uv.2‖) +
        (∑ uv ∈ closePairSet M N D, ‖a uv.1.1 * b uv.1.2‖ * ‖a uv.2.1 * b uv.2.2‖) ≤
        ((2 * (D : ℝ) + 1) * (T : ℝ)) * (∑ m ∈ M, ‖a m‖ ^ 2) * (∑ n ∈ N, ‖b n‖ ^ 2) := by
    linarith [hdiag, hoff]
  exact hsum_le

end

end GoldbachCircleToolkit
