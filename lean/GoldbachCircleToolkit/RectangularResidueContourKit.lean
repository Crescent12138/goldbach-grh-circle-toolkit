/-
Copyright (c) 2026 YiMing-N8S. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

L1 General Pure-Mathlib Complex Analysis Toolkit:
Rectangular Cauchy Boundary Integrals, Slit-Plane Logarithmic Primitives, Inside/Outside
Winding Index Dichotomy, and Finite Simple-Pole Residue Summation (`2πi ∑ r(p)`).

Distilled and generalized from the community high-frequency cluster (`35` independent
occurrences across `CGandGameEngineLearner/goldbach-proofs`, Apache-2.0, including
`5ef229aed` by `@kewang0622`), placed in `GoldbachCircleToolkit.RectangularResidue`
with inside/outside pole dichotomy and zero external axioms.
-/
import Mathlib

open Complex Set MeasureTheory
open scoped BigOperators Interval

namespace GoldbachCircleToolkit.RectangularResidue

/-- Counterclockwise boundary integral of `f : ℂ → ℂ` around the axis-aligned rectangle
`[a, b] × [c, d]`: bottom edge `a → b` at height `c`, minus top edge `a → b` at height `d`,
plus `i` times right edge `c → d` at abscissa `b`, minus `i` times left edge `c → d` at `a`. -/
noncomputable def rectBoundaryIntegral (f : ℂ → ℂ) (a b c d : ℝ) : ℂ :=
  (∫ x : ℝ in a..b, f (x + c * I)) - (∫ x : ℝ in a..b, f (x + d * I)) +
    I * (∫ y : ℝ in c..d, f (b + y * I)) - I * (∫ y : ℝ in c..d, f (a + y * I))

/-- Fundamental theorem of calculus for `t ↦ v / (t * v + u)` along `[a, b]` whenever the
affine segment remains inside `Complex.slitPlane`. -/
theorem integral_div_affine_slitPlane (u v : ℂ) (a b : ℝ)
    (hpath : ∀ t ∈ [[a, b]], (t : ℂ) * v + u ∈ slitPlane) :
    (∫ t : ℝ in a..b, v / ((t : ℂ) * v + u)) =
      log ((b : ℂ) * v + u) - log ((a : ℂ) * v + u) := by
  have hint : IntervalIntegrable (fun t : ℝ => v / ((t : ℂ) * v + u)) volume a b :=
    (continuousOn_const.div (by fun_prop) fun t ht => slitPlane_ne_zero (hpath t ht)).intervalIntegrable
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun s : ℝ => log ((s : ℂ) * v + u)) (fun t ht => ?_) hint
  have hreal : HasDerivAt (fun s : ℝ => (s : ℂ)) (1 : ℂ) t := by
    have hf : (ofRealCLM : ℝ → ℂ) = (fun s : ℝ => (s : ℂ)) := rfl
    simpa only [hf, ofRealCLM_apply, ofReal_one] using (ofRealCLM.hasDerivAt (x := t))
  have haff : HasDerivAt (fun s : ℝ => (s : ℂ) * v + u) v t := by
    simpa only [one_mul] using (hreal.mul_const v).add_const u
  simpa only [Function.comp_def, smul_eq_mul, div_eq_mul_inv] using
    (hasDerivAt_log (hpath t ht)).scomp t haff

/-- Horizontal segment integral of `(z - p)⁻¹` at height `y ≠ p.im`. -/
theorem horizontal_inv_sub (p : ℂ) (a b y : ℝ) (hy : y ≠ p.im) :
    (∫ x : ℝ in a..b, ((x : ℂ) + y * I - p)⁻¹) =
      log ((b : ℂ) + y * I - p) - log ((a : ℂ) + y * I - p) := by
  have hs (t : ℝ) : (t : ℂ) * 1 + ((y : ℂ) * I - p) ∈ slitPlane := by
    apply mem_slitPlane_iff.mpr
    right
    simpa [add_im, sub_im, mul_im] using sub_ne_zero.mpr hy
  simpa only [mul_one, one_div, add_sub_assoc] using
    integral_div_affine_slitPlane ((y : ℂ) * I - p) 1 a b (fun t _ => hs t)

/-- Right vertical segment integral of `(z - p)⁻¹` at abscissa `x > p.re`. -/
theorem vertical_inv_right_sub (p : ℂ) (x a b : ℝ) (hx : p.re < x) :
    I * (∫ y : ℝ in a..b, ((x : ℂ) + y * I - p)⁻¹) =
      log ((x : ℂ) + b * I - p) - log ((x : ℂ) + a * I - p) := by
  have hs (t : ℝ) : (t : ℂ) * I + ((x : ℂ) - p) ∈ slitPlane := by
    apply mem_slitPlane_iff.mpr
    left
    simpa [add_re, sub_re, mul_re] using sub_pos.mpr hx
  rw [← intervalIntegral.integral_const_mul]
  simpa only [div_eq_mul_inv, ← add_sub_assoc, add_comm ((x : ℂ))] using
    integral_div_affine_slitPlane ((x : ℂ) - p) I a b (fun t _ => hs t)

/-- Left vertical segment integral of `(z - p)⁻¹` at abscissa `x < p.re`, reflected into `slitPlane`. -/
theorem vertical_inv_left_sub (p : ℂ) (x a b : ℝ) (hx : x < p.re) :
    I * (∫ y : ℝ in a..b, ((x : ℂ) + y * I - p)⁻¹) =
      log (-((x : ℂ) + b * I - p)) - log (-((x : ℂ) + a * I - p)) := by
  have harg (t : ℝ) : (t : ℂ) * (-I) + (p - (x : ℂ)) = -((x : ℂ) + t * I - p) := by ring
  have hs (t : ℝ) : (t : ℂ) * (-I) + (p - (x : ℂ)) ∈ slitPlane := by
    apply mem_slitPlane_iff.mpr
    left
    simpa [add_re, sub_re, mul_re, neg_re, neg_im] using sub_pos.mpr hx
  rw [← intervalIntegral.integral_const_mul]
  have h := integral_div_affine_slitPlane (p - (x : ℂ)) (-I) a b (fun t _ => hs t)
  simp only [harg] at h
  simpa only [div_eq_mul_inv, inv_neg, neg_mul, mul_neg, neg_neg] using h

/-- Principal-branch jump `log z - log (-z) = πi` in the upper half-plane `0 < z.im`. -/
theorem log_sub_log_neg_of_im_pos {z : ℂ} (hz : 0 < z.im) :
    log z - log (-z) = (Real.pi : ℂ) * I := by
  apply Complex.ext
  · simp [sub_re, log_re, mul_re]
  · simp [sub_im, log_im, mul_im, arg_neg_eq_arg_sub_pi_of_im_pos hz]

/-- Principal-branch jump `log z - log (-z) = -πi` in the lower half-plane `z.im < 0`. -/
theorem log_sub_log_neg_of_im_neg {z : ℂ} (hz : z.im < 0) :
    log z - log (-z) = -(Real.pi : ℂ) * I := by
  apply Complex.ext
  · simp [sub_re, log_re, mul_re, neg_re]
  · simp [sub_im, log_im, mul_im, arg_neg_eq_arg_add_pi_of_im_neg hz]

/-- Cauchy index `2πi` of `(z - p)⁻¹` for a point `p` strictly inside `(a, b) × (c, d)`. -/
theorem rectBoundaryIntegral_inv_sub {a b c d : ℝ} {p : ℂ}
    (ha : a < p.re) (hb : p.re < b) (hc : c < p.im) (hd : p.im < d) :
    rectBoundaryIntegral (fun z => (z - p)⁻¹) a b c d = 2 * (Real.pi : ℂ) * I := by
  have htop : 0 < ((a : ℂ) + d * I - p).im := by
    simpa [add_im, sub_im, mul_im] using sub_pos.mpr hd
  have hbot : ((a : ℂ) + c * I - p).im < 0 := by
    simpa [add_im, sub_im, mul_im] using sub_neg.mpr hc
  unfold rectBoundaryIntegral
  rw [horizontal_inv_sub p a b c hc.ne, horizontal_inv_sub p a b d hd.ne',
    vertical_inv_right_sub p b c d hb, vertical_inv_left_sub p a c d ha]
  calc
    _ = (log ((a : ℂ) + d * I - p) - log (-((a : ℂ) + d * I - p))) -
          (log ((a : ℂ) + c * I - p) - log (-((a : ℂ) + c * I - p))) := by ring
    _ = 2 * (Real.pi : ℂ) * I := by
          rw [log_sub_log_neg_of_im_pos htop, log_sub_log_neg_of_im_neg hbot]; ring

/-- Cauchy-Goursat vanishing on `[a, b] × [c, d]` off a countable exceptional set. -/
theorem rectBoundaryIntegral_eq_zero_of_differentiable_off_countable
    {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) (g : ℂ → ℂ) (E : Set ℂ) (hE : E.Countable)
    (hg : ContinuousOn g (Icc a b ×ℂ Icc c d))
    (hgd : ∀ z ∈ (Ioo a b ×ℂ Ioo c d) \ E, DifferentiableAt ℂ g z) :
    rectBoundaryIntegral g a b c d = 0 := by
  have hgc : ContinuousOn g ([[a, b]] ×ℂ [[c, d]]) := by
    simpa only [uIcc_of_le hab, uIcc_of_le hcd] using hg
  have hgd' : ∀ z ∈ (Ioo (min a b) (max a b) ×ℂ Ioo (min c d) (max c d)) \ E,
      DifferentiableAt ℂ g z := by
    simpa only [min_eq_left hab, max_eq_right hab, min_eq_left hcd, max_eq_right hcd] using hgd
  simpa only [rectBoundaryIntegral, smul_eq_mul] using
    Complex.integral_boundary_rect_eq_zero_of_differentiable_on_off_countable
      g (⟨a, c⟩ : ℂ) (⟨b, d⟩ : ℂ) E hE hgc hgd'

/-- Exterior vanishing dichotomy: when `p` lies strictly outside the closed rectangle
`[a, b] ×ℂ [c, d]`, the rectangular boundary integral of `(z - p)⁻¹` vanishes. -/
theorem rectBoundaryIntegral_inv_sub_outside_eq_zero
    {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) {p : ℂ}
    (hout : p ∉ Icc a b ×ℂ Icc c d) :
    rectBoundaryIntegral (fun z => (z - p)⁻¹) a b c d = 0 := by
  have hne : ∀ z ∈ Icc a b ×ℂ Icc c d, z - p ≠ 0 := by
    intro z hz hsub
    exact hout (sub_eq_zero.mp hsub ▸ hz)
  have hcont : ContinuousOn (fun z : ℂ => (z - p)⁻¹) (Icc a b ×ℂ Icc c d) :=
    (continuousOn_id.sub continuousOn_const).inv₀ hne
  have hdiff : ∀ z ∈ (Ioo a b ×ℂ Ioo c d) \ (∅ : Set ℂ),
      DifferentiableAt ℂ (fun w : ℂ => (w - p)⁻¹) z := by
    intro z hz
    have hz_in : z ∈ Icc a b ×ℂ Icc c d :=
      ⟨Ioo_subset_Icc_self hz.1.1, Ioo_subset_Icc_self hz.1.2⟩
    exact (differentiableAt_id.sub (differentiableAt_const p)).inv (hne z hz_in)
  exact rectBoundaryIntegral_eq_zero_of_differentiable_off_countable
    hab hcd _ ∅ countable_empty hcont hdiff

/-- Linearity of path integrals for `f = g + ∑_{p ∈ S} r(p) / (z - p)` away from `S`. -/
theorem contour_integral_simple_poles_decompose {a b : ℝ} {f g : ℂ → ℂ}
    (S : Finset ℂ) (r : ℂ → ℂ) (γ : ℝ → ℂ) (hγ : Continuous γ)
    (hg : ContinuousOn (g ∘ γ) [[a, b]]) (haway : ∀ t ∈ [[a, b]], γ t ∉ S)
    (he : ∀ t ∈ [[a, b]], f (γ t) = g (γ t) + ∑ p ∈ S, r p / (γ t - p)) :
    (∫ t : ℝ in a..b, f (γ t)) =
      (∫ t : ℝ in a..b, g (γ t)) + ∑ p ∈ S, r p * (∫ t : ℝ in a..b, (γ t - p)⁻¹) := by
  have hterms (p : ℂ) (hp : p ∈ S) :
      ContinuousOn (fun t : ℝ => r p / (γ t - p)) [[a, b]] := by
    have hnum : ContinuousOn (fun _ : ℝ => r p) [[a, b]] := continuousOn_const
    have hdenom : ContinuousOn (fun t : ℝ => γ t - p) [[a, b]] :=
      (hγ.sub continuous_const).continuousOn
    exact hnum.div hdenom fun t ht => sub_ne_zero.mpr fun htp => haway t ht (htp.symm ▸ hp)
  have hsum : ContinuousOn (fun t : ℝ => ∑ p ∈ S, r p / (γ t - p)) [[a, b]] :=
    continuousOn_finsetSum S hterms
  calc
    _ = ∫ t : ℝ in a..b, g (γ t) + ∑ p ∈ S, r p / (γ t - p) :=
      intervalIntegral.integral_congr he
    _ = (∫ t : ℝ in a..b, g (γ t)) + ∑ p ∈ S, ∫ t : ℝ in a..b, r p / (γ t - p) := by
      have hgi : IntervalIntegrable (fun t : ℝ => g (γ t)) volume a b := hg.intervalIntegrable
      have hsi : IntervalIntegrable (fun t : ℝ => ∑ p ∈ S, r p / (γ t - p)) volume a b :=
        hsum.intervalIntegrable
      rw [intervalIntegral.integral_add hgi hsi]
      congr 1
      exact intervalIntegral.integral_finsetSum (fun p hp => (hterms p hp).intervalIntegrable)
    _ = _ := by simp_rw [div_eq_mul_inv, intervalIntegral.integral_const_mul]

/-- Algebraic recombination of the four boundary sums around a rectangle. -/
theorem rect_sum_combine (S : Finset ℂ) (r bot top right left : ℂ → ℂ) :
    (∑ p ∈ S, r p * bot p) - (∑ p ∈ S, r p * top p) +
      I * (∑ p ∈ S, r p * right p) - I * (∑ p ∈ S, r p * left p) =
    ∑ p ∈ S, r p * (bot p - top p + I * right p - I * left p) := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun p _ => by ring

/-- **Rectangular Cauchy Residue Formula for Finite Simple-Pole Decompositions**:
if `f(z) = g(z) + ∑_{p ∈ S} r(p) / (z - p)` on `([a, b] ×ℂ [c, d]) \ S`, where `g` is
continuous on the closed rectangle and holomorphic on `(a, b) ×ℂ (c, d) \ S`, and every
pole `p ∈ S` lies strictly inside `(a, b) × (c, d)`, then
`rectBoundaryIntegral f a b c d = 2πi * ∑_{p ∈ S} r(p)`. -/
theorem rectBoundaryIntegral_eq_sum_residues {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (f g : ℂ → ℂ) (S : Finset ℂ) (r : ℂ → ℂ)
    (hpoles : ∀ p ∈ S, a < p.re ∧ p.re < b ∧ c < p.im ∧ p.im < d)
    (hg : ContinuousOn g (Icc a b ×ℂ Icc c d))
    (hgd : ∀ z ∈ (Ioo a b ×ℂ Ioo c d) \ (S : Set ℂ), DifferentiableAt ℂ g z)
    (hfg : EqOn f (fun z => g z + ∑ p ∈ S, r p / (z - p))
      ((Icc a b ×ℂ Icc c d) \ (S : Set ℂ))) :
    rectBoundaryIntegral f a b c d = (2 * (Real.pi : ℂ) * I) * ∑ p ∈ S, r p := by
  have hzero : rectBoundaryIntegral g a b c d = 0 :=
    rectBoundaryIntegral_eq_zero_of_differentiable_off_countable
      hab hcd g (S : Set ℂ) S.finite_toSet.countable hg hgd
  have edge {u v : ℝ} (γ : ℝ → ℂ) (hγ : Continuous γ)
      (hmem : MapsTo γ [[u, v]] (Icc a b ×ℂ Icc c d))
      (haway : ∀ t ∈ [[u, v]], γ t ∉ S) :=
    contour_integral_simple_poles_decompose S r γ hγ (hg.comp hγ.continuousOn hmem) haway
      (fun t ht => hfg ⟨hmem ht, haway t ht⟩)
  have horizontal (y : ℝ) (hy : y ∈ Icc c d) (hy' : ∀ p ∈ S, y ≠ p.im) :=
    edge (u := a) (v := b) (fun x : ℝ => x + y * I) (by fun_prop)
      (fun t ht => by
        rw [mem_reProdIm]
        exact ⟨by simpa [add_re, mul_re, uIcc_of_le hab] using ht,
               by simpa [add_im, mul_im] using hy⟩)
      (fun t _ hp => (hy' _ hp) (by simp [add_im, mul_im]))
  have vertical (x : ℝ) (hx : x ∈ Icc a b) (hx' : ∀ p ∈ S, x ≠ p.re) :=
    edge (u := c) (v := d) (fun y : ℝ => x + y * I) (by fun_prop)
      (fun t ht => by
        rw [mem_reProdIm]
        exact ⟨by simpa [add_re, mul_re] using hx,
               by simpa [add_im, mul_im, uIcc_of_le hcd] using ht⟩)
      (fun t _ hp => (hx' _ hp) (by simp [add_re, mul_re]))
  have hdecomp :
      rectBoundaryIntegral f a b c d =
        rectBoundaryIntegral g a b c d +
          ∑ p ∈ S, r p * rectBoundaryIntegral (fun z => (z - p)⁻¹) a b c d := by
    unfold rectBoundaryIntegral
    rw [horizontal c ⟨le_rfl, hcd⟩ (fun p hp => (hpoles p hp).2.2.1.ne),
      horizontal d ⟨hcd, le_rfl⟩ (fun p hp => (hpoles p hp).2.2.2.ne'),
      vertical b ⟨hab, le_rfl⟩ (fun p hp => (hpoles p hp).2.1.ne'),
      vertical a ⟨le_rfl, hab⟩ (fun p hp => (hpoles p hp).1.ne)]
    rw [← rect_sum_combine]
    ring
  rw [hdecomp, hzero, zero_add, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  obtain ⟨ha, hb, hc, hd⟩ := hpoles p hp
  rw [rectBoundaryIntegral_inv_sub ha hb hc hd]
  ring

end GoldbachCircleToolkit.RectangularResidue
