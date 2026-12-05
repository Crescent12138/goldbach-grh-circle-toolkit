import GoldbachCircleToolkit.BesselJAnalysisKit
import GoldbachCircleToolkit.BesselKImaginaryOrderKit
import Mathlib

/-!
# Compact-window Bessel transforms for the Kuznetsov formula

This file defines the three Bessel transforms displayed in equations (1.21)--(1.23)
of Deshouillers--Iwaniec on a compact interval contained in the positive axis. It
proves integrability of their kernels on that interval. This is transform-level
analysis only; it does not assert Kuznetsov's spectral trace formula.
-/

public section

open MeasureTheory Set

namespace GoldbachCircleToolkit
namespace KuznetsovBesselTransforms

/-! ## Kernels and compact-window transforms -/

/-- The `J_ν` kernel with the logarithmic measure `dx / x`. -/
noncomputable def besselJKernel (ν : ℂ) (φ : ℝ → ℂ) (x : ℝ) : ℂ :=
  Complex.besselJ ν (x : ℂ) * φ x * ((x⁻¹ : ℝ) : ℂ)

/-- The `K_{2ir}` kernel used in the continuous spectrum transform. -/
noncomputable def besselKKernel (r : ℝ) (φ : ℝ → ℂ) (x : ℝ) : ℂ :=
  (BesselK.imaginaryOrderValue (2 * r) x : ℂ) * φ x * ((x⁻¹ : ℝ) : ℂ)

/-- A windowed form of the holomorphic Bessel transform (1.21). -/
noncomputable def holomorphicTransform (ν : ℂ) (φ : ℝ → ℂ) (a b : ℝ) : ℂ :=
  ∫ x in Icc a b, besselJKernel ν φ x

/-- The inner Maass `J` kernel in (1.22), including the `2i` normalization. -/
noncomputable def maassJKernel (r : ℝ) (φ : ℝ → ℂ) (x : ℝ) : ℂ :=
  ((Complex.besselJ (2 * Complex.I * r) (x : ℂ) -
    Complex.besselJ (-2 * Complex.I * r) (x : ℂ)) * (2 * Complex.I)⁻¹) *
    φ x * ((x⁻¹ : ℝ) : ℂ)

/-- A windowed Maass `J` transform, defined away from its removable value at `r = 0`. -/
noncomputable def maassJTransform (r : ℝ) (_hr : r ≠ 0)
    (φ : ℝ → ℂ) (a b : ℝ) : ℂ :=
  (Real.pi / Real.sinh (Real.pi * r) : ℝ) •
    ∫ x in Icc a b, maassJKernel r φ x

/-- A windowed form of the continuous-spectrum `K` transform (1.23). -/
noncomputable def maassKTransform (r : ℝ) (φ : ℝ → ℂ) (a b : ℝ) : ℂ :=
  (4 / Real.pi * Real.cosh (Real.pi * r) : ℝ) •
    ∫ x in Icc a b, besselKKernel r φ x

/-- The positive-axis integral defining the holomorphic transform (1.21). -/
noncomputable def holomorphicPositiveAxisTransform (ν : ℂ) (φ : ℝ → ℂ) : ℂ :=
  ∫ x in Ioi 0, besselJKernel ν φ x

/-- The positive-axis integral defining the Maass `J` transform (1.22), away
from the removable value at `r = 0`. -/
noncomputable def maassJPositiveAxisTransform (r : ℝ) (_hr : r ≠ 0)
    (φ : ℝ → ℂ) : ℂ :=
  (Real.pi / Real.sinh (Real.pi * r) : ℝ) •
    ∫ x in Ioi 0, maassJKernel r φ x

/-- The positive-axis integral defining the continuous-spectrum `K` transform
(1.23). -/
noncomputable def maassKPositiveAxisTransform (r : ℝ) (φ : ℝ → ℂ) : ℂ :=
  (4 / Real.pi * Real.cosh (Real.pi * r) : ℝ) •
    ∫ x in Ioi 0, besselKKernel r φ x

/-! ## Algebraic symmetries of the Maass `J` transform -/

/-- At order zero the two Bessel terms in the Maass kernel cancel exactly. -/
theorem maassJKernel_zero (φ : ℝ → ℂ) (x : ℝ) :
    maassJKernel 0 φ x = 0 := by
  simp [maassJKernel]

/-- The unnormalised Maass `J` kernel is odd in its real spectral parameter. -/
theorem maassJKernel_neg (r : ℝ) (φ : ℝ → ℂ) (x : ℝ) :
    maassJKernel (-r) φ x = -maassJKernel r φ x := by
  unfold maassJKernel
  have h₁ : 2 * Complex.I * ((-r : ℝ) : ℂ) =
      -(2 * Complex.I * (r : ℂ)) := by
    push_cast
    ring
  have h₂ : -2 * Complex.I * ((-r : ℝ) : ℂ) =
      2 * Complex.I * (r : ℂ) := by
    push_cast
    ring
  rw [h₁, h₂]
  ring

/-- Away from zero, the hyperbolic prefactor and odd kernel combine to make
the windowed Maass `J` transform even in its spectral parameter. -/
theorem maassJTransform_neg (r : ℝ) (hr : r ≠ 0)
    (φ : ℝ → ℂ) (a b : ℝ) :
    maassJTransform (-r) (neg_ne_zero.mpr hr) φ a b =
      maassJTransform r hr φ a b := by
  simp only [maassJTransform, maassJKernel_neg]
  rw [integral_neg]
  have hsinh : Real.sinh (Real.pi * -r) = -Real.sinh (Real.pi * r) := by
    rw [show Real.pi * -r = -(Real.pi * r) by ring, Real.sinh_neg]
  rw [hsinh]
  simp only [div_neg, neg_smul, smul_neg, neg_neg]

/-- The same evenness holds for the positive-axis transform whenever its
defining integral is used. -/
theorem maassJPositiveAxisTransform_neg (r : ℝ) (hr : r ≠ 0)
    (φ : ℝ → ℂ) :
    maassJPositiveAxisTransform (-r) (neg_ne_zero.mpr hr) φ =
      maassJPositiveAxisTransform r hr φ := by
  simp only [maassJPositiveAxisTransform, maassJKernel_neg]
  rw [integral_neg]
  have hsinh : Real.sinh (Real.pi * -r) = -Real.sinh (Real.pi * r) := by
    rw [show Real.pi * -r = -(Real.pi * r) by ring, Real.sinh_neg]
  rw [hsinh]
  simp only [div_neg, neg_smul, smul_neg, neg_neg]

/-! The continuous-spectrum `K` transform has the complementary evenness
coming from the evenness of the pure-imaginary order in `K_{2ir}`. -/

/-- The `K_{2ir}` kernel is even in its real spectral parameter. -/
theorem besselKKernel_neg (r : ℝ) (φ : ℝ → ℂ) (x : ℝ) :
    besselKKernel (-r) φ x = besselKKernel r φ x := by
  unfold besselKKernel
  have horder : 2 * (-r : ℝ) = -(2 * r) := by ring
  rw [horder, BesselK.imaginaryOrderValue_neg_order]

/-- The windowed continuous-spectrum `K` transform is even in its spectral
parameter. -/
theorem maassKTransform_neg (r : ℝ) (φ : ℝ → ℂ) (a b : ℝ) :
    maassKTransform (-r) φ a b = maassKTransform r φ a b := by
  unfold maassKTransform
  rw [funext (besselKKernel_neg r φ), mul_neg, Real.cosh_neg]

/-- The same evenness holds for the positive-axis continuous-spectrum
transform. -/
theorem maassKPositiveAxisTransform_neg (r : ℝ) (φ : ℝ → ℂ) :
    maassKPositiveAxisTransform (-r) φ = maassKPositiveAxisTransform r φ := by
  unfold maassKPositiveAxisTransform
  rw [funext (besselKKernel_neg r φ), mul_neg, Real.cosh_neg]

/-! ## Integrability on positive compact windows -/

private theorem besselJ_continuousOn_of_pos (ν : ℂ) {a b : ℝ} (ha : 0 < a) :
    ContinuousOn (fun x : ℝ => Complex.besselJ ν (x : ℂ)) (Icc a b) := by
  intro x hx
  have hxpos : 0 < x := lt_of_lt_of_le ha hx.1
  have hJ : ContinuousAt (fun z : ℂ => Complex.besselJ ν z) (x : ℂ) :=
    (Complex.analyticAt_besselJ ν (Complex.ofReal_mem_slitPlane.mpr hxpos)).continuousAt
  exact (hJ.comp Complex.continuous_ofReal.continuousAt).continuousWithinAt

private theorem imaginaryOrderValue_continuousOn_of_pos (τ : ℝ) {a b : ℝ}
    (ha : 0 < a) :
    ContinuousOn (fun x : ℝ => BesselK.imaginaryOrderValue τ x) (Icc a b) := by
  intro x hx
  exact (BesselK.hasDerivAt_imaginaryOrderValue (τ := τ)
    (lt_of_lt_of_le ha hx.1)).continuousAt.continuousWithinAt

private theorem invRealCast_continuousOn {a b : ℝ} (ha : 0 < a) :
    ContinuousOn (fun x : ℝ => ((x⁻¹ : ℝ) : ℂ)) (Icc a b) := by
  intro x hx
  have hxne : x ≠ 0 := ne_of_gt (lt_of_lt_of_le ha hx.1)
  exact (Complex.continuous_ofReal.continuousAt.comp
    (continuousAt_id.inv₀ hxne)).continuousWithinAt

/-- The compact-window `J` transform's integrand is integrable for every
continuous test function when the interval stays away from zero. -/
theorem besselJKernel_integrableOn (ν : ℂ) (φ : ℝ → ℂ)
    (hφ : Continuous φ) {a b : ℝ} (ha : 0 < a) :
    IntegrableOn (besselJKernel ν φ) (Icc a b) := by
  have hJ := besselJ_continuousOn_of_pos ν (a := a) (b := b) ha
  have hφ' : ContinuousOn φ (Icc a b) := hφ.continuousOn
  have hInv := invRealCast_continuousOn (a := a) (b := b) ha
  have hcont : ContinuousOn (besselJKernel ν φ) (Icc a b) := by
    exact hJ.mul hφ' |>.mul hInv
  exact hcont.integrableOn_compact isCompact_Icc

/-- The inner Maass `J` transform kernel is integrable on a positive compact
window. The parameter `r` may be any real number. -/
theorem maassJKernel_integrableOn (r : ℝ) (φ : ℝ → ℂ)
    (hφ : Continuous φ) {a b : ℝ} (ha : 0 < a) :
    IntegrableOn (maassJKernel r φ) (Icc a b) := by
  have h₁ := besselJ_continuousOn_of_pos (2 * Complex.I * r) (a := a) (b := b) ha
  have h₂ := besselJ_continuousOn_of_pos (-2 * Complex.I * r) (a := a) (b := b) ha
  have hdiff : ContinuousOn
      (fun x : ℝ => Complex.besselJ (2 * Complex.I * r) (x : ℂ) -
        Complex.besselJ (-2 * Complex.I * r) (x : ℂ)) (Icc a b) :=
    h₁.sub h₂
  have hscaled : ContinuousOn
      (fun x : ℝ => (Complex.besselJ (2 * Complex.I * r) (x : ℂ) -
        Complex.besselJ (-2 * Complex.I * r) (x : ℂ)) * (2 * Complex.I)⁻¹)
      (Icc a b) := hdiff.mul continuousOn_const
  have hφ' : ContinuousOn φ (Icc a b) := hφ.continuousOn
  have hInv := invRealCast_continuousOn (a := a) (b := b) ha
  have hcont : ContinuousOn (maassJKernel r φ) (Icc a b) := by
    change ContinuousOn
      (fun x : ℝ => ((Complex.besselJ (2 * Complex.I * r) (x : ℂ) -
        Complex.besselJ (-2 * Complex.I * r) (x : ℂ)) * (2 * Complex.I)⁻¹) *
        φ x * ((x⁻¹ : ℝ) : ℂ)) (Icc a b)
    exact hscaled.mul hφ' |>.mul hInv
  exact hcont.integrableOn_compact isCompact_Icc

/-- The continuous-spectrum `K` transform's integrand is integrable on a
positive compact window. -/
theorem besselKKernel_integrableOn (r : ℝ) (φ : ℝ → ℂ)
    (hφ : Continuous φ) {a b : ℝ} (ha : 0 < a) :
    IntegrableOn (besselKKernel r φ) (Icc a b) := by
  have hKreal := imaginaryOrderValue_continuousOn_of_pos (2 * r) (a := a) (b := b) ha
  have hK : ContinuousOn
      (fun x : ℝ => (BesselK.imaginaryOrderValue (2 * r) x : ℂ)) (Icc a b) :=
    Complex.continuous_ofReal.comp_continuousOn hKreal
  have hφ' : ContinuousOn φ (Icc a b) := hφ.continuousOn
  have hInv := invRealCast_continuousOn (a := a) (b := b) ha
  have hcont : ContinuousOn (besselKKernel r φ) (Icc a b) := by
    exact hK.mul hφ' |>.mul hInv
  exact hcont.integrableOn_compact isCompact_Icc

/-! ## Full positive-axis integrals for compactly supported tests -/

private theorem test_eq_zero_of_not_mem_support {φ : ℝ → ℂ} {x : ℝ}
    (hx : x ∉ Function.support φ) : φ x = 0 := by
  by_contra hφx
  exact hx (Function.mem_support.mpr hφx)

/-- The `J_ν` kernel is integrable on the whole real line when the continuous
test function is supported in a compact interval bounded away from zero. -/
theorem besselJKernel_integrable_of_compact_support (ν : ℂ) (φ : ℝ → ℂ)
    (hφ : Continuous φ) {a b : ℝ} (ha : 0 < a)
    (hsupp : Function.support φ ⊆ Icc a b) :
    Integrable (besselJKernel ν φ) := by
  rw [← integrableOn_univ, ← compl_union_self (Icc a b), integrableOn_union]
  refine ⟨?_, besselJKernel_integrableOn ν φ hφ ha⟩
  apply integrableOn_zero.congr_fun
  · intro x hx
    have hxout : x ∉ Icc a b := hx
    have hxφ : φ x = 0 :=
      test_eq_zero_of_not_mem_support (fun hmem => hxout (hsupp hmem))
    simp [besselJKernel, hxφ]
  · exact measurableSet_Icc.compl

/-- The inner Maass `J` kernel is integrable on the whole real line for a
continuous test function supported away from zero in a compact interval. -/
theorem maassJKernel_integrable_of_compact_support (r : ℝ) (φ : ℝ → ℂ)
    (hφ : Continuous φ) {a b : ℝ} (ha : 0 < a)
    (hsupp : Function.support φ ⊆ Icc a b) :
    Integrable (maassJKernel r φ) := by
  rw [← integrableOn_univ, ← compl_union_self (Icc a b), integrableOn_union]
  refine ⟨?_, maassJKernel_integrableOn r φ hφ ha⟩
  apply integrableOn_zero.congr_fun
  · intro x hx
    have hxout : x ∉ Icc a b := hx
    have hxφ : φ x = 0 :=
      test_eq_zero_of_not_mem_support (fun hmem => hxout (hsupp hmem))
    simp [maassJKernel, hxφ]
  · exact measurableSet_Icc.compl

/-- The `K_{2ir}` kernel is integrable on the whole real line for a continuous
test function supported away from zero in a compact interval. -/
theorem besselKKernel_integrable_of_compact_support (r : ℝ) (φ : ℝ → ℂ)
    (hφ : Continuous φ) {a b : ℝ} (ha : 0 < a)
    (hsupp : Function.support φ ⊆ Icc a b) :
    Integrable (besselKKernel r φ) := by
  rw [← integrableOn_univ, ← compl_union_self (Icc a b), integrableOn_union]
  refine ⟨?_, besselKKernel_integrableOn r φ hφ ha⟩
  apply integrableOn_zero.congr_fun
  · intro x hx
    have hxout : x ∉ Icc a b := hx
    have hxφ : φ x = 0 :=
      test_eq_zero_of_not_mem_support (fun hmem => hxout (hsupp hmem))
    simp [besselKKernel, hxφ]
  · exact measurableSet_Icc.compl

end KuznetsovBesselTransforms
end GoldbachCircleToolkit
