import Mathlib.Analysis.MellinInversion
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Data.ENat.Monoid

/-!
# Schwartz control of vertical Mellin transforms

The Mellin transform on a vertical line is a Fourier transform in logarithmic
coordinates. This module packages the consequence needed by the DI argument:
if the logarithmic profile is smooth and compactly supported, then its Mellin
transform is integrable on every vertical line.

The paper-specific cutoff and its uniform derivative estimates are not asserted
here; callers must prove the stated compact-support and smoothness hypotheses.
-/

public section

open MeasureTheory
open scoped FourierTransform ContDiff
open Real Complex

private theorem exp_neg_deriv_aux :
    ∀ u ∈ (Set.univ : Set ℝ),
      HasDerivWithinAt (Real.exp ∘ Neg.neg) (-Real.exp (-u)) Set.univ u :=
  fun u _ ↦ mul_neg_one (Real.exp (-u)) ▸
    ((Real.hasDerivAt_exp (-u)).comp u (hasDerivAt_neg u)).hasDerivWithinAt

private theorem exp_neg_injOn_aux :
    (Set.univ : Set ℝ).InjOn (Real.exp ∘ Neg.neg) :=
  fun _ _ _ _ h ↦ neg_injective (Real.exp_injective h)

private theorem exp_neg_image_aux :
    (Real.exp ∘ Neg.neg) '' (Set.univ : Set ℝ) = Set.Ioi 0 := by
  rw [Set.image_comp, Set.image_univ_of_surjective neg_surjective, Set.image_univ,
    Real.range_exp]

private theorem exp_neg_cpow_smul_aux (u σ : ℝ) (z : ℂ) :
    Real.exp (-u) • (((Real.exp (-u) : ℂ) ^ ((σ : ℂ) - 1)) • z) =
      Real.exp (-σ * u) • z := by
  let a : ℝ := Real.exp (-u)
  have ha : 0 < a := Real.exp_pos _
  have haC : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  have hpow : (a : ℂ) * (a : ℂ) ^ ((σ : ℂ) - 1) = (a : ℂ) ^ (σ : ℂ) := by
    calc
      _ = (a : ℂ) ^ (1 : ℂ) * (a : ℂ) ^ ((σ : ℂ) - 1) := by rw [cpow_one]
      _ = (a : ℂ) ^ (1 + ((σ : ℂ) - 1)) := (cpow_add _ _ haC).symm
      _ = _ := by rw [add_comm (1 : ℂ), sub_add_cancel]
  change (a : ℂ) * ((a : ℂ) ^ ((σ : ℂ) - 1) * z) = (Real.exp (-σ * u) : ℂ) * z
  rw [← mul_assoc, hpow, ← Complex.ofReal_cpow ha.le, Real.rpow_def_of_pos ha]
  dsimp only [a]
  rw [Real.log_exp, mul_comm (-u), mul_neg, neg_mul]

namespace GoldbachCircleToolkit
namespace DIMellinSeparation

/-- The logarithmic profile on the vertical line `re(s) = σ`. -/
noncomputable def logMellinProfile (f : ℝ → ℂ) (σ u : ℝ) : ℂ :=
  Real.exp (-σ * u) • f (Real.exp (-u))

/-- A Schwartz logarithmic profile implies vertical integrability of the Mellin
transform. The hypothesis `hprofile` states that the Schwartz function is the
logarithmic profile of `f` on the chosen vertical line. -/
theorem mellin_line_eq_fourier_schwartzLogProfile
    (f : ℝ → ℂ) (σ t : ℝ) (g : SchwartzMap ℝ ℂ)
    (hprofile : (g : ℝ → ℂ) = logMellinProfile f σ) :
    mellin f ((σ : ℂ) + (t : ℂ) * Complex.I) =
      𝓕 (g : ℝ → ℂ) (t / (2 * Real.pi)) := by
  rw [mellin_eq_fourier]
  have hre : ((σ : ℂ) + (t : ℂ) * Complex.I).re = σ := by simp
  have him : ((σ : ℂ) + (t : ℂ) * Complex.I).im = t := by simp
  rw [hre, him]
  change 𝓕 (logMellinProfile f σ) (t / (2 * Real.pi)) = _
  rw [← hprofile]

/-- A Schwartz logarithmic profile implies vertical integrability of the Mellin
transform. -/
theorem verticalIntegrable_mellin_of_schwartzLogProfile
    (f : ℝ → ℂ) (σ : ℝ) (g : SchwartzMap ℝ ℂ)
    (hprofile : (g : ℝ → ℂ) = logMellinProfile f σ) :
    Complex.VerticalIntegrable (mellin f) σ := by
  let ghat : SchwartzMap ℝ ℂ := FourierTransform.fourier g
  have hFourier : Integrable (ghat : ℝ → ℂ) := ghat.integrable
  have hscale : (2 * Real.pi : ℝ) ≠ 0 :=
    ne_of_gt (mul_pos (by norm_num) Real.pi_pos)
  have hScaled0 : Integrable (fun t : ℝ => (ghat : ℝ → ℂ) (t / (2 * Real.pi))) :=
    hFourier.comp_div hscale
  have hScaled : Integrable (fun t : ℝ => 𝓕 (g : ℝ → ℂ) (t / (2 * Real.pi))) := by
    exact hScaled0.congr (Filter.Eventually.of_forall fun t => by
      rw [SchwartzMap.fourier_coe])
  rw [Complex.VerticalIntegrable]
  exact hScaled.congr (Filter.Eventually.of_forall fun t =>
    (mellin_line_eq_fourier_schwartzLogProfile f σ t g hprofile).symm)

/-- Smooth compact support is a concrete sufficient condition for the Schwartz
logarithmic-profile hypothesis above. -/
theorem verticalIntegrable_mellin_of_smooth_compact_logProfile
    (f : ℝ → ℂ) (σ : ℝ)
    (hcont : ContDiff ℝ ∞ (logMellinProfile f σ))
    (hcompact : HasCompactSupport (logMellinProfile f σ)) :
    Complex.VerticalIntegrable (mellin f) σ := by
  apply verticalIntegrable_mellin_of_schwartzLogProfile f σ
    (hcompact.toSchwartzMap hcont)
  rfl

/-- A smooth compactly supported logarithmic profile also gives convergence
of the Mellin integral at the matching real exponent. -/
theorem mellinConvergent_of_smooth_compact_logProfile
    (f : ℝ → ℂ) (σ : ℝ)
    (hcont : ContDiff ℝ ∞ (logMellinProfile f σ))
    (hcompact : HasCompactSupport (logMellinProfile f σ)) :
    MellinConvergent f (σ : ℂ) := by
  have hprofile : Integrable (logMellinProfile f σ) :=
    hcont.continuous.integrable_of_hasCompactSupport hcompact
  rw [MellinConvergent, ← exp_neg_image_aux]
  rw [integrableOn_image_iff_integrableOn_abs_deriv_smul
    MeasurableSet.univ exp_neg_deriv_aux exp_neg_injOn_aux]
  refine hprofile.integrableOn.congr_fun (fun u _ ↦ ?_) MeasurableSet.univ
  simp only [Function.comp_apply, abs_neg, abs_of_pos (Real.exp_pos (-u))]
  exact (exp_neg_cpow_smul_aux u σ (f (Real.exp (-u)))).symm

private theorem hasCompactSupport_iteratedDeriv_logProfile
    (f : ℝ → ℂ) (n : ℕ)
    (hcompact : HasCompactSupport f) :
    HasCompactSupport (iteratedDeriv n f) := by
  induction n with
  | zero => simpa using hcompact
  | succ n ih =>
      rw [iteratedDeriv_succ]
      exact ih.deriv

private theorem iteratedDeriv_integrable_of_smooth_compact_logProfile
    (f : ℝ → ℂ) (n : ℕ)
    (hcont : ContDiff ℝ ∞ f) (hcompact : HasCompactSupport f) :
    Integrable (iteratedDeriv n f) := by
  exact (hcont.continuous_iteratedDeriv n
      (ENat.natCast_le_of_coe_top_le_withTop
        (show (⊤ : ℕ∞) ≤ (∞ : ℕ∞ω) by simp) n)).integrable_of_hasCompactSupport
    (hasCompactSupport_iteratedDeriv_logProfile f n hcompact)

/-- Explicit polynomial decay of a vertical Mellin transform. The constant is
controlled by the L1 norms of the logarithmic profile and its `n`-th
derivative. The Fourier frequency is `t / (2π)`, matching Mathlib's Mellin
normalization. -/
theorem mellin_norm_decay_of_smooth_compact_logProfile
    (f : ℝ → ℂ) (σ t : ℝ) (n : ℕ)
    (hcont : ContDiff ℝ ∞ (logMellinProfile f σ))
    (hcompact : HasCompactSupport (logMellinProfile f σ)) :
    (1 + |t / (2 * Real.pi)| ^ n) *
        ‖mellin f ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      (∫ u : ℝ, ‖logMellinProfile f σ u‖) +
        ((2 * Real.pi) ^ n)⁻¹ *
          ∫ u : ℝ, ‖iteratedDeriv n (logMellinProfile f σ) u‖ := by
  let g : SchwartzMap ℝ ℂ := hcompact.toSchwartzMap hcont
  have hFourier := Real.one_add_pow_mul_norm_fourier_le (n := n)
    (hcont.of_le (m := n)
      (ENat.natCast_le_of_coe_top_le_withTop
        (show (⊤ : ℕ∞) ≤ (∞ : ℕ∞ω) by simp) n))
    (fun (k : ℕ) (hk : k ≤ n) => iteratedDeriv_integrable_of_smooth_compact_logProfile
      (logMellinProfile f σ) k hcont hcompact)
    (t / (2 * Real.pi))
  have hFourier' :
      (1 + |t / (2 * Real.pi)| ^ n) *
          ‖𝓕 (g : ℝ → ℂ) (t / (2 * Real.pi))‖ ≤
        (∫ u : ℝ, ‖logMellinProfile f σ u‖) +
          ((2 * Real.pi) ^ n)⁻¹ *
            ∫ u : ℝ, ‖iteratedDeriv n (logMellinProfile f σ) u‖ := by
    simpa only [show (g : ℝ → ℂ) = logMellinProfile f σ from rfl] using hFourier
  calc
    (1 + |t / (2 * Real.pi)| ^ n) *
        ‖mellin f ((σ : ℂ) + (t : ℂ) * Complex.I)‖ =
      (1 + |t / (2 * Real.pi)| ^ n) *
        ‖𝓕 (logMellinProfile f σ) (t / (2 * Real.pi))‖ := by
          rw [mellin_line_eq_fourier_schwartzLogProfile f σ t g rfl]
          rfl
    _ ≤ _ := hFourier'

end DIMellinSeparation
end GoldbachCircleToolkit
