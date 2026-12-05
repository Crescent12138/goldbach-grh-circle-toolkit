import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import GoldbachCircleToolkit.DIMellinSeparationKit
import GoldbachCircleToolkit.DIMellinSchwartzKit
import GoldbachCircleToolkit.OscillatoryIntegralSmoothingKit

/-!
# A smooth dyadic cutoff for the DI Mellin weight

The logarithmic bump is one on the interval corresponding to `1 ≤ x ≤ 2`.
Multiplying it by the oscillatory phase gives a smooth, compactly supported
logarithmic Mellin profile, hence an integrable Mellin transform on each
vertical line.
-/

public section

open Set Real
open scoped ContDiff FourierTransform

namespace GoldbachCircleToolkit
namespace DIMellinSeparation

private lemma log_two_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)

/-- Center and radii for a bump which is one on `[-log 2, 0]`. -/
noncomputable def dyadicLogBump : ContDiffBump (-(Real.log 2) / 2) :=
  { rIn := Real.log 2 / 2
    rOut := Real.log 2
    rIn_pos := by positivity
    rIn_lt_rOut := by linarith [log_two_pos] }

/-- The bump is smooth in the logarithmic variable. -/
theorem contDiff_dyadicLogBump :
    ContDiff ℝ ∞ (dyadicLogBump : ℝ → ℝ) :=
  dyadicLogBump.contDiff

/-- The dyadic logarithmic interval lies in the inner closed ball. -/
theorem dyadicLogInterval_mem_closedBall {u : ℝ}
    (hu : u ∈ Icc (-(Real.log 2)) 0) :
    u ∈ Metric.closedBall (-(Real.log 2) / 2) dyadicLogBump.rIn := by
  rw [Metric.mem_closedBall, Real.dist_eq]
  change |u - (-(Real.log 2) / 2)| ≤ Real.log 2 / 2
  rw [abs_le]
  constructor <;> linarith [hu.1, hu.2]

/-- The cutoff is exactly one throughout the dyadic logarithmic interval. -/
theorem dyadicLogBump_eq_one_of_mem {u : ℝ}
    (hu : u ∈ Icc (-(Real.log 2)) 0) : dyadicLogBump u = 1 := by
  exact dyadicLogBump.one_of_mem_closedBall (dyadicLogInterval_mem_closedBall hu)

/-- The logarithmic support is the outer closed ball of radius `log 2`. -/
theorem dyadicLogBump_tsupport_subset :
    tsupport (dyadicLogBump : ℝ → ℝ) ⊆
      Metric.closedBall (-(Real.log 2) / 2) (Real.log 2) := by
  rw [dyadicLogBump.tsupport_eq]
  simp [dyadicLogBump]

/-- The logarithmic bump is compactly supported. -/
theorem dyadicLogBump_hasCompactSupport :
    HasCompactSupport (dyadicLogBump : ℝ → ℝ) :=
  dyadicLogBump.hasCompactSupport

/-- A real-variable cutoff, extended by zero outside the positive half-line. -/
noncomputable def dyadicCutoff (x : ℝ) : ℝ :=
  if 0 < x then dyadicLogBump (-Real.log x) else 0

/-- The real cutoff is one on the full dyadic interval `[1,2]`. -/
theorem dyadicCutoff_eq_one {x : ℝ} (hx₁ : 1 ≤ x) (hx₂ : x ≤ 2) :
    dyadicCutoff x = 1 := by
  have hx : 0 < x := lt_of_lt_of_le (by norm_num) hx₁
  have hlogLower : 0 ≤ Real.log x := by
    have h := Real.log_le_log (by norm_num : (0 : ℝ) < 1) hx₁
    simpa using h
  have hlogUpper : Real.log x ≤ Real.log 2 :=
    Real.log_le_log hx hx₂
  simp [dyadicCutoff, hx]
  apply dyadicLogBump_eq_one_of_mem
  constructor <;> linarith

/-- The oscillatory weight used before applying Mellin inversion. -/
noncomputable def dyadicOscillatoryWeight (θ x : ℝ) : ℂ :=
  if 0 < x then
    (dyadicLogBump (-Real.log x) : ℂ) *
      Complex.exp (((2 * Real.pi * θ * x : ℝ) : ℂ) * Complex.I)
  else 0

/-- The logarithmic Mellin profile of the dyadic oscillatory weight. -/
noncomputable def dyadicOscillatoryLogProfile (σ θ u : ℝ) : ℂ :=
  Real.exp (-σ * u) •
    ((dyadicLogBump u : ℂ) *
      Complex.exp (((2 * Real.pi * θ * Real.exp (-u) : ℝ) : ℂ) * Complex.I))

/-- Logarithmic substitution identifies the Mellin profile exactly. -/
theorem logMellinProfile_dyadicOscillatoryWeight (σ θ : ℝ) :
    logMellinProfile (dyadicOscillatoryWeight θ) σ =
      dyadicOscillatoryLogProfile σ θ := by
  funext u
  simp [logMellinProfile, dyadicOscillatoryWeight, dyadicOscillatoryLogProfile,
    Real.exp_pos, Real.log_exp]

/-- The oscillatory logarithmic profile is smooth. -/
theorem contDiff_dyadicOscillatoryLogProfile (σ θ : ℝ) :
    ContDiff ℝ ∞ (dyadicOscillatoryLogProfile σ θ) := by
  have hb : ContDiff ℝ ∞ (fun u : ℝ => (dyadicLogBump u : ℂ)) := by
    exact Complex.ofRealCLM.contDiff.comp contDiff_dyadicLogBump
  have hreal : ContDiff ℝ ∞ (fun u : ℝ => 2 * Real.pi * θ * Real.exp (-u)) := by
    fun_prop
  have hrealC : ContDiff ℝ ∞ (fun u : ℝ =>
      ((2 * Real.pi * θ * Real.exp (-u) : ℝ) : ℂ)) := by
    exact Complex.ofRealCLM.contDiff.comp hreal
  have himag : ContDiff ℝ ∞ (fun _ : ℝ => Complex.I) := contDiff_const
  have hphase : ContDiff ℝ ∞ (fun u : ℝ =>
      Complex.exp (((2 * Real.pi * θ * Real.exp (-u) : ℝ) : ℂ) * Complex.I)) := by
    have hmul := hrealC.mul himag
    exact Complex.contDiff_exp.comp hmul
  have hscale : ContDiff ℝ ∞ (fun u : ℝ => Real.exp (-σ * u)) := by
    fun_prop
  unfold dyadicOscillatoryLogProfile
  exact hscale.smul (hb.mul hphase)

/-- Casting the real bump to `ℂ` preserves compact support. -/
private theorem dyadicLogBump_complex_hasCompactSupport :
    HasCompactSupport (fun u : ℝ => (dyadicLogBump u : ℂ)) := by
  change HasCompactSupport
    (Complex.ofRealCLM ∘ (dyadicLogBump : ℝ → ℝ))
  exact dyadicLogBump_hasCompactSupport.comp_left rfl

/-- The oscillatory logarithmic profile is compactly supported. -/
theorem hasCompactSupport_dyadicOscillatoryLogProfile (σ θ : ℝ) :
    HasCompactSupport (dyadicOscillatoryLogProfile σ θ) := by
  unfold dyadicOscillatoryLogProfile
  exact HasCompactSupport.smul_left (R := ℝ)
    dyadicLogBump_complex_hasCompactSupport.mul_right

/-- The concrete dyadic oscillatory weight has an integrable Mellin transform
on every vertical line. -/
theorem verticalIntegrable_mellin_dyadicOscillatoryWeight (σ θ : ℝ) :
    Complex.VerticalIntegrable (mellin (dyadicOscillatoryWeight θ)) σ := by
  apply verticalIntegrable_mellin_of_smooth_compact_logProfile
  · rw [logMellinProfile_dyadicOscillatoryWeight]
    exact contDiff_dyadicOscillatoryLogProfile σ θ
  · rw [logMellinProfile_dyadicOscillatoryWeight]
    exact hasCompactSupport_dyadicOscillatoryLogProfile σ θ

/-- Explicit polynomial decay for the Mellin transform of the concrete
dyadic oscillatory weight. The constant is expressed by the L1 norms of the
logarithmic profile and its `n`-th derivative, so this statement does not
claim uniformity in `θ`. -/
theorem mellin_norm_decay_dyadicOscillatoryWeight
    (σ θ t : ℝ) (n : ℕ) :
    (1 + |t / (2 * Real.pi)| ^ n) *
        ‖mellin (dyadicOscillatoryWeight θ)
          ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      (∫ u : ℝ, ‖dyadicOscillatoryLogProfile σ θ u‖) +
        ((2 * Real.pi) ^ n)⁻¹ *
          ∫ u : ℝ, ‖iteratedDeriv n (dyadicOscillatoryLogProfile σ θ) u‖ := by
  simpa only [logMellinProfile_dyadicOscillatoryWeight] using
    (mellin_norm_decay_of_smooth_compact_logProfile
      (f := dyadicOscillatoryWeight θ) σ t n
      (by
        rw [logMellinProfile_dyadicOscillatoryWeight]
        exact contDiff_dyadicOscillatoryLogProfile σ θ)
      (by
        rw [logMellinProfile_dyadicOscillatoryWeight]
        exact hasCompactSupport_dyadicOscillatoryLogProfile σ θ))

/-- The concrete dyadic oscillatory weight satisfies the convergence
hypothesis required by Mellin inversion at every real abscissa. -/
theorem mellinConvergent_dyadicOscillatoryWeight (σ θ : ℝ) :
    MellinConvergent (dyadicOscillatoryWeight θ) (σ : ℂ) := by
  apply mellinConvergent_of_smooth_compact_logProfile
  · rw [logMellinProfile_dyadicOscillatoryWeight]
    exact contDiff_dyadicOscillatoryLogProfile σ θ
  · rw [logMellinProfile_dyadicOscillatoryWeight]
    exact hasCompactSupport_dyadicOscillatoryLogProfile σ θ

/-- The oscillatory Mellin weight is continuous at every positive argument. -/
theorem continuousAt_dyadicOscillatoryWeight (θ x : ℝ) (hx : 0 < x) :
    ContinuousAt (dyadicOscillatoryWeight θ) x := by
  let g : ℝ → ℂ := fun y ↦
    (dyadicLogBump (-Real.log y) : ℂ) *
      Complex.exp (((2 * Real.pi * θ * y : ℝ) : ℂ) * Complex.I)
  have hlog : ContinuousAt (fun y : ℝ => -Real.log y) x :=
    (continuousAt_log hx.ne').neg
  have hbumpR : ContinuousAt (fun y : ℝ => dyadicLogBump (-Real.log y)) x :=
    dyadicLogBump.continuous.continuousAt.comp hlog
  have hbump : ContinuousAt (fun y : ℝ => (dyadicLogBump (-Real.log y) : ℂ)) x :=
    Complex.continuous_ofReal.continuousAt.comp hbumpR
  have hreal : ContinuousAt (fun y : ℝ => 2 * Real.pi * θ * y) x := by
    fun_prop
  have harg : ContinuousAt (fun y : ℝ =>
      (((2 * Real.pi * θ * y : ℝ) : ℂ) * Complex.I)) x :=
    (Complex.continuous_ofReal.continuousAt.comp hreal).mul continuousAt_const
  have hphase : ContinuousAt (fun y : ℝ =>
      Complex.exp (((2 * Real.pi * θ * y : ℝ) : ℂ) * Complex.I)) x :=
    Complex.continuous_exp.continuousAt.comp harg
  have hg : ContinuousAt g x := by
    exact hbump.mul hphase
  apply hg.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hx] with y hy
  have hypos : 0 < y := by simpa using hy
  simp [dyadicOscillatoryWeight, g, hypos]

/-- Mellin inversion for the concrete DI oscillatory weight, with its Mellin
integrand already separated into the two arithmetic variables. -/
theorem mellinInversion_geometricMean_dyadicOscillatoryWeight
    (σ θ x y N : ℝ) (hx : 0 < x) (hy : 0 < y) (hN : 0 < N) :
    dyadicOscillatoryWeight θ (geometricMeanScale x y N) =
      (1 / (2 * Real.pi) : ℝ) •
        ∫ t : ℝ,
          separatedMellinIntegrand (mellin (dyadicOscillatoryWeight θ))
            x y N σ t := by
  apply mellinInversion_geometricMean_separates hx hy hN
  · exact mellinConvergent_dyadicOscillatoryWeight σ θ
  · exact verticalIntegrable_mellin_dyadicOscillatoryWeight σ θ
  · apply continuousAt_dyadicOscillatoryWeight
    exact div_pos (Real.sqrt_pos.2 (mul_pos hx hy)) hN

/-- A finite bilinear form with the concrete DI dyadic oscillatory weight can
be rewritten as the separated Mellin integral term by term. -/
theorem finite_bilinear_dyadicOscillatoryWeight_separation
    (s : Finset ℕ) (b : ℕ → ℂ) (K : ℕ → ℕ → ℂ) (θ σ N : ℝ)
    (hN : 0 < N) (hpos : ∀ m ∈ s, 0 < m) :
    (∑ m ∈ s, ∑ n ∈ s,
      b m * star (b n) * K m n *
        dyadicOscillatoryWeight θ (geometricMeanScale (m : ℝ) (n : ℝ) N)) =
      ∑ m ∈ s, ∑ n ∈ s,
        b m * star (b n) * K m n *
          ((1 / (2 * Real.pi) : ℝ) •
            ∫ t : ℝ,
              separatedMellinIntegrand (mellin (dyadicOscillatoryWeight θ))
                (m : ℝ) (n : ℝ) N σ t) := by
  apply finite_bilinear_mellin_separation s b K (dyadicOscillatoryWeight θ)
    σ N hN hpos
    (mellinConvergent_dyadicOscillatoryWeight σ θ)
    (verticalIntegrable_mellin_dyadicOscillatoryWeight σ θ)
  intro m hm n hn
  apply continuousAt_dyadicOscillatoryWeight
  exact div_pos
    (Real.sqrt_pos.2
      (mul_pos (Nat.cast_pos.mpr (hpos m hm)) (Nat.cast_pos.mpr (hpos n hn)))) hN

/-! ## Uniform bounds on the line Re(s) = 1 -/

open MeasureTheory

private noncomputable def lineOneAmplitude (u : ℝ) : ℝ :=
  Real.exp (-u) * dyadicLogBump u

private theorem contDiff_lineOneAmplitude : ContDiff ℝ ∞ lineOneAmplitude := by
  exact (by fun_prop : ContDiff ℝ ∞ (fun u : ℝ ↦ Real.exp (-u))).mul contDiff_dyadicLogBump

private theorem lineOneAmplitude_eq_zero {u : ℝ}
    (hu : u ∉ Icc (-(2 * Real.log 2)) (2 * Real.log 2)) : lineOneAmplitude u = 0 := by
  unfold lineOneAmplitude
  suffices h : dyadicLogBump u = 0 by rw [h, mul_zero]
  by_contra h
  have hb := dyadicLogBump_tsupport_subset (subset_tsupport (f := ⇑dyadicLogBump) h)
  rw [Metric.mem_closedBall, Real.dist_eq, abs_le] at hb
  apply hu
  constructor <;> linarith [hb.1, hb.2, log_two_pos]

private theorem mellin_lineOne_eq_intervalIntegral (θ t : ℝ) :
    mellin (dyadicOscillatoryWeight θ) (1 + (t : ℂ) * Complex.I) =
      ∫ u in -(2 * Real.log 2)..(2 * Real.log 2),
        (lineOneAmplitude u : ℂ) *
          Complex.exp (((2 * Real.pi * θ * Real.exp (-u) - t * u : ℝ) : ℂ) * Complex.I) := by
  rw [← Complex.ofReal_one, mellin_line_eq_fourier_schwartzLogProfile _ 1 t
    (hasCompactSupport_dyadicOscillatoryLogProfile 1 θ |>.toSchwartzMap
      (contDiff_dyadicOscillatoryLogProfile 1 θ))
    (logMellinProfile_dyadicOscillatoryWeight 1 θ).symm]
  rw [Real.fourier_real_eq_integral_exp_smul]
  rw [intervalIntegral.integral_of_le (by linarith [log_two_pos]), ← integral_Icc_eq_integral_Ioc,
    setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun u hu ↦ by rw [lineOneAmplitude_eq_zero hu, Complex.ofReal_zero, zero_mul])]
  apply integral_congr_ae
  filter_upwards [] with u
  change Complex.exp (↑(-2 * Real.pi * u * (t / (2 * Real.pi))) * Complex.I) •
      dyadicOscillatoryLogProfile 1 θ u = _
  unfold dyadicOscillatoryLogProfile lineOneAmplitude
  simp only [neg_mul, one_mul, Complex.real_smul, smul_eq_mul]
  rw [show -(2 * Real.pi * u * (t / (2 * Real.pi))) = -(t * u) by
    field_simp [Real.pi_ne_zero]]
  rw [Complex.ofReal_sub, sub_mul, ← neg_mul, sub_eq_add_neg, Complex.exp_add]
  push_cast
  ring_nf

/-- A uniform upper bound for the real amplitude on the fixed integration interval. -/
private theorem abs_lineOneAmplitude_le {u : ℝ}
    (hu : u ∈ Icc (-(2 * Real.log 2)) (2 * Real.log 2)) :
    |lineOneAmplitude u| ≤ Real.exp (2 * Real.log 2) := by
  unfold lineOneAmplitude
  rw [abs_of_nonneg (mul_nonneg (Real.exp_pos _).le dyadicLogBump.nonneg)]
  exact (mul_le_of_le_one_right (Real.exp_pos _).le dyadicLogBump.le_one).trans
    (Real.exp_le_exp.mpr (by linarith [hu.1]))

/-- The Mellin transform is bounded on the whole vertical line by one constant
independent of both the oscillation and the frequency. -/
theorem mellin_norm_lineOne_dyadicOscillatoryWeight_le (θ t : ℝ) :
    ‖mellin (dyadicOscillatoryWeight θ) (1 + (t : ℂ) * Complex.I)‖ ≤
      (4 * Real.log 2) * Real.exp (2 * Real.log 2) := by
  rw [mellin_lineOne_eq_intervalIntegral]
  have hab : -(2 * Real.log 2) ≤ 2 * Real.log 2 := by linarith [log_two_pos]
  rw [intervalIntegral.integral_of_le hab]
  calc
    _ ≤ Real.exp (2 * Real.log 2) *
        (volume (Ioc (-(2 * Real.log 2)) (2 * Real.log 2))).toReal := by
      refine norm_setIntegral_le_of_norm_le_const (by simp) fun u hu ↦ ?_
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
      exact abs_lineOneAmplitude_le (Ioc_subset_Icc_self hu)
    _ = _ := by
      rw [Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]
      ring

/-- The variation term of the fixed logarithmic cutoff on Re(s) = 1. -/
noncomputable def dyadicLineOneVariation : ℝ :=
  ∫ u in -(2 * Real.log 2)..(2 * Real.log 2), |deriv lineOneAmplitude u|

/-- The phase in log coordinates has a second derivative independent of the
Mellin frequency. For positive oscillation this gives uniform square-root
decay by the van der Corput second-derivative test. -/
theorem mellin_norm_lineOne_dyadicOscillatoryWeight_le_vdc {θ : ℝ}
    (hθ : 0 < θ) (t : ℝ) :
    ‖mellin (dyadicOscillatoryWeight θ) (1 + (t : ℂ) * Complex.I)‖ ≤
      (10 * Real.exp (2 * Real.log 2) + 2 * dyadicLineOneVariation) /
        Real.sqrt (2 * Real.pi * θ * Real.exp (-(2 * Real.log 2))) := by
  rw [mellin_lineOne_eq_intervalIntegral]
  let k := 2 * Real.pi * θ
  let φ (u : ℝ) := k * Real.exp (-u) - t * u
  let g (u : ℝ) := -k * Real.exp (-u) - t
  let g' (u : ℝ) := k * Real.exp (-u)
  have hk : 0 < k := by unfold k; positivity
  have hA (u : ℝ) : HasDerivAt lineOneAmplitude (deriv lineOneAmplitude u) u :=
    (contDiff_lineOneAmplitude.differentiable (by simp) u).hasDerivAt
  have hA' : Continuous (deriv lineOneAmplitude) :=
    contDiff_lineOneAmplitude.continuous_deriv (by simp)
  have hexp (u : ℝ) : HasDerivAt (fun x : ℝ ↦ Real.exp (-x)) (-Real.exp (-u)) u := by
    have hneg : HasDerivAt (fun x : ℝ ↦ -x) (-1) u := (hasDerivAt_id' u).neg
    exact (Real.hasDerivAt_exp (-u)).comp u hneg |> fun h ↦ by
      rwa [mul_neg_one] at h
  have hφ (u : ℝ) : HasDerivAt φ (g u) u := by
    have hl : HasDerivAt (fun x : ℝ ↦ t * x) t u := by
      simpa only [mul_one] using (hasDerivAt_id' u).const_mul t
    have h := ((hexp u).const_mul k).sub hl
    rw [mul_neg, ← neg_mul] at h
    exact h
  have hg (u : ℝ) : HasDerivAt g (g' u) u := by
    have h := ((hexp u).const_mul (-k)).sub (hasDerivAt_const u t)
    rw [neg_mul_neg, sub_zero] at h
    exact h
  have hg' : Continuous g' := by unfold g'; fun_prop
  change ‖∫ u in -(2 * Real.log 2)..(2 * Real.log 2),
      (lineOneAmplitude u : ℂ) * Complex.exp ((φ u : ℂ) * Complex.I)‖ ≤ _
  exact vdc_second_deriv_bound (by linarith [log_two_pos]) hA hφ hg hA' hg'
    (mul_pos hk (Real.exp_pos _))
    (fun u hu ↦ mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hu.2)) hk.le)
    (fun _ hu ↦ abs_lineOneAmplitude_le hu) le_rfl

private theorem amplitude_notMem_tsupport {u : ℝ}
    (hu : u ≤ -(2 * Real.log 2) ∨ 2 * Real.log 2 ≤ u) : u ∉ tsupport lineOneAmplitude := by
  have hsub : tsupport lineOneAmplitude ⊆ tsupport (dyadicLogBump : ℝ → ℝ) := by
    apply closure_mono
    intro x hx
    rw [Function.mem_support] at hx ⊢
    intro h
    exact hx (by simp [lineOneAmplitude, h])
  intro hx
  have hh := dyadicLogBump_tsupport_subset (hsub hx)
  rw [Metric.mem_closedBall, Real.dist_eq, abs_le] at hh
  rcases hu with hu | hu
  · linarith [hh.1, log_two_pos]
  · linarith [hh.2, log_two_pos]

private theorem exp_neg_deriv (u : ℝ) :
    HasDerivAt (fun x : ℝ ↦ Real.exp (-x)) (-Real.exp (-u)) u := by
  have hneg : HasDerivAt (fun x : ℝ ↦ -x) (-1) u := (hasDerivAt_id' u).neg
  exact (Real.hasDerivAt_exp (-u)).comp u hneg |> fun h ↦ by rwa [mul_neg_one] at h

private theorem abs_phase_derivs_le {ξ t u : ℝ} (hξ : 0 ≤ ξ)
    (ht : 2 * (1 + 8 * Real.pi * ξ) < |t|)
    (hu : u ∈ Icc (-(2 * Real.log 2)) (2 * Real.log 2)) :
    |t| / 2 ≤ |-(2 * Real.pi * ξ) * Real.exp (-u) - t| ∧
    |(2 * Real.pi * ξ) * Real.exp (-u)| ≤ |t| / 2 ∧
    |-(2 * Real.pi * ξ) * Real.exp (-u)| ≤ |t| / 2 := by
  have hexp : Real.exp (-u) ≤ 4 := by
    have he := Real.exp_le_exp.mpr (show -u ≤ 2 * Real.log 2 by linarith [hu.1])
    rw [two_mul, Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 2)] at he
    norm_num at he ⊢
    exact he
  have hpos : 0 ≤ (2 * Real.pi * ξ) * Real.exp (-u) := by positivity
  have hsmall : (2 * Real.pi * ξ) * Real.exp (-u) ≤ |t| / 2 := by
    refine (mul_le_mul_of_nonneg_left hexp (by positivity)).trans ?_
    linarith only [ht]
  rw [neg_mul, abs_neg, abs_of_nonneg hpos]
  refine ⟨?_, hsmall, hsmall⟩
  have htri := abs_add_le (-(2 * Real.pi * ξ * Real.exp (-u)) - t)
    (2 * Real.pi * ξ * Real.exp (-u))
  rw [show -(2 * Real.pi * ξ * Real.exp (-u)) - t +
    2 * Real.pi * ξ * Real.exp (-u) = -t by ring, abs_neg, abs_of_nonneg hpos] at htri
  linarith


private theorem lineOneAmplitude_deriv_contDiff :
    ContDiff ℝ ∞ (deriv lineOneAmplitude) :=
  (contDiff_infty_iff_deriv.mp contDiff_lineOneAmplitude).2

private theorem lineOneAmplitude_deriv2_continuous :
    Continuous (deriv (deriv lineOneAmplitude)) :=
  lineOneAmplitude_deriv_contDiff.continuous_deriv (by simp)

private theorem exists_lineOneAmplitude_bounds :
    ∃ M₁ M₂ : ℝ, 0 ≤ M₁ ∧ 0 ≤ M₂ ∧
      ∀ u ∈ Icc (-(2 * Real.log 2)) (2 * Real.log 2),
        |deriv lineOneAmplitude u| ≤ M₁ ∧ |deriv (deriv lineOneAmplitude) u| ≤ M₂ := by
  let s := Icc (-(2 * Real.log 2)) (2 * Real.log 2)
  have hb₁ : BddAbove ((fun u ↦ |deriv lineOneAmplitude u|) '' s) :=
    isCompact_Icc.bddAbove_image lineOneAmplitude_deriv_contDiff.continuous.abs.continuousOn
  have hb₂ : BddAbove ((fun u ↦ |deriv (deriv lineOneAmplitude) u|) '' s) :=
    isCompact_Icc.bddAbove_image lineOneAmplitude_deriv2_continuous.abs.continuousOn
  obtain ⟨M₁, h₁⟩ := hb₁
  obtain ⟨M₂, h₂⟩ := hb₂
  refine ⟨max M₁ 0, max M₂ 0, le_max_right _ _, le_max_right _ _, ?_⟩
  intro u hu
  exact ⟨(h₁ ⟨u, hu, rfl⟩).trans (le_max_left _ _),
    (h₂ ⟨u, hu, rfl⟩).trans (le_max_left _ _)⟩

/-- Far from the stationary range, the Mellin transform is bounded by an
inverse square with a constant independent of the oscillation. -/
theorem exists_dyadicMellin_lineOne_uniform_tail_bound :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {ξ : ℝ}, 0 ≤ ξ → ∀ t : ℝ,
      2 * (1 + 8 * Real.pi * ξ) < |t| →
        ‖mellin (dyadicOscillatoryWeight ξ) (1 + (t : ℂ) * Complex.I)‖ ≤ K / t ^ 2 := by
  obtain ⟨M₁, M₂, hM₁, hM₂, hM⟩ := exists_lineOneAmplitude_bounds
  let a := -(2 * Real.log 2)
  let b := 2 * Real.log 2
  let C := M₂ + 3 * M₁ + 4 * Real.exp (2 * Real.log 2)
  have hab : a ≤ b := by dsimp [a,b]; linarith [log_two_pos]
  refine ⟨C * (b - a) * 4, by unfold C; positivity, ?_⟩
  intro ξ hξ t ht
  let k := 2 * Real.pi * ξ
  let φ (u : ℝ) := k * Real.exp (-u) - t * u
  let g (u : ℝ) := -k * Real.exp (-u) - t
  let g' (u : ℝ) := k * Real.exp (-u)
  let g'' (u : ℝ) := -k * Real.exp (-u)
  have hp : 0 < |t| / 2 := by
    have hn : 0 ≤ 8 * Real.pi * ξ := by positivity
    linarith
  have hφ (u : ℝ) : HasDerivAt φ (g u) u := by
    have hl : HasDerivAt (fun x : ℝ ↦ t * x) t u := by
      simpa only [mul_one] using (hasDerivAt_id' u).const_mul t
    have h := ((exp_neg_deriv u).const_mul k).sub hl
    rwa [mul_neg, ← neg_mul] at h
  have hg (u : ℝ) : HasDerivAt g (g' u) u := by
    have h := ((exp_neg_deriv u).const_mul (-k)).sub (hasDerivAt_const u t)
    rwa [neg_mul_neg, sub_zero] at h
  have hg' (u : ℝ) : HasDerivAt g' (g'' u) u := by
    have h := (exp_neg_deriv u).const_mul k
    rwa [mul_neg, ← neg_mul] at h
  have ha := amplitude_notMem_tsupport (u := a) (Or.inl le_rfl)
  have hb := amplitude_notMem_tsupport (u := b) (Or.inr le_rfl)
  have hα (u : ℝ) : HasDerivAt lineOneAmplitude (deriv lineOneAmplitude u) u :=
    (contDiff_lineOneAmplitude.differentiable (by simp) u).hasDerivAt
  have hα₁ (u : ℝ) : HasDerivAt (deriv lineOneAmplitude) (deriv (deriv lineOneAmplitude) u) u :=
    (lineOneAmplitude_deriv_contDiff.differentiable (by simp) u).hasDerivAt
  have hγ₂ : Continuous g'' := by unfold g''; fun_prop
  rw [mellin_lineOne_eq_intervalIntegral]
  change ‖∫ u in a..b, (lineOneAmplitude u : ℂ) * Complex.exp ((φ u : ℂ) * Complex.I)‖ ≤ _
  have hmain :
      ‖∫ u in a..b, (lineOneAmplitude u : ℂ) * Complex.exp ((φ u : ℂ) * Complex.I)‖ ≤
        C / (|t| / 2)^2 * (b - a) := by
    refine norm_oscIntegral_le_ibp_twice hab hp hα hα₁ hφ hg hg'
      lineOneAmplitude_deriv2_continuous hγ₂ (image_eq_zero_of_notMem_tsupport ha)
      (image_eq_zero_of_notMem_tsupport hb) ((HasDerivAt.of_notMem_tsupport ha).deriv)
      ((HasDerivAt.of_notMem_tsupport hb).deriv) ?_
    intro u hu
    obtain ⟨hg₀, hg₁, hg₂⟩ := abs_phase_derivs_le hξ ht hu
    exact ⟨hg₀, hg₁, hg₂, abs_lineOneAmplitude_le hu, (hM u hu).1, (hM u hu).2⟩
  refine hmain.trans_eq ?_
  have ht0 : t ≠ 0 := abs_pos.mp (by linarith : 0 < |t|)
  rw [div_pow, sq_abs]
  field_simp [ht0]
  ring

private theorem single_tail {F : ℝ → ℝ} {R K : ℝ} (hR : 0 < R)
    (hF : IntegrableOn F (Ioi R)) (hbound : ∀ t > R, F t ≤ K / t ^ 2) :
    (∫ t in Ioi R, F t) ≤ K / R := by
  have hpow : IntegrableOn (fun t : ℝ ↦ t ^ (-2 : ℝ)) (Ioi R) :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) hR
  have hsum : (∫ t in Ioi R, t ^ (-2 : ℝ)) = R⁻¹ := by
    rw [integral_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hR]
    norm_num [Real.rpow_neg_one]
  calc
    _ ≤ ∫ t in Ioi R, K * t ^ (-2 : ℝ) := by
      refine setIntegral_mono_on hF (hpow.const_mul K) measurableSet_Ioi fun t ht ↦ ?_
      rw [Real.rpow_neg (hR.trans ht).le, Real.rpow_two, ← div_eq_mul_inv]
      exact hbound t ht
    _ = K / R := by rw [integral_const_mul, hsum, div_eq_mul_inv]

/-- An inverse-square pointwise bound gives an exact two-sided tail bound. -/
private theorem integral_compl_Icc_le_of_le_div_sq {F : ℝ → ℝ} {R K : ℝ} (hR : 0 < R)
    (hF : Integrable F) (hbound : ∀ t, R < |t| → F t ≤ K / t ^ 2) :
    (∫ t in (Icc (-R) R)ᶜ, F t) ≤ 2 * K / R := by
  have hset : (Icc (-R) R)ᶜ = Iio (-R) ∪ Ioi R := by
    ext t
    simp only [mem_compl_iff, mem_Icc, mem_union, mem_Iio, mem_Ioi, not_and_or, not_le]
  have hpos : (∫ t in Ioi R, F t) ≤ K / R :=
    single_tail hR hF.integrableOn fun t ht ↦ hbound t (by rwa [abs_of_pos (hR.trans ht)])
  have hneg : (∫ t in Iio (-R), F t) ≤ K / R := by
    rw [← integral_Iic_eq_integral_Iio, ← integral_comp_neg_Ioi R F]
    apply single_tail hR hF.comp_neg.integrableOn
    intro t ht
    rw [← neg_sq t]
    exact hbound (-t) (by rwa [abs_neg, abs_of_pos (hR.trans ht)])
  rw [hset, setIntegral_union (Ioi_disjoint_Iio_of_le (by linarith : -R ≤ R)).symm
    measurableSet_Ioi hF.integrableOn hF.integrableOn]
  have h := add_le_add hneg hpos
  rwa [← add_div, ← two_mul] at h

/-- The L1 tail is uniformly bounded in the oscillation parameter. -/
theorem exists_dyadicMellin_lineOne_uniform_tail_mass :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ ξ : ℝ, 0 ≤ ξ →
      let T := 1 + 8 * Real.pi * ξ
      (∫ t in (Icc (-(2 * T)) (2 * T))ᶜ,
        ‖mellin (dyadicOscillatoryWeight ξ) (1 + (t : ℂ) * Complex.I)‖) ≤ K := by
  obtain ⟨K, hK, htail⟩ := exists_dyadicMellin_lineOne_uniform_tail_bound
  refine ⟨K, hK, ?_⟩
  intro ξ hξ T
  have hT : 1 ≤ T := by
    have h : 0 ≤ 8 * Real.pi * ξ := by positivity
    dsimp [T]
    linarith
  have hpos : 0 < 2 * T := by linarith
  have hf : Integrable (fun t : ℝ =>
      ‖mellin (dyadicOscillatoryWeight ξ) (1 + (t : ℂ) * Complex.I)‖) := by
    have h := (verticalIntegrable_mellin_dyadicOscillatoryWeight 1 ξ).norm
    simpa only [Complex.ofReal_one] using h
  have hmain := integral_compl_Icc_le_of_le_div_sq hpos hf (fun t ht ↦ htail hξ t ht)
  refine hmain.trans ?_
  apply (div_le_iff₀ hpos).2
  nlinarith only [mul_nonneg hK (sub_nonneg.mpr hT)]

end DIMellinSeparation
end GoldbachCircleToolkit
