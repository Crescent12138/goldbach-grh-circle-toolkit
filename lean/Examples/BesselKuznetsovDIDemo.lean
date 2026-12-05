/-
Copyright (c) 2026 Crescent12138. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Worked examples for the Bessel, DI hybrid sieve, Mellin, and Kuznetsov modules.
-/
import GoldbachCircleToolkit.BesselJAnalysisKit
import GoldbachCircleToolkit.BesselJRealnessKit
import GoldbachCircleToolkit.ModifiedBesselKKit
import GoldbachCircleToolkit.BesselKDerivativesKit
import GoldbachCircleToolkit.BesselKOdeKit
import GoldbachCircleToolkit.BesselKImaginaryOrderKit
import GoldbachCircleToolkit.MixedLargeSieveKit
import GoldbachCircleToolkit.DIHybridLargeSieveKit
import GoldbachCircleToolkit.DIProposition3Kit
import GoldbachCircleToolkit.DICuspKloostermanKit
import GoldbachCircleToolkit.DIMellinSeparationKit
import GoldbachCircleToolkit.DIMellinSchwartzKit
import GoldbachCircleToolkit.DIDyadicCutoffKit
import GoldbachCircleToolkit.KuznetsovBesselTransformsKit

namespace GoldbachCircleToolkitExamples

open Finset GoldbachCircleToolkit ArithmeticFunction
open scoped BigOperators Classical ContDiff

/-- The integer-order Bessel `J` equation is available from the toolkit. -/
theorem besselJIntODEModuleDemo (x : ℂ) :
    x ^ 2 * deriv (deriv (Complex.besselJ (0 : ℂ))) x +
      x * deriv (Complex.besselJ (0 : ℂ)) x +
      x ^ 2 * Complex.besselJ (0 : ℂ) x = 0 := by
  simpa using GoldbachCircleToolkit.BesselJ.besselJ_int_ode 0 x

/-- Real arguments and integral orders give real values of Bessel `J`. -/
theorem besselJRealityModuleDemo (n : ℤ) (x : ℝ) :
    star (Complex.besselJ (n : ℂ) (x : ℂ)) =
      Complex.besselJ (n : ℂ) (x : ℂ) :=
  GoldbachCircleToolkit.BesselJ.conj_besselJ_int_order n x

/-- The integral model of modified Bessel `K` is strictly positive for `x > 0`. -/
theorem modifiedBesselKValueDemo {ν x : ℝ} (hx : 0 < x) :
    0 < GoldbachCircleToolkit.BesselK.value ν x :=
  GoldbachCircleToolkit.BesselK.value_pos_of_pos hx

/-- Differentiation of the integral-defined `K` is justified on positive arguments. -/
theorem modifiedBesselKDerivativeDemo {ν x : ℝ} (hx : 0 < x) :
    HasDerivAt (GoldbachCircleToolkit.BesselK.value ν)
      (∫ t in Set.Ioi (0 : ℝ),
        -Real.cosh t * GoldbachCircleToolkit.BesselK.integrand ν x t) x :=
  GoldbachCircleToolkit.BesselK.hasDerivAt_value hx

/-- The integral model of modified Bessel `K` satisfies its differential equation. -/
theorem modifiedBesselKOdeDemo {ν x : ℝ} (hx : 0 < x) :
    x ^ 2 * deriv (fun y : ℝ => deriv (GoldbachCircleToolkit.BesselK.value ν) y) x +
      x * deriv (GoldbachCircleToolkit.BesselK.value ν) x =
        (x ^ 2 + ν ^ 2) * GoldbachCircleToolkit.BesselK.value ν x :=
  GoldbachCircleToolkit.BesselK.modifiedBessel_differential_equation hx

/-- The real integral model for imaginary-order `K` satisfies its ODE. -/
theorem imaginaryOrderBesselKOdeDemo {τ x : ℝ} (hx : 0 < x) :
    x ^ 2 * deriv (fun y : ℝ => deriv (GoldbachCircleToolkit.BesselK.imaginaryOrderValue τ) y) x +
      x * deriv (GoldbachCircleToolkit.BesselK.imaginaryOrderValue τ) x =
        (x ^ 2 - τ ^ 2) * GoldbachCircleToolkit.BesselK.imaginaryOrderValue τ x :=
  GoldbachCircleToolkit.BesselK.imaginaryOrder_differential_equation hx

/-- The mixed finite-energy inequality is available without extra axioms. -/
theorem mixedLargeSieveCertificateDemo {ι : Type*} (s : Finset ι) (f : ι → ℂ) :
    0 ≤ GoldbachCircleToolkit.MixedLargeSieve.energy s f :=
  GoldbachCircleToolkit.MixedLargeSieve.energy_nonneg s f

/-- The zero-frequency Fourier kernel on `[-T,T]` is exactly its interval length. -/
theorem diHybridKernelDemo (T : ℝ) :
    (∫ t in -T..T,
      Complex.exp (Complex.I * ((t * 0 : ℝ) : ℂ))) = (2 * T : ℂ) :=
  GoldbachCircleToolkit.DIHybridLargeSieve.intervalIntegral_exp_I_mul_frequency_zero T

/-- The fully integrated DI hybrid large-sieve estimate is available with
the explicit Gaussian constant and no additional assumptions. -/
theorem diHybridLargeSieveDemo {c : ℕ} [NeZero c] {N T : ℝ}
    (hN : 0 < N) (hT : 0 < T) (b : ℕ → ℂ) :
    GoldbachCircleToolkit.DIHybridLargeSieve.fareyHybridEnergy (c := c) N T b ≤
      (c : ℝ) *
        GoldbachCircleToolkit.DIHybridLargeSieve.gaussianHybridResidueConstant
          c N T *
          GoldbachCircleToolkit.DIHybridLargeSieve.dyadicCoefficientEnergy N b :=
  GoldbachCircleToolkit.DIHybridLargeSieve.fareyHybridEnergy_le_explicit_gaussian_bound
    (c := c) hN hT b

/-- A bounded unit-modulus kernel gives a finite quadratic-form energy bound.
The cusp-specific kernel estimate needed by DI Proposition 3 remains a separate
arithmetic obligation. -/
theorem diFiniteKernelQuadraticFormDemo {ι : Type*} (s : Finset ι)
    (b : ι → ℂ) (S phase : ι → ι → ℂ) {K : ℝ} (hK : 0 ≤ K)
    (hS : ∀ m ∈ s, ∀ n ∈ s, ‖S m n‖ ≤ K)
    (hphase : ∀ m ∈ s, ∀ n ∈ s, ‖phase m n‖ = 1) :
    ‖GoldbachCircleToolkit.DIProposition3.quadraticForm s b S phase‖ ≤
      K * (s.card : ℝ) * (∑ m ∈ s, ‖b m‖ ^ 2) :=
  GoldbachCircleToolkit.DIProposition3.norm_quadraticForm_le_card_mul_energy
    s b S phase hK hS hphase

/-- The DI oscillatory bilinear form obeys the elementary finite-energy bound
once a uniform bound for its cusp Kloosterman kernel is supplied. -/
theorem diBilinearKloostermanFormDemo (s : Finset ℕ) (b : ℕ → ℂ)
    (S : ℕ → ℕ → ℂ) (θ c : ℝ) {K : ℝ} (hK : 0 ≤ K)
    (hS : ∀ m ∈ s, ∀ n ∈ s, ‖S m n‖ ≤ K) :
    ‖GoldbachCircleToolkit.DIProposition3.bilinearKloostermanForm
        s b S θ c‖ ≤ K * (s.card : ℝ) * (∑ m ∈ s, ‖b m‖ ^ 2) :=
  GoldbachCircleToolkit.DIProposition3.norm_bilinearKloostermanForm_le_card_mul_energy
    s b S θ c hK hS

/-- The finite cusp kernel in the DI parametrization has the elementary
cardinality bound once the two CRT residue conditions are supplied. -/
theorem diCuspKloostermanKernelNormDemo
    (P : GoldbachCircleToolkit.DICuspKloosterman.CuspParameters)
    (A : GoldbachCircleToolkit.DICuspKloosterman.AlphaSelector P)
    (m n : ℕ) :
    ‖GoldbachCircleToolkit.DICuspKloosterman.cuspKloostermanSum P A m n‖ ≤
      (P.modulusC : ℝ) :=
  GoldbachCircleToolkit.DICuspKloosterman.cuspKloostermanSum_norm_le_modulusC
    P A m n

/-- The Mellin power at a geometric mean separates exactly into the two
arithmetic variables used by the DI bilinear form. -/
theorem diMellinSeparationDemo {x y N : ℝ}
    (hx : 0 < x) (hy : 0 < y) (hN : 0 < N) (s : ℂ) :
    (((Real.sqrt (x * y) / N : ℝ) : ℂ) ^ (-s)) =
      (N : ℂ) ^ s * (x : ℂ) ^ (-s / 2) * (y : ℂ) ^ (-s / 2) :=
  GoldbachCircleToolkit.DIMellinSeparation.cpow_sqrt_mul_div_separates hx hy hN s

/-- A smooth compactly supported logarithmic Mellin profile makes the Mellin
transform integrable on the corresponding vertical line. -/
theorem diMellinVerticalIntegrabilityDemo (f : ℝ → ℂ) (σ : ℝ)
    (hcont : ContDiff ℝ ∞
      (GoldbachCircleToolkit.DIMellinSeparation.logMellinProfile f σ))
    (hcompact : HasCompactSupport
      (GoldbachCircleToolkit.DIMellinSeparation.logMellinProfile f σ)) :
    Complex.VerticalIntegrable (mellin f) σ :=
  GoldbachCircleToolkit.DIMellinSeparation.verticalIntegrable_mellin_of_smooth_compact_logProfile
    f σ hcont hcompact

/-- The concrete DI dyadic oscillatory weight is one on `[1,2]` and has an
integrable Mellin transform on each vertical line. -/
theorem diDyadicCutoffMellinDemo {x : ℝ} (hx₁ : 1 ≤ x) (hx₂ : x ≤ 2)
    (σ θ : ℝ) :
    GoldbachCircleToolkit.DIMellinSeparation.dyadicCutoff x = 1 ∧
      MellinConvergent
        (GoldbachCircleToolkit.DIMellinSeparation.dyadicOscillatoryWeight θ) (σ : ℂ) ∧
      Complex.VerticalIntegrable
        (mellin (GoldbachCircleToolkit.DIMellinSeparation.dyadicOscillatoryWeight θ)) σ :=
  ⟨GoldbachCircleToolkit.DIMellinSeparation.dyadicCutoff_eq_one hx₁ hx₂,
    GoldbachCircleToolkit.DIMellinSeparation.mellinConvergent_dyadicOscillatoryWeight σ θ,
    GoldbachCircleToolkit.DIMellinSeparation.verticalIntegrable_mellin_dyadicOscillatoryWeight
      σ θ⟩

/-- The concrete DI oscillatory weight admits Mellin inversion at the
geometric mean, with its two variable powers already separated. -/
theorem diDyadicCutoffMellinInversionDemo {x y N : ℝ} (σ θ : ℝ)
    (hx : 0 < x) (hy : 0 < y) (hN : 0 < N) :
    GoldbachCircleToolkit.DIMellinSeparation.dyadicOscillatoryWeight θ
        (GoldbachCircleToolkit.DIMellinSeparation.geometricMeanScale x y N) =
      (1 / (2 * Real.pi) : ℝ) •
        ∫ t : ℝ,
          GoldbachCircleToolkit.DIMellinSeparation.separatedMellinIntegrand
            (mellin
              (GoldbachCircleToolkit.DIMellinSeparation.dyadicOscillatoryWeight θ))
            x y N σ t :=
  GoldbachCircleToolkit.DIMellinSeparation.mellinInversion_geometricMean_dyadicOscillatoryWeight
    σ θ x y N hx hy hN

/-- The concrete weight can be inserted into any finite DI-shaped bilinear
form and separated termwise by Mellin inversion. -/
theorem diDyadicCutoffFiniteBilinearDemo (s : Finset ℕ) (b : ℕ → ℂ)
    (K : ℕ → ℕ → ℂ) (σ θ N : ℝ) (hN : 0 < N)
    (hpos : ∀ m ∈ s, 0 < m) :
    (∑ m ∈ s, ∑ n ∈ s,
      b m * star (b n) * K m n *
        GoldbachCircleToolkit.DIMellinSeparation.dyadicOscillatoryWeight θ
          (GoldbachCircleToolkit.DIMellinSeparation.geometricMeanScale
            (m : ℝ) (n : ℝ) N)) =
      ∑ m ∈ s, ∑ n ∈ s,
        b m * star (b n) * K m n *
          ((1 / (2 * Real.pi) : ℝ) •
            ∫ t : ℝ,
              GoldbachCircleToolkit.DIMellinSeparation.separatedMellinIntegrand
                (mellin
                  (GoldbachCircleToolkit.DIMellinSeparation.dyadicOscillatoryWeight θ))
                (m : ℝ) (n : ℝ) N σ t) :=
  GoldbachCircleToolkit.DIMellinSeparation.finite_bilinear_dyadicOscillatoryWeight_separation
    s b K θ σ N hN hpos

/-- The three Bessel transform kernels used in the Kuznetsov setup are
integrable on a compact positive interval for a continuous test weight. -/
theorem kuznetsovBesselWindowIntegrabilityDemo (φ : ℝ → ℂ) (hφ : Continuous φ)
    {a b : ℝ} (ha : 0 < a) (r : ℝ) (ν : ℂ) :
    MeasureTheory.IntegrableOn (GoldbachCircleToolkit.KuznetsovBesselTransforms.besselJKernel ν φ)
        (Set.Icc a b) ∧
      MeasureTheory.IntegrableOn (GoldbachCircleToolkit.KuznetsovBesselTransforms.maassJKernel r φ)
        (Set.Icc a b) ∧
      MeasureTheory.IntegrableOn (GoldbachCircleToolkit.KuznetsovBesselTransforms.besselKKernel r φ)
        (Set.Icc a b) := by
  exact ⟨
    GoldbachCircleToolkit.KuznetsovBesselTransforms.besselJKernel_integrableOn ν φ hφ ha,
    GoldbachCircleToolkit.KuznetsovBesselTransforms.maassJKernel_integrableOn r φ hφ ha,
    GoldbachCircleToolkit.KuznetsovBesselTransforms.besselKKernel_integrableOn r φ hφ ha⟩

/-- For tests supported in a positive compact interval, all three full-axis
Kuznetsov kernels are integrable. -/
theorem kuznetsovBesselCompactSupportIntegrabilityDemo
    (φ : ℝ → ℂ) (hφ : Continuous φ) {a b : ℝ} (ha : 0 < a)
    (hsupp : Function.support φ ⊆ Set.Icc a b) (r : ℝ) (ν : ℂ) :
    MeasureTheory.Integrable
        (GoldbachCircleToolkit.KuznetsovBesselTransforms.besselJKernel ν φ) ∧
      MeasureTheory.Integrable
        (GoldbachCircleToolkit.KuznetsovBesselTransforms.maassJKernel r φ) ∧
      MeasureTheory.Integrable
        (GoldbachCircleToolkit.KuznetsovBesselTransforms.besselKKernel r φ) := by
  exact ⟨
    GoldbachCircleToolkit.KuznetsovBesselTransforms.besselJKernel_integrable_of_compact_support
      ν φ hφ ha hsupp,
    GoldbachCircleToolkit.KuznetsovBesselTransforms.maassJKernel_integrable_of_compact_support
      r φ hφ ha hsupp,
    GoldbachCircleToolkit.KuznetsovBesselTransforms.besselKKernel_integrable_of_compact_support
      r φ hφ ha hsupp⟩

/-- The main-band bound, stated using the original dyadic cusp parameters,
needs no analytic hypothesis on the Mellin transform. -/
theorem diCuspMellinCentralBandDemo
    (P : GoldbachCircleToolkit.DICuspKloosterman.CuspParameters)
    {N θ : ℝ} (hN : 0 < N) (hθ : 0 < θ) (b : ℕ → ℂ) :
    let T := 1 + 8 * Real.pi * (2 * θ * N / (P.modulusC : ℝ))
    (∫ t in Set.Icc (-(2 * T)) (2 * T),
      ‖GoldbachCircleToolkit.DICuspKloosterman.cuspMellinIntegrand P N θ b t‖) ≤
      GoldbachCircleToolkit.DICuspKloosterman.cuspMellinBandConstant *
        ((P.modulusC : ℝ) + N + Real.sqrt (θ * (P.modulusC : ℝ) * N)) *
        GoldbachCircleToolkit.DIHybridLargeSieve.dyadicCoefficientEnergy N b :=
  GoldbachCircleToolkit.DICuspKloosterman.setIntegral_norm_cuspMellinIntegrand_central_le
    P hN hθ b

/-- The bound has a single absolute constant, independent of the cusp parameters,
dyadic scale, oscillation, and coefficients. It is about the finite model. -/
theorem diCuspFiniteMellinBoundDemo :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (P : GoldbachCircleToolkit.DICuspKloosterman.CuspParameters) {N θ : ℝ},
      0 < N → 0 < θ →
      ∀ b : ℕ → ℂ,
        ‖GoldbachCircleToolkit.DICuspKloosterman.cuspProposition3BPaper P N θ b‖ ≤
        C * ((P.modulusC : ℝ) + N + Real.sqrt (θ * (P.modulusC : ℝ) * N)) *
          GoldbachCircleToolkit.DIHybridLargeSieve.dyadicCoefficientEnergy N b :=
  GoldbachCircleToolkit.DICuspKloosterman.exists_norm_cuspProposition3BPaper_le

end GoldbachCircleToolkitExamples
