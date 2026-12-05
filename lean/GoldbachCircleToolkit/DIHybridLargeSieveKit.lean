
import GoldbachCircleToolkit.KloostermanDispersionKit
import GoldbachCircleToolkit.MixedLargeSieveKit
import Mathlib
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

set_option maxHeartbeats 1000000

/-!
# The Deshouillers--Iwaniec hybrid large-sieve target

This file formalizes the all-residue finite-modulus expression in equation
(5.1) of Deshouillers--Iwaniec. The two phases are `n^(it)` and the standard
additive character `e(nd/c)`. The uniform `c*T + N` estimate is derived below
from Gaussian smoothing and logarithmic separation on each residue class.
-/

public section

open scoped BigOperators

namespace GoldbachCircleToolkit
namespace DIHybridLargeSieve

/-- Exact Fourier kernel for a nonzero frequency difference on `[-T,T]`. -/
theorem intervalIntegral_exp_I_mul_frequency {T ω : ℝ} (hω : ω ≠ 0) :
    (∫ t in -T..T,
      Complex.exp (Complex.I * ((t * ω : ℝ) : ℂ))) =
      (Complex.exp (Complex.I * ((T * ω : ℝ) : ℂ)) -
        Complex.exp (Complex.I * ((-T * ω : ℝ) : ℂ))) /
        (Complex.I * (ω : ℂ)) := by
  have hωc : (ω : ℂ) ≠ 0 := by exact_mod_cast hω
  have hcoef : Complex.I * (ω : ℂ) ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero hωc
  have hintegrand :
      (fun t : ℝ => Complex.exp (Complex.I * ((t * ω : ℝ) : ℂ))) =
        fun t : ℝ => Complex.exp ((Complex.I * (ω : ℂ)) * (t : ℂ)) := by
    funext t
    congr 1
    push_cast
    ring
  rw [hintegrand, integral_exp_mul_complex hcoef]
  congr 1
  push_cast
  ring

/-- At zero frequency, the same Fourier kernel is the interval length. -/
theorem intervalIntegral_exp_I_mul_frequency_zero (T : ℝ) :
    (∫ t in -T..T,
      Complex.exp (Complex.I * ((t * 0 : ℝ) : ℂ))) = (2 * T : ℂ) := by
  simp [intervalIntegral.integral_const]
  ring

/-- Fourier transform of a positive Gaussian at a real frequency.  This is
the smoothing kernel used to turn frequency separation into a large-sieve
bound without the logarithmic loss from absolute integration by parts. -/
theorem integral_exp_neg_gaussian_mul_exp_I_frequency {a ω : ℝ} (ha : 0 < a) :
    (∫ x : ℝ,
      Complex.exp (Complex.I * (ω : ℂ) * (x : ℂ)) *
        Complex.exp (- (a : ℂ) * (x : ℂ) ^ 2)) =
      ((Real.pi : ℂ) / (a : ℂ)) ^ (1 / 2 : ℂ) *
        Complex.exp (- (ω : ℂ) ^ 2 / (4 * (a : ℂ))) := by
  exact fourierIntegral_gaussian (b := (a : ℂ)) (by exact_mod_cast ha) (ω : ℂ)

/-- The Gaussian Fourier kernel has positive real magnitude with Gaussian
decay in the frequency. -/
theorem norm_integral_exp_neg_gaussian_mul_exp_I_frequency {a ω : ℝ}
    (ha : 0 < a) :
    ‖∫ x : ℝ,
      Complex.exp (Complex.I * (ω : ℂ) * (x : ℂ)) *
        Complex.exp (- (a : ℂ) * (x : ℂ) ^ 2)‖ =
      Real.sqrt (Real.pi / a) * Real.exp (-ω ^ 2 / (4 * a)) := by
  rw [integral_exp_neg_gaussian_mul_exp_I_frequency ha]
  have hratio : 0 < Real.pi / a := div_pos Real.pi_pos ha
  rw [← Complex.ofReal_div, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hratio]
  simp only [Complex.norm_exp]
  rw [Real.sqrt_eq_rpow]
  congr 1
  · norm_num
  · congr 1
    norm_cast

/-- A Gaussian weight controls interval energy on its matching scale.  For
`|t| ≤ T`, the factor `exp(-(t/T)^2)` is at least `exp(-1)`. -/
theorem intervalIntegral_le_gaussian_weighted {T : ℝ} (hT : 0 < T)
    (f : ℝ → ℝ) (hf : Continuous f) (hf_nonneg : ∀ t, 0 ≤ f t) :
    (∫ t in -T..T, f t) ≤
      Real.exp 1 * (∫ t in -T..T, f t * Real.exp (-(t / T) ^ 2)) := by
  let g : ℝ → ℝ := fun t ↦ f t * Real.exp (-(t / T) ^ 2)
  have hg : Continuous g := hf.mul (by fun_prop)
  have hpoint : ∀ t ∈ Set.Icc (-T) T, f t ≤ Real.exp 1 * g t := by
    intro t ht
    have ht_abs : |t| ≤ T := abs_le.mpr ⟨by linarith [ht.1], ht.2⟩
    have hratio : |t / T| ≤ 1 := by
      rw [abs_div, abs_of_pos hT]
      exact (div_le_one hT).2 ht_abs
    have hratio' := abs_le.mp hratio
    have hsq : (t / T) ^ 2 ≤ 1 := by
      nlinarith [sq_nonneg (1 - t / T), sq_nonneg (1 + t / T), hratio'.1, hratio'.2]
    have hweight : 1 ≤ Real.exp 1 * Real.exp (-(t / T) ^ 2) := by
      calc
        1 = Real.exp 0 := by simp
        _ ≤ Real.exp (1 - (t / T) ^ 2) := Real.exp_le_exp.mpr (by linarith)
        _ = Real.exp 1 * Real.exp (-(t / T) ^ 2) := by
          rw [← Real.exp_add]
          congr 1
    calc
      f t = 1 * f t := by ring
      _ ≤ (Real.exp 1 * Real.exp (-(t / T) ^ 2)) * f t :=
        mul_le_mul_of_nonneg_right hweight (hf_nonneg t)
      _ = Real.exp 1 * g t := by simp [g]; ring
  have hmono := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume)
    (f := f) (g := fun t ↦ Real.exp 1 * g t) (by linarith)
    (hf.intervalIntegrable _ _) ((continuous_const.mul hg).intervalIntegrable _ _)
    hpoint
  calc
    (∫ t in -T..T, f t) ≤ ∫ t in -T..T, Real.exp 1 * g t := hmono
    _ = Real.exp 1 * (∫ t in -T..T, g t) := by
      rw [intervalIntegral.integral_const_mul]
    _ = Real.exp 1 * (∫ t in -T..T, f t * Real.exp (-(t / T) ^ 2)) := by rfl

/-- Expanding a finite squared norm gives the exact double sum of cross terms. -/
theorem normSq_finsetSum {ι : Type*} (s : Finset ι) (f : ι → ℂ) :
    (Complex.normSq (∑ i ∈ s, f i) : ℂ) =
      ∑ i ∈ s, ∑ j ∈ s, star (f i) * f j := by
  rw [Complex.normSq_eq_conj_mul_self]
  rw [map_sum, Finset.sum_mul_sum]
  simp only [starRingEnd_apply]

/-- Parseval grouping for a finite partition: summing the squared norms of
the fibre polynomials is exactly the pair sum restricted to equal fibres. -/
theorem sum_normSq_fiber_eq_pairs {ι κ : Type*} [Fintype κ]
    [DecidableEq κ] (s : Finset ι) (fibre : ι → κ) (g : ι → ℂ) :
    (∑ r : κ,
      (Complex.normSq (∑ i ∈ s.filter (fun i => fibre i = r), g i) : ℂ)) =
      ∑ i ∈ s, ∑ j ∈ s,
        if fibre i = fibre j then star (g i) * g j else 0 := by
  classical
  have hpair (i j : ι) :
      (∑ r : κ,
        if fibre i = r then if fibre j = r then star (g i) * g j else 0 else 0) =
        if fibre i = fibre j then star (g i) * g j else 0 := by
    rw [Finset.sum_ite_eq]
    by_cases hij : fibre i = fibre j
    · simp [hij]
    · have hji : fibre j ≠ fibre i := fun h => hij h.symm
      simp [hij, hji]
  calc
    (∑ r : κ,
        (Complex.normSq (∑ i ∈ s.filter (fun i => fibre i = r), g i) : ℂ)) =
        ∑ r : κ, ∑ i ∈ s.filter (fun i => fibre i = r),
          ∑ j ∈ s.filter (fun j => fibre j = r), star (g i) * g j := by
      apply Finset.sum_congr rfl
      intro r hr
      exact normSq_finsetSum (s.filter (fun i => fibre i = r)) g
    _ = ∑ r : κ, ∑ i ∈ s, ∑ j ∈ s,
          if fibre i = r then if fibre j = r then star (g i) * g j else 0 else 0 := by
      apply Finset.sum_congr rfl
      intro r hr
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro i hi
      by_cases hir : fibre i = r
      · simp only [ite_eq_left hir]
        rw [Finset.sum_filter]
      · simp [hir]
    _ = ∑ i ∈ s, ∑ j ∈ s, ∑ r : κ,
          if fibre i = r then if fibre j = r then star (g i) * g j else 0 else 0 := by
      calc
        (∑ r : κ, ∑ i ∈ s, ∑ j ∈ s,
            if fibre i = r then if fibre j = r then star (g i) * g j else 0 else 0) =
            ∑ i ∈ s, ∑ r : κ, ∑ j ∈ s,
              if fibre i = r then if fibre j = r then star (g i) * g j else 0 else 0 := by
          rw [Finset.sum_comm]
        _ = ∑ i ∈ s, ∑ j ∈ s, ∑ r : κ,
              if fibre i = r then if fibre j = r then star (g i) * g j else 0 else 0 := by
          apply Finset.sum_congr rfl
          intro i hi
          rw [Finset.sum_comm]
    _ = ∑ i ∈ s, ∑ j ∈ s,
          if fibre i = fibre j then star (g i) * g j else 0 := by
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      exact hpair i j

private theorem exp_star (z : ℂ) : star (Complex.exp z) = Complex.exp (star z) := by
  simpa only [starRingEnd_apply] using (Complex.exp_conj z).symm

private theorem phase_poly_expand {ι : Type*} (s : Finset ι) (b : ι → ℂ)
    (ω : ι → ℝ) (t : ℝ) :
    (Complex.normSq (∑ i ∈ s,
      b i * Complex.exp (Complex.I * ((ω i * t : ℝ) : ℂ)) : ℂ) : ℂ) =
      ∑ i ∈ s, ∑ j ∈ s,
        (star (b i) * b j) *
          Complex.exp (Complex.I * (((ω j - ω i) * t : ℝ) : ℂ)) := by
  rw [normSq_finsetSum]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  calc
    star (b i * Complex.exp (Complex.I * ((ω i * t : ℝ) : ℂ))) *
        (b j * Complex.exp (Complex.I * ((ω j * t : ℝ) : ℂ))) =
      (star (b i) * b j) *
        (Complex.exp (star (Complex.I * ((ω i * t : ℝ) : ℂ))) *
          Complex.exp (Complex.I * ((ω j * t : ℝ) : ℂ))) := by
      rw [star_mul, exp_star]
      ring
    _ = (star (b i) * b j) *
        Complex.exp (Complex.I * (((ω j - ω i) * t : ℝ) : ℂ)) := by
      rw [← Complex.exp_add]
      congr 1
      simp only [← starRingEnd_apply, map_mul, Complex.conj_ofReal, Complex.conj_I]
      push_cast
      ring

private theorem integrable_gaussian_phase {a ω : ℝ} (ha : 0 < a) :
    MeasureTheory.Integrable
      (fun x : ℝ => Complex.exp (Complex.I * ((ω * x : ℝ) : ℂ)) *
        Complex.exp (-(a : ℂ) * (x : ℂ) ^ 2)) := by
  have hreal : MeasureTheory.Integrable
      (fun x : ℝ => Real.exp (-a * x ^ 2)) := integrable_exp_neg_mul_sq ha
  refine hreal.mono' (by fun_prop) ?_
  filter_upwards [] with x
  rw [norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul, norm_cexp_neg_mul_sq]
  simp [Complex.ofReal_re]

private theorem integral_gaussian_phase {a ω : ℝ} (ha : 0 < a) :
    (∫ x : ℝ,
      Complex.exp (Complex.I * ((ω * x : ℝ) : ℂ)) *
        Complex.exp (-(a : ℂ) * (x : ℂ) ^ 2)) =
      ((Real.pi : ℂ) / (a : ℂ)) ^ (1 / 2 : ℂ) *
        Complex.exp (- (ω : ℂ) ^ 2 / (4 * (a : ℂ))) := by
  have hphase (x : ℝ) :
      Complex.exp (Complex.I * ((ω * x : ℝ) : ℂ)) =
        Complex.exp (Complex.I * (ω : ℂ) * (x : ℂ)) := by
    congr 1
    push_cast
    ring
  calc
    (∫ x : ℝ,
      Complex.exp (Complex.I * ((ω * x : ℝ) : ℂ)) *
        Complex.exp (-(a : ℂ) * (x : ℂ) ^ 2)) =
      ∫ x : ℝ,
        Complex.exp (Complex.I * (ω : ℂ) * (x : ℂ)) *
          Complex.exp (-(a : ℂ) * (x : ℂ) ^ 2) := by
      apply MeasureTheory.integral_congr_ae
      filter_upwards [] with x
      rw [hphase x]
    _ = _ := integral_exp_neg_gaussian_mul_exp_I_frequency ha

private theorem integrable_phasePoly_gaussian {ι : Type*} (s : Finset ι)
    (b : ι → ℂ) (ω : ι → ℝ) {a : ℝ} (ha : 0 < a) :
    MeasureTheory.Integrable (fun x : ℝ =>
      (Complex.normSq (∑ i ∈ s,
        b i * Complex.exp (Complex.I * ((ω i * x : ℝ) : ℂ)) : ℂ) : ℂ) *
          Complex.exp (-(a : ℂ) * (x : ℂ) ^ 2)) := by
  have hcross (i j : ι) : MeasureTheory.Integrable (fun x : ℝ =>
      Complex.exp (Complex.I * (((ω j - ω i) * x : ℝ) : ℂ)) *
        Complex.exp (-(a : ℂ) * (x : ℂ) ^ 2)) :=
    integrable_gaussian_phase ha
  have hpoint (x : ℝ) :
      (Complex.normSq (∑ i ∈ s,
        b i * Complex.exp (Complex.I * ((ω i * x : ℝ) : ℂ)) : ℂ) : ℂ) *
          Complex.exp (-(a : ℂ) * (x : ℂ) ^ 2) =
        ∑ i ∈ s, ∑ j ∈ s,
          (star (b i) * b j) * (Complex.exp
            (Complex.I * (((ω j - ω i) * x : ℝ) : ℂ)) *
              Complex.exp (-(a : ℂ) * (x : ℂ) ^ 2)) := by
    rw [phase_poly_expand]
    simp_rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    ring
  have hsum : MeasureTheory.Integrable (fun x : ℝ =>
      ∑ i ∈ s, ∑ j ∈ s,
        (star (b i) * b j) * (Complex.exp
          (Complex.I * (((ω j - ω i) * x : ℝ) : ℂ)) *
            Complex.exp (-(a : ℂ) * (x : ℂ) ^ 2))) := by
    apply MeasureTheory.integrable_finsetSum
    intro i hi
    apply MeasureTheory.integrable_finsetSum
    intro j hj
    exact (hcross i j).const_mul _
  exact hsum.congr (Filter.Eventually.of_forall fun x => (hpoint x).symm)

private theorem integrable_phasePoly_gaussian_real {ι : Type*} (s : Finset ι)
    (b : ι → ℂ) (ω : ι → ℝ) {a : ℝ} (ha : 0 < a) :
    MeasureTheory.Integrable (fun x : ℝ =>
      Complex.normSq (∑ i ∈ s,
        b i * Complex.exp (Complex.I * ((ω i * x : ℝ) : ℂ)) : ℂ) *
          Real.exp (-a * x ^ 2)) := by
  let P : ℝ → ℂ := fun x => ∑ i ∈ s,
    b i * Complex.exp (Complex.I * ((ω i * x : ℝ) : ℂ))
  let g : ℝ → ℂ := fun x =>
    (Complex.normSq (P x) : ℂ) * Complex.exp (-(a : ℂ) * (x : ℂ) ^ 2)
  let f : ℝ → ℝ := fun x => Complex.normSq (P x) * Real.exp (-a * x ^ 2)
  have hg : MeasureTheory.Integrable g := integrable_phasePoly_gaussian s b ω ha
  have hexp (x : ℝ) : Complex.exp (-(a : ℂ) * (x : ℂ) ^ 2) =
      (Real.exp (-a * x ^ 2) : ℂ) := by
    rw [show -(a : ℂ) * (x : ℂ) ^ 2 = ((-a * x ^ 2 : ℝ) : ℂ) by
      push_cast
      ring, ← Complex.ofReal_exp]
  have hcast (x : ℝ) : (f x : ℂ) = g x := by
    dsimp [f, g, P]
    rw [hexp]
    push_cast
    ring
  have hrealpoint (x : ℝ) : Complex.re (g x) = f x := by
    rw [← hcast x]
    simp
  change MeasureTheory.Integrable f
  exact hg.re.congr (Filter.Eventually.of_forall hrealpoint)

/-- Exact Gaussian-weighted quadratic expansion for a finite Dirichlet polynomial.
The cross term at frequencies `ω i` and `ω j` is the Gaussian Fourier kernel
at their difference. -/
theorem phasePoly_gaussian_integral {ι : Type*} (s : Finset ι)
    (b : ι → ℂ) (ω : ι → ℝ) {a : ℝ} (ha : 0 < a) :
    (∫ x : ℝ,
      (Complex.normSq (∑ i ∈ s,
        b i * Complex.exp (Complex.I * ((ω i * x : ℝ) : ℂ)) : ℂ) : ℂ) *
        Complex.exp (-(a : ℂ) * (x : ℂ) ^ 2)) =
      ∑ i ∈ s, ∑ j ∈ s,
        (star (b i) * b j) *
          (((Real.pi : ℂ) / (a : ℂ)) ^ (1 / 2 : ℂ) *
            Complex.exp (- (ω j - ω i : ℂ) ^ 2 / (4 * (a : ℂ)))) := by
  have hcross (i j : ι) : MeasureTheory.Integrable (fun x : ℝ =>
      Complex.exp (Complex.I * (((ω j - ω i) * x : ℝ) : ℂ)) *
        Complex.exp (-(a : ℂ) * (x : ℂ) ^ 2)) :=
    integrable_gaussian_phase ha
  have hpoint : ∀ x : ℝ,
      (Complex.normSq (∑ i ∈ s,
        b i * Complex.exp (Complex.I * ((ω i * x : ℝ) : ℂ)) : ℂ) : ℂ) *
          Complex.exp (-(a : ℂ) * (x : ℂ) ^ 2) =
        ∑ i ∈ s, ∑ j ∈ s,
          (star (b i) * b j) * (Complex.exp
            (Complex.I * (((ω j - ω i) * x : ℝ) : ℂ)) *
              Complex.exp (-(a : ℂ) * (x : ℂ) ^ 2)) := by
    intro x
    rw [phase_poly_expand]
    simp_rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    ring
  conv_lhs => rw [show (fun x : ℝ =>
      (Complex.normSq (∑ i ∈ s,
        b i * Complex.exp (Complex.I * ((ω i * x : ℝ) : ℂ)) : ℂ) : ℂ) *
          Complex.exp (-(a : ℂ) * (x : ℂ) ^ 2)) =
      fun x => ∑ i ∈ s, ∑ j ∈ s,
        (star (b i) * b j) * (Complex.exp
          (Complex.I * (((ω j - ω i) * x : ℝ) : ℂ)) *
            Complex.exp (-(a : ℂ) * (x : ℂ) ^ 2)) by
    funext x
    exact hpoint x]
  rw [MeasureTheory.integral_finsetSum s]
  · apply Finset.sum_congr rfl
    intro i hi
    rw [MeasureTheory.integral_finsetSum s]
    · apply Finset.sum_congr rfl
      intro j hj
      rw [MeasureTheory.integral_const_mul]
      rw [integral_gaussian_phase ha]
      norm_cast
    · intro j hj
      exact (hcross i j).const_mul _
  · intro i hi
    apply MeasureTheory.integrable_finsetSum
    intro j hj
    exact (hcross i j).const_mul _

/-- Natural indices in the dyadic interval `N < n ≤ 2N`. -/
noncomputable def dyadicIndices (N : ℝ) : Finset ℕ := by
  classical
  exact (Finset.Icc 0 (Nat.floor (2 * N))).filter
    (fun n => N < (n : ℝ) ∧ (n : ℝ) ≤ 2 * N)

/-- A dyadic interval contains at most `floor (2N) / d` positive multiples
of a fixed positive integer `d`.  The quotient map is injective on those
multiples, and its image lies in `[1, floor (2N) / d]`. -/
theorem dyadicMultiplesCard_le_floor_div (N : ℝ) (hN : 0 < N)
    {d : ℕ} (hd : 0 < d) :
    ((dyadicIndices N).filter (fun n => d ∣ n)).card ≤ Nat.floor (2 * N) / d := by
  classical
  let s := (dyadicIndices N).filter (fun n => d ∣ n)
  let quotient : ℕ → ℕ := fun n => n / d
  have hinj : ∀ n₁ ∈ s, ∀ n₂ ∈ s, quotient n₁ = quotient n₂ → n₁ = n₂ := by
    intro n₁ hn₁ n₂ hn₂ hq
    have hd₁ := (Finset.mem_filter.mp hn₁).2
    have hd₂ := (Finset.mem_filter.mp hn₂).2
    obtain ⟨k₁, hk₁⟩ := hd₁
    obtain ⟨k₂, hk₂⟩ := hd₂
    have hq₁ : quotient n₁ = k₁ := by
      dsimp [quotient]
      rw [hk₁, Nat.mul_div_right _ hd]
    have hq₂ : quotient n₂ = k₂ := by
      dsimp [quotient]
      rw [hk₂, Nat.mul_div_right _ hd]
    rw [hq₁, hq₂] at hq
    rw [hk₁, hk₂, hq]
  have himage : s.card = (s.image quotient).card := by
    symm
    exact Finset.card_image_iff.mpr hinj
  have hsubset : s.image quotient ⊆
      Finset.Icc 1 (Nat.floor (2 * N) / d) := by
    intro k hk
    rcases Finset.mem_image.mp hk with ⟨n, hn, rfl⟩
    have hmem := (Finset.mem_filter.mp hn).1
    have hdiv := (Finset.mem_filter.mp hn).2
    rcases Finset.mem_filter.mp hmem with ⟨hncc, hndyad⟩
    have hpositive : 0 < n := by
      have hreal : (0 : ℝ) < (n : ℝ) := lt_trans hN hndyad.1
      exact_mod_cast hreal
    obtain ⟨j, hj⟩ := hdiv
    have hjpos : 0 < j := by
      by_contra hj'
      have : j = 0 := Nat.eq_zero_of_not_pos hj'
      rw [this, mul_zero] at hj
      exact Nat.ne_of_gt hpositive hj
    have hqpos : 0 < n / d := by
      rw [hj, Nat.mul_div_right _ hd]
      exact hjpos
    have hqle : n / d ≤ Nat.floor (2 * N) / d :=
      Nat.div_le_div_right (Finset.mem_Icc.mp hncc).2
    exact Finset.mem_Icc.mpr ⟨hqpos, hqle⟩
  calc
    s.card = (s.image quotient).card := himage
    _ ≤ (Finset.Icc 1 (Nat.floor (2 * N) / d)).card := Finset.card_le_card hsubset
    _ = Nat.floor (2 * N) / d := by simp

/-- Real-valued form of `dyadicMultiplesCard_le_floor_div`. -/
theorem dyadicMultiplesCard_le (N : ℝ) (hN : 0 < N)
    {d : ℕ} (hd : 0 < d) :
    ((dyadicIndices N).filter (fun n => d ∣ n)).card ≤ 2 * N / (d : ℝ) := by
  calc
    ((dyadicIndices N).filter (fun n => d ∣ n)).card ≤
        ((Nat.floor (2 * N) / d : ℕ) : ℝ) := by
      exact_mod_cast dyadicMultiplesCard_le_floor_div N hN hd
    _ ≤ (Nat.floor (2 * N) : ℝ) / (d : ℝ) := Nat.cast_div_le
    _ ≤ 2 * N / (d : ℝ) := by
      have hnonneg : 0 ≤ (2 : ℝ) * N := by positivity
      exact div_le_div_of_nonneg_right (Nat.floor_le hnonneg) (by positivity)

/-- The squared coefficient norm `‖b_N‖²` on `N < n ≤ 2N`. -/
noncomputable def dyadicCoefficientEnergy (N : ℝ) (b : ℕ → ℂ) : ℝ :=
  ∑ n ∈ dyadicIndices N, ‖b n‖ ^ 2

theorem dyadicCoefficientEnergy_nonneg (N : ℝ) (b : ℕ → ℂ) :
    0 ≤ dyadicCoefficientEnergy N b := by
  unfold dyadicCoefficientEnergy
  exact Finset.sum_nonneg fun n hn => sq_nonneg _

/-! ## A gcd-weighted quadratic-form reduction for Proposition 3 -/

/-- The square root of a common divisor is bounded by the sum over all common
divisors of `c`. This expands the gcd weight into a positive divisor sum. -/
theorem sqrt_gcd_le_divisor_sum {m n c : ℕ} (hm : 0 < m) (_hn : 0 < n)
    (hc : 0 < c) :
    Real.sqrt ((Nat.gcd (Nat.gcd m n) c : ℕ) : ℝ) ≤
      ∑ d ∈ c.divisors,
        if d ∣ m ∧ d ∣ n then Real.sqrt (d : ℝ) else 0 := by
  let g := Nat.gcd (Nat.gcd m n) c
  have hInner : 0 < Nat.gcd m n := Nat.gcd_pos_of_pos_left _ hm
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hInner
  have hgm : g ∣ m := Nat.dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)
  have hgn : g ∣ n := Nat.dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
  have hgc : g ∣ c := Nat.gcd_dvd_right _ _
  have hmem : g ∈ c.divisors := Nat.mem_divisors.mpr ⟨hgc, hc.ne'⟩
  have h := Finset.single_le_sum
    (s := c.divisors)
    (f := fun d => if d ∣ m ∧ d ∣ n then Real.sqrt (d : ℝ) else 0)
    (fun d hd => by split_ifs <;> positivity) hmem
  simpa [g, hgm, hgn] using h

/-- A nonnegative symmetric kernel with row sums at most `R` is bounded as a
quadratic form by `R` times the squared Euclidean norm. -/
theorem sum_symmetric_weight_le_of_rows {ι : Type*} (s : Finset ι)
    (x : ι → ℝ) (w : ι → ι → ℝ) {R : ℝ}
    (hw : ∀ i ∈ s, ∀ j ∈ s, 0 ≤ w i j)
    (hsym : ∀ i ∈ s, ∀ j ∈ s, w i j = w j i)
    (hrow : ∀ i ∈ s, ∑ j ∈ s, w i j ≤ R) :
    (∑ i ∈ s, ∑ j ∈ s, x i * x j * w i j) ≤
      R * ∑ i ∈ s, x i ^ 2 := by
  have hterm (i j : ι) (hi : i ∈ s) (hj : j ∈ s) :
      x i * x j * w i j ≤ ((x i ^ 2 + x j ^ 2) / 2) * w i j := by
    have hAM : x i * x j ≤ (x i ^ 2 + x j ^ 2) / 2 := by
      nlinarith [sq_nonneg (x i - x j)]
    exact mul_le_mul_of_nonneg_right hAM (hw i hi j hj)
  have hmajor :
      (∑ i ∈ s, ∑ j ∈ s, x i * x j * w i j) ≤
        ∑ i ∈ s, ∑ j ∈ s, ((x i ^ 2 + x j ^ 2) / 2) * w i j := by
    apply Finset.sum_le_sum
    intro i hi
    apply Finset.sum_le_sum
    intro j hj
    exact hterm i j hi hj
  let A := ∑ i ∈ s, x i ^ 2 * (∑ j ∈ s, w i j)
  let B := ∑ j ∈ s, x j ^ 2 * (∑ i ∈ s, w i j)
  have hA : A ≤ R * ∑ i ∈ s, x i ^ 2 := by
    dsimp [A]
    calc
      (∑ i ∈ s, x i ^ 2 * (∑ j ∈ s, w i j)) ≤
          ∑ i ∈ s, x i ^ 2 * R := by
        apply Finset.sum_le_sum
        intro i hi
        exact mul_le_mul_of_nonneg_left (hrow i hi) (sq_nonneg _)
      _ = R * ∑ i ∈ s, x i ^ 2 := by
        rw [← Finset.sum_mul]
        ring
  have hcol (j : ι) (hj : j ∈ s) : ∑ i ∈ s, w i j ≤ R := by
    calc
      (∑ i ∈ s, w i j) = ∑ i ∈ s, w j i := by
        apply Finset.sum_congr rfl
        intro i hi
        exact hsym i hi j hj
      _ ≤ R := hrow j hj
  have hB : B ≤ R * ∑ j ∈ s, x j ^ 2 := by
    dsimp [B]
    calc
      (∑ j ∈ s, x j ^ 2 * (∑ i ∈ s, w i j)) ≤
          ∑ j ∈ s, x j ^ 2 * R := by
        apply Finset.sum_le_sum
        intro j hj
        exact mul_le_mul_of_nonneg_left (hcol j hj) (sq_nonneg _)
      _ = R * ∑ j ∈ s, x j ^ 2 := by
        rw [← Finset.sum_mul]
        ring
  have hAeq :
      (∑ i ∈ s, ∑ j ∈ s, x i ^ 2 * w i j) = A := by
    dsimp [A]
    apply Finset.sum_congr rfl
    intro i hi
    rw [← Finset.mul_sum]
  have hBeq :
      (∑ i ∈ s, ∑ j ∈ s, x j ^ 2 * w i j) = B := by
    dsimp [B]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j hj
    rw [← Finset.mul_sum]
  have hidentity :
      (∑ i ∈ s, ∑ j ∈ s, ((x i ^ 2 + x j ^ 2) / 2) * w i j) =
        (A + B) / 2 := by
    calc
      (∑ i ∈ s, ∑ j ∈ s, ((x i ^ 2 + x j ^ 2) / 2) * w i j) =
          (∑ i ∈ s, ∑ j ∈ s, (x i ^ 2 * w i j + x j ^ 2 * w i j) / 2) := by
        apply Finset.sum_congr rfl
        intro i hi
        apply Finset.sum_congr rfl
        intro j hj
        ring
      _ = ((∑ i ∈ s, ∑ j ∈ s, x i ^ 2 * w i j) +
          (∑ i ∈ s, ∑ j ∈ s, x j ^ 2 * w i j)) / 2 := by
        simp_rw [← Finset.sum_div, Finset.sum_add_distrib]
      _ = ((∑ i ∈ s, x i ^ 2 * (∑ j ∈ s, w i j)) +
          (∑ j ∈ s, x j ^ 2 * (∑ i ∈ s, w i j))) / 2 := by
        congr 1
        rw [hAeq, hBeq]
  calc
    (∑ i ∈ s, ∑ j ∈ s, x i * x j * w i j) ≤
        ∑ i ∈ s, ∑ j ∈ s, ((x i ^ 2 + x j ^ 2) / 2) * w i j := hmajor
    _ = (A + B) / 2 := hidentity
    _ ≤ (R * (∑ i ∈ s, x i ^ 2) + R * (∑ j ∈ s, x j ^ 2)) / 2 := by
      apply div_le_div_of_nonneg_right _ (by norm_num)
      exact add_le_add hA hB
    _ = R * ∑ i ∈ s, x i ^ 2 := by ring

/-- Row-sum estimate for the gcd weight on the real dyadic interval. Each
common divisor contributes at most `sqrt d * 2N/d ≤ 2N`; summing over the
divisors of `c` gives the explicit row bound. -/
theorem dyadic_sqrt_gcd_row_sum_le (N : ℝ) (hN : 0 < N) (c : ℕ)
    (hc : 0 < c) {m : ℕ}
    (hm : m ∈ dyadicIndices N) :
    (∑ n ∈ dyadicIndices N,
      Real.sqrt ((Nat.gcd (Nat.gcd m n) c : ℕ) : ℝ)) ≤
        2 * N * (c.divisors.card : ℝ) := by
  classical
  let s := dyadicIndices N
  let D := c.divisors
  have hmp : 0 < m := by
    have hprops := (Finset.mem_filter.mp hm).2
    have hreal : (0 : ℝ) < (m : ℝ) := lt_trans hN hprops.1
    exact_mod_cast hreal
  have hmajor :
      (∑ n ∈ s, Real.sqrt ((Nat.gcd (Nat.gcd m n) c : ℕ) : ℝ)) ≤
        ∑ n ∈ s, ∑ d ∈ D,
          if d ∣ m ∧ d ∣ n then Real.sqrt (d : ℝ) else 0 := by
    apply Finset.sum_le_sum
    intro n hn
    have hnprops := (Finset.mem_filter.mp hn).2
    have hnpos : 0 < n := by
      have hreal : (0 : ℝ) < (n : ℝ) := lt_trans hN hnprops.1
      exact_mod_cast hreal
    exact sqrt_gcd_le_divisor_sum hmp hnpos hc
  have hreorder :
      (∑ n ∈ s, ∑ d ∈ D,
        if d ∣ m ∧ d ∣ n then Real.sqrt (d : ℝ) else 0) =
      ∑ d ∈ D, ∑ n ∈ s,
        if d ∣ m ∧ d ∣ n then Real.sqrt (d : ℝ) else 0 := by
    rw [Finset.sum_comm]
  have hterm (d : ℕ) (hd : d ∈ D) :
      (∑ n ∈ s, if d ∣ m ∧ d ∣ n then Real.sqrt (d : ℝ) else 0) ≤ 2 * N := by
    have hdpos : 0 < d := Nat.pos_of_mem_divisors hd
    have hdreal : 0 < (d : ℝ) := by exact_mod_cast hdpos
    have hcount := dyadicMultiplesCard_le N hN hdpos
    by_cases hdm : d ∣ m
    · have hsum :
          (∑ n ∈ s, if d ∣ m ∧ d ∣ n then Real.sqrt (d : ℝ) else 0) =
            Real.sqrt (d : ℝ) * ((s.filter (fun n => d ∣ n)).card : ℝ) := by
        simp only [hdm, true_and]
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
      rw [hsum]
      have hroot : Real.sqrt (d : ℝ) ≤ (d : ℝ) := by
        have hsquare := Real.sq_sqrt (le_of_lt hdreal)
        have hone : (1 : ℝ) ≤ d := by exact_mod_cast hdpos
        nlinarith [Real.sqrt_nonneg (d : ℝ)]
      calc
        Real.sqrt (d : ℝ) * ((s.filter (fun n => d ∣ n)).card : ℝ) ≤
            Real.sqrt (d : ℝ) * (2 * N / (d : ℝ)) :=
          mul_le_mul_of_nonneg_left hcount (Real.sqrt_nonneg _)
        _ = (Real.sqrt (d : ℝ) / (d : ℝ)) * (2 * N) := by
          field_simp
        _ ≤ 1 * (2 * N) :=
          mul_le_mul_of_nonneg_right
            ((div_le_one₀ hdreal).2 hroot) (by positivity)
        _ = 2 * N := by ring
    · simp [hdm]
      positivity
  calc
    (∑ n ∈ s, Real.sqrt ((Nat.gcd (Nat.gcd m n) c : ℕ) : ℝ)) ≤
        ∑ n ∈ s, ∑ d ∈ D,
          if d ∣ m ∧ d ∣ n then Real.sqrt (d : ℝ) else 0 := hmajor
    _ = ∑ d ∈ D, ∑ n ∈ s,
          if d ∣ m ∧ d ∣ n then Real.sqrt (d : ℝ) else 0 := hreorder
    _ ≤ ∑ d ∈ D, (2 * N) := by
      apply Finset.sum_le_sum
      intro d hd
      exact hterm d hd
    _ = 2 * N * (c.divisors.card : ℝ) := by
      simp [D, Finset.sum_const, nsmul_eq_mul]
      ring

/-- Explicit gcd-weighted energy estimate on `(N,2N]`. This supplies the
positive-kernel summation step in the first DI Proposition 3 estimate. -/
theorem dyadic_gcd_weighted_energy_le (N : ℝ) (hN : 0 < N)
    (c : ℕ) (hc : 0 < c) (b : ℕ → ℂ) :
    (∑ m ∈ dyadicIndices N,
      ∑ n ∈ dyadicIndices N,
        ‖b m‖ * ‖b n‖ *
          Real.sqrt ((Nat.gcd (Nat.gcd m n) c : ℕ) : ℝ)) ≤
      (2 * N * (c.divisors.card : ℝ)) * dyadicCoefficientEnergy N b := by
  let s := dyadicIndices N
  let w := fun m n => Real.sqrt ((Nat.gcd (Nat.gcd m n) c : ℕ) : ℝ)
  apply sum_symmetric_weight_le_of_rows s (fun m => ‖b m‖) w
    (R := 2 * N * (c.divisors.card : ℝ))
  · intro m hm n hn
    exact Real.sqrt_nonneg _
  · intro m hm n hn
    simp [w, Nat.gcd_comm]
  · intro m hm
    exact dyadic_sqrt_gcd_row_sum_le N hN c hc hm

/-- The one-sided Gaussian lattice sum is bounded by its half-line integral.
This is the row-sum estimate used below after scaling a separated frequency
set to the integer lattice. -/
theorem gaussian_lattice_tsum_le {q : ℝ} (hq : 0 < q) :
    (∑' k : ℕ, Real.exp (-(q * (k + 1 : ℕ)) ^ 2)) ≤
      Real.sqrt Real.pi / (2 * q) := by
  let f : ℝ → ℝ := fun x => Real.exp (-(q ^ 2) * x ^ 2)
  have hanti : AntitoneOn f (Set.Ici 0) := by
    intro x hx y hy hxy
    apply Real.exp_le_exp.mpr
    have hsq : x ^ 2 ≤ y ^ 2 := (sq_le_sq₀ hx hy).2 hxy
    have hmul := mul_le_mul_of_nonneg_left hsq (sq_nonneg q)
    nlinarith [hmul]
  have hInt0 : MeasureTheory.Integrable
      (fun x : ℝ => Real.exp (-(q ^ 2) * x ^ 2)) :=
    integrable_exp_neg_mul_sq (sq_pos_of_pos hq)
  have hInt : MeasureTheory.IntegrableOn f (Set.Ioi 0) := hInt0.integrableOn
  have hnonneg : ∀ x ∈ Set.Ioi (0 : ℝ), 0 ≤ f x := by
    intro x hx
    exact (Real.exp_pos _).le
  have htest := hanti.tsum_add_one_le_integral hInt hnonneg
  have hformula :
      (∫ x in Set.Ioi (0 : ℝ), f x) = Real.sqrt Real.pi / (2 * q) := by
    change (∫ x in Set.Ioi (0 : ℝ), Real.exp (-(q ^ 2) * x ^ 2)) =
      Real.sqrt Real.pi / (2 * q)
    rw [integral_gaussian_Ioi]
    rw [Real.sqrt_div Real.pi_nonneg, Real.sqrt_sq hq.le]
    ring
  calc
    (∑' k : ℕ, Real.exp (-(q * (k + 1 : ℕ)) ^ 2)) =
        ∑' k : ℕ, f (k + 1) := by
          apply tsum_congr
          intro k
          simp only [f]
          congr 1
          push_cast
          ring
    _ ≤ ∫ x in Set.Ioi (0 : ℝ), f x := by
          simpa only [Nat.cast_add, Nat.cast_one] using htest
    _ = Real.sqrt Real.pi / (2 * q) := hformula

private theorem gaussian_nat_series_summable {q : ℝ} (hq : 0 < q) :
    Summable (fun k : ℕ => Real.exp (-(q * (k : ℝ)) ^ 2)) := by
  let f : ℝ → ℝ := fun x => Real.exp (-(q ^ 2) * x ^ 2)
  have hanti : AntitoneOn f (Set.Ici 0) := by
    intro x hx y hy hxy
    apply Real.exp_le_exp.mpr
    have hsq : x ^ 2 ≤ y ^ 2 := (sq_le_sq₀ hx hy).2 hxy
    have hmul := mul_le_mul_of_nonneg_left hsq (sq_nonneg q)
    nlinarith [hmul]
  have hInt0 : MeasureTheory.Integrable
      (fun x : ℝ => Real.exp (-(q ^ 2) * x ^ 2)) :=
    integrable_exp_neg_mul_sq (sq_pos_of_pos hq)
  have hInt : MeasureTheory.IntegrableOn f (Set.Ioi 0) := hInt0.integrableOn
  have hnonneg : ∀ x ∈ Set.Ioi (0 : ℝ), 0 ≤ f x := by
    intro x hx
    exact (Real.exp_pos _).le
  have hs := hanti.summable_of_integrableOn_Ioi_zero hInt hnonneg
  have heq : (fun k : ℕ => Real.exp (-(q * (k : ℝ)) ^ 2)) =
      fun k : ℕ => f (k : ℝ) := by
    funext k
    simp only [f]
    congr 1
    ring
  rw [heq]
  exact hs

private theorem bin_left_injective {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (ω : ι → ℝ) (x : ι) {δ : ℝ}
    (hδ : 0 < δ)
    (hsep : ∀ y ∈ s, ∀ z ∈ s, y ≠ z → δ ≤ |ω y - ω z|) :
    ∀ y ∈ s.filter (fun y => ω y < ω x),
      ∀ z ∈ s.filter (fun z => ω z < ω x),
        Nat.floor (|ω x - ω y| / δ) = Nat.floor (|ω x - ω z| / δ) → y = z := by
  intro y hy z hz hb
  let k : ℕ := Nat.floor (|ω x - ω y| / δ)
  have hys : ω y < ω x := (Finset.mem_filter.mp hy).2
  have hzs : ω z < ω x := (Finset.mem_filter.mp hz).2
  have hk : k = Nat.floor (|ω x - ω z| / δ) := by
    dsimp [k]
    exact hb
  have hyL : (k : ℝ) ≤ |ω x - ω y| / δ := by
    dsimp [k]
    exact Nat.floor_le (div_nonneg (abs_nonneg _) hδ.le)
  have hzL : (k : ℝ) ≤ |ω x - ω z| / δ := by
    rw [hk]
    exact Nat.floor_le (div_nonneg (abs_nonneg _) hδ.le)
  have hyU : |ω x - ω y| / δ < (k : ℝ) + 1 := by
    dsimp [k]
    exact Nat.lt_floor_add_one _
  have hzU : |ω x - ω z| / δ < (k : ℝ) + 1 := by
    rw [hk]
    exact Nat.lt_floor_add_one _
  have hyAbs : |ω x - ω y| = ω x - ω y := abs_of_nonneg (by linarith)
  have hzAbs : |ω x - ω z| = ω x - ω z := abs_of_nonneg (by linarith)
  have hyDistL : δ * (k : ℝ) ≤ |ω x - ω y| := by
    calc
      δ * (k : ℝ) ≤ δ * (|ω x - ω y| / δ) :=
        mul_le_mul_of_nonneg_left hyL hδ.le
      _ = |ω x - ω y| := by field_simp
  have hzDistL : δ * (k : ℝ) ≤ |ω x - ω z| := by
    calc
      δ * (k : ℝ) ≤ δ * (|ω x - ω z| / δ) :=
        mul_le_mul_of_nonneg_left hzL hδ.le
      _ = |ω x - ω z| := by field_simp
  have hyDistU : |ω x - ω y| < δ * ((k : ℝ) + 1) := by
    have hh := mul_lt_mul_of_pos_left hyU hδ
    have heq : δ * (|ω x - ω y| / δ) = |ω x - ω y| := by field_simp
    rw [← heq]
    exact hh
  have hzDistU : |ω x - ω z| < δ * ((k : ℝ) + 1) := by
    have hh := mul_lt_mul_of_pos_left hzU hδ
    have heq : δ * (|ω x - ω z| / δ) = |ω x - ω z| := by field_simp
    rw [← heq]
    exact hh
  have hyDistL' : δ * (k : ℝ) ≤ ω x - ω y := hyDistL.trans_eq hyAbs
  have hyDistU' : ω x - ω y < δ * ((k : ℝ) + 1) := by
    simpa only [hyAbs] using hyDistU
  have hzDistL' : δ * (k : ℝ) ≤ ω x - ω z := hzDistL.trans_eq hzAbs
  have hzDistU' : ω x - ω z < δ * ((k : ℝ) + 1) := by
    simpa only [hzAbs] using hzDistU
  have hneg : -δ < ω y - ω z := by nlinarith [hyDistU', hzDistL']
  have hpos : ω y - ω z < δ := by nlinarith [hzDistU', hyDistL']
  have hclose : |ω y - ω z| < δ := abs_lt.mpr ⟨hneg, hpos⟩
  exact Classical.byContradiction (fun hne => (not_le_of_gt hclose)
    (hsep y (Finset.mem_filter.mp hy).1 z (Finset.mem_filter.mp hz).1 hne))

/-- A Gaussian row bound for a finite, separated set of real frequencies.
Binning distances on each side of the center controls the row by an explicit
one-sided Gaussian lattice sum. -/
theorem gaussian_separated_row_sum {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (ω : ι → ℝ) (x : ι) {δ q : ℝ}
    (hδ : 0 < δ) (hq : 0 < q) (hx : x ∈ s)
    (hsep : ∀ y ∈ s, ∀ z ∈ s, y ≠ z → δ ≤ |ω y - ω z|) :
    (∑ y ∈ s, Real.exp (-(q * (ω x - ω y)) ^ 2)) ≤
      1 + 2 * (1 + Real.sqrt Real.pi / (2 * (q * δ))) := by
  classical
  let bin : ι → ℕ := fun y => Nat.floor (|ω x - ω y| / δ)
  let g : ℕ → ℝ := fun k => Real.exp (-((q * δ) * (k : ℝ)) ^ 2)
  let left := s.filter (fun y => ω y < ω x)
  let right := s.filter (fun y => ω x < ω y)
  have hp : 0 < q * δ := mul_pos hq hδ
  have hseries := gaussian_nat_series_summable hp
  have htail : (∑' k : ℕ, g (k + 1)) ≤
      Real.sqrt Real.pi / (2 * (q * δ)) := by
    simpa only [g, Nat.cast_add, Nat.cast_one] using gaussian_lattice_tsum_le hp
  have hseriesBound : (∑' k : ℕ, g k) ≤
      1 + Real.sqrt Real.pi / (2 * (q * δ)) := by
    rw [hseries.tsum_eq_zero_add]
    simpa [g] using add_le_add_left htail 1
  have hleftInj : ∀ y ∈ left, ∀ z ∈ left, bin y = bin z → y = z := by
    intro y hy z hz hb
    simpa [left, bin] using bin_left_injective s ω x hδ hsep y hy z hz hb
  have hrightInj : ∀ y ∈ right, ∀ z ∈ right, bin y = bin z → y = z := by
    intro y hy z hz hb
    let ωneg : ι → ℝ := fun y => -ω y
    have hsepNeg : ∀ y ∈ s, ∀ z ∈ s, y ≠ z → δ ≤ |ωneg y - ωneg z| := by
      intro a ha b hb hab
      have habs : |ωneg a - ωneg b| = |ω a - ω b| := by
        dsimp [ωneg]
        rw [show -ω a - -ω b = -(ω a - ω b) by ring, abs_neg]
      rw [habs]
      exact hsep a ha b hb hab
    have hy' : y ∈ s.filter (fun u => ωneg u < ωneg x) := by
      simp only [Finset.mem_filter]
      exact ⟨(Finset.mem_filter.mp hy).1, by
        dsimp [ωneg]
        linarith [(Finset.mem_filter.mp hy).2]⟩
    have hz' : z ∈ s.filter (fun u => ωneg u < ωneg x) := by
      simp only [Finset.mem_filter]
      exact ⟨(Finset.mem_filter.mp hz).1, by
        dsimp [ωneg]
        linarith [(Finset.mem_filter.mp hz).2]⟩
    have habsY : |ωneg x - ωneg y| = |ω x - ω y| := by
      dsimp [ωneg]
      rw [show -ω x - -ω y = -(ω x - ω y) by ring, abs_neg]
    have habsZ : |ωneg x - ωneg z| = |ω x - ω z| := by
      dsimp [ωneg]
      rw [show -ω x - -ω z = -(ω x - ω z) by ring, abs_neg]
    have hb' : Nat.floor (|ωneg x - ωneg y| / δ) =
        Nat.floor (|ωneg x - ωneg z| / δ) := by
      rw [habsY, habsZ]
      exact hb
    have heq := bin_left_injective s ωneg x hδ hsepNeg y hy' z hz' hb'
    exact heq
  have hleftBound : (∑ y ∈ left, Real.exp (-(q * (ω x - ω y)) ^ 2)) ≤
      1 + Real.sqrt Real.pi / (2 * (q * δ)) := by
    calc
      (∑ y ∈ left, Real.exp (-(q * (ω x - ω y)) ^ 2)) ≤ ∑ y ∈ left, g (bin y) := by
        apply Finset.sum_le_sum
        intro y hy
        have hfloor : (bin y : ℝ) ≤ |ω x - ω y| / δ :=
          Nat.floor_le (div_nonneg (abs_nonneg _) hδ.le)
        have hdist : δ * (bin y : ℝ) ≤ |ω x - ω y| := by
          calc
            δ * (bin y : ℝ) ≤ δ * (|ω x - ω y| / δ) :=
              mul_le_mul_of_nonneg_left hfloor hδ.le
            _ = |ω x - ω y| := by field_simp
        have hscaled : (q * δ) * (bin y : ℝ) ≤ q * |ω x - ω y| := by
          nlinarith [mul_le_mul_of_nonneg_left hdist hq.le]
        have hsq : ((q * δ) * (bin y : ℝ)) ^ 2 ≤ (q * |ω x - ω y|) ^ 2 :=
          (sq_le_sq₀ (by positivity) (by positivity)).2 hscaled
        have habs : (q * (ω x - ω y)) ^ 2 = (q * |ω x - ω y|) ^ 2 := by
          calc
            (q * (ω x - ω y)) ^ 2 = q ^ 2 * (ω x - ω y) ^ 2 := by ring
            _ = (q * |ω x - ω y|) ^ 2 := by rw [mul_pow, sq_abs]
        change Real.exp (-(q * (ω x - ω y)) ^ 2) ≤
          Real.exp (-((q * δ) * (bin y : ℝ)) ^ 2)
        rw [habs]
        exact Real.exp_le_exp.mpr (by nlinarith [hsq])
      _ = ∑ k ∈ left.image bin, g k := by
        symm
        exact Finset.sum_image hleftInj
      _ ≤ ∑' k : ℕ, g k :=
        hseries.sum_le_tsum _ (fun _ _ => (Real.exp_pos _).le)
      _ ≤ 1 + Real.sqrt Real.pi / (2 * (q * δ)) := hseriesBound
  have hrightBound : (∑ y ∈ right, Real.exp (-(q * (ω x - ω y)) ^ 2)) ≤
      1 + Real.sqrt Real.pi / (2 * (q * δ)) := by
    calc
      (∑ y ∈ right, Real.exp (-(q * (ω x - ω y)) ^ 2)) ≤ ∑ y ∈ right, g (bin y) := by
        apply Finset.sum_le_sum
        intro y hy
        have hfloor : (bin y : ℝ) ≤ |ω x - ω y| / δ :=
          Nat.floor_le (div_nonneg (abs_nonneg _) hδ.le)
        have hdist : δ * (bin y : ℝ) ≤ |ω x - ω y| := by
          calc
            δ * (bin y : ℝ) ≤ δ * (|ω x - ω y| / δ) :=
              mul_le_mul_of_nonneg_left hfloor hδ.le
            _ = |ω x - ω y| := by field_simp
        have hscaled : (q * δ) * (bin y : ℝ) ≤ q * |ω x - ω y| := by
          nlinarith [mul_le_mul_of_nonneg_left hdist hq.le]
        have hsq : ((q * δ) * (bin y : ℝ)) ^ 2 ≤ (q * |ω x - ω y|) ^ 2 :=
          (sq_le_sq₀ (by positivity) (by positivity)).2 hscaled
        have habs : (q * (ω x - ω y)) ^ 2 = (q * |ω x - ω y|) ^ 2 := by
          calc
            (q * (ω x - ω y)) ^ 2 = q ^ 2 * (ω x - ω y) ^ 2 := by ring
            _ = (q * |ω x - ω y|) ^ 2 := by rw [mul_pow, sq_abs]
        change Real.exp (-(q * (ω x - ω y)) ^ 2) ≤
          Real.exp (-((q * δ) * (bin y : ℝ)) ^ 2)
        rw [habs]
        exact Real.exp_le_exp.mpr (by nlinarith [hsq])
      _ = ∑ k ∈ right.image bin, g k := by
        symm
        exact Finset.sum_image hrightInj
      _ ≤ ∑' k : ℕ, g k :=
        hseries.sum_le_tsum _ (fun _ _ => (Real.exp_pos _).le)
      _ ≤ 1 + Real.sqrt Real.pi / (2 * (q * δ)) := hseriesBound
  have hsum : (∑ y ∈ s, Real.exp (-(q * (ω x - ω y)) ^ 2)) ≤
      1 + (∑ y ∈ left, Real.exp (-(q * (ω x - ω y)) ^ 2)) +
        (∑ y ∈ right, Real.exp (-(q * (ω x - ω y)) ^ 2)) := by
    let f : ι → ℝ := fun y => Real.exp (-(q * (ω x - ω y)) ^ 2)
    let diag := s.filter (fun y => y = x)
    let rest := s.filter (fun y => y ≠ x)
    have hdiagSet : diag = {x} := by
      ext y
      simp only [diag, Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨_, hyx⟩
        exact hyx
      · intro hyx
        subst y
        exact ⟨hx, rfl⟩
    have hdiag : ∑ y ∈ diag, f y = 1 := by
      rw [hdiagSet]
      simp [f]
    have hleft : rest.filter (fun y => ω y < ω x) = left := by
      ext y
      simp only [Finset.mem_filter, rest, left]
      constructor
      · rintro ⟨⟨hy, hne⟩, hyx⟩
        exact ⟨hy, hyx⟩
      · rintro ⟨hy, hyx⟩
        have hne : y ≠ x := by
          intro heq
          subst y
          exact (lt_irrefl _ hyx).elim
        exact ⟨⟨hy, hne⟩, hyx⟩
    have hright : rest.filter (fun y => ¬ ω y < ω x) = right := by
      ext y
      simp only [Finset.mem_filter, rest, right]
      constructor
      · rintro ⟨⟨hy, hne⟩, hnot⟩
        have htri := lt_trichotomy (ω y) (ω x)
        rcases htri with hyx | hyx | hxy
        · exact (hnot hyx).elim
        · have hsep' : δ ≤ 0 := by
            simpa [hyx] using hsep y hy x hx hne
          exact (not_le_of_gt hδ hsep').elim
        · exact ⟨hy, hxy⟩
      · rintro ⟨hy, hxy⟩
        have hne : y ≠ x := by
          intro heq
          subst y
          exact (lt_irrefl _ hxy).elim
        exact ⟨⟨hy, hne⟩, not_lt_of_ge hxy.le⟩
    have hsplitDiag : ∑ y ∈ s, f y = (∑ y ∈ diag, f y) + ∑ y ∈ rest, f y := by
      rw [← Finset.sum_filter_add_sum_filter_not s (fun y => y = x)]
    have hsplitRest : ∑ y ∈ rest, f y =
        (∑ y ∈ rest.filter (fun y => ω y < ω x), f y) +
          ∑ y ∈ rest.filter (fun y => ¬ ω y < ω x), f y := by
      rw [← Finset.sum_filter_add_sum_filter_not rest (fun y => ω y < ω x)]
    change (∑ y ∈ s, f y) ≤
      1 + (∑ y ∈ left, f y) + (∑ y ∈ right, f y)
    rw [hsplitDiag, hdiag, hsplitRest, hleft, hright]
    exact le_of_eq (by ring)
  calc
    (∑ y ∈ s, Real.exp (-(q * (ω x - ω y)) ^ 2)) ≤
        1 + (∑ y ∈ left, Real.exp (-(q * (ω x - ω y)) ^ 2)) +
          (∑ y ∈ right, Real.exp (-(q * (ω x - ω y)) ^ 2)) := hsum
    _ ≤ 1 + (1 + Real.sqrt Real.pi / (2 * (q * δ))) +
          (1 + Real.sqrt Real.pi / (2 * (q * δ))) := by
      nlinarith [hleftBound, hrightBound]
    _ = 1 + 2 * (1 + Real.sqrt Real.pi / (2 * (q * δ))) := by ring

/-- Schur's row-sum argument turns the Gaussian row estimate into a quadratic
form bound for arbitrary complex coefficients. -/
theorem gaussian_kernel_quadratic_bound {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (ω : ι → ℝ) {δ q : ℝ}
    (hδ : 0 < δ) (hq : 0 < q)
    (hsep : ∀ y ∈ s, ∀ z ∈ s, y ≠ z → δ ≤ |ω y - ω z|)
    (b : ι → ℂ) :
    (∑ x ∈ s, ∑ y ∈ s,
      ‖b x‖ * ‖b y‖ * Real.exp (-(q * (ω x - ω y)) ^ 2)) ≤
      2 * (1 + 2 * (1 + Real.sqrt Real.pi / (2 * (q * δ)))) *
        (∑ x ∈ s, ‖b x‖ ^ 2) := by
  classical
  let K : ι → ι → ℝ := fun x y => Real.exp (-(q * (ω x - ω y)) ^ 2)
  let a : ι → ℝ := fun x => ‖b x‖
  let R : ℝ := 1 + 2 * (1 + Real.sqrt Real.pi / (2 * (q * δ)))
  have hK_nonneg (x y : ι) : 0 ≤ K x y := (Real.exp_pos _).le
  have hK_symm (x y : ι) : K x y = K y x := by
    dsimp [K]
    congr 1
    ring
  have hrow (x : ι) (hx : x ∈ s) : ∑ y ∈ s, K x y ≤ R := by
    simpa [K, R] using gaussian_separated_row_sum s ω x hδ hq hx hsep
  have hrowRev (x : ι) (hx : x ∈ s) : ∑ y ∈ s, K y x ≤ R := by
    calc
      (∑ y ∈ s, K y x) = ∑ y ∈ s, K x y := by
        apply Finset.sum_congr rfl
        intro y hy
        exact hK_symm y x
      _ ≤ R := hrow x hx
  have hpoint (x y : ι) : a x * a y * K x y ≤ (a x ^ 2 + a y ^ 2) * K x y := by
    have hmul : a x * a y ≤ a x ^ 2 + a y ^ 2 := by
      have hx0 : 0 ≤ a x := by simp [a]
      have hy0 : 0 ≤ a y := by simp [a]
      nlinarith [sq_nonneg (a x - a y)]
    exact mul_le_mul_of_nonneg_right hmul (hK_nonneg x y)
  have hfirst : (∑ x ∈ s, ∑ y ∈ s, a x ^ 2 * K x y) =
      ∑ x ∈ s, a x ^ 2 * (∑ y ∈ s, K x y) := by
    apply Finset.sum_congr rfl
    intro x hx
    rw [← Finset.mul_sum]
  have hsecond : (∑ x ∈ s, ∑ y ∈ s, a y ^ 2 * K x y) =
      ∑ y ∈ s, a y ^ 2 * (∑ x ∈ s, K x y) := by
    rw [Finset.sum_comm (s := s) (t := s)]
    apply Finset.sum_congr rfl
    intro y hy
    rw [← Finset.mul_sum]
  have hsplit : (∑ x ∈ s, ∑ y ∈ s, (a x ^ 2 + a y ^ 2) * K x y) =
      (∑ x ∈ s, a x ^ 2 * (∑ y ∈ s, K x y)) +
        (∑ y ∈ s, a y ^ 2 * (∑ x ∈ s, K x y)) := by
    calc
      (∑ x ∈ s, ∑ y ∈ s, (a x ^ 2 + a y ^ 2) * K x y) =
          (∑ x ∈ s, ∑ y ∈ s, a x ^ 2 * K x y) +
            (∑ x ∈ s, ∑ y ∈ s, a y ^ 2 * K x y) := by
        simp_rw [add_mul, Finset.sum_add_distrib]
      _ = _ := by rw [hfirst, hsecond]
  have hfirstBound : (∑ x ∈ s, a x ^ 2 * (∑ y ∈ s, K x y)) ≤
      R * (∑ x ∈ s, a x ^ 2) := by
    calc
      (∑ x ∈ s, a x ^ 2 * (∑ y ∈ s, K x y)) ≤
          ∑ x ∈ s, a x ^ 2 * R :=
        Finset.sum_le_sum fun x hx =>
          mul_le_mul_of_nonneg_left (hrow x hx) (sq_nonneg (a x))
      _ = R * (∑ x ∈ s, a x ^ 2) := by rw [← Finset.sum_mul]; ring
  have hsecondBound : (∑ y ∈ s, a y ^ 2 * (∑ x ∈ s, K x y)) ≤
      R * (∑ y ∈ s, a y ^ 2) := by
    calc
      (∑ y ∈ s, a y ^ 2 * (∑ x ∈ s, K x y)) ≤
          ∑ y ∈ s, a y ^ 2 * R :=
        Finset.sum_le_sum fun y hy =>
          mul_le_mul_of_nonneg_left (hrowRev y hy) (sq_nonneg (a y))
      _ = R * (∑ y ∈ s, a y ^ 2) := by rw [← Finset.sum_mul]; ring
  calc
    (∑ x ∈ s, ∑ y ∈ s, a x * a y * K x y) ≤
        ∑ x ∈ s, ∑ y ∈ s, (a x ^ 2 + a y ^ 2) * K x y := by
      apply Finset.sum_le_sum
      intro x hx
      apply Finset.sum_le_sum
      intro y hy
      exact hpoint x y
    _ = (∑ x ∈ s, a x ^ 2 * (∑ y ∈ s, K x y)) +
          (∑ y ∈ s, a y ^ 2 * (∑ x ∈ s, K x y)) := hsplit
    _ ≤ R * (∑ x ∈ s, a x ^ 2) + R * (∑ y ∈ s, a y ^ 2) :=
      add_le_add hfirstBound hsecondBound
    _ = 2 * R * (∑ x ∈ s, a x ^ 2) := by ring

/-- The exact Gaussian Fourier expansion combined with the separated-frequency
Schur bound gives a uniform estimate for the full-line Gaussian integral of a
finite exponential polynomial.  The scale relation `a = 1/(4q²)` is stated
explicitly so the decay kernel in the Fourier transform matches the row-sum
lemma without hidden constants. -/
theorem phasePoly_gaussian_integral_norm_le {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (b : ι → ℂ) (ω : ι → ℝ) {δ q a : ℝ}
    (hδ : 0 < δ) (hq : 0 < q) (ha : 0 < a)
    (hscale : a = 1 / (4 * q ^ 2))
    (hsep : ∀ y ∈ s, ∀ z ∈ s, y ≠ z → δ ≤ |ω y - ω z|) :
    ‖∫ x : ℝ,
      (Complex.normSq (∑ i ∈ s,
        b i * Complex.exp (Complex.I * ((ω i * x : ℝ) : ℂ)) : ℂ) : ℂ) *
        Complex.exp (-(a : ℂ) * (x : ℂ) ^ 2)‖ ≤
      Real.sqrt (Real.pi / a) *
        (2 * (1 + 2 * (1 + Real.sqrt Real.pi / (2 * (q * δ))))) *
          (∑ i ∈ s, ‖b i‖ ^ 2) := by
  have hkernel (i j : ι) :
      ‖Complex.exp (- (ω j - ω i : ℂ) ^ 2 / (4 * (a : ℂ)) : ℂ)‖ =
        Real.exp (-(q * (ω j - ω i)) ^ 2) := by
    have hcast :
        - (ω j - ω i : ℂ) ^ 2 / (4 * (a : ℂ)) =
          ((- (ω j - ω i) ^ 2 / (4 * a) : ℝ) : ℂ) := by
      push_cast
      ring
    rw [hcast, Complex.norm_exp, Complex.ofReal_re]
    congr 1
    rw [hscale]
    field_simp [hq.ne']
  have hconst :
      ‖((Real.pi : ℂ) / (a : ℂ)) ^ (1 / 2 : ℂ)‖ = Real.sqrt (Real.pi / a) := by
    have hratio : 0 < Real.pi / a := div_pos Real.pi_pos ha
    rw [← Complex.ofReal_div, Complex.norm_cpow_eq_rpow_re_of_pos hratio]
    rw [Real.sqrt_eq_rpow]
    norm_num
  have hterm (i j : ι) :
      ‖(star (b i) * b j) *
          (((Real.pi : ℂ) / (a : ℂ)) ^ (1 / 2 : ℂ) *
            Complex.exp (- (ω j - ω i : ℂ) ^ 2 / (4 * (a : ℂ))))‖ =
        Real.sqrt (Real.pi / a) *
          (‖b i‖ * ‖b j‖ * Real.exp (-(q * (ω j - ω i)) ^ 2)) := by
    rw [norm_mul, norm_mul, norm_mul, norm_star, hconst, hkernel]
    ring
  have hquad := gaussian_kernel_quadratic_bound s ω hδ hq hsep b
  have hquadRev :
      (∑ i ∈ s, ∑ j ∈ s,
        ‖b i‖ * ‖b j‖ * Real.exp (-(q * (ω j - ω i)) ^ 2)) ≤
        2 * (1 + 2 * (1 + Real.sqrt Real.pi / (2 * (q * δ)))) *
          (∑ i ∈ s, ‖b i‖ ^ 2) := by
    have hswap :
        (∑ i ∈ s, ∑ j ∈ s,
          ‖b i‖ * ‖b j‖ * Real.exp (-(q * (ω j - ω i)) ^ 2)) =
          ∑ i ∈ s, ∑ j ∈ s,
            ‖b i‖ * ‖b j‖ * Real.exp (-(q * (ω i - ω j)) ^ 2) := by
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      congr 1
      ring
    rw [hswap]
    exact hquad
  have hfactor : 0 ≤ Real.sqrt (Real.pi / a) := Real.sqrt_nonneg _
  rw [phasePoly_gaussian_integral s b ω ha]
  calc
    ‖∑ i ∈ s, ∑ j ∈ s,
        (star (b i) * b j) *
          (((Real.pi : ℂ) / (a : ℂ)) ^ (1 / 2 : ℂ) *
            Complex.exp (- (ω j - ω i : ℂ) ^ 2 / (4 * (a : ℂ))))‖ ≤
        ∑ i ∈ s, ∑ j ∈ s,
          ‖(star (b i) * b j) *
            (((Real.pi : ℂ) / (a : ℂ)) ^ (1 / 2 : ℂ) *
              Complex.exp (- (ω j - ω i : ℂ) ^ 2 / (4 * (a : ℂ))))‖ := by
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi =>
        norm_sum_le _ _)
    _ = Real.sqrt (Real.pi / a) *
          (∑ i ∈ s, ∑ j ∈ s,
            ‖b i‖ * ‖b j‖ * Real.exp (-(q * (ω j - ω i)) ^ 2)) := by
      simp_rw [hterm]
      calc
        (∑ i ∈ s, ∑ j ∈ s,
            Real.sqrt (Real.pi / a) *
              (‖b i‖ * ‖b j‖ * Real.exp (-(q * (ω j - ω i)) ^ 2))) =
            ∑ i ∈ s, Real.sqrt (Real.pi / a) *
              (∑ j ∈ s, ‖b i‖ * ‖b j‖ * Real.exp (-(q * (ω j - ω i)) ^ 2)) := by
          apply Finset.sum_congr rfl
          intro i hi
          rw [← Finset.mul_sum]
        _ = Real.sqrt (Real.pi / a) *
            (∑ i ∈ s, ∑ j ∈ s,
              ‖b i‖ * ‖b j‖ * Real.exp (-(q * (ω j - ω i)) ^ 2)) := by
          rw [← Finset.mul_sum]
    _ ≤ Real.sqrt (Real.pi / a) *
          (2 * (1 + 2 * (1 + Real.sqrt Real.pi / (2 * (q * δ)))) *
            (∑ i ∈ s, ‖b i‖ ^ 2)) := by
      exact mul_le_mul_of_nonneg_left hquadRev hfactor
    _ = _ := by ring

/-- Real Gaussian-weighted energy is controlled by the same explicit
separated-frequency bound.  This is the version used to dominate the interval
energy in the hybrid large-sieve argument. -/
theorem phasePoly_gaussian_real_integral_bound {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (b : ι → ℂ) (ω : ι → ℝ) {δ q a : ℝ}
    (hδ : 0 < δ) (hq : 0 < q) (ha : 0 < a)
    (hscale : a = 1 / (4 * q ^ 2))
    (hsep : ∀ y ∈ s, ∀ z ∈ s, y ≠ z → δ ≤ |ω y - ω z|) :
    (∫ x : ℝ,
      Complex.normSq (∑ i ∈ s,
        b i * Complex.exp (Complex.I * ((ω i * x : ℝ) : ℂ)) : ℂ) *
          Real.exp (-a * x ^ 2)) ≤
      Real.sqrt (Real.pi / a) *
        (2 * (1 + 2 * (1 + Real.sqrt Real.pi / (2 * (q * δ))))) *
          (∑ i ∈ s, ‖b i‖ ^ 2) := by
  let P : ℝ → ℂ := fun x => ∑ i ∈ s,
    b i * Complex.exp (Complex.I * ((ω i * x : ℝ) : ℂ))
  let g : ℝ → ℂ := fun x =>
    (Complex.normSq (P x) : ℂ) * Complex.exp (-(a : ℂ) * (x : ℂ) ^ 2)
  let f : ℝ → ℝ := fun x => Complex.normSq (P x) * Real.exp (-a * x ^ 2)
  have hcomplex : MeasureTheory.Integrable g := by
    exact integrable_phasePoly_gaussian s b ω ha
  have hexp (x : ℝ) :
      Complex.exp (-(a : ℂ) * (x : ℂ) ^ 2) =
        (Real.exp (-a * x ^ 2) : ℂ) := by
    rw [show -(a : ℂ) * (x : ℂ) ^ 2 = ((-a * x ^ 2 : ℝ) : ℂ) by
      push_cast
      ring, ← Complex.ofReal_exp]
  have hcast (x : ℝ) : (f x : ℂ) = g x := by
    dsimp [f, g, P]
    rw [hexp]
    push_cast
    ring
  have hrealpoint (x : ℝ) : Complex.re (g x) = f x := by
    rw [← hcast x]
    simp
  have hwholeRe : (∫ x : ℝ, f x) = Complex.re (∫ x : ℝ, g x) := by
    calc
      (∫ x : ℝ, f x) = ∫ x : ℝ, Complex.re (g x) := by
        apply MeasureTheory.integral_congr_ae
        exact Filter.Eventually.of_forall fun x => (hrealpoint x).symm
      _ = Complex.re (∫ x : ℝ, g x) := integral_re hcomplex
  have hnorm := phasePoly_gaussian_integral_norm_le s b ω hδ hq ha hscale hsep
  change (∫ x : ℝ, f x) ≤ _
  calc
    (∫ x : ℝ, f x) ≤ |∫ x : ℝ, f x| := le_abs_self _
    _ = |Complex.re (∫ x : ℝ, g x)| := by rw [hwholeRe]
    _ ≤ ‖∫ x : ℝ, g x‖ := Complex.abs_re_le_norm _
    _ ≤ _ := hnorm

/-- The finite-interval exponential-polynomial energy is bounded by the
separated-frequency Gaussian estimate.  This is the analytic large-sieve
step before the finite residue-class decomposition. -/
theorem intervalIntegral_phasePoly_energy_le {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (b : ι → ℂ) (ω : ι → ℝ) {T δ : ℝ}
    (hT : 0 < T) (hδ : 0 < δ)
    (hsep : ∀ y ∈ s, ∀ z ∈ s, y ≠ z → δ ≤ |ω y - ω z|) :
    (∫ t in -T..T,
      Complex.normSq (∑ i ∈ s,
        b i * Complex.exp (Complex.I * ((ω i * t : ℝ) : ℂ)) : ℂ)) ≤
      Real.exp 1 * Real.sqrt (Real.pi / (1 / T ^ 2)) *
        (2 * (1 + 2 * (1 + Real.sqrt Real.pi / (2 * ((T / 2) * δ))))) *
          (∑ i ∈ s, ‖b i‖ ^ 2) := by
  let P : ℝ → ℂ := fun t => ∑ i ∈ s,
    b i * Complex.exp (Complex.I * ((ω i * t : ℝ) : ℂ))
  let f : ℝ → ℝ := fun t => Complex.normSq (P t)
  let a : ℝ := 1 / T ^ 2
  let q : ℝ := T / 2
  have ha : 0 < a := by dsimp [a]; positivity
  have hq : 0 < q := by dsimp [q]; positivity
  have hscale : a = 1 / (4 * q ^ 2) := by
    dsimp [a, q]
    field_simp
    norm_num
  have hfreq (t : ℝ) : (t / T) ^ 2 = a * t ^ 2 := by
    dsimp [a]
    field_simp
  have hP : Continuous P := by
    dsimp [P]
    refine continuous_finsetSum _ fun i hi => ?_
    exact continuous_const.mul (by fun_prop)
  have hf : Continuous f := by
    dsimp [f]
    exact Complex.continuous_normSq.comp hP
  have hf_nonneg (t : ℝ) : 0 ≤ f t := by
    dsimp [f]
    exact Complex.normSq_nonneg _
  have hint : MeasureTheory.Integrable (fun t : ℝ =>
      f t * Real.exp (-(t / T) ^ 2)) := by
    have hreal := integrable_phasePoly_gaussian_real s b ω ha
    have heq : (fun t : ℝ => f t * Real.exp (-(t / T) ^ 2)) =
        fun t => Complex.normSq (P t) * Real.exp (-a * t ^ 2) := by
      funext t
      simp only [f]
      rw [hfreq]
      congr 1
      ring
    exact hreal.congr (Filter.Eventually.of_forall fun t => (congrFun heq t).symm)
  have hwhole := phasePoly_gaussian_real_integral_bound s b ω hδ hq ha hscale hsep
  have hintervalWeighted :
      (∫ t in -T..T, f t * Real.exp (-(t / T) ^ 2)) ≤
        ∫ t : ℝ, Complex.normSq (P t) * Real.exp (-a * t ^ 2) := by
    calc
      (∫ t in -T..T, f t * Real.exp (-(t / T) ^ 2)) =
          ∫ t in Set.Ioc (-T) T, f t * Real.exp (-(t / T) ^ 2) := by
        rw [intervalIntegral.integral_of_le (by linarith)]
      _ ≤ ∫ t : ℝ, f t * Real.exp (-(t / T) ^ 2) :=
        MeasureTheory.setIntegral_le_integral hint
          (Filter.Eventually.of_forall fun t => mul_nonneg (hf_nonneg t) (Real.exp_nonneg _))
      _ = ∫ t : ℝ, Complex.normSq (P t) * Real.exp (-a * t ^ 2) := by
        apply MeasureTheory.integral_congr_ae
        filter_upwards [] with t
        rw [hfreq]
        congr 1
        ring
  have hsmooth := intervalIntegral_le_gaussian_weighted hT f hf hf_nonneg
  change (∫ t in -T..T, f t) ≤ _
  calc
    (∫ t in -T..T, f t) ≤ Real.exp 1 *
        (∫ t in -T..T, f t * Real.exp (-(t / T) ^ 2)) := hsmooth
    _ ≤ Real.exp 1 *
        (Real.sqrt (Real.pi / a) *
          (2 * (1 + 2 * (1 + Real.sqrt Real.pi / (2 * (q * δ))))) *
            (∑ i ∈ s, ‖b i‖ ^ 2)) := by
      have hbound := hintervalWeighted.trans hwhole
      exact mul_le_mul_of_nonneg_left hbound (Real.exp_pos 1).le
    _ = _ := by dsimp [a, q]; ring

section

variable {c : ℕ} [NeZero c]

/-- Orthogonality of the standard additive character on the full residue ring. -/
theorem sum_standardAddChar_mul (x : ZMod c) :
    (∑ d ∈ (Finset.univ : Finset (ZMod c)), ZMod.stdAddChar (x * d)) =
      if x = 0 then (Fintype.card (ZMod c) : ℂ) else 0 := by
  simpa [ZMod.card, mul_comm] using
    GoldbachCircleToolkit.sum_stdAddChar_mul_left x

/-- Parseval for a finite polynomial sampled against all additive characters.
The double sum is supported exactly on pairs with the same frequency modulo
`c`. -/
theorem sum_normSq_addCharPolynomial_eq {ι : Type*} (s : Finset ι)
    (a : ι → ℂ) (freq : ι → ZMod c) :
    (∑ d ∈ (Finset.univ : Finset (ZMod c)),
      (Complex.normSq (∑ n ∈ s, a n * ZMod.stdAddChar (freq n * d) : ℂ) : ℂ)) =
    ∑ n ∈ s, ∑ m ∈ s,
      (star (a n) * a m) *
        (if freq m = freq n then (Fintype.card (ZMod c) : ℂ) else 0) := by
  classical
  calc
    (∑ d ∈ (Finset.univ : Finset (ZMod c)),
      (Complex.normSq (∑ n ∈ s, a n * ZMod.stdAddChar (freq n * d) : ℂ) : ℂ)) =
      ∑ d ∈ (Finset.univ : Finset (ZMod c)), ∑ n ∈ s, ∑ m ∈ s,
        (star (a n) * a m) *
          ZMod.stdAddChar ((freq m - freq n) * d) := by
      apply Finset.sum_congr rfl
      intro d hd
      rw [normSq_finsetSum]
      apply Finset.sum_congr rfl
      intro n hn
      apply Finset.sum_congr rfl
      intro m hm
      calc
        star (a n * ZMod.stdAddChar (freq n * d)) *
            (a m * ZMod.stdAddChar (freq m * d)) =
          (star (a n) * a m) *
            (star (ZMod.stdAddChar (freq n * d)) *
              ZMod.stdAddChar (freq m * d)) := by
          simp only [star_mul]
          ring_nf
        _ = (star (a n) * a m) *
            ZMod.stdAddChar ((freq m - freq n) * d) := by
          rw [GoldbachCircleToolkit.star_stdAddChar,
            ← ZMod.stdAddChar.map_add_eq_mul]
          congr 1
          ring_nf
    _ = ∑ n ∈ s, ∑ m ∈ s,
        (star (a n) * a m) *
          (∑ d ∈ (Finset.univ : Finset (ZMod c)),
            ZMod.stdAddChar ((freq m - freq n) * d)) := by
      rw [Finset.sum_comm (s := Finset.univ) (t := s)]
      apply Finset.sum_congr rfl
      intro n hn
      rw [Finset.sum_comm (s := Finset.univ) (t := s)]
      apply Finset.sum_congr rfl
      intro m hm
      rw [← Finset.mul_sum]
    _ = ∑ n ∈ s, ∑ m ∈ s,
        (star (a n) * a m) *
          (if freq m = freq n then (Fintype.card (ZMod c) : ℂ) else 0) := by
      apply Finset.sum_congr rfl
      intro n hn
      apply Finset.sum_congr rfl
      intro m hm
      rw [sum_standardAddChar_mul]
      simp [sub_eq_zero]

/-- In a dyadic interval, separation in the original variable forces a
logarithmic frequency gap.  This quantitative step is needed after grouping
the DI polynomial into residue classes. -/
theorem log_separation_of_dyadic_interval {N x y δ : ℝ}
    (hN : 0 < N) (hx₁ : N < x) (hx₂ : x ≤ 2 * N)
    (hy₁ : N < y) (hy₂ : y ≤ 2 * N) (hδ : 0 ≤ δ)
    (hsep : δ ≤ |x - y|) :
    δ / (2 * N) ≤ |Real.log x - Real.log y| := by
  have hx : 0 < x := lt_trans hN hx₁
  have hy : 0 < y := lt_trans hN hy₁
  have hordered {u v : ℝ} (hu : N < u) (hv : v ≤ 2 * N)
      (huv : u ≤ v) (hsep' : δ ≤ v - u) :
      δ / (2 * N) ≤ Real.log v - Real.log u := by
    have hu_pos : 0 < u := lt_trans hN hu
    have hv_pos : 0 < v := lt_trans hN (lt_of_lt_of_le hu huv)
    have hlog := Real.log_le_sub_one_of_pos (div_pos hu_pos hv_pos)
    rw [Real.log_div hu_pos.ne' hv_pos.ne'] at hlog
    have hbase : (v - u) / v ≤ Real.log v - Real.log u := by
      have hratio : (v - u) / v = 1 - u / v := by
        field_simp
      rw [hratio]
      linarith
    have hscale : δ / (2 * N) ≤ (v - u) / v := by
      calc
        δ / (2 * N) ≤ δ / v :=
          div_le_div_of_nonneg_left hδ hv_pos (by linarith [hv])
        _ ≤ (v - u) / v :=
          div_le_div_of_nonneg_right hsep' (le_of_lt hv_pos)
    exact hscale.trans hbase
  rcases le_total x y with hxy | hyx
  · have hsep' : δ ≤ y - x := by
      simpa [abs_of_nonpos (sub_nonpos.mpr hxy)] using hsep
    have hlog := hordered hx₁ hy₂ hxy hsep'
    have hmono : Real.log x ≤ Real.log y := Real.log_le_log hx hxy
    simpa [abs_of_nonpos (sub_nonpos.mpr hmono)] using hlog
  · have hsep' : δ ≤ x - y := by
      simpa [abs_of_nonneg (sub_nonneg.mpr hyx)] using hsep
    have hlog := hordered hy₁ hx₂ hyx hsep'
    have hmono : Real.log y ≤ Real.log x := Real.log_le_log hy hyx
    simpa [abs_of_nonneg (sub_nonneg.mpr hmono)] using hlog

/-- Logarithmic frequencies on the dyadic block are separated in proportion
to the natural distance between their indices. -/
theorem log_gap_of_dyadic_indices {m n : ℕ} {N : ℝ}
    (hN : 0 < N) (hm : m ∈ dyadicIndices N) (hn : n ∈ dyadicIndices N) :
    (Nat.dist m n : ℝ) / (2 * N) ≤
      |Real.log (m : ℝ) - Real.log (n : ℝ)| := by
  have hm' := hm
  have hn' := hn
  simp only [dyadicIndices, Finset.mem_filter] at hm' hn'
  have hdist : (Nat.dist m n : ℝ) = |(m : ℝ) - (n : ℝ)| := by
    rcases le_total m n with hle | hge
    · rw [Nat.dist_eq_sub_of_le hle, Nat.cast_sub hle,
        abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast hle))]
      ring
    · rw [Nat.dist_eq_sub_of_le_right hge, Nat.cast_sub hge,
        abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hge))]
  have hgap := log_separation_of_dyadic_interval hN
    hm'.2.1 hm'.2.2 hn'.2.1 hn'.2.2
    (abs_nonneg ((m : ℝ) - (n : ℝ))) (le_rfl :
      |(m : ℝ) - (n : ℝ)| ≤ |(m : ℝ) - (n : ℝ)|)
  rw [hdist]
  exact hgap

/-- Distinct indices in one residue class modulo `c` have logarithmic
frequencies separated by at least `c/(2N)` on the dyadic block. -/
theorem log_gap_of_same_residue {c m n : ℕ} [NeZero c] {N : ℝ}
    (hN : 0 < N) (hm : m ∈ dyadicIndices N) (hn : n ∈ dyadicIndices N)
    (hmn : m ≠ n) (hres : (m : ZMod c) = (n : ZMod c)) :
    (c : ℝ) / (2 * N) ≤
      |Real.log (m : ℝ) - Real.log (n : ℝ)| := by
  have hm' := hm
  have hn' := hn
  simp only [dyadicIndices, Finset.mem_filter] at hm' hn'
  have hmod : m ≡ n [MOD c] :=
    (ZMod.natCast_eq_natCast_iff m n c).mp hres
  have hsep : c ≤ Nat.dist m n := by
    rcases le_total m n with hle | hge
    · have hlt : m < n := by omega
      have hdvd : c ∣ n - m := (Nat.modEq_iff_dvd' hle).mp hmod
      have hle' : c ≤ n - m := Nat.le_of_dvd (Nat.sub_pos_of_lt hlt) hdvd
      simpa [Nat.dist_eq_sub_of_le hle] using hle'
    · have hlt : n < m := by omega
      have hdvd : c ∣ m - n := (Nat.modEq_iff_dvd' hge).mp hmod.symm
      have hle' : c ≤ m - n := Nat.le_of_dvd (Nat.sub_pos_of_lt hlt) hdvd
      simpa [Nat.dist_eq_sub_of_le_right hge] using hle'
  have hsepReal : (c : ℝ) ≤ (Nat.dist m n : ℝ) := by exact_mod_cast hsep
  calc
    (c : ℝ) / (2 * N) ≤ (Nat.dist m n : ℝ) / (2 * N) :=
      div_le_div_of_nonneg_right hsepReal (by positivity)
    _ ≤ |Real.log (m : ℝ) - Real.log (n : ℝ)| :=
      log_gap_of_dyadic_indices hN hm hn

/-- The two modulus-one oscillatory factors in the DI Dirichlet polynomial. -/
noncomputable def fareyHybridPhase (t : ℝ) (d : (ZMod c)ˣ) (n : ℕ) : ℂ :=
  Complex.exp (Complex.I * ((t * Real.log (n : ℝ) : ℝ) : ℂ)) *
    ZMod.stdAddChar ((n : ZMod c) * (d : ZMod c))

/-- The oscillatory phase has unit modulus. -/
theorem fareyHybridPhase_norm (t : ℝ) (d : (ZMod c)ˣ) (n : ℕ) :
    ‖fareyHybridPhase (c := c) t d n‖ = 1 := by
  rw [fareyHybridPhase, norm_mul, Complex.norm_exp_I_mul_ofReal,
    GoldbachCircleToolkit.norm_stdAddChar, mul_one]

/-- The Dirichlet polynomial at `t` and a primitive residue `d mod c`:
`Σ b_n n^(it) e(nd/c)`.  The unit `d` encodes `gcd(d,c)=1`. -/
noncomputable def fareyHybridAmplitude (N : ℝ) (b : ℕ → ℂ) (t : ℝ)
    (d : (ZMod c)ˣ) : ℂ := by
  classical
  exact ∑ n ∈ dyadicIndices N,
    b n * fareyHybridPhase (c := c) t d n

/-- The same Dirichlet polynomial for an arbitrary residue `d mod c`. -/
noncomputable def completeFareyHybridAmplitude (N : ℝ) (b : ℕ → ℂ) (t : ℝ)
    (d : ZMod c) : ℂ := by
  classical
  exact ∑ n ∈ dyadicIndices N,
    b n * (Complex.exp (Complex.I * ((t * Real.log (n : ℝ) : ℝ) : ℂ)) *
      ZMod.stdAddChar ((n : ZMod c) * d))

theorem fareyHybridAmplitude_eq_complete (N : ℝ) (b : ℕ → ℂ) (t : ℝ)
    (d : (ZMod c)ˣ) :
    fareyHybridAmplitude (c := c) N b t d =
      completeFareyHybridAmplitude (c := c) N b t (d : ZMod c) := by
  simp [fareyHybridAmplitude, completeFareyHybridAmplitude, fareyHybridPhase]

theorem fareyHybridAmplitude_norm_sq_le (N : ℝ) (b : ℕ → ℂ) (t : ℝ)
    (d : (ZMod c)ˣ) :
    ‖fareyHybridAmplitude (c := c) N b t d‖ ^ 2 ≤
      (dyadicIndices N).card * dyadicCoefficientEnergy N b := by
  classical
  have hcs := MixedLargeSieve.mixed_cauchy (dyadicIndices N)
    b (fun n => fareyHybridPhase (c := c) t d n)
  have hphase : MixedLargeSieve.energy (dyadicIndices N)
      (fun n => fareyHybridPhase (c := c) t d n) = (dyadicIndices N).card := by
    unfold MixedLargeSieve.energy
    calc
      (∑ n ∈ dyadicIndices N,
          ‖fareyHybridPhase (c := c) t d n‖ ^ 2) =
          ∑ n ∈ dyadicIndices N, (1 : ℝ) := by
        apply Finset.sum_congr rfl
        intro n hn
        simp [fareyHybridPhase_norm]
      _ = (dyadicIndices N).card := by simp
  have hcoeff : MixedLargeSieve.energy (dyadicIndices N) b =
      dyadicCoefficientEnergy N b := by
    rfl
  have hsum : (∑ n ∈ dyadicIndices N,
      b n * fareyHybridPhase (c := c) t d n) =
      fareyHybridAmplitude (c := c) N b t d := by
    simp [fareyHybridAmplitude]
  rw [hsum, hcoeff, hphase] at hcs
  have hnorm : 0 ≤ ‖fareyHybridAmplitude (c := c) N b t d‖ := norm_nonneg _
  have hE : 0 ≤ dyadicCoefficientEnergy N b := dyadicCoefficientEnergy_nonneg _ _
  have hcard : 0 ≤ ((dyadicIndices N).card : ℝ) := Nat.cast_nonneg _
  nlinarith [sq_nonneg (‖fareyHybridAmplitude (c := c) N b t d‖ -
    Real.sqrt (dyadicCoefficientEnergy N b) * Real.sqrt ((dyadicIndices N).card : ℝ)),
    Real.sq_sqrt hE, Real.sq_sqrt hcard]

theorem continuous_fareyHybridPhase (d : (ZMod c)ˣ) (n : ℕ) :
    Continuous (fun t : ℝ => fareyHybridPhase (c := c) t d n) := by
  change Continuous (fun t : ℝ =>
    Complex.exp (Complex.I * ((t * Real.log (n : ℝ) : ℝ) : ℂ)) *
      ZMod.stdAddChar ((n : ZMod c) * (d : ZMod c)))
  fun_prop

/-- The energy over primitive residues appearing as a finite sub-sum. -/
noncomputable def fareyHybridIntegrand (N : ℝ) (b : ℕ → ℂ) (t : ℝ) : ℝ :=
  ∑ d : (ZMod c)ˣ, ‖fareyHybridAmplitude (c := c) N b t d‖ ^ 2

/-- The complete-residue version of the quadratic energy. -/
noncomputable def completeFareyHybridIntegrand (N : ℝ) (b : ℕ → ℂ) (t : ℝ) : ℝ :=
  ∑ d : ZMod c, ‖completeFareyHybridAmplitude (c := c) N b t d‖ ^ 2

/-- The logarithmic Dirichlet polynomial restricted to one residue class
modulo `c`. -/
noncomputable def logarithmicResiduePolynomial (N : ℝ) (b : ℕ → ℂ)
    (t : ℝ) (r : ZMod c) : ℂ := by
  classical
  exact Finset.sum
    ((dyadicIndices N).filter (fun n : ℕ => (n : ZMod c) = r))
    (fun n : ℕ =>
      b n * Complex.exp (Complex.I * ((t * Real.log (n : ℝ) : ℝ) : ℂ)))

/-- Parseval expands the full-residue hybrid energy into a sum over pairs of
frequencies that agree modulo `c`.  This is the exact algebraic reduction
behind the congruence-class decomposition in the hybrid large sieve. -/
theorem completeFareyHybridIntegrand_cast_eq (N : ℝ) (b : ℕ → ℂ) (t : ℝ) :
    (completeFareyHybridIntegrand (c := c) N b t : ℂ) =
      ∑ n ∈ dyadicIndices N, ∑ m ∈ dyadicIndices N,
        (star (b n * Complex.exp
          (Complex.I * ((t * Real.log (n : ℝ) : ℝ) : ℂ))) *
          (b m * Complex.exp
            (Complex.I * ((t * Real.log (m : ℝ) : ℝ) : ℂ)))) *
          (if (m : ZMod c) = (n : ZMod c) then
            (Fintype.card (ZMod c) : ℂ) else 0) := by
  classical
  let s := dyadicIndices N
  let a : ℕ → ℂ := fun n ↦
    b n * Complex.exp (Complex.I * ((t * Real.log (n : ℝ) : ℝ) : ℂ))
  let freq : ℕ → ZMod c := fun n ↦ (n : ZMod c)
  have hparseval := sum_normSq_addCharPolynomial_eq (c := c) s a freq
  have hcast :
      (completeFareyHybridIntegrand (c := c) N b t : ℂ) =
        ∑ d ∈ (Finset.univ : Finset (ZMod c)),
          (Complex.normSq (∑ n ∈ s,
            a n * ZMod.stdAddChar (freq n * d) : ℂ) : ℂ) := by
    unfold completeFareyHybridIntegrand
    push_cast
    apply Finset.sum_congr rfl
    intro d hd
    have hpoly : completeFareyHybridAmplitude (c := c) N b t d =
        ∑ n ∈ s, a n * ZMod.stdAddChar (freq n * d) := by
      unfold completeFareyHybridAmplitude
      apply Finset.sum_congr rfl
      intro n hn
      dsimp [a, freq, s]
      ring
    rw [hpoly]
    exact_mod_cast (Complex.normSq_eq_norm_sq
      (∑ n ∈ s, a n * ZMod.stdAddChar (freq n * d))).symm
  rw [hcast, hparseval]

/-- Additive-character Parseval is exactly the sum of the logarithmic
polynomial energies over residue classes, with the expected factor `c`. -/
theorem completeFareyHybridIntegrand_eq_residueClassEnergy (N : ℝ)
    (b : ℕ → ℂ) (t : ℝ) :
    (completeFareyHybridIntegrand (c := c) N b t : ℂ) =
      (Fintype.card (ZMod c) : ℂ) *
        ∑ r : ZMod c,
          (Complex.normSq
            (logarithmicResiduePolynomial (c := c) N b t r) : ℂ) := by
  classical
  let s := dyadicIndices N
  let g : ℕ → ℂ := fun n =>
    b n * Complex.exp (Complex.I * ((t * Real.log (n : ℝ) : ℝ) : ℂ))
  let freq : ℕ → ZMod c := fun n => (n : ZMod c)
  have hgroup := sum_normSq_fiber_eq_pairs s freq g
  have hterm (n m : ℕ) :
      (star (g n) * g m) *
          (if freq m = freq n then (Fintype.card (ZMod c) : ℂ) else 0) =
        (Fintype.card (ZMod c) : ℂ) *
          (if freq n = freq m then star (g n) * g m else 0) := by
    by_cases h : freq n = freq m
    · simp [h]
      ring
    · have h' : freq m ≠ freq n := fun hmn => h hmn.symm
      simp [h, h']
  have hfactor :
      (∑ n ∈ s, ∑ m ∈ s,
        (star (g n) * g m) *
          (if freq m = freq n then (Fintype.card (ZMod c) : ℂ) else 0)) =
        (Fintype.card (ZMod c) : ℂ) *
          (∑ n ∈ s, ∑ m ∈ s,
            if freq n = freq m then star (g n) * g m else 0) := by
    calc
      (∑ n ∈ s, ∑ m ∈ s,
          (star (g n) * g m) *
            (if freq m = freq n then (Fintype.card (ZMod c) : ℂ) else 0)) =
          ∑ n ∈ s, ∑ m ∈ s,
            (Fintype.card (ZMod c) : ℂ) *
              (if freq n = freq m then star (g n) * g m else 0) := by
        apply Finset.sum_congr rfl
        intro n hn
        apply Finset.sum_congr rfl
        intro m hm
        exact hterm n m
      _ = (Fintype.card (ZMod c) : ℂ) *
            (∑ n ∈ s, ∑ m ∈ s,
              if freq n = freq m then star (g n) * g m else 0) := by
        calc
          (∑ n ∈ s, ∑ m ∈ s,
              (Fintype.card (ZMod c) : ℂ) *
                (if freq n = freq m then star (g n) * g m else 0)) =
              ∑ n ∈ s, (Fintype.card (ZMod c) : ℂ) *
                (∑ m ∈ s, if freq n = freq m then star (g n) * g m else 0) := by
            apply Finset.sum_congr rfl
            intro n hn
            rw [← Finset.mul_sum]
          _ = _ := by rw [← Finset.mul_sum]
  rw [completeFareyHybridIntegrand_cast_eq, hfactor]
  rw [← hgroup]
  rfl

/-- The real-valued complete-residue energy is `c` times the sum of the
energies of the logarithmic polynomials in each residue class. -/
theorem completeFareyHybridIntegrand_eq_card_mul_residueClassEnergy
    (N : ℝ) (b : ℕ → ℂ) (t : ℝ) :
    completeFareyHybridIntegrand (c := c) N b t =
      (c : ℝ) * ∑ r : ZMod c,
        Complex.normSq (logarithmicResiduePolynomial (c := c) N b t r) := by
  have h := completeFareyHybridIntegrand_eq_residueClassEnergy
    (c := c) N b t
  have hre := congrArg Complex.re h
  simpa [ZMod.card] using hre

/-- A pointwise full-residue estimate for the Mellin tail. Each residue fiber
contains at most `1 + 2N/c` indices, and Parseval then gives the scale `c + 2N`. -/
theorem completeFareyHybridIntegrand_le_pointwise {N : ℝ} (hN : 0 < N)
    (b : ℕ → ℂ) (t : ℝ) :
    completeFareyHybridIntegrand (c := c) N b t ≤
      ((c : ℝ) + 2 * N) * dyadicCoefficientEnergy N b := by
  classical
  have hc : 0 < c := Nat.pos_of_ne_zero (NeZero.ne c)
  have hcR : 0 < (c : ℝ) := Nat.cast_pos.mpr hc
  let s (r : ZMod c) := (dyadicIndices N).filter (fun n : ℕ ↦ (n : ZMod c) = r)
  have hcard (r : ZMod c) : ((s r).card : ℝ) ≤ 1 + 2 * N / (c : ℝ) := by
    have hinj : Set.InjOn (fun n : ℕ ↦ n / c) (↑(s r) : Set ℕ) := by
      intro m hm n hn he
      have hmod : m % c = n % c := (ZMod.natCast_eq_natCast_iff' m n c).mp
        (((Finset.mem_filter.mp hm).2).trans ((Finset.mem_filter.mp hn).2).symm)
      change m / c = n / c at he
      calc
        m = m % c + c * (m / c) := (Nat.mod_add_div m c).symm
        _ = n % c + c * (n / c) := by rw [hmod, he]
        _ = n := Nat.mod_add_div n c
    have hsub : (s r).image (fun n : ℕ ↦ n / c) ⊆ Finset.range (⌊2 * N⌋₊ / c + 1) := by
      intro k hk
      obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hk
      have hn' := (Finset.mem_filter.mp (Finset.mem_filter.mp hn).1).1
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le
        (Nat.div_le_div_right (Finset.mem_Icc.mp hn').2))
    have himage : (s r).card = ((s r).image (fun n : ℕ ↦ n / c)).card := by
      symm
      exact Finset.card_image_iff.mpr (by
        intro m hm n hn he
        exact hinj hm hn he)
    have hnat : (s r).card ≤ ⌊2 * N⌋₊ / c + 1 := by
      rw [himage]
      simpa only [Finset.card_range] using Finset.card_le_card hsub
    calc
      _ ≤ ((⌊2 * N⌋₊ / c + 1 : ℕ) : ℝ) := by exact_mod_cast hnat
      _ ≤ 1 + (⌊2 * N⌋₊ : ℝ) / (c : ℝ) := by
        have hd : ((⌊2 * N⌋₊ / c : ℕ) : ℝ) ≤ (⌊2 * N⌋₊ : ℝ) / (c : ℝ) :=
          Nat.cast_div_le
        simpa only [Nat.cast_add, Nat.cast_one, add_comm] using add_le_add hd (le_refl (1 : ℝ))
      _ ≤ _ := by
        apply add_le_add le_rfl
        change (Nat.floor (2 * N) : ℝ) / (c : ℝ) ≤ 2 * N / (c : ℝ)
        exact div_le_div_of_nonneg_right (Nat.floor_le (by positivity)) hcR.le
  have hpoly (r : ZMod c) : Complex.normSq (logarithmicResiduePolynomial N b t r) ≤
      (1 + 2 * N / (c : ℝ)) * ∑ n ∈ s r, ‖b n‖ ^ 2 := by
    have hcs := MixedLargeSieve.mixed_cauchy (s r) b
      (fun n ↦ Complex.exp (Complex.I * ((t * Real.log (n : ℝ) : ℝ) : ℂ)))
    have hphase : MixedLargeSieve.energy (s r)
        (fun n ↦ Complex.exp (Complex.I * ((t * Real.log (n : ℝ) : ℝ) : ℂ))) =
        ((s r).card : ℝ) := by
      unfold MixedLargeSieve.energy
      calc
        _ = ∑ _n ∈ s r, (1 : ℝ) := by
          apply Finset.sum_congr rfl
          intro n _
          simp only [Complex.norm_exp_I_mul_ofReal, one_pow]
        _ = _ := by simp
    rw [hphase] at hcs
    rw [Complex.normSq_eq_norm_sq]
    change ‖logarithmicResiduePolynomial N b t r‖ ≤ _ at hcs
    unfold MixedLargeSieve.energy at hcs
    have hE : 0 ≤ ∑ n ∈ s r, ‖b n‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    calc
      _ ≤ (Real.sqrt (∑ n ∈ s r, ‖b n‖ ^ 2) * Real.sqrt ((s r).card : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hcs 2
      _ = ((s r).card : ℝ) * ∑ n ∈ s r, ‖b n‖ ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hE, Real.sq_sqrt (Nat.cast_nonneg _), mul_comm]
      _ ≤ _ := mul_le_mul_of_nonneg_right (hcard r) hE
  rw [completeFareyHybridIntegrand_eq_card_mul_residueClassEnergy]
  calc
    _ ≤ (c : ℝ) * ∑ r : ZMod c, (1 + 2 * N / (c : ℝ)) * ∑ n ∈ s r, ‖b n‖ ^ 2 :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ ↦ hpoly r) hcR.le
    _ = _ := by
      rw [← Finset.mul_sum, ← mul_assoc]
      change (c : ℝ) * (1 + 2 * N / (c : ℝ)) *
          (∑ r : ZMod c, ∑ n ∈ (dyadicIndices N).filter
            (fun n : ℕ ↦ (n : ZMod c) = r), ‖b n‖ ^ 2) = _
      have hfiber :
          (∑ r : ZMod c,
            ∑ n ∈ (dyadicIndices N).filter (fun n : ℕ ↦ (n : ZMod c) = r),
              ‖b n‖ ^ 2) = dyadicCoefficientEnergy N b := by
        unfold dyadicCoefficientEnergy
        simpa using
          (Finset.sum_fiberwise_eq_sum_filter (dyadicIndices N)
            (Finset.univ : Finset (ZMod c)) (fun n : ℕ ↦ (n : ZMod c))
            (fun n : ℕ ↦ ‖b n‖ ^ 2))
      rw [hfiber]
      field_simp [hcR.ne']

omit [NeZero c] in
/-- Each logarithmic residue polynomial is a finite sum of continuous
exponentials, hence is continuous in the real parameter. -/
theorem continuous_logarithmicResiduePolynomial (N : ℝ) (b : ℕ → ℂ)
    (r : ZMod c) :
    Continuous (fun t : ℝ => logarithmicResiduePolynomial (c := c) N b t r) := by
  classical
  unfold logarithmicResiduePolynomial
  refine continuous_finsetSum _ fun n hn => ?_
  exact continuous_const.mul (by fun_prop)

/-- The complete-residue integrand is continuous, by its finite sum of
residue-class polynomial energies. -/
theorem continuous_completeFareyHybridIntegrand (N : ℝ) (b : ℕ → ℂ) :
    Continuous (completeFareyHybridIntegrand (c := c) N b) := by
  classical
  have hcont : Continuous (fun t : ℝ =>
      (c : ℝ) * ∑ r : ZMod c,
        Complex.normSq (logarithmicResiduePolynomial (c := c) N b t r)) := by
    apply continuous_const.mul
    refine continuous_finsetSum _ fun r hr => ?_
    exact Complex.continuous_normSq.comp
      (continuous_logarithmicResiduePolynomial (c := c) N b r)
  apply hcont.congr
  intro t
  exact (completeFareyHybridIntegrand_eq_card_mul_residueClassEnergy
    (c := c) N b t).symm

theorem completeFareyHybridIntegrand_intervalIntegrable (N T : ℝ)
    (b : ℕ → ℂ) :
    IntervalIntegrable (completeFareyHybridIntegrand (c := c) N b)
      MeasureTheory.volume (-T) T :=
  (continuous_completeFareyHybridIntegrand (c := c) N b).intervalIntegrable _ _

/-- A single congruence class has logarithmic frequencies separated by
`c/(2N)`, so the Gaussian large-sieve estimate applies to it. -/
theorem logarithmicResiduePolynomial_energy_le {N T : ℝ}
    (hN : 0 < N) (hT : 0 < T) (b : ℕ → ℂ) (r : ZMod c) :
    (∫ t in -T..T,
      Complex.normSq (logarithmicResiduePolynomial (c := c) N b t r)) ≤
      Real.exp 1 * Real.sqrt (Real.pi / (1 / T ^ 2)) *
        (2 * (1 + 2 * (1 + Real.sqrt Real.pi /
          (2 * ((T / 2) * ((c : ℝ) / (2 * N))))))) *
        (∑ n ∈ (dyadicIndices N).filter
          (fun n : ℕ => (n : ZMod c) = r), ‖b n‖ ^ 2) := by
  classical
  let s := (dyadicIndices N).filter (fun n : ℕ => (n : ZMod c) = r)
  have hc : 0 < c := Nat.pos_of_ne_zero (NeZero.ne c)
  have hδ : 0 < (c : ℝ) / (2 * N) := by exact div_pos (Nat.cast_pos.mpr hc) (by positivity)
  have hsep : ∀ y ∈ s, ∀ z ∈ s, y ≠ z →
      (c : ℝ) / (2 * N) ≤
        |Real.log (y : ℝ) - Real.log (z : ℝ)| := by
    intro y hy z hz hyz
    have hy' : y ∈ dyadicIndices N := (Finset.mem_filter.mp hy).1
    have hz' : z ∈ dyadicIndices N := (Finset.mem_filter.mp hz).1
    have hyres : (y : ZMod c) = r := (Finset.mem_filter.mp hy).2
    have hzres : (z : ZMod c) = r := (Finset.mem_filter.mp hz).2
    exact log_gap_of_same_residue hN hy' hz' hyz (hyres.trans hzres.symm)
  have hpoly (t : ℝ) :
      logarithmicResiduePolynomial (c := c) N b t r =
        ∑ n ∈ s, b n * Complex.exp
          (Complex.I * ((Real.log (n : ℝ) * t : ℝ) : ℂ)) := by
    dsimp [logarithmicResiduePolynomial, s]
    apply Finset.sum_congr rfl
    intro n hn
    congr 2
    push_cast
    ring
  have hbase := intervalIntegral_phasePoly_energy_le
    s b (fun n => Real.log (n : ℝ)) hT hδ hsep
  calc
    (∫ t in -T..T,
        Complex.normSq (logarithmicResiduePolynomial (c := c) N b t r)) =
        ∫ t in -T..T, Complex.normSq
          (∑ n ∈ s, b n * Complex.exp
            (Complex.I * ((Real.log (n : ℝ) * t : ℝ) : ℂ))) := by
          apply intervalIntegral.integral_congr
          intro t ht
          exact congrArg Complex.normSq (hpoly t)
    _ ≤ _ := by simpa [s] using hbase

/-- The coefficient energies of all residue classes partition the full
dyadic coefficient energy exactly once. -/
theorem sum_logarithmicResidueCoefficientEnergy (N : ℝ) (b : ℕ → ℂ) :
    (∑ r : ZMod c,
      ∑ n ∈ (dyadicIndices N).filter
        (fun n : ℕ => (n : ZMod c) = r), ‖b n‖ ^ 2) =
      dyadicCoefficientEnergy N b := by
  classical
  unfold dyadicCoefficientEnergy
  simpa using
    (Finset.sum_fiberwise_eq_sum_filter (dyadicIndices N)
      (Finset.univ : Finset (ZMod c)) (fun n : ℕ => (n : ZMod c))
      (fun n : ℕ => ‖b n‖ ^ 2))

/-- Explicit constant supplied by the Gaussian smoothing and separated
frequency estimate for a single residue class. -/
noncomputable def gaussianHybridResidueConstant (c : ℕ) (N T : ℝ) : ℝ :=
  Real.exp 1 * Real.sqrt (Real.pi / (1 / T ^ 2)) *
    (2 * (1 + 2 * (1 + Real.sqrt Real.pi /
      (2 * ((T / 2) * ((c : ℝ) / (2 * N)))))))

/-- After multiplying by the number of residue classes, the Gaussian
constant has the expected `cT + N` scale. -/
theorem mul_gaussianHybridResidueConstant_eq {c : ℕ} [NeZero c]
    {N T : ℝ} (hN : 0 < N) (hT : 0 < T) :
    (c : ℝ) * gaussianHybridResidueConstant c N T =
      Real.exp 1 * Real.sqrt Real.pi *
        (6 * (c : ℝ) * T + 8 * Real.sqrt Real.pi * N) := by
  have hc : 0 < c := Nat.pos_of_ne_zero (NeZero.ne c)
  have hcR : 0 < (c : ℝ) := Nat.cast_pos.mpr hc
  have hsqrt : Real.sqrt (Real.pi / (1 / T ^ 2)) =
      Real.sqrt Real.pi * T := by
    have harg : Real.pi / (1 / T ^ 2) = Real.pi * T ^ 2 := by
      field_simp
    rw [harg, Real.sqrt_mul (le_of_lt Real.pi_pos), Real.sqrt_sq_eq_abs,
      abs_of_pos hT]
  have hden : 2 * ((T / 2) * ((c : ℝ) / (2 * N))) =
      (c : ℝ) * T / (2 * N) := by
    field_simp
  have hbracket :
      2 * (1 + 2 * (1 + Real.sqrt Real.pi /
          (2 * ((T / 2) * ((c : ℝ) / (2 * N)))))) =
        6 + 8 * Real.sqrt Real.pi * N / ((c : ℝ) * T) := by
    rw [hden]
    field_simp
    ring
  rw [gaussianHybridResidueConstant, hsqrt, hbracket]
  field_simp

/-- A coefficientwise form of the desired uniform `cT+N` bound. -/
theorem mul_gaussianHybridResidueConstant_le {c : ℕ} [NeZero c]
    {N T : ℝ} (hN : 0 < N) (hT : 0 < T) :
    (c : ℝ) * gaussianHybridResidueConstant c N T ≤
      (6 * Real.exp 1 * Real.sqrt Real.pi +
        8 * Real.exp 1 * Real.pi) * ((c : ℝ) * T + N) := by
  rw [mul_gaussianHybridResidueConstant_eq hN hT]
  have hsqrtpi : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi := by
    have hsq := Real.sq_sqrt (le_of_lt Real.pi_pos)
    have hnonneg := Real.sqrt_nonneg Real.pi
    nlinarith
  have hA : 0 ≤ 6 * Real.exp 1 * Real.sqrt Real.pi := by positivity
  have hB : 0 ≤ 8 * Real.exp 1 * Real.pi := by positivity
  have hx : 0 ≤ (c : ℝ) * T := mul_nonneg (Nat.cast_nonneg _) hT.le
  have hy : 0 ≤ N := hN.le
  let A : ℝ := 6 * Real.exp 1 * Real.sqrt Real.pi
  let B : ℝ := 8 * Real.exp 1 * Real.pi
  have hcross₁ : 0 ≤ A * N := mul_nonneg (by simpa [A] using hA) hy
  have hcross₂ : 0 ≤ B * ((c : ℝ) * T) :=
    mul_nonneg (by simpa [B] using hB) hx
  calc
    Real.exp 1 * Real.sqrt Real.pi *
        (6 * (c : ℝ) * T + 8 * Real.sqrt Real.pi * N) =
        Real.exp 1 * Real.sqrt Real.pi *
          (6 * ((c : ℝ) * T)) +
          Real.exp 1 * Real.sqrt Real.pi * (8 * Real.sqrt Real.pi * N) := by
            rw [mul_add]
            ring
    _ = A * ((c : ℝ) * T) + B * N := by
      have hterm : Real.exp 1 * Real.sqrt Real.pi *
          (8 * Real.sqrt Real.pi * N) = 8 * Real.exp 1 * Real.pi * N := by
        calc
          Real.exp 1 * Real.sqrt Real.pi * (8 * Real.sqrt Real.pi * N) =
              8 * Real.exp 1 * (Real.sqrt Real.pi * Real.sqrt Real.pi) * N := by ring
          _ = 8 * Real.exp 1 * Real.pi * N := by rw [hsqrtpi]
      dsimp [A, B]
      rw [hterm]
      ring
    _ ≤ (A + B) * ((c : ℝ) * T + N) := by nlinarith

theorem fareyHybridIntegrand_le_complete (N : ℝ) (b : ℕ → ℂ) (t : ℝ) :
    fareyHybridIntegrand (c := c) N b t ≤
      completeFareyHybridIntegrand (c := c) N b t := by
  classical
  let unitResidues : Finset (ZMod c) :=
    Finset.univ.image (fun d : (ZMod c)ˣ => (d : ZMod c))
  have hval : Function.Injective (fun d : (ZMod c)ˣ => (d : ZMod c)) :=
    Units.val_injective
  have hsum :
      (∑ d : (ZMod c)ˣ, ‖fareyHybridAmplitude (c := c) N b t d‖ ^ 2) =
        ∑ d ∈ unitResidues,
          ‖completeFareyHybridAmplitude (c := c) N b t d‖ ^ 2 := by
    calc
      (∑ d : (ZMod c)ˣ, ‖fareyHybridAmplitude (c := c) N b t d‖ ^ 2) =
          ∑ d : (ZMod c)ˣ,
            ‖completeFareyHybridAmplitude (c := c) N b t (d : ZMod c)‖ ^ 2 := by
        apply Finset.sum_congr rfl
        intro d hd
        rw [fareyHybridAmplitude_eq_complete]
      _ = ∑ d ∈ unitResidues,
            ‖completeFareyHybridAmplitude (c := c) N b t d‖ ^ 2 := by
        symm
        simpa [unitResidues] using
          (Finset.sum_image (s := Finset.univ)
            (g := fun d : (ZMod c)ˣ => (d : ZMod c))
            (f := fun x : ZMod c =>
              ‖completeFareyHybridAmplitude (c := c) N b t x‖ ^ 2) hval.injOn)
  rw [fareyHybridIntegrand, completeFareyHybridIntegrand, hsum]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro x hx
    exact Finset.mem_univ x
  · intro x hx hxnot
    exact sq_nonneg _

/-- The energy over unit residues, integrated over `-T ≤ t ≤ T`. -/
noncomputable def fareyHybridEnergy (N T : ℝ) (b : ℕ → ℂ) : ℝ :=
  ∫ t in -T..T, fareyHybridIntegrand (c := c) N b t

/-- The full-residue DI energy, with `d` ranging over every class modulo `c`. -/
noncomputable def completeFareyHybridEnergy (N T : ℝ) (b : ℕ → ℂ) : ℝ :=
  ∫ t in -T..T, completeFareyHybridIntegrand (c := c) N b t

theorem continuous_fareyHybridAmplitude (N : ℝ) (b : ℕ → ℂ)
    (d : (ZMod c)ˣ) :
    Continuous (fun t : ℝ => fareyHybridAmplitude (c := c) N b t d) := by
  unfold fareyHybridAmplitude
  refine continuous_finsetSum _ fun n _ => ?_
  exact continuous_const.mul (continuous_fareyHybridPhase d n)

theorem continuous_fareyHybridIntegrand (N : ℝ) (b : ℕ → ℂ) :
    Continuous (fareyHybridIntegrand (c := c) N b) := by
  unfold fareyHybridIntegrand
  refine continuous_finsetSum _ fun d _ => ?_
  exact Continuous.pow (Continuous.norm (continuous_fareyHybridAmplitude N b d)) 2

theorem fareyHybridEnergy_intervalIntegrable (N T : ℝ) (b : ℕ → ℂ) :
    IntervalIntegrable (fareyHybridIntegrand (c := c) N b) MeasureTheory.volume (-T) T :=
  (continuous_fareyHybridIntegrand (c := c) N b).intervalIntegrable _ _

theorem fareyHybridIntegrand_nonneg (N : ℝ) (b : ℕ → ℂ) (t : ℝ) :
    0 ≤ fareyHybridIntegrand (c := c) N b t := by
  unfold fareyHybridIntegrand
  exact Finset.sum_nonneg fun d hd => sq_nonneg _

/-- A finite Cauchy--Schwarz bound for the primitive-residue energy.  This
elementary bound is weaker than the DI large sieve, but supplies a verified
baseline estimate before the oscillation in `t` is exploited. -/
theorem fareyHybridIntegrand_le_card_mul_card_mul_energy {N : ℝ}
    (b : ℕ → ℂ) (t : ℝ) :
    fareyHybridIntegrand (c := c) N b t ≤
      (Fintype.card (ZMod c)ˣ : ℝ) *
        ((dyadicIndices N).card * dyadicCoefficientEnergy N b) := by
  unfold fareyHybridIntegrand
  calc
    (∑ d : (ZMod c)ˣ,
        ‖fareyHybridAmplitude (c := c) N b t d‖ ^ 2) ≤
        ∑ _d : (ZMod c)ˣ,
          ((dyadicIndices N).card * dyadicCoefficientEnergy N b) :=
      Finset.sum_le_sum fun d hd => fareyHybridAmplitude_norm_sq_le N b t d
    _ = (Fintype.card (ZMod c)ˣ : ℝ) *
          ((dyadicIndices N).card * dyadicCoefficientEnergy N b) := by
      simp [Finset.sum_const, nsmul_eq_mul]

/-- Integrating full-residue Parseval and summing the separated-frequency
bounds gives an explicit uniform hybrid large-sieve constant. -/
theorem completeFareyHybridEnergy_le_explicit_gaussian_bound {N T : ℝ}
    (hN : 0 < N) (hT : 0 < T) (b : ℕ → ℂ) :
    completeFareyHybridEnergy (c := c) N T b ≤
      (c : ℝ) * gaussianHybridResidueConstant c N T *
        dyadicCoefficientEnergy N b := by
  classical
  let residueEnergy : ℝ → ℝ := fun t =>
    ∑ r : ZMod c,
      Complex.normSq (logarithmicResiduePolynomial (c := c) N b t r)
  have hresidueIntegrable (r : ZMod c) :
      IntervalIntegrable
        (fun t : ℝ => Complex.normSq
          (logarithmicResiduePolynomial (c := c) N b t r))
        MeasureTheory.volume (-T) T :=
    (Complex.continuous_normSq.comp
      (continuous_logarithmicResiduePolynomial (c := c) N b r)).intervalIntegrable _ _
  have hcomplete_eq :
      (fun t : ℝ => completeFareyHybridIntegrand (c := c) N b t) =
        (fun t : ℝ => (c : ℝ) * residueEnergy t) := by
    funext t
    exact completeFareyHybridIntegrand_eq_card_mul_residueClassEnergy
      (c := c) N b t
  have hsum_integral :
      (∫ t in -T..T, residueEnergy t) =
        ∑ r : ZMod c,
          ∫ t in -T..T, Complex.normSq
            (logarithmicResiduePolynomial (c := c) N b t r) := by
    dsimp [residueEnergy]
    simpa using
      (intervalIntegral.integral_finsetSum
        (μ := MeasureTheory.volume) (a := -T) (b := T)
        (s := (Finset.univ : Finset (ZMod c)))
        (f := fun r t => Complex.normSq
          (logarithmicResiduePolynomial (c := c) N b t r))
        (fun r hr => hresidueIntegrable r))
  have hclass_sum_bound :
      (∑ r : ZMod c,
        ∫ t in -T..T, Complex.normSq
          (logarithmicResiduePolynomial (c := c) N b t r)) ≤
        gaussianHybridResidueConstant c N T *
          dyadicCoefficientEnergy N b := by
    calc
      (∑ r : ZMod c,
          ∫ t in -T..T, Complex.normSq
            (logarithmicResiduePolynomial (c := c) N b t r)) ≤
          ∑ r : ZMod c,
            (gaussianHybridResidueConstant c N T *
              (∑ n ∈ (dyadicIndices N).filter
                (fun n : ℕ => (n : ZMod c) = r), ‖b n‖ ^ 2)) := by
              apply Finset.sum_le_sum
              intro r hr
              exact logarithmicResiduePolynomial_energy_le hN hT b r
      _ = gaussianHybridResidueConstant c N T *
            dyadicCoefficientEnergy N b := by
          rw [← Finset.mul_sum, sum_logarithmicResidueCoefficientEnergy,
            gaussianHybridResidueConstant]
  rw [completeFareyHybridEnergy]
  calc
    (∫ t in -T..T, completeFareyHybridIntegrand (c := c) N b t) =
        (c : ℝ) *
        (∑ r : ZMod c,
          ∫ t in -T..T, Complex.normSq
            (logarithmicResiduePolynomial (c := c) N b t r)) := by
      rw [show (fun t : ℝ => completeFareyHybridIntegrand (c := c) N b t) =
        (fun t => (c : ℝ) * residueEnergy t) from hcomplete_eq]
      rw [intervalIntegral.integral_const_mul, hsum_integral]
    _ ≤ (c : ℝ) *
        (gaussianHybridResidueConstant c N T *
          dyadicCoefficientEnergy N b) :=
      mul_le_mul_of_nonneg_left hclass_sum_bound (Nat.cast_nonneg _)
    _ = (c : ℝ) * gaussianHybridResidueConstant c N T *
          dyadicCoefficientEnergy N b := by ring

/-- The primitive-residue energy is bounded by the complete-residue estimate.
The full-residue estimate is the form of (5.1) used in DI. -/
theorem fareyHybridEnergy_le_explicit_gaussian_bound {N T : ℝ}
    (hN : 0 < N) (hT : 0 < T) (b : ℕ → ℂ) :
    fareyHybridEnergy (c := c) N T b ≤
      (c : ℝ) * gaussianHybridResidueConstant c N T *
        dyadicCoefficientEnergy N b := by
  rw [fareyHybridEnergy]
  calc
    (∫ t in -T..T, fareyHybridIntegrand (c := c) N b t) ≤
        ∫ t in -T..T, completeFareyHybridIntegrand (c := c) N b t := by
      apply intervalIntegral.integral_mono_on (by linarith)
        (fareyHybridEnergy_intervalIntegrable (c := c) N T b)
        (completeFareyHybridIntegrand_intervalIntegrable (c := c) N T b)
      intro t ht
      exact fareyHybridIntegrand_le_complete (c := c) N b t
    _ = completeFareyHybridEnergy (c := c) N T b := rfl
    _ ≤ (c : ℝ) * gaussianHybridResidueConstant c N T *
          dyadicCoefficientEnergy N b :=
      completeFareyHybridEnergy_le_explicit_gaussian_bound hN hT b


theorem fareyHybridEnergy_nonneg {N T : ℝ} (b : ℕ → ℂ) (hT : 0 ≤ T) :
    0 ≤ fareyHybridEnergy (c := c) N T b := by
  rw [fareyHybridEnergy]
  apply intervalIntegral.integral_nonneg (by linarith)
  intro t ht
  exact fareyHybridIntegrand_nonneg (c := c) N b t

/-- An elementary integrated bound obtained without cancellation in `t`. -/
theorem fareyHybridEnergy_trivial_bound {N T : ℝ} (hT : 0 ≤ T)
    (b : ℕ → ℂ) :
    fareyHybridEnergy (c := c) N T b ≤
      (2 * T) * (Fintype.card (ZMod c)ˣ : ℝ) *
        (dyadicIndices N).card * dyadicCoefficientEnergy N b := by
  let K : ℝ := (Fintype.card (ZMod c)ˣ : ℝ) *
    ((dyadicIndices N).card * dyadicCoefficientEnergy N b)
  have hK : 0 ≤ K := by
    dsimp [K]
    exact mul_nonneg (Nat.cast_nonneg _)
      (mul_nonneg (Nat.cast_nonneg _) (dyadicCoefficientEnergy_nonneg _ _))
  rw [fareyHybridEnergy]
  calc
    (∫ t in -T..T, fareyHybridIntegrand (c := c) N b t) ≤
        ∫ _t in -T..T, K := by
      apply intervalIntegral.integral_mono_on (by linarith)
        (fareyHybridEnergy_intervalIntegrable (c := c) N T b)
        (intervalIntegrable_const (μ := MeasureTheory.volume) (a := -T) (b := T) :
          IntervalIntegrable (fun _ : ℝ => K) MeasureTheory.volume (-T) T)
      intro t ht
      simpa [K] using
        (fareyHybridIntegrand_le_card_mul_card_mul_energy (c := c) (N := N) b t)
    _ = (2 * T) *
          (Fintype.card (ZMod c)ˣ : ℝ) *
            (dyadicIndices N).card * dyadicCoefficientEnergy N b := by
      simp [K, intervalIntegral.integral_const]
      ring

end

/-- The full-residue uniform `≪ (cT+N) ‖b_N‖²` assertion from equation
(5.1). The constant is uniform in `c`, `N`, `T`, and the coefficient sequence. -/
def fareyHybridLargeSieveStatement : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (c : ℕ) [NeZero c] {N T : ℝ},
      0 < c → 0 < N → 0 < T → ∀ b : ℕ → ℂ,
        completeFareyHybridEnergy (c := c) N T b ≤
          C * ((c : ℝ) * T + N) * dyadicCoefficientEnergy N b

/-- The uniform hybrid large-sieve estimate follows from the verified
Gaussian smoothing bound, residue-class Parseval, and logarithmic separation.
The explicit constant is `6 e √π + 8 e π`. -/
theorem fareyHybridLargeSieveStatement_proved :
    fareyHybridLargeSieveStatement := by
  let C : ℝ := 6 * Real.exp 1 * Real.sqrt Real.pi +
    8 * Real.exp 1 * Real.pi
  have hC : 0 < C := by
    dsimp [C]
    positivity
  refine ⟨C, hC, ?_⟩
  intro c _ N T hc hN hT b
  have henergy := completeFareyHybridEnergy_le_explicit_gaussian_bound
    (c := c) hN hT b
  have hconstant := mul_gaussianHybridResidueConstant_le
    (c := c) hN hT
  have hcoeff := dyadicCoefficientEnergy_nonneg N b
  calc
    completeFareyHybridEnergy (c := c) N T b ≤
        (c : ℝ) * gaussianHybridResidueConstant c N T *
          dyadicCoefficientEnergy N b := henergy
    _ ≤ C * ((c : ℝ) * T + N) * dyadicCoefficientEnergy N b := by
      have hmul := mul_le_mul_of_nonneg_right hconstant hcoeff
      dsimp [C]
      nlinarith [hmul]

end DIHybridLargeSieve
end GoldbachCircleToolkit
