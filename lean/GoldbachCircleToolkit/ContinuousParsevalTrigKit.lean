/-
Copyright (c) 2026 waw129420-tech. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

L1 General Pure-Mathlib Harmonic Analysis Toolkit:
Additive Characters `e(x) = exp(2πix)`, Unit-Interval Orthogonality on Arbitrary `[a, a+1]`,
Continuous Plancherel and Parseval Identities for Arbitrary Finite `Finset ℤ` / `Finset ℕ` /
Injective-Frequency `Finset ι` Exponential Sums, Fourier Coefficient Extraction, and
Sub-Interval `L²` Upper Bounds.

Distilled and generalized from the #1 community high-frequency cluster (`37` independent
occurrences across `CGandGameEngineLearner/goldbach-proofs`, Apache-2.0, including
`Conjectures/**` (commit `f2566a035f7d8d52d5a12e28e66f966e8c425e52`)), placed in
`GoldbachCircleToolkit.ContinuousParseval` with zero external axioms.
-/
import Mathlib
import GoldbachCircleToolkit.FareySobolevKit

open Complex Set MeasureTheory intervalIntegral
open scoped BigOperators Interval

namespace GoldbachCircleToolkit.ContinuousParseval

/-! ### Section 1: Additive Character `e(x) = exp(2πix)` -/

/-- The standard analytic number theory additive character `e(x) = exp(2πix)`. -/
noncomputable def eChar (x : ℝ) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (x : ℂ))

/-- **Bridge to `GoldbachCircleToolkit.phase` (`FareySobolevKit`)**:
`eChar` is definitionally the same additive character as `GoldbachCircleToolkit.phase`. -/
theorem eChar_eq_phase : eChar = GoldbachCircleToolkit.phase := by
  funext x
  unfold eChar GoldbachCircleToolkit.phase
  congr 1
  push_cast
  ring

lemma eChar_zero : eChar 0 = 1 := by
  simp [eChar]

lemma eChar_add (x y : ℝ) : eChar (x + y) = eChar x * eChar y := by
  simp only [eChar, Complex.ofReal_add, ← Complex.exp_add]
  congr 1
  ring

lemma eChar_neg (x : ℝ) : eChar (-x) = (eChar x)⁻¹ := by
  simp only [eChar, Complex.ofReal_neg, ← Complex.exp_neg]
  congr 1
  ring

lemma eChar_int (k : ℤ) : eChar (k : ℝ) = 1 := by
  unfold eChar
  have h : 2 * (Real.pi : ℂ) * Complex.I * ((k : ℝ) : ℂ) = (k : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast; ring
  rw [h]
  exact Complex.exp_int_mul_two_pi_mul_I k

lemma conj_eChar (x : ℝ) : starRingEnd ℂ (eChar x) = eChar (-x) := by
  simp only [eChar, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I,
    map_ofNat, Complex.ofReal_neg]
  congr 1
  ring

lemma norm_eChar (x : ℝ) : ‖eChar x‖ = 1 := by
  unfold eChar
  rw [Complex.norm_exp]
  have hre : (2 * (Real.pi : ℂ) * Complex.I * (x : ℂ)).re = 0 := by
    have : 2 * (Real.pi : ℂ) * Complex.I * (x : ℂ) = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [this, Complex.mul_I_re, Complex.ofReal_im, neg_zero]
  rw [hre, Real.exp_zero]

lemma continuous_eChar : Continuous eChar := by
  unfold eChar
  fun_prop

lemma eChar_mul_conj (x y : ℝ) : eChar x * starRingEnd ℂ (eChar y) = eChar (x - y) := by
  rw [conj_eChar, ← eChar_add, sub_eq_add_neg]

/-! ### Section 2: Continuous Orthogonality on Any Unit Interval `[a, a + 1]` -/

/-- Continuous orthogonality of `t ↦ e(kt)` on any unit-length interval `[a, a + 1]`. -/
theorem integral_eChar_int_shift (a : ℝ) (k : ℤ) :
    (∫ t : ℝ in a..(a + 1), eChar ((k : ℝ) * t)) = if k = 0 then 1 else 0 := by
  by_cases hk : k = 0
  · subst hk
    simp [eChar_zero]
  · simp only [hk, ↓reduceIte]
    set c : ℂ := 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ)
    have hc_ne : c ≠ 0 := by
      have hkC : (k : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hk
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hpi) Complex.I_ne_zero) hkC
    have hderiv : ∀ t ∈ Set.uIcc a (a + 1),
        HasDerivAt (fun s : ℝ => Complex.exp (c * (s : ℂ)) / c) (eChar ((k : ℝ) * t)) t := by
      intro t _
      have ht : HasDerivAt (fun s : ℝ => (s : ℂ)) (1 : ℂ) t := by
        have hf : (Complex.ofRealCLM : ℝ → ℂ) = (fun s : ℝ => (s : ℂ)) := rfl
        simpa only [hf, Complex.ofRealCLM_apply, Complex.ofReal_one] using
          (Complex.ofRealCLM.hasDerivAt (x := t))
      have hlin : HasDerivAt (fun s : ℝ => c * (s : ℂ)) c t := by
        simpa [mul_one] using ht.const_mul c
      have hexp : HasDerivAt (fun s : ℝ => Complex.exp (c * (s : ℂ)))
          (Complex.exp (c * (t : ℂ)) * c) t := hlin.cexp
      have hdiv : HasDerivAt (fun s : ℝ => Complex.exp (c * (s : ℂ)) / c)
          (Complex.exp (c * (t : ℂ)) * c / c) t := hexp.div_const c
      have hval : Complex.exp (c * (t : ℂ)) * c / c = eChar ((k : ℝ) * t) := by
        rw [mul_div_cancel_right₀ _ hc_ne]
        unfold eChar
        congr 1
        simp only [c, Complex.ofReal_mul, Complex.ofReal_intCast]
        ring
      rwa [hval] at hdiv
    have hint : IntervalIntegrable (fun t : ℝ => eChar ((k : ℝ) * t)) volume a (a + 1) :=
      (continuous_eChar.comp (continuous_const.mul continuous_id)).intervalIntegrable a (a + 1)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have hper : Complex.exp (c * ((a + 1 : ℝ) : ℂ)) = Complex.exp (c * (a : ℂ)) := by
      have hsplit : c * ((a + 1 : ℝ) : ℂ) = c * (a : ℂ) + (k : ℂ) * (2 * Real.pi * Complex.I) := by
        simp only [c, Complex.ofReal_add, Complex.ofReal_one]
        ring
      rw [hsplit, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I k, mul_one]
    rw [hper, sub_self]

/-- Continuous orthogonality of `t ↦ e(kt)` on `[0, 1]`. -/
theorem integral_eChar_int_unit (k : ℤ) :
    (∫ t : ℝ in (0 : ℝ)..1, eChar ((k : ℝ) * t)) = if k = 0 then 1 else 0 := by
  simpa using integral_eChar_int_shift 0 k

/-- Cross-orthogonality of `e(mt) * conj(e(nt))` on `[a, a + 1]`. -/
theorem integral_eChar_mul_conj_shift (a : ℝ) (m n : ℤ) :
    (∫ t : ℝ in a..(a + 1), eChar ((m : ℝ) * t) * starRingEnd ℂ (eChar ((n : ℝ) * t))) =
      if m = n then 1 else 0 := by
  have heq : (fun t : ℝ => eChar ((m : ℝ) * t) * starRingEnd ℂ (eChar ((n : ℝ) * t))) =
      fun t : ℝ => eChar (((m - n : ℤ) : ℝ) * t) := by
    ext t
    rw [eChar_mul_conj]
    congr 1
    push_cast
    ring
  rw [heq, integral_eChar_int_shift a (m - n)]
  simp [sub_eq_zero]

/-! ### Section 3: Trigonometric Polynomials, Plancherel, and Parseval Identities -/

/-- Finite trigonometric polynomial `∑ k ∈ I, w k * e(kt)` over an arbitrary finite integer
frequency set `I : Finset ℤ` with complex weights `w : ℤ → ℂ`. -/
noncomputable def trigPoly (I : Finset ℤ) (w : ℤ → ℂ) (t : ℝ) : ℂ :=
  ∑ k ∈ I, w k * eChar ((k : ℝ) * t)

lemma continuous_trigPoly (I : Finset ℤ) (w : ℤ → ℂ) : Continuous (trigPoly I w) := by
  unfold trigPoly
  classical
  induction I using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (continuous_const.mul (continuous_eChar.comp (continuous_const.mul continuous_id))).add ih

private lemma intervalIntegrable_sum_int {a b : ℝ} (s : Finset ℤ) (f : ℤ → ℝ → ℂ)
    (hf : ∀ k ∈ s, IntervalIntegrable (f k) volume a b) :
    IntervalIntegrable (fun t : ℝ => ∑ k ∈ s, f k t) volume a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    simp_rw [Finset.sum_insert hx]
    exact (hf x (Finset.mem_insert_self x s)).add (ih fun k hk => hf k (Finset.mem_insert_of_mem hk))

private lemma intervalIntegral_sum_int {a b : ℝ} (s : Finset ℤ) (f : ℤ → ℝ → ℂ)
    (hf : ∀ k ∈ s, IntervalIntegrable (f k) volume a b) :
    (∫ t : ℝ in a..b, ∑ k ∈ s, f k t) = ∑ k ∈ s, ∫ t : ℝ in a..b, f k t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    simp_rw [Finset.sum_insert hx]
    rw [intervalIntegral.integral_add (hf x (Finset.mem_insert_self x s))
      (intervalIntegrable_sum_int s f fun k hk => hf k (Finset.mem_insert_of_mem hk)),
      ih (fun k hk => hf k (Finset.mem_insert_of_mem hk))]

/-- **Continuous Plancherel Identity on `[a, a + 1]`**:
For any finite integer frequency sets `I, J : Finset ℤ`, complex weights `w, v : ℤ → ℂ`,
and shift `a : ℝ`,
`∫ t in a..(a + 1), trigPoly I w t * conj(trigPoly J v t) = ∑ k ∈ I ∩ J, w k * conj(v k)`. -/
theorem continuous_plancherel_int_shift (a : ℝ) (I J : Finset ℤ) (w v : ℤ → ℂ) :
    (∫ t : ℝ in a..(a + 1), trigPoly I w t * starRingEnd ℂ (trigPoly J v t)) =
      ∑ k ∈ I ∩ J, w k * starRingEnd ℂ (v k) := by
  have hexpand : ∀ t : ℝ,
      trigPoly I w t * starRingEnd ℂ (trigPoly J v t) =
      ∑ k ∈ I, ∑ l ∈ J,
        (w k * starRingEnd ℂ (v l)) * (eChar ((k : ℝ) * t) * starRingEnd ℂ (eChar ((l : ℝ) * t))) := by
    intro t
    unfold trigPoly
    rw [map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_mul]
    ring
  simp_rw [hexpand]
  have hint_inner : ∀ k l : ℤ, IntervalIntegrable
      (fun t : ℝ => (w k * starRingEnd ℂ (v l)) *
        (eChar ((k : ℝ) * t) * starRingEnd ℂ (eChar ((l : ℝ) * t)))) volume a (a + 1) := by
    intro k l
    refine Continuous.intervalIntegrable ?_ a (a + 1)
    exact continuous_const.mul
      ((continuous_eChar.comp (continuous_const.mul continuous_id)).mul
        (Complex.continuous_conj.comp (continuous_eChar.comp (continuous_const.mul continuous_id))))
  rw [intervalIntegral_sum_int I (fun k t => ∑ l ∈ J,
    (w k * starRingEnd ℂ (v l)) * (eChar ((k : ℝ) * t) * starRingEnd ℂ (eChar ((l : ℝ) * t))))
    (fun k _ => intervalIntegrable_sum_int J (fun l t => (w k * starRingEnd ℂ (v l)) * (eChar ((k : ℝ) * t) * starRingEnd ℂ (eChar ((l : ℝ) * t)))) fun l _ => hint_inner k l)]
  have hterm : ∀ k ∈ I,
      (∫ t : ℝ in a..(a + 1), ∑ l ∈ J,
        (w k * starRingEnd ℂ (v l)) * (eChar ((k : ℝ) * t) * starRingEnd ℂ (eChar ((l : ℝ) * t)))) =
      if k ∈ J then w k * starRingEnd ℂ (v k) else 0 := by
    intro k _
    rw [intervalIntegral_sum_int J (fun l t =>
      (w k * starRingEnd ℂ (v l)) * (eChar ((k : ℝ) * t) * starRingEnd ℂ (eChar ((l : ℝ) * t))))
      (fun l _ => hint_inner k l)]
    have hinner : ∀ l ∈ J,
        (∫ t : ℝ in a..(a + 1),
          (w k * starRingEnd ℂ (v l)) * (eChar ((k : ℝ) * t) * starRingEnd ℂ (eChar ((l : ℝ) * t)))) =
        if k = l then w k * starRingEnd ℂ (v l) else 0 := by
      intro l _
      rw [intervalIntegral.integral_const_mul, integral_eChar_mul_conj_shift]
      split_ifs <;> simp
    rw [Finset.sum_congr rfl hinner]
    by_cases hkJ : k ∈ J
    · simp only [hkJ, ↓reduceIte]
      rw [Finset.sum_eq_single k]
      · simp
      · intro l _ hlk; simp [Ne.symm hlk]
      · intro hk; exact absurd hkJ hk
    · simp only [hkJ, ↓reduceIte]
      refine Finset.sum_eq_zero fun l hl => ?_
      have hne : k ≠ l := fun h => hkJ (h ▸ hl)
      simp [hne]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
  congr 1

/-- **Continuous Parseval Identity on `[a, a + 1]` for `Finset ℤ`**:
`∫ t in a..(a + 1), ‖∑ k ∈ I, w k * e(kt)‖² = ∑ k ∈ I, ‖w k‖²`. -/
theorem continuous_parseval_int_shift (a : ℝ) (I : Finset ℤ) (w : ℤ → ℂ) :
    (∫ t : ℝ in a..(a + 1), ‖trigPoly I w t‖ ^ 2) = ∑ k ∈ I, ‖w k‖ ^ 2 := by
  have hcast : ((∫ t : ℝ in a..(a + 1), ‖trigPoly I w t‖ ^ 2 : ℝ) : ℂ) =
      ((∑ k ∈ I, ‖w k‖ ^ 2 : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_ofReal]
    have hsq : ∀ t : ℝ, ((‖trigPoly I w t‖ ^ 2 : ℝ) : ℂ) =
        trigPoly I w t * starRingEnd ℂ (trigPoly I w t) := by
      intro t
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    simp_rw [hsq]
    rw [continuous_plancherel_int_shift a I I w w, Finset.inter_self, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  exact Complex.ofReal_injective hcast

/-- **Continuous Parseval Identity on `[0, 1]` for `Finset ℤ`**:
`∫ t in (0 : ℝ)..1, ‖∑ k ∈ I, w k * e(kt)‖² = ∑ k ∈ I, ‖w k‖²`. -/
theorem continuous_parseval_int (I : Finset ℤ) (w : ℤ → ℂ) :
    (∫ t : ℝ in (0 : ℝ)..1, ‖∑ k ∈ I, w k * eChar ((k : ℝ) * t)‖ ^ 2) = ∑ k ∈ I, ‖w k‖ ^ 2 := by
  simpa [trigPoly] using continuous_parseval_int_shift 0 I w

/-- **Continuous Parseval Identity on `[0, 1]` for `Finset ℕ`**:
`∫ t in (0 : ℝ)..1, ‖∑ n ∈ I, w n * e(nt)‖² = ∑ n ∈ I, ‖w n‖²`. -/
theorem continuous_parseval_nat (I : Finset ℕ) (w : ℕ → ℂ) :
    (∫ t : ℝ in (0 : ℝ)..1, ‖∑ n ∈ I, w n * eChar ((n : ℝ) * t)‖ ^ 2) = ∑ n ∈ I, ‖w n‖ ^ 2 := by
  classical
  let J : Finset ℤ := I.image (fun n : ℕ => (n : ℤ))
  let wZ : ℤ → ℂ := fun k => if 0 ≤ k then w k.toNat else 0
  have hinj : Set.InjOn (fun n : ℕ => (n : ℤ)) I := fun _ _ _ _ h => Int.ofNat.inj h
  have hsum_eq : ∀ t : ℝ,
      (∑ n ∈ I, w n * eChar ((n : ℝ) * t)) = trigPoly J wZ t := by
    intro t
    unfold trigPoly
    change (∑ n ∈ I, w n * eChar ((n : ℝ) * t)) = ∑ k ∈ I.image (fun n : ℕ => (n : ℤ)), wZ k * eChar ((k : ℝ) * t)
    rw [Finset.sum_image hinj]
    refine Finset.sum_congr rfl fun n _ => ?_
    have hnn : (0 : ℤ) ≤ (n : ℤ) := Int.natCast_nonneg n
    simp [wZ, hnn]
  simp_rw [hsum_eq]
  have h01 := continuous_parseval_int_shift 0 J wZ
  simp only [zero_add] at h01
  rw [h01]
  change (∑ k ∈ I.image (fun n : ℕ => (n : ℤ)), ‖wZ k‖ ^ 2) = ∑ n ∈ I, ‖w n‖ ^ 2
  rw [Finset.sum_image hinj]
  refine Finset.sum_congr rfl fun n _ => ?_
  have hnn : (0 : ℤ) ≤ (n : ℤ) := Int.natCast_nonneg n
  simp [wZ, hnn]

/-- **General Continuous Parseval Identity for Any Finite Index Type with Injective Frequencies**:
If `freq : ι → ℤ` is injective on `s : Finset ι`, then for any `w : ι → ℂ` and `a : ℝ`,
`∫ t in a..(a + 1), ‖∑ i ∈ s, w i * e(freq i * t)‖² = ∑ i ∈ s, ‖w i‖²`. -/
theorem continuous_parseval_general {ι : Type*} (a : ℝ) (s : Finset ι)
    (freq : ι → ℤ) (hinj : Set.InjOn freq s) (w : ι → ℂ) :
    (∫ t : ℝ in a..(a + 1), ‖∑ i ∈ s, w i * eChar ((freq i : ℝ) * t)‖ ^ 2) =
      ∑ i ∈ s, ‖w i‖ ^ 2 := by
  classical
  let J : Finset ℤ := s.image freq
  let wZ : ℤ → ℂ := fun k =>
    if h : ∃ i ∈ s, freq i = k then w (Classical.choose h) else 0
  have hwZ_eq : ∀ i ∈ s, wZ (freq i) = w i := by
    intro i hi
    have hex : ∃ j ∈ s, freq j = freq i := ⟨i, hi, rfl⟩
    simp only [wZ, hex, ↓reduceDIte]
    have hchoose := Classical.choose_spec hex
    rw [hinj hchoose.1 hi hchoose.2]
  have hsum_eq : ∀ t : ℝ,
      (∑ i ∈ s, w i * eChar ((freq i : ℝ) * t)) = trigPoly J wZ t := by
    intro t
    unfold trigPoly
    rw [Finset.sum_image hinj]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [hwZ_eq i hi]
  simp_rw [hsum_eq]
  rw [continuous_parseval_int_shift a J wZ, Finset.sum_image hinj]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [hwZ_eq i hi]

/-! ### Section 4: Fourier Coefficient Extraction and Sub-Interval `L²` Upper Bounds -/

/-- Exact Fourier coefficient extraction on `[a, a + 1]`:
`∫ t in a..(a + 1), trigPoly I w t * e(-mt) = if m ∈ I then w m else 0`. -/
theorem fourier_coeff_trigPoly_shift (a : ℝ) (I : Finset ℤ) (w : ℤ → ℂ) (m : ℤ) :
    (∫ t : ℝ in a..(a + 1), trigPoly I w t * eChar (-(m : ℝ) * t)) =
      if m ∈ I then w m else 0 := by
  have hconj : ∀ t : ℝ, eChar (-(m : ℝ) * t) = starRingEnd ℂ (trigPoly {m} (fun _ => 1) t) := by
    intro t
    simp only [trigPoly, Finset.sum_singleton, one_mul, conj_eChar]
    congr 1
    ring
  simp_rw [hconj]
  rw [continuous_plancherel_int_shift a I {m} w (fun _ => 1)]
  by_cases hm : m ∈ I
  · have hinter : I ∩ {m} = {m} := by
      ext k; simp only [Finset.mem_inter, Finset.mem_singleton]
      exact ⟨fun h => h.2, fun h => ⟨h ▸ hm, h⟩⟩
    simp only [hm, ↓reduceIte, hinter, Finset.sum_singleton, map_one, mul_one]
  · have hinter : I ∩ {m} = ∅ := by
      ext k; simp only [Finset.mem_inter, Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]
      intro hk hkm; exact hm (hkm ▸ hk)
    simp only [hm, ↓reduceIte, hinter, Finset.sum_empty]

/-- **Sub-Interval `L²` Parseval Upper Bound** (for major-arc / minor-arc integrals):
For any sub-interval `[c, d] ⊆ [a, a + 1]`,
`∫ t in c..d, ‖trigPoly I w t‖² ≤ ∑ k ∈ I, ‖w k‖²`. -/
theorem continuous_parseval_subinterval_le (a c d : ℝ) (hac : a ≤ c)
    (hda : d ≤ a + 1) (I : Finset ℤ) (w : ℤ → ℂ) :
    (∫ t : ℝ in c..d, ‖trigPoly I w t‖ ^ 2) ≤ ∑ k ∈ I, ‖w k‖ ^ 2 := by
  have hcont : Continuous (fun t : ℝ => ‖trigPoly I w t‖ ^ 2) :=
    ((continuous_trigPoly I w).norm).pow 2
  have hnonneg : ∀ t : ℝ, 0 ≤ ‖trigPoly I w t‖ ^ 2 := fun t => sq_nonneg _
  have h1 : 0 ≤ ∫ t : ℝ in a..c, ‖trigPoly I w t‖ ^ 2 :=
    intervalIntegral.integral_nonneg hac (fun t _ => hnonneg t)
  have h2 : 0 ≤ ∫ t : ℝ in d..(a + 1), ‖trigPoly I w t‖ ^ 2 :=
    intervalIntegral.integral_nonneg hda (fun t _ => hnonneg t)
  have hsplit1 : (∫ t : ℝ in a..c, ‖trigPoly I w t‖ ^ 2) +
      (∫ t : ℝ in c..d, ‖trigPoly I w t‖ ^ 2) =
      ∫ t : ℝ in a..d, ‖trigPoly I w t‖ ^ 2 :=
    intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable a c) (hcont.intervalIntegrable c d)
  have hsplit2 : (∫ t : ℝ in a..d, ‖trigPoly I w t‖ ^ 2) +
      (∫ t : ℝ in d..(a + 1), ‖trigPoly I w t‖ ^ 2) =
      ∫ t : ℝ in a..(a + 1), ‖trigPoly I w t‖ ^ 2 :=
    intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable a d) (hcont.intervalIntegrable d (a + 1))
  have htot := continuous_parseval_int_shift a I w
  linarith


/-- **Corollary recovering `GoldbachCircleToolkit.trigPoly_parseval` (`FareySobolevKit`)**:
Specializing `continuous_parseval_nat` to `I = Finset.range N` at `a = 0` recovers
`FareySobolevKit.trigPoly_parseval`. -/
theorem trigPoly_parseval_of_continuous (N : ℕ) (a : ℕ → ℂ) :
    (∫ t : ℝ in (0 : ℝ)..1, ‖GoldbachCircleToolkit.poly N a t‖ ^ 2) =
      ∑ k ∈ Finset.range N, ‖a k‖ ^ 2 := by
  have hpoly : ∀ t : ℝ, GoldbachCircleToolkit.poly N a t =
      ∑ k ∈ Finset.range N, a k * eChar ((k : ℝ) * t) := by
    intro t
    unfold GoldbachCircleToolkit.poly
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← eChar_eq_phase]
  simp_rw [hpoly]
  simpa using continuous_parseval_nat (Finset.range N) a

end GoldbachCircleToolkit.ContinuousParseval
