/-
Copyright (c) 2026 Goldbach Proofs Third-Party Resources Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Portions adapted from OpenAI's openai/math, lean/OAI/NumberTheory/PrimeGaps (modules
`DirichletGrowth` and `MellinSmoothing`, revision f5702854040e97fa7675c21ba37a9608f5f92dd3),
Apache License 2.0. This file is a modified version: selected declarations, reorganized,
renamed and generalized, not a copy of the upstream files. The list of changes is in
docs/attribution.d/RegularizedLSeriesMellinKit.md.

L1/L2 pure-Mathlib toolkit: regularized continuation of Dirichlet series past `Re s = 1`,
Mellin tail integrals and the Riesz-mean inverse Mellin formula.

Relation to `DirichletSeriesAbelTailKit` (issue #175 candidate B, PR #184): that kit covers
the basic Abel identity and partial-sum bounds. This kit is the complementary part. The
Abel identity is kept here in a real-cutoff form (`weighted_cpow_sum_abel_real`) because
the continuation and cutoff bounds are built on it. Separate namespace, so the two kits coexist.

What this module does:
* complex-exponent Abel summation for weighted Dirichlet polynomials, for every `s : ℂ`,
  every coefficient sequence and every real cutoff `x ≥ 1`;
* an explicit bound for `‖∑_{n ≤ N} f(n) n^{-s}‖` when `‖f n‖ ≤ C` and `1 - ε ≤ Re s`;
* the Mellin-type tail integral `∫_{u}^{∞} A(t) t^{-s-1} dt` of a bounded remainder:
  integrability, norm bound, Mellin form and holomorphy in `Re s > 0`;
* bounds for sums of periodic mean-zero sequences and of nonprincipal Dirichlet characters;
* the regularized continuation `c + s ∫_1^∞ R(t) t^{-s-1} dt` of a Dirichlet series whose
  summatory function is `c t + R(t)` with `R` bounded: agreement with `LSeries f s - c/(s-1)`,
  cutoff identity, explicit cutoff bound and small-power growth bounds for it and its derivative;
* the Riesz-mean inverse Mellin formula
  `mellinInv σ (LSeries a s / (s (s+1))) (1/x) = ∑_{n ≤ x} a n (1 - n/x)` together with the
  integrability and summability facts behind it.

Main theorems (namespace `GoldbachCircleToolkit.RegularizedLSeriesMellin`):
`weighted_cpow_sum_abel_real`, `weighted_cpow_sum_abel`, `norm_weighted_cpow_sum_le`,
`cpowTailIntegral_integrableOn`, `norm_cpowTailIntegral_le`, `cpowTailIntegral_eq_mellin`,
`cpowTailIntegral_differentiableAt`, `norm_sum_range_le_of_periodic`,
`norm_dirichletCharacter_sum_Icc_le`, `regularizedLSeries_eq_LSeries_sub`,
`regularizedLSeries_eq_cutoff`, `norm_regularizedLSeries_le_cutoff`,
`norm_regularizedLSeries_le_small_power`, `norm_deriv_regularizedLSeries_le_small_power`,
`rieszInverseIntegrand_integrable_summable`, `mellinInv_LSeries_div_riesz`,
`mellinInv_LSeries_eq_rieszMeanSum`.

Attribution: ported from openai/math (namespace `OAI.LargePrimeGaps`, source modules
`DirichletGrowth` and `MellinSmoothing`, Apache-2.0) as vendored in
`CGandGameEngineLearner/goldbach-proofs`, file
`lean/Conjectures/Cuts/Task99e80d58f6e0903252cdff36.lean`. Reorganized, renamed and
generalized by the goldbach-grh-circle-toolkit contributors (issue #175 follow-up): Abel summation for
all `s` without the `f 0 = 0` side condition and with a real cutoff, coefficient bound `C`
instead of `1`, redundant hypotheses removed, periodic bound for any seminormed group, and
character bound `q` instead of `q + 1`.
-/
import Mathlib

open Complex Set Filter MeasureTheory Asymptotics Topology

namespace GoldbachCircleToolkit.RegularizedLSeriesMellin

/-! ### Abel summation with complex exponents -/

section Abel

/-- Summing a sequence with its zeroth term replaced by `0` over `Icc 0 m` is the same as
summing the original sequence over `Icc 1 m`. -/
theorem sum_Icc_zero_ite_eq_sum_Icc_one {M : Type*} [AddCommMonoid M] (f : ℕ → M) (m : ℕ) :
    ∑ k ∈ Finset.Icc 0 m, (if k = 0 then 0 else f k) = ∑ k ∈ Finset.Icc 1 m, f k := by
  rw [← Finset.insert_Icc_add_one_left_eq_Icc (Nat.zero_le m), Finset.sum_insert (by simp)]
  simp only [↓reduceIte, zero_add]
  exact Finset.sum_congr rfl fun k hk => by
    have hk0 : k ≠ 0 := by have := (Finset.mem_Icc.mp hk).1; omega
    simp [hk0]

/-- Derivative of `t ↦ t ^ (-s)` at any real `t ≠ 0`, valid for every complex `s`. -/
theorem hasDerivAt_ofReal_cpow_neg {t : ℝ} (ht : t ≠ 0) (s : ℂ) :
    HasDerivAt (fun x : ℝ => (x : ℂ) ^ (-s)) (-s * (t : ℂ) ^ (-(s + 1))) t := by
  rcases eq_or_ne s 0 with rfl | hs
  · simpa using hasDerivAt_const t (1 : ℂ)
  · rw [show -(s + 1) = -s - 1 by ring]
    exact hasDerivAt_ofReal_cpow_const ht (neg_ne_zero.mpr hs)

/-- **Abel summation with a real cutoff.** For every coefficient sequence `f`, every `s : ℂ`
and every `x ≥ 1`,
`∑_{n ≤ x} f(n) n^{-s} = F(x) x^{-s} + s ∫_1^x F(t) t^{-s-1} dt` with `F(t) = ∑_{1 ≤ n ≤ t} f(n)`. -/
theorem weighted_cpow_sum_abel_real (f : ℕ → ℂ) {x : ℝ} (hx : 1 ≤ x) (s : ℂ) :
    ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n * (n : ℂ) ^ (-s) =
      (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n) * (x : ℂ) ^ (-s) +
        s * ∫ t in (1 : ℝ)..x, (∑ n ∈ Finset.Icc 1 ⌊t⌋₊, f n) * (t : ℂ) ^ (-(s + 1)) := by
  have hd : ∀ t ∈ Set.Icc (1 : ℝ) x,
      HasDerivAt (fun y : ℝ => (y : ℂ) ^ (-s)) (-s * (t : ℂ) ^ (-(s + 1))) t :=
    fun t ht => hasDerivAt_ofReal_cpow_neg (zero_lt_one.trans_le ht.1).ne' s
  have hcont : ContinuousOn (fun t : ℝ => -s * (t : ℂ) ^ (-(s + 1))) (Set.Icc 1 x) := by
    intro t ht
    exact (continuousAt_const.mul (Complex.continuousAt_ofReal_cpow_const _ _
      (.inr (zero_lt_one.trans_le ht.1).ne'))).continuousWithinAt
  have hi : IntegrableOn (deriv fun y : ℝ => (y : ℂ) ^ (-s)) (Set.Icc 1 x) :=
    hcont.integrableOn_Icc.congr_fun (fun t ht => (hd t ht).deriv.symm) measurableSet_Icc
  have ha := sum_mul_eq_sub_integral_mul₀ (fun n => if n = 0 then 0 else f n) (by simp) x
    (fun t ht => (hd t ht).differentiableAt) hi
  have hint : (∫ t in Set.Ioc (1 : ℝ) x, deriv (fun y : ℝ => (y : ℂ) ^ (-s)) t *
      ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, (if k = 0 then 0 else f k)) =
      -s * ∫ t in (1 : ℝ)..x, (∑ n ∈ Finset.Icc 1 ⌊t⌋₊, f n) * (t : ℂ) ^ (-(s + 1)) := by
    rw [intervalIntegral.integral_of_le hx, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
    simp only [(hd t ⟨ht.1.le, ht.2⟩).deriv, sum_Icc_zero_ite_eq_sum_Icc_one]
    ring
  rw [hint] at ha
  simp only [mul_ite, mul_zero, sum_Icc_zero_ite_eq_sum_Icc_one, Complex.ofReal_natCast] at ha
  rw [Finset.sum_congr rfl fun n _ => mul_comm (f n) _, ha]
  ring

/-- **Abel summation for Dirichlet polynomials** (`ℕ` cutoff). For every `f`, `s : ℂ` and
`N ≥ 1`, `∑_{n=1}^N f(n) n^{-s} = F(N) N^{-s} + s ∫_1^N F(t) t^{-s-1} dt`. -/
theorem weighted_cpow_sum_abel (f : ℕ → ℂ) {N : ℕ} (hN : 1 ≤ N) (s : ℂ) :
    ∑ n ∈ Finset.Icc 1 N, f n * (n : ℂ) ^ (-s) =
      (∑ n ∈ Finset.Icc 1 N, f n) * (N : ℂ) ^ (-s) +
        s * ∫ t in (1 : ℝ)..N, (∑ n ∈ Finset.Icc 1 ⌊t⌋₊, f n) * (t : ℂ) ^ (-(s + 1)) := by
  have h := weighted_cpow_sum_abel_real f (x := N) (by exact_mod_cast hN) s
  simpa only [Nat.floor_natCast, Complex.ofReal_natCast] using h

/-- `N^{1-s} - 1 = (1 - s) ∫_1^N t^{-s} dt` for every `s : ℂ` and real `N ≥ 1`. -/
theorem cpow_one_sub_sub_one_eq_mul_integral {N : ℝ} (hN : 1 ≤ N) (s : ℂ) :
    (N : ℂ) ^ (1 - s) - 1 = (1 - s) * ∫ t in (1 : ℝ)..N, (t : ℂ) ^ (-s) := by
  by_cases hs : s = 1
  · subst s
    simp
  · have hn : (0 : ℝ) ∉ Set.uIcc 1 N := by rw [Set.uIcc_of_le hN]; simp
    rw [integral_cpow (.inr ⟨by simpa using hs, hn⟩)]
    simp only [Complex.ofReal_one, one_cpow]
    have he : -s + 1 = 1 - s := by ring
    rw [he]
    field_simp

/-- **Explicit Dirichlet polynomial bound.** If `‖f n‖ ≤ C` for all `n` and `1 - ε ≤ Re s`
with `ε > 0`, then `‖∑_{n=1}^N f(n) n^{-s}‖ ≤ C (∑_n n^{-1-ε}) N^{2ε}`. -/
theorem norm_weighted_cpow_sum_le {f : ℕ → ℂ} {C : ℝ} (hf : ∀ n, ‖f n‖ ≤ C) {ε : ℝ}
    (hε : 0 < ε) {s : ℂ} (hs : 1 - ε ≤ s.re) (N : ℕ) :
    ‖∑ n ∈ Finset.Icc 1 N, f n * (n : ℂ) ^ (-s)‖ ≤
      C * (∑' n : ℕ, (n : ℝ) ^ (-1 - ε)) * (N : ℝ) ^ (2 * ε) := by
  have hC : 0 ≤ C := (norm_nonneg _).trans (hf 0)
  have hsumm : Summable (fun n : ℕ => (n : ℝ) ^ (-1 - ε)) :=
    Real.summable_nat_rpow.mpr (by linarith)
  calc
    _ ≤ ∑ n ∈ Finset.Icc 1 N, ‖f n * (n : ℂ) ^ (-s)‖ := norm_sum_le _ _
    _ ≤ ∑ n ∈ Finset.Icc 1 N, C * ((n : ℝ) ^ (-1 - ε) * (N : ℝ) ^ (2 * ε)) := by
      apply Finset.sum_le_sum
      intro n hn
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (Finset.mem_Icc.mp hn).1
      have hnN : (n : ℝ) ≤ N := by exact_mod_cast (Finset.mem_Icc.mp hn).2
      have hn0 := zero_lt_one.trans_le hn1
      rw [norm_mul]
      have hn0C : (n : ℂ) = ((n : ℝ) : ℂ) := by simp
      rw [hn0C, Complex.norm_cpow_eq_rpow_re_of_pos hn0, Complex.neg_re]
      refine mul_le_mul (hf n) ?_ (Real.rpow_nonneg hn0.le _) hC
      calc
        (n : ℝ) ^ (-s.re) ≤ (n : ℝ) ^ (-1 + ε) :=
          Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
        _ = (n : ℝ) ^ (-1 - ε) * (n : ℝ) ^ (2 * ε) := by
          rw [← Real.rpow_add hn0]; congr 1; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hn0.le hnN (by positivity))
          (Real.rpow_nonneg hn0.le _)
    _ = C * (∑ n ∈ Finset.Icc 1 N, (n : ℝ) ^ (-1 - ε)) * (N : ℝ) ^ (2 * ε) := by
      rw [← Finset.mul_sum, ← Finset.sum_mul]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (hsumm.sum_le_tsum _ (fun n _ => Real.rpow_nonneg n.cast_nonneg _)) hC)
      (Real.rpow_nonneg N.cast_nonneg _)

/-- `‖∫_1^N t^{-s} dt‖ ≤ N^ε / ε` whenever `1 - ε ≤ Re s`, `ε > 0`, `N ≥ 1`. -/
theorem norm_integral_cpow_neg_le {ε N : ℝ} (hε : 0 < ε) (hN : 1 ≤ N)
    {s : ℂ} (hs : 1 - ε ≤ s.re) :
    ‖∫ t in (1 : ℝ)..N, (t : ℂ) ^ (-s)‖ ≤ N ^ ε / ε := by
  have hn : (0 : ℝ) ∉ Set.uIcc 1 N := by rw [Set.uIcc_of_le hN]; simp
  calc
    _ ≤ ∫ t in (1 : ℝ)..N, t ^ (-1 + ε) := by
      apply intervalIntegral.norm_integral_le_of_norm_le hN
        (.of_forall (fun t ht => ?_)) (intervalIntegral.intervalIntegrable_rpow (.inr hn))
      rw [Complex.norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans ht.1), Complex.neg_re]
      exact Real.rpow_le_rpow_of_exponent_le ht.1.le (by linarith)
    _ = (N ^ ε - 1) / ε := by
      rw [integral_rpow (.inl (by linarith : -1 < -1 + ε))]
      have he : -1 + ε + 1 = ε := by ring
      simp [he]
    _ ≤ _ := div_le_div_of_nonneg_right (by linarith) hε.le

end Abel

/-! ### Mellin-type tail integrals of bounded remainders -/

section Tail

/-- The tail integral `∫_{u}^{∞} A(t) t^{-s-1} dt` of a remainder function `A`. -/
noncomputable def cpowTailIntegral (A : ℝ → ℂ) (u : ℝ) (s : ℂ) : ℂ :=
  ∫ t in Ioi u, A t * (t : ℂ) ^ (-(s + 1))

/-- The integrand of `cpowTailIntegral A u s` is integrable on `(u, ∞)` when `A` is measurable
and bounded there, `u > 0` and `Re s > 0`. -/
theorem cpowTailIntegral_integrableOn {A : ℝ → ℂ} {u D : ℝ} (hu : 0 < u)
    (hA : Measurable A) (hbound : ∀ t, u < t → ‖A t‖ ≤ D) {s : ℂ} (hs : 0 < s.re) :
    IntegrableOn (fun t => A t * (t : ℂ) ^ (-(s + 1))) (Ioi u) := by
  have hD : 0 ≤ D := (norm_nonneg _).trans (hbound (u + 1) (by linarith))
  have hp : (-(s + 1)).re < -1 := by simp only [neg_re, add_re, one_re]; linarith
  have hi := (integrableOn_Ioi_norm_cpow_of_lt hp hu).const_mul D
  have hm := (integrableOn_Ioi_cpow_of_lt hp hu).aestronglyMeasurable
  refine hi.mono (hA.aestronglyMeasurable.restrict.mul hm) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hD (norm_nonneg _))]
  exact mul_le_mul_of_nonneg_right (hbound t ht) (norm_nonneg _)

/-- `‖∫_{u}^{∞} A(t) t^{-s-1} dt‖ ≤ D u^{-Re s} / Re s` when `‖A‖ ≤ D` on `(u, ∞)`. -/
theorem norm_cpowTailIntegral_le {A : ℝ → ℂ} {u D : ℝ} (hu : 0 < u)
    (hbound : ∀ t, u < t → ‖A t‖ ≤ D) {s : ℂ} (hs : 0 < s.re) :
    ‖cpowTailIntegral A u s‖ ≤ D * u ^ (-s.re) / s.re := by
  have hi := (integrableOn_Ioi_rpow_of_lt (by linarith : -s.re - 1 < -1) hu).const_mul D
  calc
    _ ≤ ∫ t in Ioi u, D * t ^ (-s.re - 1) := by
      apply norm_integral_le_of_norm_le hi
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [norm_mul, norm_cpow_eq_rpow_re_of_pos (hu.trans ht)]
      simp only [neg_re, add_re, one_re, neg_add_rev]
      have he : -1 + -s.re = -s.re - 1 := by ring
      rw [he]
      exact mul_le_mul_of_nonneg_right (hbound t ht) (Real.rpow_nonneg (hu.trans ht).le _)
    _ = _ := by
      rw [integral_const_mul, integral_Ioi_rpow_of_lt (by linarith : -s.re - 1 < -1) hu]
      ring_nf

/-- The tail integral is the Mellin transform of `A` cut off to `(u, ∞)`, evaluated at `-s`. -/
theorem cpowTailIntegral_eq_mellin {A : ℝ → ℂ} {u : ℝ} (hu : 0 ≤ u) (s : ℂ) :
    cpowTailIntegral A u s = mellin ((Ioi u).indicator A) (-s) := by
  rw [mellin]
  simp_rw [← Set.indicator_smul]
  rw [integral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi]
  have he : Ioi u ∩ Ioi 0 = Ioi u := Set.inter_eq_left.mpr (fun t ht => hu.trans_lt ht)
  rw [he]
  unfold cpowTailIntegral
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  simp only [smul_eq_mul]
  rw [mul_comm]
  congr 2
  ring

/-- The tail integral of a bounded measurable remainder is holomorphic in `Re s > 0`. -/
theorem cpowTailIntegral_differentiableAt {A : ℝ → ℂ} {u D : ℝ} (hu : 0 < u)
    (hA : Measurable A) (hbound : ∀ t, u < t → ‖A t‖ ≤ D) {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ (cpowTailIntegral A u) s := by
  have hD : 0 ≤ D := (norm_nonneg _).trans (hbound (u + 1) (by linarith))
  let B := (Ioi u).indicator A
  have hm : Measurable B := hA.indicator measurableSet_Ioi
  have hb : ∀ t, ‖B t‖ ≤ D := by
    intro t
    by_cases ht : u < t
    · simpa [B, ht] using hbound t ht
    · simpa [B, ht] using hD
  have hloc : LocallyIntegrableOn B (Ioi 0) :=
    ((locallyIntegrable_const D).mono hm.aestronglyMeasurable
      (.of_forall (fun t => (hb t).trans (le_abs_self D)))).locallyIntegrableOn _
  have htop : B =O[atTop] (fun t : ℝ => t ^ (-(0 : ℝ))) := by
    refine isBigO_iff.mpr ⟨D, Eventually.of_forall ?_⟩
    intro t
    simpa using hb t
  have hbot : B =O[𝓝[>] 0] (fun t : ℝ => t ^ (-(-s.re - 1))) := by
    refine isBigO_iff.mpr ⟨0, ?_⟩
    filter_upwards [nhdsWithin_le_nhds (gt_mem_nhds hu)] with t ht
    simp [B, not_lt.mpr ht.le]
  have hd := mellin_differentiableAt_of_isBigO_rpow hloc htop
    (by simpa using hs : (-s).re < 0) hbot (by simp : -s.re - 1 < (-s).re)
  have he : cpowTailIntegral A u = fun z => mellin B (-z) :=
    funext (cpowTailIntegral_eq_mellin hu.le)
  rw [he]
  exact hd.comp s differentiableAt_id.neg

end Tail

/-! ### Periodic and Dirichlet-character summatory bounds -/

section Periodic

/-- If `f` is `q`-periodic with vanishing sum over one period and `‖f n‖ ≤ C`, then every
initial-segment sum satisfies `‖∑_{n < N} f n‖ ≤ q C`. -/
theorem norm_sum_range_le_of_periodic {E : Type*} [SeminormedAddCommGroup E] {f : ℕ → E}
    {q : ℕ} (hq : 0 < q) (hp : Function.Periodic f q) (hz : ∑ n ∈ Finset.range q, f n = 0)
    {C : ℝ} (hb : ∀ n, ‖f n‖ ≤ C) (N : ℕ) : ‖∑ n ∈ Finset.range N, f n‖ ≤ q * C := by
  have hC : 0 ≤ C := (norm_nonneg _).trans (hb 0)
  have hp' : ∀ n, f (q + n) = f n := fun n => by rw [add_comm]; exact hp n
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    by_cases hN : N < q
    · calc
        _ ≤ ∑ n ∈ Finset.range N, ‖f n‖ := norm_sum_le _ _
        _ ≤ ∑ _n ∈ Finset.range N, C := Finset.sum_le_sum (fun n _ => hb n)
        _ = N * C := by simp
        _ ≤ q * C := mul_le_mul_of_nonneg_right (by exact_mod_cast hN.le) hC
    · have he : q + (N - q) = N := Nat.add_sub_of_le (not_lt.mp hN)
      rw [← he, Finset.sum_range_add, hz, zero_add]
      simp_rw [hp']
      exact ih _ (Nat.sub_lt (lt_of_lt_of_le hq (not_lt.mp hN)) hq)

/-- A nonprincipal Dirichlet character sums to zero over `0 ≤ n < q`. -/
theorem dirichletCharacter_sum_range_eq_zero {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ ≠ 1) : ∑ n ∈ Finset.range q, χ (n : ZMod q) = 0 := by
  rw [← Fin.sum_univ_eq_sum_range]
  have he := (ZMod.finEquiv q).toEquiv.sum_comp χ
  cases q with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ q =>
    have hz := he.trans (MulChar.sum_eq_zero_of_ne_one hχ)
    change (∑ i : Fin (q + 1), χ i) = 0 at hz
    calc
      _ = ∑ i : Fin (q + 1), χ (i : Fin (q + 1)) := by
        apply Finset.sum_congr rfl
        intro i hi
        congr 1
        exact Fin.cast_val_eq_self i
      _ = 0 := hz

/-- **Character sum bound.** For a nonprincipal Dirichlet character `χ` mod `q`,
`‖∑_{n=1}^N χ(n)‖ ≤ q` for every `N`. -/
theorem norm_dirichletCharacter_sum_Icc_le {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ ≠ 1) (N : ℕ) : ‖∑ n ∈ Finset.Icc 1 N, χ (n : ZMod q)‖ ≤ q := by
  rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]
  have hz : ∑ n ∈ Finset.range q, χ ((1 + n : ℕ) : ZMod q) = 0 := by
    have h1 := Finset.sum_range_succ' (fun k => χ (k : ZMod q)) q
    have h2 := Finset.sum_range_succ (fun k => χ (k : ZMod q)) q
    rw [dirichletCharacter_sum_range_eq_zero hχ, ZMod.natCast_self, zero_add] at h2
    simp only [Nat.cast_zero] at h1
    simp_rw [add_comm 1]
    linear_combination h1.symm.trans h2
  have h := norm_sum_range_le_of_periodic (NeZero.pos q)
    (f := fun n => χ ((1 + n : ℕ) : ZMod q)) (fun n => by simp) hz
    (fun n => χ.norm_le_one _) N
  simpa using h

end Periodic

/-! ### Regularized continuation of Dirichlet series with bounded discrepancy -/

section Regularized

open Finset

/-- Discrepancy `∑_{1 ≤ n ≤ t} f(n) - c t` between the summatory function of `f` and the
linear main term `c t`. -/
noncomputable def summatoryDiscrepancy (f : ℕ → ℂ) (c : ℂ) (t : ℝ) : ℂ :=
  (∑ n ∈ Icc 1 ⌊t⌋₊, f n) - c * t

theorem measurable_summatoryDiscrepancy (f : ℕ → ℂ) (c : ℂ) :
    Measurable (summatoryDiscrepancy f c) :=
  ((measurable_of_countable (fun N : ℕ => ∑ n ∈ Icc 1 N, f n)).comp
    Nat.measurable_floor).sub (measurable_const.mul Complex.continuous_ofReal.measurable)

/-- The regularized continuation `c + s ∫_1^∞ R(t) t^{-s-1} dt` of the Dirichlet series of `f`,
where `R = summatoryDiscrepancy f c`. -/
noncomputable def regularizedLSeries (f : ℕ → ℂ) (c : ℂ) (s : ℂ) : ℂ :=
  c + s * cpowTailIntegral (summatoryDiscrepancy f c) 1 s

/-- The regularized continuation is holomorphic in `Re s > 0` once the discrepancy is bounded. -/
theorem regularizedLSeries_differentiableAt {f : ℕ → ℂ} {c : ℂ} {D : ℝ}
    (hb : ∀ t, 1 < t → ‖summatoryDiscrepancy f c t‖ ≤ D) {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ (regularizedLSeries f c) s :=
  (differentiableAt_const c).add (differentiableAt_id.mul
    (cpowTailIntegral_differentiableAt zero_lt_one (measurable_summatoryDiscrepancy f c) hb hs))

/-- In `Re s > 1` the regularized continuation equals `LSeries f s - c / (s - 1)`. -/
theorem regularizedLSeries_eq_LSeries_sub {f : ℕ → ℂ} {c : ℂ} {C D : ℝ}
    (hf : ∀ n, ‖f n‖ ≤ C) (hb : ∀ t, 1 < t → ‖summatoryDiscrepancy f c t‖ ≤ D)
    {s : ℂ} (hs : 1 < s.re) :
    regularizedLSeries f c s = LSeries f s - c / (s - 1) := by
  have hO : (fun n => ∑ k ∈ Icc 1 n, ‖f k‖) =O[atTop] (fun n => (n : ℝ) ^ (1 : ℝ)) := by
    refine isBigO_iff.mpr ⟨C, .of_forall (fun n => ?_)⟩
    simp only [Real.rpow_one, Real.norm_eq_abs]
    rw [abs_of_nonneg (sum_nonneg (fun _ _ => norm_nonneg _)), Nat.abs_cast]
    calc
      _ ≤ ∑ _k ∈ Icc 1 n, C := sum_le_sum (fun n _ => hf n)
      _ = C * n := by simp [mul_comm]
  rw [LSeries_eq_mul_integral' f zero_le_one hs hO]
  have hiA := cpowTailIntegral_integrableOn zero_lt_one (measurable_summatoryDiscrepancy f c) hb
    (zero_lt_one.trans hs)
  have hi := integrableOn_Ioi_cpow_of_lt (by simpa using neg_lt_neg hs : (-s).re < -1)
    zero_lt_one
  have he (t : ℝ) (ht : 1 < t) :
      (∑ k ∈ Icc 1 ⌊t⌋₊, f k) * (t : ℂ) ^ (-(s + 1)) =
      summatoryDiscrepancy f c t * (t : ℂ) ^ (-(s + 1)) + c * (t : ℂ) ^ (-s) := by
    have ht0 : (t : ℂ) ≠ 0 := by exact_mod_cast (zero_lt_one.trans ht).ne'
    have ht1 : (t : ℂ) * (t : ℂ) ^ (-(s + 1)) = (t : ℂ) ^ (-s) := by
      nth_rw 1 [← Complex.cpow_one (t : ℂ)]
      rw [← Complex.cpow_add _ _ ht0]
      congr 1
      ring
    dsimp [summatoryDiscrepancy]
    rw [sub_mul, mul_assoc c, ht1]
    ring
  have hs0 : s - 1 ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have hv : ∫ t in Ioi (1 : ℝ), (t : ℂ) ^ (-s) = 1 / (s - 1) := by
    rw [integral_Ioi_cpow_of_lt (by simpa using neg_lt_neg hs : (-s).re < -1) zero_lt_one]
    simp only [ofReal_one, one_cpow]
    have he : -s + 1 = -(s - 1) := by ring
    rw [he, neg_div_neg_eq]
  have hint : (∫ t in Ioi (1 : ℝ), (∑ k ∈ Icc 1 ⌊t⌋₊, f k) * (t : ℂ) ^ (-(s + 1))) =
      ∫ t in Ioi (1 : ℝ), summatoryDiscrepancy f c t * (t : ℂ) ^ (-(s + 1)) +
        c * (t : ℂ) ^ (-s) :=
    setIntegral_congr_fun measurableSet_Ioi (fun {t} ht => he t ht)
  rw [hint, integral_add hiA (hi.const_mul c), integral_const_mul, hv]
  dsimp [regularizedLSeries, cpowTailIntegral]
  field_simp [hs0]
  ring

/-- **Cutoff identity.** For every `N ≥ 1` and `Re s > 0`, the regularized continuation equals
`∑_{n ≤ N} f(n) n^{-s} - R(N) N^{-s} + s ∫_N^∞ R(t) t^{-s-1} dt - c ∫_1^N t^{-s} dt`. -/
theorem regularizedLSeries_eq_cutoff {f : ℕ → ℂ} {c : ℂ} {D : ℝ}
    (hb : ∀ t, 1 < t → ‖summatoryDiscrepancy f c t‖ ≤ D)
    {N : ℕ} (hN : 1 ≤ N) {s : ℂ} (hs : 0 < s.re) :
    regularizedLSeries f c s = (∑ n ∈ Icc 1 N, f n * (n : ℂ) ^ (-s)) -
      summatoryDiscrepancy f c N * (N : ℂ) ^ (-s) +
      s * cpowTailIntegral (summatoryDiscrepancy f c) N s -
      c * ∫ t in (1 : ℝ)..N, (t : ℂ) ^ (-s) := by
  have hNR : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hn0 : (N : ℂ) ≠ 0 := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hN).ne'
  have hi := cpowTailIntegral_integrableOn zero_lt_one (measurable_summatoryDiscrepancy f c) hb hs
  have htail := intervalIntegral.integral_Ioi_sub_Ioi hi hNR
  have hp : ∀ t ∈ Set.Icc (1 : ℝ) (N : ℝ),
      (t : ℂ) * (t : ℂ) ^ (-(s + 1)) = (t : ℂ) ^ (-s) := by
    intro t ht
    have ht0 : (t : ℂ) ≠ 0 := by exact_mod_cast (zero_lt_one.trans_le ht.1).ne'
    nth_rw 1 [← Complex.cpow_one (t : ℂ)]
    rw [← Complex.cpow_add _ _ ht0]
    congr 1
    ring
  have hip : IntervalIntegrable (fun t : ℝ => (t : ℂ) ^ (-s)) volume 1 N :=
    intervalIntegral.intervalIntegrable_cpow (.inr (by rw [Set.uIcc_of_le hNR]; simp))
  have hiA : IntervalIntegrable
      (fun t : ℝ => summatoryDiscrepancy f c t * (t : ℂ) ^ (-(s + 1))) volume 1 N :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hNR).mpr (hi.mono_set Set.Ioc_subset_Ioi_self)
  have hint : (∫ t in (1 : ℝ)..N, (∑ n ∈ Icc 1 ⌊t⌋₊, f n) * (t : ℂ) ^ (-(s + 1))) =
      (∫ t in (1 : ℝ)..N, summatoryDiscrepancy f c t * (t : ℂ) ^ (-(s + 1))) +
        c * ∫ t in (1 : ℝ)..N, (t : ℂ) ^ (-s) := by
    rw [← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add hiA (hip.const_mul c)]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le hNR] at ht
    dsimp [summatoryDiscrepancy]
    rw [sub_mul, mul_assoc c, hp t ht]
    ring
  have hab := weighted_cpow_sum_abel f hN s
  rw [hint, ← htail] at hab
  have hpow : (N : ℂ) * (N : ℂ) ^ (-s) = (N : ℂ) ^ (1 - s) := by
    nth_rw 1 [← Complex.cpow_one (N : ℂ)]
    rw [← Complex.cpow_add _ _ hn0]
    congr 1
  have hc := cpow_one_sub_sub_one_eq_mul_integral hNR s
  simp only [Complex.ofReal_natCast] at hc
  dsimp [regularizedLSeries, cpowTailIntegral]
  rw [hab]
  simp only [summatoryDiscrepancy, Nat.floor_natCast, Complex.ofReal_natCast]
  rw [sub_mul, mul_assoc c, hpow, sub_eq_iff_eq_add.mp hc]
  ring

/-- **Explicit cutoff bound.** If `‖f n‖ ≤ 1`, `‖c‖ ≤ 1`, `‖R(t)‖ ≤ D` for `t ≥ 1`,
`0 < ε ≤ 1/2`, `1 - ε ≤ Re s` and `D (1 + ‖s‖) ≤ N`, then
`‖regularizedLSeries f c s‖ ≤ (∑_n n^{-1-ε} + 2 + 1/ε) N^{2ε}`. -/
theorem norm_regularizedLSeries_le_cutoff {f : ℕ → ℂ} {c : ℂ} {D ε : ℝ}
    (hf : ∀ n, ‖f n‖ ≤ 1) (hc : ‖c‖ ≤ 1)
    (hb : ∀ t, 1 ≤ t → ‖summatoryDiscrepancy f c t‖ ≤ D)
    (hε : 0 < ε) (hε1 : ε ≤ 1 / 2) {N : ℕ} (hN : 1 ≤ N) {s : ℂ}
    (hs : 1 - ε ≤ s.re) (hNs : D * (1 + ‖s‖) ≤ N) :
    ‖regularizedLSeries f c s‖ ≤ ((∑' n : ℕ, (n : ℝ) ^ (-1 - ε)) + 2 + 1 / ε) *
      (N : ℝ) ^ (2 * ε) := by
  have hD : 0 ≤ D := (norm_nonneg _).trans (hb 1 le_rfl)
  have hNR : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hNP := zero_lt_one.trans_le hNR
  have hs0 : 0 < s.re := by linarith
  have hhalf : 1 / 2 ≤ s.re := by linarith
  have htail := norm_cpowTailIntegral_le hNP
    (fun t ht => hb t (hNR.trans ht.le)) hs0
  have hboundary : ‖summatoryDiscrepancy f c N * (N : ℂ) ^ (-s)‖ ≤ D * (N : ℝ) ^ (-s.re) := by
    rw [norm_mul, ← Complex.ofReal_natCast N, Complex.norm_cpow_eq_rpow_re_of_pos hNP,
      Complex.neg_re]
    exact mul_le_mul_of_nonneg_right (hb _ hNR) (Real.rpow_nonneg hNP.le _)
  have hsmall : ‖summatoryDiscrepancy f c N * (N : ℂ) ^ (-s)‖ +
      ‖s * cpowTailIntegral (summatoryDiscrepancy f c) N s‖ ≤ 2 * (N : ℝ) ^ ε := by
    have ht : D * (N : ℝ) ^ (-s.re) / s.re ≤ 2 * D * (N : ℝ) ^ (-s.re) := by
      apply (div_le_iff₀ hs0).mpr
      have hn := Real.rpow_nonneg hNP.le (-s.re)
      nlinarith [mul_nonneg hD hn, mul_nonneg (mul_nonneg hD hn) (sub_nonneg.mpr hhalf)]
    have he : (N : ℝ) * (N : ℝ) ^ (-s.re) ≤ (N : ℝ) ^ ε := by
      nth_rw 1 [← Real.rpow_one (N : ℝ)]
      rw [← Real.rpow_add hNP]
      apply Real.rpow_le_rpow_of_exponent_le hNR
      linarith
    calc
      _ ≤ D * (N : ℝ) ^ (-s.re) + ‖s‖ * (2 * D * (N : ℝ) ^ (-s.re)) := by
        nth_rw 2 [norm_mul]
        exact add_le_add hboundary (mul_le_mul_of_nonneg_left (htail.trans ht) (norm_nonneg s))
      _ ≤ 2 * (N : ℝ) * (N : ℝ) ^ (-s.re) := by
        have hcoeff : D + 2 * ‖s‖ * D ≤ 2 * (N : ℝ) := by nlinarith
        nlinarith [mul_nonneg (sub_nonneg.mpr hcoeff) (Real.rpow_nonneg hNP.le (-s.re))]
      _ ≤ _ := by nlinarith [he]
  have hi : ‖c * ∫ t in (1 : ℝ)..N, (t : ℂ) ^ (-s)‖ ≤ (N : ℝ) ^ ε / ε := by
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_right hc (norm_nonneg _)).trans (by
      simpa using norm_integral_cpow_neg_le hε hNR hs)
  have hp : (N : ℝ) ^ ε ≤ (N : ℝ) ^ (2 * ε) := Real.rpow_le_rpow_of_exponent_le hNR (by linarith)
  have hsum := norm_weighted_cpow_sum_le hf hε hs N
  rw [one_mul] at hsum
  rw [regularizedLSeries_eq_cutoff (fun t ht => hb t ht.le) hN hs0]
  calc
    _ ≤ ‖∑ n ∈ Icc 1 N, f n * (n : ℂ) ^ (-s)‖ +
        (‖summatoryDiscrepancy f c N * (N : ℂ) ^ (-s)‖ +
        ‖s * cpowTailIntegral (summatoryDiscrepancy f c) N s‖) +
        ‖c * ∫ t in (1 : ℝ)..N, (t : ℂ) ^ (-s)‖ := by
      calc
        _ ≤ ‖(∑ n ∈ Icc 1 N, f n * (n : ℂ) ^ (-s)) -
              summatoryDiscrepancy f c N * (N : ℂ) ^ (-s) +
              s * cpowTailIntegral (summatoryDiscrepancy f c) N s‖ +
            ‖c * ∫ t in (1 : ℝ)..N, (t : ℂ) ^ (-s)‖ := norm_sub_le _ _
        _ ≤ (‖(∑ n ∈ Icc 1 N, f n * (n : ℂ) ^ (-s)) -
              summatoryDiscrepancy f c N * (N : ℂ) ^ (-s)‖ +
              ‖s * cpowTailIntegral (summatoryDiscrepancy f c) N s‖) +
            ‖c * ∫ t in (1 : ℝ)..N, (t : ℂ) ^ (-s)‖ := add_le_add (norm_add_le _ _) le_rfl
        _ ≤ _ := by
          have htri := norm_sub_le (∑ n ∈ Icc 1 N, f n * (n : ℂ) ^ (-s))
            (summatoryDiscrepancy f c N * (N : ℂ) ^ (-s))
          linarith
    _ ≤ (∑' n : ℕ, (n : ℝ) ^ (-1 - ε)) * (N : ℝ) ^ (2 * ε) +
        2 * (N : ℝ) ^ ε + (N : ℝ) ^ ε / ε := add_le_add (add_le_add hsum hsmall) hi
    _ ≤ (∑' n : ℕ, (n : ℝ) ^ (-1 - ε)) * (N : ℝ) ^ (2 * ε) +
        2 * (N : ℝ) ^ (2 * ε) + (N : ℝ) ^ (2 * ε) / ε := by
      linarith [div_le_div_of_nonneg_right hp hε.le]
    _ = _ := by ring

/-- **Small-power growth.** For `0 < ε ≤ 1/2` there is `K > 0` such that, uniformly in
`f`, `c`, `D` with `‖f n‖ ≤ 1`, `‖c‖ ≤ 1` and `‖R(t)‖ ≤ D` for `t ≥ 1`,
`‖regularizedLSeries f c s‖ ≤ K ((D + 1)(‖s‖ + 2))^{2ε}` whenever `1 - ε ≤ Re s`. -/
theorem norm_regularizedLSeries_le_small_power {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1 / 2) :
    ∃ K : ℝ, 0 < K ∧ ∀ (f : ℕ → ℂ) (c : ℂ) (D : ℝ),
      (∀ n, ‖f n‖ ≤ 1) → ‖c‖ ≤ 1 →
      (∀ t, 1 ≤ t → ‖summatoryDiscrepancy f c t‖ ≤ D) →
      ∀ s : ℂ, 1 - ε ≤ s.re →
      ‖regularizedLSeries f c s‖ ≤ K * ((D + 1) * (‖s‖ + 2)) ^ (2 * ε) := by
  let K₀ := (∑' n : ℕ, (n : ℝ) ^ (-1 - ε)) + 2 + 1 / ε
  have hK₀ : 0 < K₀ := by
    have ht : 0 ≤ ∑' n : ℕ, (n : ℝ) ^ (-1 - ε) :=
      tsum_nonneg (fun n => Real.rpow_nonneg n.cast_nonneg _)
    dsimp [K₀]
    positivity
  refine ⟨K₀ * 2 ^ (2 * ε), by positivity, ?_⟩
  intro f c D hf hc hb s hs
  have hD : 0 ≤ D := (norm_nonneg _).trans (hb 1 le_rfl)
  let B := (D + 1) * (‖s‖ + 2)
  have hB : 1 ≤ B := by dsimp [B]; nlinarith [norm_nonneg s]
  let N := ⌈B⌉₊
  have hBN : B ≤ (N : ℝ) := Nat.le_ceil B
  have hN : 1 ≤ N := by exact_mod_cast (hB.trans hBN)
  have hN2 : (N : ℝ) ≤ 2 * B := by
    have := Nat.ceil_lt_add_one (zero_lt_one.trans_le hB).le
    change (N : ℝ) < B + 1 at this
    linarith
  have hcut := norm_regularizedLSeries_le_cutoff hf hc hb hε hε1 hN hs
    (show D * (1 + ‖s‖) ≤ (N : ℝ) from (by dsimp [B] at hBN; nlinarith [norm_nonneg s]))
  calc
    _ ≤ K₀ * (N : ℝ) ^ (2 * ε) := hcut
    _ ≤ K₀ * (2 * B) ^ (2 * ε) := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow N.cast_nonneg hN2 (by positivity)) hK₀.le
    _ = _ := by rw [Real.mul_rpow (by norm_num) (by linarith : 0 ≤ B)]; ring

/-- **Small-power growth of the derivative** (Cauchy estimate on a disc of radius `ε/2`):
`‖(regularizedLSeries f c)' s‖ ≤ K ((D + 1)(‖s‖ + 2))^{2ε}` whenever `1 - ε/2 ≤ Re s`. -/
theorem norm_deriv_regularizedLSeries_le_small_power {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1 / 2) :
    ∃ K : ℝ, 0 < K ∧ ∀ (f : ℕ → ℂ) (c : ℂ) (D : ℝ),
      (∀ n, ‖f n‖ ≤ 1) → ‖c‖ ≤ 1 →
      (∀ t, 1 ≤ t → ‖summatoryDiscrepancy f c t‖ ≤ D) →
      ∀ s : ℂ, 1 - ε / 2 ≤ s.re →
      ‖deriv (regularizedLSeries f c) s‖ ≤ K * ((D + 1) * (‖s‖ + 2)) ^ (2 * ε) := by
  obtain ⟨K, hK, h⟩ := norm_regularizedLSeries_le_small_power hε hε1
  refine ⟨K * 2 ^ (2 * ε) / (ε / 2), by positivity, ?_⟩
  intro f c D hf hc hb s hs
  have hD : 0 ≤ D := (norm_nonneg _).trans (hb 1 le_rfl)
  have hε2 : 0 < ε / 2 := by positivity
  have hre (z : ℂ) (hz : dist z s ≤ ε / 2) : 1 - ε ≤ z.re := by
    have hd := Complex.re_le_norm (s - z)
    rw [Complex.sub_re, ← dist_eq_norm, dist_comm] at hd
    linarith
  have hd : DiffContOnCl ℂ (regularizedLSeries f c) (Metric.ball s (ε / 2)) := by
    apply DifferentiableOn.diffContOnCl
    rw [closure_ball _ hε2.ne']
    intro z hz
    exact (regularizedLSeries_differentiableAt (fun t ht => hb t ht.le) (by
      have := hre z (Metric.mem_closedBall.mp hz)
      linarith)).differentiableWithinAt
  have hbnd (z : ℂ) (hz : z ∈ Metric.sphere s (ε / 2)) :
      ‖regularizedLSeries f c z‖ ≤ K * 2 ^ (2 * ε) * ((D + 1) * (‖s‖ + 2)) ^ (2 * ε) := by
    have hdist := Metric.mem_sphere.mp hz
    have hzR := hre z hdist.le
    have hnorm : ‖z‖ + 2 ≤ 2 * (‖s‖ + 2) := by
      have : ‖z‖ ≤ dist z s + ‖s‖ := by simpa [dist_eq_norm] using norm_add_le (z - s) s
      rw [hdist] at this
      nlinarith [norm_nonneg s]
    calc
      _ ≤ K * ((D + 1) * (‖z‖ + 2)) ^ (2 * ε) := h f c D hf hc hb z hzR
      _ ≤ K * (2 * ((D + 1) * (‖s‖ + 2))) ^ (2 * ε) := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (by positivity) (by nlinarith) (by positivity)) hK.le
      _ = _ := by rw [Real.mul_rpow (by positivity) (by positivity)]; ring
  have hder := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hε2 hd hbnd
  convert hder using 1
  ring

/-- The discrepancy of a nonprincipal Dirichlet character against the main term `0` is
bounded by its modulus: `‖∑_{1 ≤ n ≤ t} χ(n)‖ ≤ q`. -/
theorem norm_summatoryDiscrepancy_dirichletCharacter_le {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) (t : ℝ) :
    ‖summatoryDiscrepancy (fun n => χ (n : ZMod q)) 0 t‖ ≤ q := by
  simpa [summatoryDiscrepancy] using norm_dirichletCharacter_sum_Icc_le hχ ⌊t⌋₊

/-- The discrepancy of the constant sequence `1` against the main term `t` is at most `1`
for `t ≥ 0`: `‖⌊t⌋ - t‖ ≤ 1`. -/
theorem norm_summatoryDiscrepancy_one_le {t : ℝ} (ht : 0 ≤ t) :
    ‖summatoryDiscrepancy (fun _ => 1) 1 t‖ ≤ 1 := by
  simp only [summatoryDiscrepancy, Finset.sum_const, nsmul_eq_mul, mul_one, Nat.card_Icc,
    Nat.add_sub_cancel, one_mul]
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonpos (sub_nonpos.mpr (Nat.floor_le ht))]
  have := Nat.lt_floor_add_one t
  linarith

end Regularized

/-! ### Riesz means and the inverse Mellin transform -/

section Riesz

open Real

/-- The Riesz kernel `t ↦ (1 - t)` on `(0, 1]`, extended by `0`. -/
noncomputable def rieszMeanKernel : ℝ → ℂ := (Ioc 0 1).indicator (fun t => 1 - (t : ℂ))

/-- Mellin transform of the Riesz kernel: `1 / (s (s + 1))` for `Re s > 0`. -/
theorem hasMellin_rieszMeanKernel {s : ℂ} (hs : 0 < s.re) :
    HasMellin rieszMeanKernel s (1 / (s * (s + 1))) := by
  have h₀ := hasMellin_one_Ioc hs
  have h₁ := hasMellin_cpow_Ioc 1 (by simp; linarith : 0 < s.re + (1 : ℂ).re)
  have hh := hasMellin_sub h₀.1 h₁.1
  rw [h₀.2, h₁.2] at hh
  have he : (fun t : ℝ => (Ioc 0 1).indicator (fun _ : ℝ => (1 : ℂ)) t -
      (Ioc 0 1).indicator (fun t : ℝ => (t : ℂ) ^ (1 : ℂ)) t) = rieszMeanKernel := by
    ext t
    by_cases ht : t ∈ Ioc (0 : ℝ) 1 <;> simp [rieszMeanKernel, ht]
  rw [he] at hh
  have hs0 : s ≠ 0 := by intro h; simp [h] at hs
  have hs1 : s + 1 ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have heval : 1 / s - 1 / (s + 1) = 1 / (s * (s + 1)) := by field_simp; ring
  rwa [heval] at hh

theorem rieszMeanKernel_eq_max {x : ℝ} (hx : 0 < x) :
    rieszMeanKernel x = (max (1 - x) 0 : ℝ) := by
  by_cases hx1 : x ≤ 1
  · simp [rieszMeanKernel, Set.mem_Ioc, hx, hx1]
  · simp [rieszMeanKernel, Set.mem_Ioc, hx, hx1, max_eq_right (by linarith : 1 - x ≤ (0 : ℝ))]

theorem rieszMeanKernel_continuousAt {x : ℝ} (hx : 0 < x) : ContinuousAt rieszMeanKernel x := by
  have he : rieszMeanKernel =ᶠ[𝓝 x] (fun x : ℝ => ((max (1 - x) 0 : ℝ) : ℂ)) := by
    filter_upwards [Ioi_mem_nhds hx] with y hy
    exact rieszMeanKernel_eq_max hy
  exact (show ContinuousAt (fun x : ℝ => ((max (1 - x) 0 : ℝ) : ℂ)) x by fun_prop).congr he.symm

/-- `‖1 / (s (s + 1))‖ ≤ 2 / (1 + (Im s)^2)` for `Re s ≥ 1`. -/
theorem norm_one_div_mul_add_one_le {s : ℂ} (hs : 1 ≤ s.re) :
    ‖1 / (s * (s + 1))‖ ≤ 2 / (1 + s.im ^ 2) := by
  have ha : 1 ≤ ‖s‖ := hs.trans (Complex.re_le_norm s)
  have hb : 1 ≤ ‖s + 1‖ := by have h := Complex.re_le_norm (s + 1); simp at h; linarith
  have hai : |s.im| ≤ ‖s‖ := Complex.abs_im_le_norm s
  have hbi : |s.im| ≤ ‖s + 1‖ := by simpa using Complex.abs_im_le_norm (s + 1)
  have hp : 1 ≤ ‖s‖ * ‖s + 1‖ := one_le_mul_of_one_le_of_one_le ha hb
  have hpi : s.im ^ 2 ≤ ‖s‖ * ‖s + 1‖ := by
    simpa only [← sq, sq_abs] using mul_le_mul hai hbi (abs_nonneg _) (norm_nonneg _)
  rw [norm_div, norm_one, norm_mul]
  apply (div_le_div_iff₀ (by positivity : 0 < ‖s‖ * ‖s + 1‖) (by positivity : 0 < 1 + s.im ^ 2)).mpr
  nlinarith

set_option maxHeartbeats 800000 in
/-- `s ↦ 1 / (s (s + 1))` is integrable on every vertical line `Re s = σ ≥ 1`. -/
theorem verticalIntegrable_one_div_mul_add_one {σ : ℝ} (hσ : 1 ≤ σ) :
    VerticalIntegrable (fun s : ℂ => 1 / (s * (s + 1))) σ := by
  have hne (t : ℝ) : (σ : ℂ) + (t : ℂ) * I ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp at this
    linarith
  have hne1 (t : ℝ) : (σ : ℂ) + (t : ℂ) * I + 1 ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp at this
    linarith
  have hm : Continuous (fun t : ℝ => 1 / (((σ : ℂ) + t * I) * ((σ : ℂ) + t * I + 1))) := by
    apply Continuous.div continuous_const (by fun_prop)
    intro t
    exact mul_ne_zero (hne t) (hne1 t)
  apply (integrable_inv_one_add_sq.const_mul 2).mono' hm.aestronglyMeasurable
  filter_upwards [] with t
  have hb := norm_one_div_mul_add_one_le (s := (σ : ℂ) + t * I) (by simpa using hσ)
  simpa only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, mul_zero,
    Complex.ofReal_re, Complex.I_im, mul_one, add_zero, zero_add, div_eq_mul_inv] using hb

/-- Inverse Mellin transform of `1 / (s (s + 1))` on `Re s = σ ≥ 1` is the Riesz kernel. -/
theorem mellinInv_rieszMeanKernel {σ x : ℝ} (hσ : 1 ≤ σ) (hx : 0 < x) :
    mellinInv σ (fun s : ℂ => 1 / (s * (s + 1))) x = rieszMeanKernel x := by
  have hσ0 : (0 : ℝ) < σ := by linarith
  have hm (t : ℝ) : mellin rieszMeanKernel (σ + t * I) = 1 / ((σ + t * I) * (σ + t * I + 1)) :=
    (hasMellin_rieszMeanKernel (by simpa using hσ0)).2
  have hF : VerticalIntegrable (mellin rieszMeanKernel) σ := by
    unfold VerticalIntegrable
    simp_rw [hm]
    exact verticalIntegrable_one_div_mul_add_one hσ
  rw [← mellinInv_mellin_eq σ rieszMeanKernel hx (hasMellin_rieszMeanKernel (by simpa using hσ0)).1
    hF (rieszMeanKernel_continuousAt hx)]
  simp only [mellinInv, hm]

/-- Termwise inverse Mellin transform: the `n`-th term of `LSeries a s / (s (s + 1))` inverts
to `a n · rieszMeanKernel (n y)`. -/
theorem mellinInv_LSeries_term_riesz {σ y : ℝ} (hσ : 1 ≤ σ) (hy : 0 < y)
    (a : ℕ → ℂ) (n : ℕ) :
    mellinInv σ (fun s => LSeries.term a s n / (s * (s + 1))) y =
      if n = 0 then 0 else a n * rieszMeanKernel ((n : ℝ) * y) := by
  by_cases hn : n = 0
  · simp [hn, mellinInv]
  rw [ite_eq_right hn]
  have hi := mellinInv_rieszMeanKernel hσ (mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)) hy)
  rw [← hi]
  simp only [mellinInv, LSeries.term_of_ne_zero hn, smul_eq_mul, Complex.real_smul]
  rw [mul_left_comm (a n) ((1 / (2 * π) : ℝ) : ℂ)]
  congr 1
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with t
  rw [Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg n) hy.le]
  simp only [Complex.ofReal_natCast, Complex.cpow_neg]
  ring

/-- Norm of the `n`-th Riesz inverse Mellin integrand on the line `Re s = σ`. -/
theorem norm_rieszInverseIntegrand {σ y : ℝ} (hy : 0 < y) (a : ℕ → ℂ) (n : ℕ) (t : ℝ) :
    ‖(y : ℂ) ^ (-((σ : ℂ) + t * I)) *
        (LSeries.term a ((σ : ℂ) + t * I) n / (((σ : ℂ) + t * I) * ((σ : ℂ) + t * I + 1)))‖ =
      (y ^ (-σ) * ‖LSeries.term a (σ : ℂ) n‖) *
        ‖1 / (((σ : ℂ) + t * I) * ((σ : ℂ) + t * I + 1))‖ := by
  simp only [norm_mul, norm_div, norm_one, Complex.norm_cpow_eq_rpow_re_of_pos hy,
    Complex.neg_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_self, add_zero, LSeries.norm_term_eq]
  ring

/-- **Riesz inverse Mellin summability.** If `LSeries a σ` converges absolutely with `σ ≥ 1`,
each term of the inverse Mellin integrand is integrable on the line `Re s = σ` and the
integrals of their norms are summable over `n`. -/
theorem rieszInverseIntegrand_integrable_summable {σ y : ℝ} (hσ : 1 ≤ σ) (hy : 0 < y)
    (a : ℕ → ℂ) (ha : LSeriesSummable a (σ : ℂ)) :
    (∀ n : ℕ, Integrable (fun t : ℝ => (y : ℂ) ^ (-((σ : ℂ) + t * I)) *
        (LSeries.term a ((σ : ℂ) + t * I) n / (((σ : ℂ) + t * I) * ((σ : ℂ) + t * I + 1))))) ∧
    Summable (fun n : ℕ => ∫ t : ℝ, ‖(y : ℂ) ^ (-((σ : ℂ) + t * I)) *
        (LSeries.term a ((σ : ℂ) + t * I) n / (((σ : ℂ) + t * I) * ((σ : ℂ) + t * I + 1)))‖) := by
  have hc (n : ℕ) : Continuous (fun t : ℝ => (y : ℂ) ^ (-((σ : ℂ) + t * I)) *
      (LSeries.term a ((σ : ℂ) + t * I) n / (((σ : ℂ) + t * I) * ((σ : ℂ) + t * I + 1)))) := by
    have hz (t : ℝ) : (σ : ℂ) + t * I ≠ 0 := by
      intro hh; have := congrArg Complex.re hh; simp at this; linarith
    have hz1 (t : ℝ) : (σ : ℂ) + t * I + 1 ≠ 0 := by
      intro hh; have := congrArg Complex.re hh; simp at this; linarith
    have hd : Continuous (fun t : ℝ => ((σ : ℂ) + t * I) * ((σ : ℂ) + t * I + 1)) := by fun_prop
    have he : Continuous (fun t : ℝ => -((σ : ℂ) + t * I)) := by fun_prop
    apply (he.const_cpow (.inl (Complex.ofReal_ne_zero.mpr hy.ne'))).mul
    apply Continuous.div _ hd (fun t => mul_ne_zero (hz t) (hz1 t))
    by_cases hn : n = 0
    · simpa [hn] using (continuous_const : Continuous (fun _t : ℝ => (0 : ℂ)))
    · simp only [LSeries.term_of_ne_zero hn]
      apply continuous_const.div
      · exact (show Continuous (fun t : ℝ => (σ : ℂ) + t * I) by fun_prop).const_cpow
          (.inl (Nat.cast_ne_zero.mpr hn))
      · intro t; exact Complex.cpow_ne_zero_iff.mpr (.inl (Nat.cast_ne_zero.mpr hn))
  have hnorm (n : ℕ) : Integrable (fun t : ℝ => ‖(y : ℂ) ^ (-((σ : ℂ) + t * I)) *
      (LSeries.term a ((σ : ℂ) + t * I) n / (((σ : ℂ) + t * I) * ((σ : ℂ) + t * I + 1)))‖) := by
    simp_rw [norm_rieszInverseIntegrand hy]
    exact (verticalIntegrable_one_div_mul_add_one hσ).norm.const_mul _
  refine ⟨fun n => (integrable_norm_iff (hc n).aestronglyMeasurable).mp (hnorm n), ?_⟩
  simp_rw [norm_rieszInverseIntegrand hy, integral_const_mul]
  exact (ha.norm.mul_left (y ^ (-σ))).mul_right _

/-- **Riesz inverse Mellin formula** (kernel form):
`mellinInv σ (LSeries a s / (s (s + 1))) y = ∑_{n ≥ 1} a n · rieszMeanKernel (n y)`. -/
theorem mellinInv_LSeries_div_riesz {σ y : ℝ} (hσ : 1 ≤ σ) (hy : 0 < y)
    (a : ℕ → ℂ) (ha : LSeriesSummable a (σ : ℂ)) :
    mellinInv σ (fun s => LSeries a s / (s * (s + 1))) y =
      ∑' n : ℕ, if n = 0 then 0 else a n * rieszMeanKernel ((n : ℝ) * y) := by
  obtain ⟨hi, hs⟩ := rieszInverseIntegrand_integrable_summable hσ hy a ha
  have he := integral_tsum_of_summable_integral_norm hi hs
  simp only [mellinInv, smul_eq_mul, Complex.real_smul]
  simp only [LSeries, ← tsum_div_const, ← tsum_mul_left]
  rw [← he, ← tsum_mul_left]
  apply tsum_congr
  intro n
  exact mellinInv_LSeries_term_riesz hσ hy a n

/-- The Riesz mean `∑_{n ≤ x} a n (1 - n/x)`. -/
noncomputable def rieszMeanSum (a : ℕ → ℂ) (x : ℝ) : ℂ :=
  ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, a n * (1 - (n : ℂ) / (x : ℂ))

theorem tsum_rieszMeanKernel_eq_rieszMeanSum {x : ℝ} (hx : 0 < x) (a : ℕ → ℂ) :
    (∑' n : ℕ, if n = 0 then 0 else a n * rieszMeanKernel ((n : ℝ) * (1 / x))) =
      rieszMeanSum a x := by
  rw [tsum_eq_sum (s := Finset.Ioc 0 ⌊x⌋₊)]
  · apply Finset.sum_congr rfl
    intro n hn
    obtain ⟨hn0, hnx⟩ := Finset.mem_Ioc.mp hn
    have hn0' : (0 : ℝ) < n := by exact_mod_cast hn0
    have hnx' : (n : ℝ) ≤ x := (Nat.le_floor_iff hx.le).mp hnx
    have hm0 : 0 < (n : ℝ) * (1 / x) := mul_pos hn0' (one_div_pos.mpr hx)
    have hm1 : (n : ℝ) * (1 / x) ≤ 1 := by rw [mul_one_div]; exact (div_le_one hx).mpr hnx'
    rw [ite_eq_right (by omega : n ≠ 0), rieszMeanKernel,
      Set.indicator_of_mem (show (n : ℝ) * (1 / x) ∈ Ioc (0 : ℝ) 1 from ⟨hm0, hm1⟩)]
    push_cast
    ring
  · intro n hn
    by_cases hn0 : n = 0
    · simp [hn0]
    have hnx : x < (n : ℝ) := by
      have hnot : ¬n ≤ ⌊x⌋₊ := by
        intro h; exact hn (Finset.mem_Ioc.mpr ⟨Nat.pos_of_ne_zero hn0, h⟩)
      exact lt_of_not_ge (fun h => hnot ((Nat.le_floor_iff hx.le).mpr h))
    have hm1 : ¬(n : ℝ) * (1 / x) ≤ 1 := by
      rw [mul_one_div]; exact not_le.mpr ((lt_div_iff₀ hx).mpr (by simpa using hnx))
    rw [ite_eq_right hn0, rieszMeanKernel,
      Set.indicator_of_notMem (show (n : ℝ) * (1 / x) ∉ Ioc (0 : ℝ) 1 from fun h => hm1 h.2),
      mul_zero]

/-- **Riesz mean as an inverse Mellin transform.** For `σ ≥ 1`, `x > 0` and `LSeries a`
absolutely convergent at `σ`,
`mellinInv σ (LSeries a s / (s (s + 1))) (1/x) = ∑_{n ≤ x} a n (1 - n/x)`. -/
theorem mellinInv_LSeries_eq_rieszMeanSum {σ x : ℝ} (hσ : 1 ≤ σ) (hx : 0 < x)
    (a : ℕ → ℂ) (ha : LSeriesSummable a (σ : ℂ)) :
    mellinInv σ (fun s => LSeries a s / (s * (s + 1))) (1 / x) = rieszMeanSum a x := by
  rw [mellinInv_LSeries_div_riesz hσ (one_div_pos.mpr hx) a ha,
    tsum_rieszMeanKernel_eq_rieszMeanSum hx]

end Riesz

end GoldbachCircleToolkit.RegularizedLSeriesMellin
