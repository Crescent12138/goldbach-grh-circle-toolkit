/-
Copyright (c) 2026 waw129420-tech. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

L1/L2 General Pure-Mathlib Analytic Number Theory Toolkit:
Complex-Exponent Abel Summation for Dirichlet Partial Sums (`weighted_sum_abel`),
Explicit Constant-Free Partial-Sum Norm Bounds (`sum_cpow_norm_le`, `sum_rpow_neg_le_of_lt_one`,
`sum_rpow_neg_le_of_gt_one`), Discrepancy Tail Integrability (`discrepancyTail_integrable`),
and Riesz Inverse Mellin Vertical Integrand Integrability (`riesz_inverse_integrand_integrable`).

Distilled and generalized from the community high-frequency cluster (`32–33` independent
occurrences across `CGandGameEngineLearner/goldbach-proofs`, Apache-2.0, including
`Conjectures/**` (commit `f2566a035f7d8d52d5a12e28e66f966e8c425e52`)), placed in
`GoldbachCircleToolkit.DirichletAbelTail` with zero external axioms.
-/
import Mathlib

open Complex Set MeasureTheory intervalIntegral
open scoped BigOperators Interval

namespace GoldbachCircleToolkit.DirichletAbelTail

/-! ### Section 1: Complex-Exponent Abel Summation -/

private lemma integral_cpow_neg_sub_one {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (s : ℂ) :
    s * (∫ u : ℝ in a..b, (u : ℂ) ^ (-s - 1)) = (a : ℂ) ^ (-s) - (b : ℂ) ^ (-s) := by
  by_cases hs : s = 0
  · subst hs
    simp [Complex.cpow_zero]
  · have hderiv : ∀ u ∈ Set.uIcc a b,
        HasDerivAt (fun x : ℝ => -((x : ℂ) ^ (-s)) / s) ((u : ℂ) ^ (-s - 1)) u := by
      intro u hu
      have hu_pos : 0 < u := lt_of_lt_of_le ha (Set.mem_Icc.mp (by rwa [Set.uIcc_of_le hab] at hu)).1
      have hre : 0 < (u : ℂ).re := by simpa using hu_pos
      have h2 : HasDerivAt (fun x : ℝ => (x : ℂ) ^ (-s)) ((-s) * (u : ℂ) ^ (-s - 1)) u := by
        simpa [mul_one] using
          ((hasDerivAt_id (u : ℂ)).cpow_const (c := -s) (Or.inl hre)).comp_ofReal
      have h3 : HasDerivAt (fun x : ℝ => -((x : ℂ) ^ (-s)) / s)
          (-((-s) * (u : ℂ) ^ (-s - 1)) / s) u := (h2.neg).div_const s
      have hval : -((-s) * (u : ℂ) ^ (-s - 1)) / s = (u : ℂ) ^ (-s - 1) := by
        field_simp [hs]
      rwa [hval] at h3
    have hint : IntervalIntegrable (fun u : ℝ => (u : ℂ) ^ (-s - 1)) volume a b := by
      refine ContinuousOn.intervalIntegrable ?_
      intro u hu
      have hu_pos : 0 < u := lt_of_lt_of_le ha (Set.mem_Icc.mp (by rwa [Set.uIcc_of_le hab] at hu)).1
      exact (Complex.continuous_ofReal.continuousAt.cpow continuousAt_const
        (Or.inl (by simpa using hu_pos))).continuousWithinAt
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    field_simp [hs]
    ring

/-- **Complex-Exponent Abel Summation for Dirichlet Partial Sums**:
For every `f : ℕ → ℂ`, `N : ℕ` with `1 ≤ N`, and `s : ℂ`,
`∑ n ∈ Finset.Icc 1 N, f n * (n : ℂ) ^ (-s) = (∑ n ∈ Finset.Icc 1 N, f n) * (N : ℂ) ^ (-s) + s * ∫ u in (1 : ℝ)..(N : ℝ), (∑ n ∈ Finset.Icc 1 ⌊u⌋₊, f n) * (u : ℂ) ^ (-s - 1)`.

Note: This is the `w(u) = (u : ℂ) ^ (-s)` specialization of Mathlib's
`sum_mul_eq_sub_integral_mul₀'` (`Mathlib/NumberTheory/AbelSummation.lean`), packaged here
directly in `intervalIntegral` form over `(1 : ℝ)..(N : ℝ)` for complex Dirichlet tails
(distinct from `ChebyshevKernelSieveKit.abel_sum_identity` and
`ExplicitChebyshevMertensKit.primeRecipSumIoc_abel_eq`). -/
theorem weighted_sum_abel (f : ℕ → ℂ) (N : ℕ) (hN : 1 ≤ N) (s : ℂ) :
    (∑ n ∈ Finset.Icc 1 N, f n * (n : ℂ) ^ (-s)) =
      (∑ n ∈ Finset.Icc 1 N, f n) * (N : ℂ) ^ (-s) +
        s * ∫ u : ℝ in (1 : ℝ)..(N : ℝ),
          (∑ n ∈ Finset.Icc 1 ⌊u⌋₊, f n) * (u : ℂ) ^ (-s - 1) := by
  have hcont_pow : ∀ a b : ℝ, 0 < a → a ≤ b →
      IntervalIntegrable (fun u : ℝ => (u : ℂ) ^ (-s - 1)) volume a b := by
    intro a b ha hab
    refine ContinuousOn.intervalIntegrable ?_
    intro u hu
    have hu_pos : 0 < u := lt_of_lt_of_le ha (Set.mem_Icc.mp (by rwa [Set.uIcc_of_le hab] at hu)).1
    exact (Complex.continuous_ofReal.continuousAt.cpow continuousAt_const
      (Or.inl (by simpa using hu_pos))).continuousWithinAt
  have hae_unit : ∀ m : ℕ,
      ∀ᵐ u : ℝ ∂volume, u ∈ Set.uIoc (m : ℝ) ((m + 1 : ℕ) : ℝ) →
        (∑ n ∈ Finset.Icc 1 ⌊u⌋₊, f n) * (u : ℂ) ^ (-s - 1) =
        (∑ n ∈ Finset.Icc 1 m, f n) * (u : ℂ) ^ (-s - 1) := by
    intro m
    have hle : (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ m
    have hne_end : ∀ᵐ u : ℝ ∂volume, u ≠ ((m + 1 : ℕ) : ℝ) := by
      rw [ae_iff]; simp
    filter_upwards [hne_end] with u hne hu
    rw [Set.uIoc_of_le hle] at hu
    have hlt : u < ((m + 1 : ℕ) : ℝ) := lt_of_le_of_ne hu.2 hne
    have hfl : ⌊u⌋₊ = m := by
      rw [Nat.floor_eq_iff (le_trans (Nat.cast_nonneg m) (le_of_lt hu.1))]
      exact ⟨le_of_lt hu.1, by simpa using hlt⟩
    rw [hfl]
  have hint_unit : ∀ m : ℕ, 1 ≤ m →
      IntervalIntegrable
        (fun u : ℝ => (∑ n ∈ Finset.Icc 1 ⌊u⌋₊, f n) * (u : ℂ) ^ (-s - 1))
        volume (m : ℝ) ((m + 1 : ℕ) : ℝ) := by
    intro m hm
    have hle : (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ m
    have hbase : IntervalIntegrable
        (fun u : ℝ => (∑ n ∈ Finset.Icc 1 m, f n) * (u : ℂ) ^ (-s - 1))
        volume (m : ℝ) ((m + 1 : ℕ) : ℝ) :=
      (hcont_pow (m : ℝ) ((m + 1 : ℕ) : ℝ) (Nat.cast_pos.mpr (by omega)) hle).const_mul _
    have hae_restr : (fun u : ℝ => (∑ n ∈ Finset.Icc 1 m, f n) * (u : ℂ) ^ (-s - 1)) =ᵐ[volume.restrict (Set.Ioc (m : ℝ) ((m + 1 : ℕ) : ℝ))]
        (fun u : ℝ => (∑ n ∈ Finset.Icc 1 ⌊u⌋₊, f n) * (u : ℂ) ^ (-s - 1)) := by
      change ∀ᵐ u : ℝ ∂volume.restrict (Set.Ioc (m : ℝ) ((m + 1 : ℕ) : ℝ)), _
      rw [MeasureTheory.ae_restrict_iff' measurableSet_Ioc]
      filter_upwards [hae_unit m] with u hu hmem
      exact (hu (by rwa [Set.uIoc_of_le hle])).symm
    refine ⟨hbase.1.congr hae_restr, ?_⟩
    simp [IntegrableOn]
  have hint_prefix_all : ∀ M : ℕ, 1 ≤ M →
      IntervalIntegrable
        (fun u : ℝ => (∑ n ∈ Finset.Icc 1 ⌊u⌋₊, f n) * (u : ℂ) ^ (-s - 1))
        volume (1 : ℝ) (M : ℝ) := by
    intro M hM
    induction M, hM using Nat.le_induction with
    | base => simp
    | succ m hm ihm => exact ihm.trans (hint_unit m hm)
  induction N, hN using Nat.le_induction with
  | base =>
    simp
  | succ k hk ih =>
    have hint_step := hint_unit k hk
    have hint_prefix := hint_prefix_all k hk
    have hsplit : (∫ u : ℝ in (1 : ℝ)..((k + 1 : ℕ) : ℝ),
          (∑ n ∈ Finset.Icc 1 ⌊u⌋₊, f n) * (u : ℂ) ^ (-s - 1)) =
        (∫ u : ℝ in (1 : ℝ)..(k : ℝ),
          (∑ n ∈ Finset.Icc 1 ⌊u⌋₊, f n) * (u : ℂ) ^ (-s - 1)) +
        (∫ u : ℝ in (k : ℝ)..((k + 1 : ℕ) : ℝ),
          (∑ n ∈ Finset.Icc 1 ⌊u⌋₊, f n) * (u : ℂ) ^ (-s - 1)) :=
      (intervalIntegral.integral_add_adjacent_intervals hint_prefix hint_step).symm
    have hstep_val : s * (∫ u : ℝ in (k : ℝ)..((k + 1 : ℕ) : ℝ),
          (∑ n ∈ Finset.Icc 1 ⌊u⌋₊, f n) * (u : ℂ) ^ (-s - 1)) =
        (∑ n ∈ Finset.Icc 1 k, f n) * ((k : ℂ) ^ (-s) - ((k + 1 : ℕ) : ℂ) ^ (-s)) := by
      rw [intervalIntegral.integral_congr_ae (hae_unit k)]
      rw [intervalIntegral.integral_const_mul, ← mul_assoc, mul_comm s, mul_assoc,
        integral_cpow_neg_sub_one (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast Nat.le_succ k) s]
      simp only [Complex.ofReal_natCast]
    have hIcc_succ : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnotmem : k + 1 ∉ Finset.Icc 1 k := by simp
    rw [hIcc_succ, Finset.sum_insert hnotmem, Finset.sum_insert hnotmem, ih, hsplit, mul_add, hstep_val]
    ring

/-! ### Section 2: Explicit Constant-Free Dirichlet Partial Sum Norm Bounds -/

/-- General norm bound for a weighted Dirichlet partial sum in terms of `∑ n^{-σ}`. -/
theorem sum_cpow_norm_le_of_re_ge {f : ℕ → ℂ} {B σ : ℝ} {s : ℂ} (N : ℕ)
    (hB : ∀ n ∈ Finset.Icc 1 N, ‖f n‖ ≤ B) (hσ : σ ≤ s.re) :
    ‖∑ n ∈ Finset.Icc 1 N, f n * (n : ℂ) ^ (-s)‖ ≤ B * ∑ n ∈ Finset.Icc 1 N, (n : ℝ) ^ (-σ) := by
  rw [Finset.mul_sum]
  refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun n hn => ?_)
  have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hcpow : ‖(n : ℂ) ^ (-s)‖ = (n : ℝ) ^ (-s.re) := by
    have hcast : ((n : ℝ) : ℂ) = (n : ℂ) := Complex.ofReal_natCast n
    rw [← hcast, Complex.norm_cpow_eq_rpow_re_of_pos hn_pos, Complex.neg_re]
  rw [norm_mul, hcpow]
  have hrpow_le : (n : ℝ) ^ (-s.re) ≤ (n : ℝ) ^ (-σ) :=
    Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hn1) (neg_le_neg hσ)
  exact le_trans (mul_le_mul_of_nonneg_right (hB n hn) (Real.rpow_nonneg (le_of_lt hn_pos) _))
    (mul_le_mul_of_nonneg_left hrpow_le (le_trans (norm_nonneg (f n)) (hB n hn)))

/-- Integral comparison bound for `∑_{n=1}^N n^{-σ}` when `0 ≤ σ < 1`:
`∑ n ∈ Finset.Icc 1 N, (n : ℝ) ^ (-σ) ≤ (N : ℝ) ^ (1 - σ) / (1 - σ)`. -/
theorem sum_rpow_neg_le_of_lt_one {σ : ℝ} (hσ0 : 0 ≤ σ) (hσ1 : σ < 1) (N : ℕ) :
    (∑ n ∈ Finset.Icc 1 N, (n : ℝ) ^ (-σ)) ≤ (N : ℝ) ^ (1 - σ) / (1 - σ) := by
  have h1σ : 0 < 1 - σ := sub_pos.mpr hσ1
  induction N with
  | zero =>
    simp [Real.zero_rpow (ne_of_gt h1σ)]
  | succ k ih =>
    have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnotmem : k + 1 ∉ Finset.Icc 1 k := by simp
    rw [hIcc, Finset.sum_insert hnotmem]
    have hstep : ((k + 1 : ℕ) : ℝ) ^ (-σ) ≤
        (((k + 1 : ℕ) : ℝ) ^ (1 - σ) - (k : ℝ) ^ (1 - σ)) / (1 - σ) := by
      by_cases hk0 : k = 0
      · subst hk0
        simp only [Nat.zero_add, Nat.cast_one, Real.one_rpow, Nat.cast_zero,
          Real.zero_rpow (ne_of_gt h1σ), sub_zero]
        exact (le_div_iff₀ h1σ).mpr (by linarith)
      · have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
        have hlt : (k : ℝ) < ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_self k
        have hcont : ContinuousOn (fun u : ℝ => u ^ (1 - σ)) (Set.Icc (k : ℝ) ((k + 1 : ℕ) : ℝ)) := by
          intro u hu
          have hu_pos : 0 < u := lt_of_lt_of_le hk_pos hu.1
          exact (Real.continuousAt_rpow_const u (1 - σ) (Or.inl (ne_of_gt hu_pos))).continuousWithinAt
        have hdiff : ∀ u ∈ Set.Ioo (k : ℝ) ((k + 1 : ℕ) : ℝ),
            HasDerivAt (fun x : ℝ => x ^ (1 - σ)) ((1 - σ) * u ^ (-σ)) u := by
          intro u hu
          have hu_pos : 0 < u := lt_trans hk_pos hu.1
          have h := Real.hasDerivAt_rpow_const (p := 1 - σ) (Or.inl (ne_of_gt hu_pos))
          have hexp : 1 - σ - 1 = -σ := by ring
          rwa [hexp] at h
        rcases exists_hasDerivAt_eq_slope (fun u : ℝ => u ^ (1 - σ))
            (fun u => (1 - σ) * u ^ (-σ)) hlt hcont hdiff with ⟨c, hc, hc_eq⟩
        have hdiff1 : ((k + 1 : ℕ) : ℝ) - (k : ℝ) = 1 := by push_cast; ring
        rw [hdiff1, div_one] at hc_eq
        have hc_pos : 0 < c := lt_trans hk_pos hc.1
        have hmono : ((k + 1 : ℕ) : ℝ) ^ (-σ) ≤ c ^ (-σ) :=
          Real.rpow_le_rpow_of_nonpos hc_pos (le_of_lt hc.2) (neg_nonpos.mpr hσ0)
        rw [le_div_iff₀ h1σ, ← hc_eq]
        nlinarith
    have hcomb : (k : ℝ) ^ (1 - σ) / (1 - σ) +
        (((k + 1 : ℕ) : ℝ) ^ (1 - σ) - (k : ℝ) ^ (1 - σ)) / (1 - σ) =
        ((k + 1 : ℕ) : ℝ) ^ (1 - σ) / (1 - σ) := by ring
    linarith

/-- Explicit constant-free bound for `‖∑_{n=1}^N f(n) n^{-s}‖` when `‖f(n)‖ ≤ 1` and
`1 - ε ≤ s.re` (`0 < ε ≤ 1`):
`‖∑ n ∈ Finset.Icc 1 N, f n * (n : ℂ) ^ (-s)‖ ≤ (N : ℝ) ^ ε / ε`. -/
theorem sum_cpow_norm_le {f : ℕ → ℂ} {ε : ℝ} {s : ℂ} (N : ℕ)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hf : ∀ n ∈ Finset.Icc 1 N, ‖f n‖ ≤ 1) (hs : 1 - ε ≤ s.re) :
    ‖∑ n ∈ Finset.Icc 1 N, f n * (n : ℂ) ^ (-s)‖ ≤ (N : ℝ) ^ ε / ε := by
  have h1 := sum_cpow_norm_le_of_re_ge N hf hs
  rw [one_mul] at h1
  have h2 := sum_rpow_neg_le_of_lt_one (σ := 1 - ε) (by linarith) (by linarith) N
  have hexp : 1 - (1 - ε) = ε := by ring
  rw [hexp] at h2
  exact le_trans h1 h2

/-- Integral comparison bound for `∑_{n=1}^N n^{-σ}` when `1 < σ`:
`∑ n ∈ Finset.Icc 1 N, (n : ℝ) ^ (-σ) ≤ 1 + 1 / (σ - 1)`. -/
theorem sum_rpow_neg_le_of_gt_one {σ : ℝ} (hσ : 1 < σ) (N : ℕ) :
    (∑ n ∈ Finset.Icc 1 N, (n : ℝ) ^ (-σ)) ≤ 1 + 1 / (σ - 1) := by
  have hσ1 : 0 < σ - 1 := sub_pos.mpr hσ
  have hstrong : ∀ M : ℕ, 1 ≤ M →
      (∑ n ∈ Finset.Icc 1 M, (n : ℝ) ^ (-σ)) ≤ 1 + (1 - (M : ℝ) ^ (1 - σ)) / (σ - 1) := by
    intro M hM
    induction M, hM using Nat.le_induction with
    | base => simp
    | succ k hk ih =>
      have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnotmem : k + 1 ∉ Finset.Icc 1 k := by simp
      rw [hIcc, Finset.sum_insert hnotmem]
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
      have hlt : (k : ℝ) < ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_self k
      have hcont : ContinuousOn (fun u : ℝ => -(u ^ (1 - σ))) (Set.Icc (k : ℝ) ((k + 1 : ℕ) : ℝ)) := by
        intro u hu
        have hu_pos : 0 < u := lt_of_lt_of_le hk_pos hu.1
        exact (Real.continuousAt_rpow_const u (1 - σ) (Or.inl (ne_of_gt hu_pos))).neg.continuousWithinAt
      have hdiff : ∀ u ∈ Set.Ioo (k : ℝ) ((k + 1 : ℕ) : ℝ),
          HasDerivAt (fun x : ℝ => -(x ^ (1 - σ))) ((σ - 1) * u ^ (-σ)) u := by
        intro u hu
        have hu_pos : 0 < u := lt_trans hk_pos hu.1
        have h := (Real.hasDerivAt_rpow_const (p := 1 - σ) (Or.inl (ne_of_gt hu_pos))).neg
        have hval : -((1 - σ) * u ^ (1 - σ - 1)) = (σ - 1) * u ^ (-σ) := by
          have hexp : 1 - σ - 1 = -σ := by ring
          rw [hexp]; ring
        rwa [hval] at h
      rcases exists_hasDerivAt_eq_slope (fun u : ℝ => -(u ^ (1 - σ)))
          (fun u => (σ - 1) * u ^ (-σ)) hlt hcont hdiff with ⟨c, hc, hc_eq⟩
      have hdiff1 : ((k + 1 : ℕ) : ℝ) - (k : ℝ) = 1 := by push_cast; ring
      rw [hdiff1, div_one] at hc_eq
      have hc_pos : 0 < c := lt_trans hk_pos hc.1
      have hmono : ((k + 1 : ℕ) : ℝ) ^ (-σ) ≤ c ^ (-σ) :=
        Real.rpow_le_rpow_of_nonpos hc_pos (le_of_lt hc.2) (by linarith)
      have hstep : ((k + 1 : ℕ) : ℝ) ^ (-σ) ≤
          ((k : ℝ) ^ (1 - σ) - ((k + 1 : ℕ) : ℝ) ^ (1 - σ)) / (σ - 1) := by
        rw [le_div_iff₀ hσ1]
        have hmul : (σ - 1) * ((k + 1 : ℕ) : ℝ) ^ (-σ) ≤ (σ - 1) * c ^ (-σ) :=
          mul_le_mul_of_nonneg_left hmono (le_of_lt hσ1)
        linarith
      have hcomb : (1 - (k : ℝ) ^ (1 - σ)) / (σ - 1) +
          ((k : ℝ) ^ (1 - σ) - ((k + 1 : ℕ) : ℝ) ^ (1 - σ)) / (σ - 1) =
          (1 - ((k + 1 : ℕ) : ℝ) ^ (1 - σ)) / (σ - 1) := by ring
      linarith
  cases N with
  | zero =>
    simp; positivity
  | succ m =>
    have h1 := hstrong (m + 1) (Nat.succ_pos m)
    have hpow_nonneg : 0 ≤ ((m + 1 : ℕ) : ℝ) ^ (1 - σ) :=
      Real.rpow_nonneg (Nat.cast_nonneg _) _
    have hdiv : (1 - ((m + 1 : ℕ) : ℝ) ^ (1 - σ)) / (σ - 1) ≤ 1 / (σ - 1) :=
      div_le_div_of_nonneg_right (by linarith) (le_of_lt hσ1)
    linarith

/-! ### Section 3: Discrepancy Tail & Riesz Inverse Mellin Integrability -/

/-- **Discrepancy Tail Integrability on `[1, ∞)`**:
If `E : ℝ → ℂ` is `AEStronglyMeasurable` on `Set.Ici (1 : ℝ)` and satisfies a power bound
`‖E u‖ ≤ C * u ^ α` for all `u ≥ 1`, then `u ↦ E u * (u : ℂ) ^ (-s - 1)` is
`IntegrableOn` `Set.Ici (1 : ℝ)` whenever `α < s.re`. -/
theorem discrepancyTail_integrable {E : ℝ → ℂ} {C α : ℝ} {s : ℂ}
    (hα : α < s.re)
    (hmeas : AEStronglyMeasurable E (volume.restrict (Set.Ici (1 : ℝ))))
    (hbound : ∀ u ∈ Set.Ici (1 : ℝ), ‖E u‖ ≤ C * u ^ α) :
    IntegrableOn (fun u : ℝ => E u * (u : ℂ) ^ (-s - 1)) (Set.Ici (1 : ℝ)) volume := by
  have hpow_int : IntegrableOn (fun u : ℝ => u ^ (α - s.re - 1)) (Set.Ioi (1 : ℝ)) volume :=
    integrableOn_Ioi_rpow_of_lt (by linarith) (by norm_num)
  have hpow_Ici : IntegrableOn (fun u : ℝ => C * u ^ (α - s.re - 1)) (Set.Ici (1 : ℝ)) volume :=
    ((integrableOn_Ici_iff_integrableOn_Ioi).mpr hpow_int).const_mul C
  have hcpow_meas : AEStronglyMeasurable (fun u : ℝ => (u : ℂ) ^ (-s - 1))
      (volume.restrict (Set.Ici (1 : ℝ))) := by
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ici
    intro u hu
    have hu_pos : 0 < u := lt_of_lt_of_le zero_lt_one hu
    exact (Complex.continuous_ofReal.continuousAt.cpow continuousAt_const
      (Or.inl (by simpa using hu_pos))).continuousWithinAt
  refine hpow_Ici.mono' (hmeas.mul hcpow_meas) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ici] with u hu
  have hu_pos : 0 < u := lt_of_lt_of_le zero_lt_one hu
  have hnorm_cpow : ‖(u : ℂ) ^ (-s - 1)‖ = u ^ (-s.re - 1) := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hu_pos]
    simp
  rw [norm_mul, hnorm_cpow]
  calc ‖E u‖ * u ^ (-s.re - 1)
      ≤ (C * u ^ α) * u ^ (-s.re - 1) :=
        mul_le_mul_of_nonneg_right (hbound u hu) (Real.rpow_nonneg (le_of_lt hu_pos) _)
    _ = C * (u ^ α * u ^ (-s.re - 1)) := by ring
    _ = C * u ^ (α - s.re - 1) := by
        rw [← Real.rpow_add hu_pos]
        congr 2; ring

/-- **Riesz Inverse Mellin Vertical Integrand Integrability**:
For any `c > 0` and `x > 0`, the vertical inverse-Mellin Riesz kernel
`t ↦ x ^ (c + t * I) / ((c + t * I) * (c + t * I + 1))` is `Integrable` on `ℝ`. -/
theorem riesz_inverse_integrand_integrable {c x : ℝ} (hc : 0 < c) (hx : 0 < x) :
    Integrable (fun t : ℝ =>
      (x : ℂ) ^ ((c : ℂ) + (t : ℂ) * Complex.I) /
        (((c : ℂ) + (t : ℂ) * Complex.I) * ((c : ℂ) + (t : ℂ) * Complex.I + 1))) volume := by
  have hdom_base : Integrable (fun t : ℝ => (1 + (t / c) ^ 2)⁻¹) volume := by
    have h1 : Integrable (fun u : ℝ => (1 + u ^ 2)⁻¹) volume := integrable_inv_one_add_sq
    simpa [div_eq_mul_inv] using h1.comp_div (ne_of_gt hc)
  have hdom : Integrable (fun t : ℝ => (x ^ c / c ^ 2) * (1 + (t / c) ^ 2)⁻¹) volume :=
    hdom_base.const_mul (x ^ c / c ^ 2)
  have hline : Continuous (fun t : ℝ => (c : ℂ) + (t : ℂ) * Complex.I) :=
    continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  have hx_ne : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hx)
  have hcpow_cont : Continuous (fun t : ℝ => (x : ℂ) ^ ((c : ℂ) + (t : ℂ) * Complex.I)) := by
    have heq : (fun t : ℝ => (x : ℂ) ^ ((c : ℂ) + (t : ℂ) * Complex.I)) =
        (fun t : ℝ => Complex.exp (Complex.log (x : ℂ) * ((c : ℂ) + (t : ℂ) * Complex.I))) := by
      ext t; exact Complex.cpow_def_of_ne_zero hx_ne _
    rw [heq]
    exact Complex.continuous_exp.comp (continuous_const.mul hline)
  have hden_cont : Continuous (fun t : ℝ =>
      ((c : ℂ) + (t : ℂ) * Complex.I) * ((c : ℂ) + (t : ℂ) * Complex.I + 1)) :=
    hline.mul (hline.add continuous_const)
  have hden_ne : ∀ t : ℝ,
      ((c : ℂ) + (t : ℂ) * Complex.I) * ((c : ℂ) + (t : ℂ) * Complex.I + 1) ≠ 0 := by
    intro t
    refine mul_ne_zero ?_ ?_
    · intro h0; have := congrArg Complex.re h0; simp at this; linarith
    · intro h0; have := congrArg Complex.re h0; simp at this; linarith
  have hcont : Continuous (fun t : ℝ =>
      (x : ℂ) ^ ((c : ℂ) + (t : ℂ) * Complex.I) /
        (((c : ℂ) + (t : ℂ) * Complex.I) * ((c : ℂ) + (t : ℂ) * Complex.I + 1))) :=
    hcpow_cont.div hden_cont hden_ne
  refine hdom.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun t => ?_)
  have hnum : ‖(x : ℂ) ^ ((c : ℂ) + (t : ℂ) * Complex.I)‖ = x ^ c := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hx]
    simp
  have hden1 : ‖(c : ℂ) + (t : ℂ) * Complex.I‖ ^ 2 = c ^ 2 + t ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp [sq]
  have hden2 : c ^ 2 + t ^ 2 ≤ ‖(c : ℂ) + (t : ℂ) * Complex.I + 1‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
      add_zero, one_re, add_im, mul_im, zero_add, one_im]
    nlinarith
  have hden_ge : c ^ 2 + t ^ 2 ≤
      ‖(c : ℂ) + (t : ℂ) * Complex.I‖ * ‖(c : ℂ) + (t : ℂ) * Complex.I + 1‖ := by
    have h1 : ‖(c : ℂ) + (t : ℂ) * Complex.I‖ ≤ ‖(c : ℂ) + (t : ℂ) * Complex.I + 1‖ := by
      nlinarith [norm_nonneg ((c : ℂ) + (t : ℂ) * Complex.I),
        norm_nonneg ((c : ℂ) + (t : ℂ) * Complex.I + 1)]
    have hsq : c ^ 2 + t ^ 2 = ‖(c : ℂ) + (t : ℂ) * Complex.I‖ * ‖(c : ℂ) + (t : ℂ) * Complex.I‖ := by
      rw [← sq, hden1]
    rw [hsq]
    exact mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
  rw [norm_div, norm_mul, hnum]
  have hpos : 0 < c ^ 2 + t ^ 2 := by positivity
  calc x ^ c / (‖(c : ℂ) + (t : ℂ) * Complex.I‖ * ‖(c : ℂ) + (t : ℂ) * Complex.I + 1‖)
      ≤ x ^ c / (c ^ 2 + t ^ 2) :=
        div_le_div_of_nonneg_left (Real.rpow_nonneg (le_of_lt hx) c) hpos hden_ge
    _ = (x ^ c / c ^ 2) * (1 + (t / c) ^ 2)⁻¹ := by
        have hc2 : c ^ 2 ≠ 0 := by positivity
        field_simp [ne_of_gt hc, hc2]

end GoldbachCircleToolkit.DirichletAbelTail
