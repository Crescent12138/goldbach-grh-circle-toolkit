/-
Copyright (c) 2026 Goldbach Proofs Third-Party Resources Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

L2 General Pure-Mathlib Analytic Number Theory Toolkit:
Exact Prime-Factor Decomposition and Explicit Upper Bounds for Non-Coprime von Mangoldt Sums
`∑_{n ≤ X, ¬Coprime n q} Λ(n) ≤ (log₂ X) * log q`, paired with the Fast-Converging Hyperbolic
Logarithm Series `∑_{k=0}^∞ (2 / (2k+1)) * (2a+1)^{-(2k+1)} = log(1 + a⁻¹)` and Explicit
Two-Sided Partial-Sum Tail Bounds.

Distilled and generalized from the community high-frequency cluster (`32` independent
occurrences across `CGandGameEngineLearner/goldbach-proofs`, Apache-2.0, including
`Conjectures/Cuts/Task99e80d58f6e0903252cdff36.lean` and
`Conjectures/Cuts/Task01328955a27ca54fdae69a1e.lean`), placed in
`GoldbachCircleToolkit.VonMangoldtLogSeries` with zero external axioms.
-/
import Mathlib

open Real Filter Topology
open scoped BigOperators

namespace GoldbachCircleToolkit.VonMangoldtLogSeries

/-! ### Section 1: Non-Coprime von Mangoldt Sums -/

private lemma prod_primeFactors_le (q : ℕ) (hq : 1 ≤ q) :
    (∏ p ∈ q.primeFactors, p) ≤ q := by
  have hdvd : (∏ p ∈ q.primeFactors, p) ∣ q := Nat.prod_primeFactors_dvd q
  exact Nat.le_of_dvd (by omega) hdvd

private lemma sum_log_primeFactors_le (q : ℕ) (hq : 1 ≤ q) :
    ∑ p ∈ q.primeFactors, Real.log (p : ℝ) ≤ Real.log (q : ℝ) := by
  have hpos : ∀ p ∈ q.primeFactors, (0 : ℝ) < (p : ℝ) := fun p hp =>
    Nat.cast_pos.mpr (Nat.prime_of_mem_primeFactors hp).pos
  have hlog_prod : Real.log (∏ p ∈ q.primeFactors, (p : ℝ)) =
      ∑ p ∈ q.primeFactors, Real.log (p : ℝ) := by
    rw [Real.log_prod (fun p hp => ne_of_gt (hpos p hp))]
  rw [← hlog_prod, ← Nat.cast_prod]
  have hprod_pos : (0 : ℝ) < ((∏ p ∈ q.primeFactors, p : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos)
  exact Real.log_le_log hprod_pos (Nat.cast_le.mpr (prod_primeFactors_le q hq))

private lemma nat_log_le_nat_log_two {p N : ℕ} (hp : 2 ≤ p) :
    Nat.log p N ≤ Nat.log 2 N := by
  by_cases hN : N = 0
  · subst hN; simp
  · exact Nat.le_log_of_pow_le (by norm_num)
      (le_trans (Nat.pow_le_pow_left hp _) (Nat.pow_log_le_self p hN))

private lemma minFac_prime_pow {p k : ℕ} (hp : p.Prime) (hk : k ≠ 0) :
    (p ^ k).minFac = p := by
  have hne1 : p ^ k ≠ 1 := by
    intro h1
    have hlt : 1 < p ^ k := one_lt_pow₀ hp.one_lt hk
    omega
  have hmf_prime : (p ^ k).minFac.Prime := Nat.minFac_prime hne1
  have hdvd : (p ^ k).minFac ∣ p ^ k := Nat.minFac_dvd (p ^ k)
  have hdvd_p : (p ^ k).minFac ∣ p := hmf_prime.dvd_of_dvd_pow hdvd
  exact (hp.eq_one_or_self_of_dvd _ hdvd_p).resolve_left hmf_prime.ne_one

/-- **Exact Prime-Factor Identity for the Non-Coprime von Mangoldt Sum**:
For any `N, q : ℕ` with `1 ≤ q`,
`∑ n ∈ (Finset.Icc 1 N).filter (fun n => ¬ Nat.Coprime n q), Λ(n) = ∑ p ∈ q.primeFactors, (Nat.log p N : ℝ) * Real.log p`. -/
theorem vonMangoldt_noncoprime_sum_eq (N q : ℕ) (hq : 1 ≤ q) :
    (∑ n ∈ (Finset.Icc 1 N).filter (fun n => ¬ Nat.Coprime n q),
      ArithmeticFunction.vonMangoldt n) =
    ∑ p ∈ q.primeFactors, (Nat.log p N : ℝ) * Real.log (p : ℝ) := by
  classical
  have hq0 : q ≠ 0 := by omega
  set S : Finset ℕ := (Finset.Icc 1 N).filter (fun n => ¬ Nat.Coprime n q)
  set T : Finset (ℕ × ℕ) :=
    q.primeFactors.biUnion (fun p => (Finset.Icc 1 (Nat.log p N)).image (fun k => (p, k)))
  have hT_sum : (∑ pk ∈ T, Real.log (pk.1 : ℝ)) =
      ∑ p ∈ q.primeFactors, (Nat.log p N : ℝ) * Real.log (p : ℝ) := by
    rw [Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.sum_image (fun _ _ _ _ h => (Prod.mk.inj h).2)]
      simp [Nat.card_Icc]
    · intro p₁ _ p₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_image] at hx1 hx2
      rcases hx1 with ⟨_, _, rfl⟩
      rcases hx2 with ⟨_, _, hEq⟩
      exact hne (Prod.mk.inj hEq).1.symm
  rw [← hT_sum]
  have hS_filter : (∑ n ∈ S, ArithmeticFunction.vonMangoldt n) =
      ∑ n ∈ S.filter IsPrimePow, ArithmeticFunction.vonMangoldt n := by
    symm
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun n _ => ?_
    by_cases hpp : IsPrimePow n
    · simp [hpp]
    · simp [hpp, ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hpp]
  rw [hS_filter]
  refine Finset.sum_bij'
    (fun n _ => (n.minFac, Nat.log n.minFac n))
    (fun pk _ => pk.1 ^ pk.2)
    ?_ ?_ ?_ ?_ ?_
  · intro n hn
    simp only [S, Finset.mem_filter, Finset.mem_Icc] at hn
    rcases hn with ⟨⟨⟨_, hnN⟩, hncop⟩, hpp⟩
    rcases hpp with ⟨p, k, hp, hk, rfl⟩
    have hpN : p.Prime := hp.nat_prime
    have hmin : (p ^ k).minFac = p := minFac_prime_pow hpN (by omega)
    have hlog : Nat.log p (p ^ k) = k := Nat.log_pow hpN.one_lt k
    have hp_dvd_q : p ∣ q := by
      by_contra hnd
      have hcop_p : Nat.Coprime p q := hpN.coprime_iff_not_dvd.mpr hnd
      exact hncop (hcop_p.pow_left k)
    have hp_mem : p ∈ q.primeFactors := Nat.mem_primeFactors.mpr ⟨hpN, hp_dvd_q, hq0⟩
    have hk_le : k ≤ Nat.log p N := by
      have h1 : Nat.log p (p ^ k) ≤ Nat.log p N := Nat.log_mono_right hnN
      rwa [hlog] at h1
    simp only [T, Finset.mem_biUnion, Finset.mem_image, Finset.mem_Icc]
    exact ⟨p, hp_mem, k, ⟨hk, hk_le⟩, by simp [hmin, hlog]⟩
  · intro pk hpk
    simp only [T, Finset.mem_biUnion, Finset.mem_image, Finset.mem_Icc] at hpk
    rcases hpk with ⟨p, hp_mem, k, ⟨hk1, hk_le⟩, rfl⟩
    have hpN : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
    have hp_dvd_q : p ∣ q := Nat.dvd_of_mem_primeFactors hp_mem
    have hpow_le : p ^ k ≤ N := by
      have hN0 : N ≠ 0 := by
        intro h0; subst h0; simp at hk_le; omega
      exact le_trans (Nat.pow_le_pow_right hpN.pos hk_le) (Nat.pow_log_le_self p hN0)
    have hpow_pos : 1 ≤ p ^ k := Nat.one_le_pow k p hpN.pos
    have hncop : ¬ Nat.Coprime (p ^ k) q := by
      intro hcop
      have hd : p ∣ Nat.gcd (p ^ k) q := Nat.dvd_gcd (dvd_pow_self p (by omega)) hp_dvd_q
      rw [hcop.gcd_eq_one] at hd
      exact hpN.not_dvd_one hd
    have hpp : IsPrimePow (p ^ k) := hpN.isPrimePow.pow (by omega)
    simp only [S, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨⟨hpow_pos, hpow_le⟩, hncop⟩, hpp⟩
  · intro n hn
    simp only [S, Finset.mem_filter] at hn
    rcases hn.2 with ⟨p, k, hp, hk, rfl⟩
    have hpN : p.Prime := hp.nat_prime
    rw [minFac_prime_pow hpN (by omega), Nat.log_pow hpN.one_lt k]
  · intro pk hpk
    simp only [T, Finset.mem_biUnion, Finset.mem_image, Finset.mem_Icc] at hpk
    rcases hpk with ⟨p, hp_mem, k, ⟨hk1, _⟩, rfl⟩
    have hpN : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
    ext
    · exact minFac_prime_pow hpN (by omega)
    · rw [minFac_prime_pow hpN (by omega), Nat.log_pow hpN.one_lt k]
  · intro n hn
    simp only [S, Finset.mem_filter] at hn
    rcases hn.2 with ⟨p, k, hp, hk, rfl⟩
    have hpN : p.Prime := hp.nat_prime
    rw [ArithmeticFunction.vonMangoldt_apply_pow (by omega),
      ArithmeticFunction.vonMangoldt_apply_prime hpN, minFac_prime_pow hpN (by omega)]

/-- **Non-Coprime von Mangoldt Upper Bound (Natural Cutoff `N`)**:
For every `N, q : ℕ` with `1 ≤ q`,
`∑ n ∈ (Finset.Icc 1 N).filter (fun n => ¬ Nat.Coprime n q), Λ(n) ≤ (Nat.log 2 N : ℝ) * Real.log q`. -/
theorem vonMangoldt_noncoprime_sum_le_nat (N q : ℕ) (hq : 1 ≤ q) :
    (∑ n ∈ (Finset.Icc 1 N).filter (fun n => ¬ Nat.Coprime n q),
      ArithmeticFunction.vonMangoldt n) ≤
    (Nat.log 2 N : ℝ) * Real.log (q : ℝ) := by
  rw [vonMangoldt_noncoprime_sum_eq N q hq]
  calc (∑ p ∈ q.primeFactors, (Nat.log p N : ℝ) * Real.log (p : ℝ))
      ≤ ∑ p ∈ q.primeFactors, (Nat.log 2 N : ℝ) * Real.log (p : ℝ) := by
        refine Finset.sum_le_sum fun p hp => ?_
        have hpN : p.Prime := Nat.prime_of_mem_primeFactors hp
        have hlog_nonneg : 0 ≤ Real.log (p : ℝ) :=
          Real.log_nonneg (Nat.one_le_cast.mpr hpN.one_le)
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (nat_log_le_nat_log_two hpN.two_le)) hlog_nonneg
    _ = (Nat.log 2 N : ℝ) * ∑ p ∈ q.primeFactors, Real.log (p : ℝ) := by
        rw [Finset.mul_sum]
    _ ≤ (Nat.log 2 N : ℝ) * Real.log (q : ℝ) :=
        mul_le_mul_of_nonneg_left (sum_log_primeFactors_le q hq) (Nat.cast_nonneg _)

/-- **Non-Coprime von Mangoldt Upper Bound (Real Cutoff `X ≥ 1`)**:
For every `X : ℝ` with `1 ≤ X` and `q : ℕ` with `1 ≤ q`,
`∑ n ∈ (Finset.Icc 1 ⌊X⌋₊).filter (fun n => ¬ Nat.Coprime n q), Λ(n) ≤ (Real.log X / Real.log 2) * Real.log q`. -/
theorem vonMangoldt_noncoprime_sum_le {X : ℝ} (hX : 1 ≤ X) (q : ℕ) (hq : 1 ≤ q) :
    (∑ n ∈ (Finset.Icc 1 ⌊X⌋₊).filter (fun n => ¬ Nat.Coprime n q),
      ArithmeticFunction.vonMangoldt n) ≤
    (Real.log X / Real.log 2) * Real.log (q : ℝ) := by
  have h1 := vonMangoldt_noncoprime_sum_le_nat ⌊X⌋₊ q hq
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hfl_pos : 0 < ⌊X⌋₊ := Nat.floor_pos.mpr hX
  have hpow : ((2 ^ Nat.log 2 ⌊X⌋₊ : ℕ) : ℝ) ≤ X := by
    have hle : 2 ^ Nat.log 2 ⌊X⌋₊ ≤ ⌊X⌋₊ := Nat.pow_log_le_self 2 (by omega)
    exact le_trans (Nat.cast_le.mpr hle) (Nat.floor_le (by linarith))
  have hlog_le : (Nat.log 2 ⌊X⌋₊ : ℝ) ≤ Real.log X / Real.log 2 := by
    have hpos : (0 : ℝ) < ((2 ^ Nat.log 2 ⌊X⌋₊ : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (pow_pos (by norm_num) _)
    have hlog := Real.log_le_log hpos hpow
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at hlog
    exact (le_div_iff₀ hlog2_pos).mpr hlog
  have hlogq_nonneg : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (Nat.one_le_cast.mpr hq)
  exact le_trans h1 (mul_le_mul_of_nonneg_right hlog_le hlogq_nonneg)

/-- **Prime-Factor Count Bound for Non-Coprime von Mangoldt Sums**:
For every `N, q : ℕ` with `1 ≤ N` and `1 ≤ q`,
`∑ n ∈ (Finset.Icc 1 N).filter (fun n => ¬ Nat.Coprime n q), Λ(n) ≤ (q.primeFactors.card : ℝ) * Real.log N`. -/
theorem vonMangoldt_noncoprime_sum_le_omega_mul_log {N q : ℕ} (hN : 1 ≤ N) (hq : 1 ≤ q) :
    (∑ n ∈ (Finset.Icc 1 N).filter (fun n => ¬ Nat.Coprime n q),
      ArithmeticFunction.vonMangoldt n) ≤
    (q.primeFactors.card : ℝ) * Real.log (N : ℝ) := by
  rw [vonMangoldt_noncoprime_sum_eq N q hq]
  calc (∑ p ∈ q.primeFactors, (Nat.log p N : ℝ) * Real.log (p : ℝ))
      ≤ ∑ _p ∈ q.primeFactors, Real.log (N : ℝ) := by
        refine Finset.sum_le_sum fun p hp => ?_
        have hpN : p.Prime := Nat.prime_of_mem_primeFactors hp
        have hpow : ((p ^ Nat.log p N : ℕ) : ℝ) ≤ (N : ℝ) :=
          Nat.cast_le.mpr (Nat.pow_log_le_self p (by omega))
        have hpow_pos : (0 : ℝ) < ((p ^ Nat.log p N : ℕ) : ℝ) :=
          Nat.cast_pos.mpr (pow_pos hpN.pos _)
        have hlog := Real.log_le_log hpow_pos hpow
        simpa [Nat.cast_pow, Real.log_pow] using hlog
    _ = (q.primeFactors.card : ℝ) * Real.log (N : ℝ) := by
        simp

/-! ### Section 2: Hyperbolic Logarithm Series and Explicit Two-Sided Tail Bounds -/

/-- **Hyperbolic Arctanh Logarithm Series**:
For every `x : ℝ` with `|x| < 1`,
`HasSum (fun k : ℕ => (2 : ℝ) / (2 * k + 1 : ℝ) * x ^ (2 * k + 1)) (Real.log ((1 + x) / (1 - x)))`. -/
theorem hasSum_log_one_add_div_one_sub {x : ℝ} (hx : |x| < 1) :
    HasSum (fun k : ℕ => (2 : ℝ) / (2 * k + 1 : ℝ) * x ^ (2 * k + 1))
      (Real.log ((1 + x) / (1 - x))) := by
  have hx1 : 0 < 1 + x := by linarith [(abs_lt.mp hx).1]
  have hx2 : 0 < 1 - x := by linarith [(abs_lt.mp hx).2]
  have h1 : HasSum (fun n : ℕ => x ^ (n + 1) / (n + 1 : ℝ)) (-Real.log (1 - x)) :=
    Real.hasSum_pow_div_log_of_abs_lt_one hx
  have hneg_abs : |-x| < 1 := by simpa [abs_neg] using hx
  have h2 : HasSum (fun n : ℕ => (-x) ^ (n + 1) / (n + 1 : ℝ)) (-Real.log (1 + x)) := by
    have h := Real.hasSum_pow_div_log_of_abs_lt_one hneg_abs
    rwa [sub_neg_eq_add] at h
  have hdiff : HasSum (fun n : ℕ => (x ^ (n + 1) - (-x) ^ (n + 1)) / (n + 1 : ℝ))
      (Real.log ((1 + x) / (1 - x))) := by
    have hsub := h1.sub h2
    have hval : -Real.log (1 - x) - -Real.log (1 + x) = Real.log ((1 + x) / (1 - x)) := by
      rw [Real.log_div (ne_of_gt hx1) (ne_of_gt hx2)]
      ring
    rw [hval] at hsub
    refine hsub.congr_fun fun n => ?_
    ring
  have hzero_odd : ∀ n : ℕ, n ∉ Set.range (fun k : ℕ => 2 * k) →
      (x ^ (n + 1) - (-x) ^ (n + 1)) / (n + 1 : ℝ) = 0 := by
    intro n hn
    have hodd : Odd n := by
      rcases Nat.even_or_odd n with ⟨k, hk⟩ | hodd
      · exact absurd ⟨k, by dsimp; omega⟩ hn
      · exact hodd
    rcases hodd with ⟨k, rfl⟩
    have heven : Even (2 * k + 1 + 1) := ⟨k + 1, by ring⟩
    rw [heven.neg_pow, sub_self, zero_div]
  have hinj : Function.Injective (fun k : ℕ => 2 * k) := fun _ _ h => by dsimp at h; omega
  have hcomp := (hinj.hasSum_iff hzero_odd).mpr hdiff
  refine hcomp.congr_fun fun k => ?_
  have hodd : Odd (2 * k + 1) := ⟨k, rfl⟩
  dsimp only [Function.comp_def]
  rw [hodd.neg_pow]
  push_cast
  ring

/-- **Fast-Converging Logarithm Series for `log(1 + a⁻¹)`** (`a > 0`):
`HasSum (fun k : ℕ => (2 : ℝ) / (2 * k + 1 : ℝ) * (2 * a + 1)⁻¹ ^ (2 * k + 1)) (Real.log (1 + a⁻¹))`. -/
theorem hasSum_log {a : ℝ} (ha : 0 < a) :
    HasSum (fun k : ℕ => (2 : ℝ) / (2 * k + 1 : ℝ) * (2 * a + 1)⁻¹ ^ (2 * k + 1))
      (Real.log (1 + a⁻¹)) := by
  have h2a1 : 0 < 2 * a + 1 := by linarith
  have hx_pos : 0 < (2 * a + 1)⁻¹ := inv_pos.mpr h2a1
  have hx_lt : |(2 * a + 1)⁻¹| < 1 := by
    rw [abs_of_pos hx_pos]
    exact inv_lt_one_of_one_lt₀ (by linarith)
  have harg : (1 + (2 * a + 1)⁻¹) / (1 - (2 * a + 1)⁻¹) = 1 + a⁻¹ := by
    field_simp [ne_of_gt ha, ne_of_gt h2a1]
    ring
  simpa only [harg] using hasSum_log_one_add_div_one_sub hx_lt

/-- **Partial-Sum Lower Bound for `log(1 + a⁻¹)`**:
For every `a > 0` and truncation `N : ℕ`, the `N`-th partial sum of `hasSum_log` is a certified
lower bound for `Real.log (1 + a⁻¹)`. -/
theorem log_one_add_inv_ge_partial_sum {a : ℝ} (ha : 0 < a) (N : ℕ) :
    (∑ k ∈ Finset.range N, (2 : ℝ) / (2 * k + 1 : ℝ) * (2 * a + 1)⁻¹ ^ (2 * k + 1)) ≤
      Real.log (1 + a⁻¹) := by
  have hsum := hasSum_log ha
  have hnonneg : ∀ k : ℕ, 0 ≤ (2 : ℝ) / (2 * k + 1 : ℝ) * (2 * a + 1)⁻¹ ^ (2 * k + 1) := by
    intro k
    have h2a1 : 0 < 2 * a + 1 := by linarith
    positivity
  have hle := hsum.summable.sum_le_tsum (Finset.range N) (fun k _ => hnonneg k)
  rwa [hsum.tsum_eq] at hle

/-- **Explicit Geometric Tail Upper Bound for `log(1 + a⁻¹)`**:
For every `a > 0` and truncation `N : ℕ`,
`Real.log (1 + a⁻¹) - ∑_{k < N} (2 / (2k+1)) * (2a+1)^{-(2k+1)} ≤ (2 / (2N+1)) * ((2a+1)^{-(2N+1)} / (1 - (2a+1)^{-2}))`. -/
theorem log_one_add_inv_sub_partial_sum_le {a : ℝ} (ha : 0 < a) (N : ℕ) :
    Real.log (1 + a⁻¹) -
      (∑ k ∈ Finset.range N, (2 : ℝ) / (2 * k + 1 : ℝ) * (2 * a + 1)⁻¹ ^ (2 * k + 1)) ≤
    (2 : ℝ) / (2 * N + 1 : ℝ) *
      ((2 * a + 1)⁻¹ ^ (2 * N + 1) / (1 - (2 * a + 1)⁻¹ ^ 2)) := by
  set x : ℝ := (2 * a + 1)⁻¹
  have h2a1 : 0 < 2 * a + 1 := by linarith
  have hx_pos : 0 < x := inv_pos.mpr h2a1
  have hx_lt : x < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  have hx2_lt : x ^ 2 < 1 := by nlinarith
  let f : ℕ → ℝ := fun k => (2 : ℝ) / (2 * k + 1 : ℝ) * x ^ (2 * k + 1)
  have hsum : HasSum f (Real.log (1 + a⁻¹)) := hasSum_log ha
  have hshift : HasSum (fun j : ℕ => f (j + N))
      (Real.log (1 + a⁻¹) - ∑ k ∈ Finset.range N, f k) :=
    (hasSum_nat_add_iff' N).mpr hsum
  have hgeom : HasSum (fun j : ℕ => (2 : ℝ) / (2 * N + 1 : ℝ) * x ^ (2 * N + 1) * (x ^ 2) ^ j)
      ((2 : ℝ) / (2 * N + 1 : ℝ) * (x ^ (2 * N + 1) / (1 - x ^ 2))) := by
    have hg := hasSum_geometric_of_lt_one (sq_nonneg x) hx2_lt
    have hmul := hg.mul_left ((2 : ℝ) / (2 * N + 1 : ℝ) * x ^ (2 * N + 1))
    convert hmul using 1
    ring
  refine hasSum_le (fun j => ?_) hshift hgeom
  change (2 : ℝ) / (2 * ((j + N : ℕ) : ℝ) + 1) * x ^ (2 * (j + N) + 1) ≤ _
  have hpow : x ^ (2 * (j + N) + 1) = x ^ (2 * N + 1) * (x ^ 2) ^ j := by
    rw [← pow_mul, ← pow_add]
    congr 1
    ring
  rw [hpow, mul_assoc]
  have hden : (2 * N + 1 : ℝ) ≤ 2 * ((j + N : ℕ) : ℝ) + 1 := by
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) j]
  have hcoeff : (2 : ℝ) / (2 * ((j + N : ℕ) : ℝ) + 1) ≤ (2 : ℝ) / (2 * N + 1 : ℝ) :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) hden
  exact mul_le_mul_of_nonneg_right hcoeff (by positivity)

end GoldbachCircleToolkit.VonMangoldtLogSeries
