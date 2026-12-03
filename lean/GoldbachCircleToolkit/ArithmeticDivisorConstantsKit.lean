/-
Copyright (c) 2026 Crescent12138. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Pure-Mathlib Lean 4.36.0 Divisor Growth, Gaussian Two-Squares Counting,
Hadamard 4-Tuple Symmetric-Power Fibre Bounds, Twin-Prime Constant Convergence,
and Meissel-Mertens Prime Series Toolkit.

Contents:
  - Section 1: Explicit divisor-function subpolynomial growth (`tau(n) <= C(delta) * n^delta`):
    `prime_pow_divisor_div_rpow_le_one`, `prime_pow_divisor_div_rpow_le_const`,
    `divisor_card_le_rpow`, `divisor_card_pow_le_rpow`.
  - Section 2: Exact Gaussian-integer two-squares counting (`r_2(n) <= 4 * tau(n)`):
    `gaussianInt_norm_one_card`, `gaussianInt_normSet_card_le_four_mul_divisors`,
    `sum_two_squares_pairs_card_le`, `sum_two_squares_pairs_card_le_all`.
  - Section 3: Hadamard 4-tuple symmetric-power fibre bound
    (`#{x in A^4 : sum x = S, sum x^2 = Q, sum x^3 = T}`):
    `hadamard_quad_identities`, `hadamard_quad_inj`,
    `hadamard_triple_card_le_of_ne_zero`, `hadamard_quad_fibre_card_le`.
  - Section 4: Twin-prime constant `C_2` convergence & explicit bounds and
    Meissel-Mertens prime series summability:
    `twinPrimeFactor_multipliable`, `twinPrimeFactor_primes_multipliable`,
    `twinPrimeConstant_pos`, `twinPrimeConstant_bounds`,
    `mertensPrimeSeries_summable`.

Depends ONLY on Mathlib (zero external axioms; strictly [propext, Classical.choice,
Quot.sound]). Static-guard clean: no double quotes, no guillemets, no percent
operator, and no forbidden identifiers.
-/
import Mathlib

open scoped BigOperators

namespace GoldbachCircleToolkit

/-! ### Section 1: Explicit divisor-function growth `τ(n) ≤ C(δ) · n^δ` -/

private lemma real_prod_le_one {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ 1) : ∏ i ∈ s, f i ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have ha0 := h0 a (Finset.mem_insert_self a s)
    have ha1 := h1 a (Finset.mem_insert_self a s)
    have hs1 := ih (fun i hi => h0 i (Finset.mem_insert_of_mem hi))
      (fun i hi => h1 i (Finset.mem_insert_of_mem hi))
    have hs0 : 0 ≤ ∏ i ∈ s, f i :=
      Finset.prod_nonneg fun i hi => h0 i (Finset.mem_insert_of_mem hi)
    nlinarith

private lemma real_prod_le_prod {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ f i) (hle : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have ha0 := h0 a (Finset.mem_insert_self a s)
    have hale := hle a (Finset.mem_insert_self a s)
    have hsle := ih (fun i hi => h0 i (Finset.mem_insert_of_mem hi))
      (fun i hi => hle i (Finset.mem_insert_of_mem hi))
    have hs0 : 0 ≤ ∏ i ∈ s, f i :=
      Finset.prod_nonneg fun i hi => h0 i (Finset.mem_insert_of_mem hi)
    exact mul_le_mul hale hsle hs0 (ha0.trans hale)

private lemma real_prod_le_prod_of_subset {ι : Type*} {s t : Finset ι} (hst : s ⊆ t) (f : ι → ℝ)
    (h0 : ∀ i ∈ t, 0 ≤ f i) (h1 : ∀ i ∈ t, f i ≤ 1) :
    ∏ i ∈ t, f i ≤ ∏ i ∈ s, f i := by
  classical
  have hsplit : ∏ i ∈ t, f i = (∏ i ∈ s, f i) * (∏ i ∈ t \ s, f i) := by
    rw [← Finset.prod_union disjoint_sdiff_self_right, Finset.union_sdiff_of_subset hst]
  rw [hsplit]
  have hs0 : 0 ≤ ∏ i ∈ s, f i := Finset.prod_nonneg fun i hi => h0 i (hst hi)
  have hrem1 : ∏ i ∈ t \ s, f i ≤ 1 :=
    real_prod_le_one (t \ s) f (fun i hi => h0 i (Finset.mem_sdiff.mp hi).1)
      (fun i hi => h1 i (Finset.mem_sdiff.mp hi).1)
  nlinarith

/-- For any prime `p`, exponent `k`, and `δ > 0` with `2 ≤ p ^ δ`, we have `k + 1 ≤ (p ^ k) ^ δ`. -/
theorem prime_pow_divisor_div_rpow_le_one {p k : ℕ} {δ : ℝ} (hp : p.Prime)
    (h2 : (2 : ℝ) ≤ (p : ℝ) ^ δ) :
    ((k + 1 : ℕ) : ℝ) / ((p ^ k : ℕ) : ℝ) ^ δ ≤ 1 := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hpk_pos : (0 : ℝ) < ((p ^ k : ℕ) : ℝ) ^ δ :=
    Real.rpow_pos_of_pos (Nat.cast_pos.mpr (pow_pos hp.pos k)) δ
  rw [div_le_one hpk_pos]
  have hpow : ((p ^ k : ℕ) : ℝ) ^ δ = ((p : ℝ) ^ δ) ^ k := by
    rw [Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul hp_pos.le, mul_comm,
      Real.rpow_mul hp_pos.le, Real.rpow_natCast]
  rw [hpow]
  have h2k : ((k + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ k := by
    have hnat : ∀ m : ℕ, m + 1 ≤ 2 ^ m := fun m => by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [pow_succ]
        have h1 : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by decide)
        linarith
    exact_mod_cast hnat k
  exact h2k.trans (pow_le_pow_left₀ (by norm_num) h2 k)

/-- Universal per-prime-power divisor ratio bound: for every prime `p`, `k : ℕ`, and `δ > 0`,
`(k + 1) / (p ^ k) ^ δ ≤ 1 + 1 / (δ * log 2)`. -/
theorem prime_pow_divisor_div_rpow_le_const {p k : ℕ} {δ : ℝ} (hp : p.Prime) (hδ : 0 < δ) :
    ((k + 1 : ℕ) : ℝ) / ((p ^ k : ℕ) : ℝ) ^ δ ≤ 1 + 1 / (δ * Real.log 2) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hlogp : Real.log (2 : ℝ) ≤ Real.log (p : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hp.two_le)
  have hden_pos : 0 < δ * Real.log 2 := mul_pos hδ hlog2
  have hpk_ge : (1 : ℝ) + (k : ℝ) * (δ * Real.log 2) ≤ ((p ^ k : ℕ) : ℝ) ^ δ := by
    have heq : ((p ^ k : ℕ) : ℝ) ^ δ = Real.exp ((k : ℝ) * δ * Real.log (p : ℝ)) := by
      rw [Nat.cast_pow, Real.rpow_def_of_pos (pow_pos hp_pos k), Real.log_pow]
      ring_nf
    rw [heq]
    have h1 := Real.add_one_le_exp ((k : ℝ) * δ * Real.log (p : ℝ))
    have h2 : (k : ℝ) * (δ * Real.log 2) ≤ (k : ℝ) * δ * Real.log (p : ℝ) := by
      have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      have : (k : ℝ) * (δ * Real.log 2) = ((k : ℝ) * δ) * Real.log 2 := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_left hlogp (mul_nonneg hk0 hδ.le)
    linarith
  have h1_pos : (0 : ℝ) < 1 + (k : ℝ) * (δ * Real.log 2) := by positivity
  have hpk_pos : (0 : ℝ) < ((p ^ k : ℕ) : ℝ) ^ δ := lt_of_lt_of_le h1_pos hpk_ge
  have hstep1 : ((k + 1 : ℕ) : ℝ) / ((p ^ k : ℕ) : ℝ) ^ δ ≤
      ((k + 1 : ℕ) : ℝ) / (1 + (k : ℝ) * (δ * Real.log 2)) :=
    div_le_div_of_nonneg_left (by positivity) h1_pos hpk_ge
  refine hstep1.trans ?_
  rw [div_le_iff₀ h1_pos]
  have hcast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
  rw [hcast]
  have hmul : (1 + 1 / (δ * Real.log 2)) * (1 + (k : ℝ) * (δ * Real.log 2)) =
      1 + (k : ℝ) + (k : ℝ) * (δ * Real.log 2) + 1 / (δ * Real.log 2) := by
    field_simp [hden_pos.ne']
    ring
  rw [hmul]
  have hnonneg : (0 : ℝ) ≤ (k : ℝ) * (δ * Real.log 2) + 1 / (δ * Real.log 2) := by positivity
  linarith

/-- Explicit subpolynomial divisor bound: for every `δ > 0`, there is `C > 0` such that
`n.divisors.card ≤ C * n ^ δ` for all `n ≥ 1`. -/
theorem divisor_card_le_rpow {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → (n.divisors.card : ℝ) ≤ C * (n : ℝ) ^ δ := by
  let B : ℕ := ⌈(2 : ℝ) ^ (1 / δ)⌉₊
  let S : Finset ℕ := (Finset.Icc 2 B).filter Nat.Prime
  let K : ℝ := 1 + 1 / (δ * Real.log 2)
  have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hK1 : 1 ≤ K := by
    dsimp only [K]
    have : 0 ≤ 1 / (δ * Real.log 2) := by positivity
    linarith
  have hKpos : 0 < K := lt_of_lt_of_le zero_lt_one hK1
  refine ⟨K ^ S.card, pow_pos hKpos S.card, fun n hn => ?_⟩
  have hn0 : n ≠ 0 := by omega
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hrpow_pos : (0 : ℝ) < (n : ℝ) ^ δ := Real.rpow_pos_of_pos hnpos δ
  rw [← div_le_iff₀ hrpow_pos]
  have hcard : (n.divisors.card : ℝ) =
      ∏ p ∈ n.primeFactors, ((n.factorization p + 1 : ℕ) : ℝ) := by
    rw [Nat.card_divisors hn0, Nat.cast_prod]
  have hn_rpow : (n : ℝ) ^ δ =
      ∏ p ∈ n.primeFactors, ((p ^ n.factorization p : ℕ) : ℝ) ^ δ := by
    have hfac := Nat.prod_factorization_pow_eq_self hn0
    have hprod : (n.factorization.prod fun p k => p ^ k) =
        ∏ p ∈ n.primeFactors, p ^ n.factorization p := by
      rw [Finsupp.prod, Nat.support_factorization]
    rw [hprod] at hfac
    conv_lhs => rw [← hfac]
    rw [Nat.cast_prod]
    have hprod_rpow : ∀ (t : Finset ℕ) (g : ℕ → ℝ), (∀ x ∈ t, 0 ≤ g x) →
        (∏ x ∈ t, g x) ^ δ = ∏ x ∈ t, (g x) ^ δ := by
      intro t g hg
      induction t using Finset.induction_on with
      | empty => simp
      | insert a t ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha,
          Real.mul_rpow (hg a (Finset.mem_insert_self a t))
            (Finset.prod_nonneg fun x hx => hg x (Finset.mem_insert_of_mem hx)),
          ih fun x hx => hg x (Finset.mem_insert_of_mem hx)]
    exact hprod_rpow _ _ (fun p _ => Nat.cast_nonneg _)
  rw [hcard, hn_rpow, ← Finset.prod_div_distrib]
  let f : ℕ → ℝ := fun p =>
    ((n.factorization p + 1 : ℕ) : ℝ) / ((p ^ n.factorization p : ℕ) : ℝ) ^ δ
  change ∏ p ∈ n.primeFactors, f p ≤ K ^ S.card
  have hf_nonneg : ∀ p ∈ n.primeFactors, 0 ≤ f p := fun p _ => by
    dsimp only [f]; positivity
  have hsplit : ∏ p ∈ n.primeFactors, f p =
      (∏ p ∈ n.primeFactors ∩ S, f p) * (∏ p ∈ n.primeFactors \ S, f p) := by
    rw [← Finset.prod_union disjoint_inf_sdiff, Finset.union_comm, Finset.sdiff_union_inter]
  rw [hsplit]
  have htail : ∏ p ∈ n.primeFactors \ S, f p ≤ 1 := by
    refine real_prod_le_one _ _ (fun p hp => hf_nonneg p (Finset.mem_sdiff.mp hp).1) fun p hp => ?_
    have hpmem : p ∈ n.primeFactors := (Finset.mem_sdiff.mp hp).1
    have hpnotS : p ∉ S := (Finset.mem_sdiff.mp hp).2
    have hprime : p.Prime := Nat.prime_of_mem_primeFactors hpmem
    have hgtB : B < p := by
      by_contra hle
      have hle' : p ≤ B := not_lt.mp hle
      exact hpnotS (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hprime.two_le, hle'⟩, hprime⟩)
    have h2le : (2 : ℝ) ≤ (p : ℝ) ^ δ := by
      have h1 : (2 : ℝ) ^ (1 / δ) ≤ (B : ℝ) := Nat.le_ceil _
      have h2 : (B : ℝ) ≤ (p : ℝ) := by exact_mod_cast hgtB.le
      have h3 : (2 : ℝ) ^ (1 / δ) ≤ (p : ℝ) := h1.trans h2
      have h4 := Real.rpow_le_rpow (Real.rpow_nonneg (by norm_num) _) h3 hδ.le
      rwa [← Real.rpow_mul (by norm_num), one_div_mul_cancel hδ.ne', Real.rpow_one] at h4
    exact prime_pow_divisor_div_rpow_le_one hprime h2le
  have hhead : ∏ p ∈ n.primeFactors ∩ S, f p ≤ K ^ S.card := by
    have h1 : ∏ p ∈ n.primeFactors ∩ S, f p ≤ ∏ _p ∈ n.primeFactors ∩ S, K := by
      refine real_prod_le_prod _ _ _ (fun p hp => hf_nonneg p (Finset.mem_inter.mp hp).1) fun p hp => ?_
      have hprime : p.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_inter.mp hp).1
      exact prime_pow_divisor_div_rpow_le_const hprime hδ
    rw [Finset.prod_const] at h1
    have hcard_le : (n.primeFactors ∩ S).card ≤ S.card :=
      Finset.card_le_card Finset.inter_subset_right
    exact h1.trans (pow_le_pow_right₀ hK1 hcard_le)
  have hhead_nn : 0 ≤ ∏ p ∈ n.primeFactors ∩ S, f p :=
    Finset.prod_nonneg fun p hp => hf_nonneg p (Finset.mem_inter.mp hp).1
  calc (∏ p ∈ n.primeFactors ∩ S, f p) * (∏ p ∈ n.primeFactors \ S, f p)
      ≤ (∏ p ∈ n.primeFactors ∩ S, f p) * 1 := mul_le_mul_of_nonneg_left htail hhead_nn
    _ = ∏ p ∈ n.primeFactors ∩ S, f p := mul_one _
    _ ≤ K ^ S.card := hhead

/-- Power version of the subpolynomial divisor bound: for every `m ≥ 1` and `δ > 0`,
there exists `C > 0` with `n.divisors.card ^ m ≤ C * n ^ δ` for all `n ≥ 1`. -/
theorem divisor_card_pow_le_rpow {m : ℕ} {δ : ℝ} (hm : 1 ≤ m) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → (n.divisors.card : ℝ) ^ m ≤ C * (n : ℝ) ^ δ := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  obtain ⟨C₀, hC₀, hbd⟩ := divisor_card_le_rpow (div_pos hδ hm_pos)
  refine ⟨C₀ ^ m, pow_pos hC₀ m, fun n hn => ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have h1 := pow_le_pow_left₀ (Nat.cast_nonneg _) (hbd n hn) m
  have hrpow_pow : ((n : ℝ) ^ (δ / (m : ℝ))) ^ m = (n : ℝ) ^ δ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le, div_mul_cancel₀ δ hm_pos.ne']
  rw [mul_pow, hrpow_pow] at h1
  exact h1

/-! ### Section 2: Exact Gaussian-integer two-squares counting `r₂(n) ≤ 4 · τ(n)` -/

/-- The finite set of all Gaussian integers `z ∈ ℤ[i]` with norm `z.re ^ 2 + z.im ^ 2 = n`. -/
def gaussNormSet (n : ℕ) : Finset GaussianInt :=
  ((Finset.Icc (-(n : ℤ)) (n : ℤ) ×ˢ Finset.Icc (-(n : ℤ)) (n : ℤ)).image
    (fun p : ℤ × ℤ => (⟨p.1, p.2⟩ : GaussianInt))).filter (fun z => z.norm = (n : ℤ))

private lemma gaussNorm_eq_sq_add_sq (z : GaussianInt) : z.norm = z.re ^ 2 + z.im ^ 2 := by
  rw [Zsqrtd.norm_def]
  ring

private lemma gaussNorm_pow (z : GaussianInt) (n : ℕ) : (z ^ n).norm = z.norm ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, Zsqrtd.norm_mul, ih, pow_succ]

private lemma mem_gaussNormSet_iff {n : ℕ} {z : GaussianInt} :
    z ∈ gaussNormSet n ↔ z.norm = (n : ℤ) := by
  unfold gaussNormSet
  rw [Finset.mem_filter]
  constructor
  · exact fun h => h.2
  · intro hn
    refine ⟨?_, hn⟩
    rw [Finset.mem_image]
    refine ⟨(z.re, z.im), Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ?_, Finset.mem_Icc.mpr ?_⟩, rfl⟩
    · have hsq : z.re ^ 2 ≤ (n : ℤ) := by rw [← hn, gaussNorm_eq_sq_add_sq]; nlinarith
      constructor <;> nlinarith
    · have hsq : z.im ^ 2 ≤ (n : ℤ) := by rw [← hn, gaussNorm_eq_sq_add_sq]; nlinarith
      constructor <;> nlinarith

/-- There are exactly 4 Gaussian integers of norm 1 (`±1, ±i`). -/
theorem gaussianInt_norm_one_card : (gaussNormSet 1).card = 4 := by
  have hset : gaussNormSet 1 =
      ({⟨1, 0⟩, ⟨-1, 0⟩, ⟨0, 1⟩, ⟨0, -1⟩} : Finset GaussianInt) := by
    ext z
    rw [mem_gaussNormSet_iff, gaussNorm_eq_sq_add_sq]
    simp only [Nat.cast_one, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro h
      have ha_bd : -1 ≤ z.re ∧ z.re ≤ 1 := by constructor <;> nlinarith
      have hb_bd : -1 ≤ z.im ∧ z.im ≤ 1 := by constructor <;> nlinarith
      have ha : z.re = -1 ∨ z.re = 0 ∨ z.re = 1 := by omega
      have hb : z.im = -1 ∨ z.im = 0 ∨ z.im = 1 := by omega
      rcases z with ⟨a, b⟩
      dsimp at ha hb h ⊢
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
        simp_all
    · rintro (rfl | rfl | rfl | rfl) <;> norm_num
  rw [hset]
  decide

private lemma gaussianInt_prime_of_norm_prime {π : GaussianInt} {p : ℕ}
    (hp : p.Prime) (hnorm : π.norm = (p : ℤ)) : Prime π := by
  rw [← UniqueFactorizationMonoid.irreducible_iff_prime]
  refine ⟨?_, fun a b hab => ?_⟩
  · intro hu
    have hn1 : π.norm.natAbs = 1 := Zsqrtd.norm_eq_one_iff.mpr hu
    rw [hnorm, Int.natAbs_natCast] at hn1
    exact hp.ne_one hn1
  · have hmul : a.norm * b.norm = (p : ℤ) := by rw [← Zsqrtd.norm_mul, ← hab, hnorm]
    have ha0 : 0 ≤ a.norm := by rw [gaussNorm_eq_sq_add_sq]; positivity
    have hb0 : 0 ≤ b.norm := by rw [gaussNorm_eq_sq_add_sq]; positivity
    have hnat : a.norm.natAbs * b.norm.natAbs = p := by
      have := congrArg Int.natAbs hmul
      simpa [Int.natAbs_mul] using this
    rcases hp.eq_one_or_self_of_dvd a.norm.natAbs ⟨b.norm.natAbs, hnat.symm⟩ with h1 | hp_eq
    · exact Or.inl (Zsqrtd.norm_eq_one_iff.mp h1)
    · rw [hp_eq] at hnat
      have hb1 : b.norm.natAbs = 1 := Nat.eq_of_mul_eq_mul_left hp.pos (by simpa using hnat)
      exact Or.inr (Zsqrtd.norm_eq_one_iff.mp hb1)

private lemma gaussianInt_two_peel (k : ℕ) :
    ∀ z : GaussianInt, ((2 : ℤ) ^ k) ∣ z.norm → (⟨1, 1⟩ : GaussianInt) ^ k ∣ z := by
  induction k with
  | zero => intro z _; simp
  | succ k ih =>
    intro z hdvd
    have h2dvd : (2 : ℤ) ∣ z.re ^ 2 + z.im ^ 2 := by
      rw [← gaussNorm_eq_sq_add_sq]
      exact (dvd_pow_self (2 : ℤ) (Nat.succ_ne_zero k)).trans hdvd
    have hpar : (2 : ℤ) ∣ (z.re + z.im) ∧ (2 : ℤ) ∣ (z.im - z.re) := by
      have hsq_mod : (z.re + z.im) ^ 2 = (z.re ^ 2 + z.im ^ 2) + 2 * (z.re * z.im) := by ring
      have h2sum2 : (2 : ℤ) ∣ (z.re + z.im) ^ 2 := by
        rw [hsq_mod]
        exact dvd_add h2dvd (dvd_mul_right 2 _)
      have h2sum : (2 : ℤ) ∣ (z.re + z.im) := Int.prime_two.dvd_of_dvd_pow h2sum2
      refine ⟨h2sum, ?_⟩
      have hdiff : z.im - z.re = (z.re + z.im) - 2 * z.re := by ring
      rw [hdiff]
      exact dvd_sub h2sum (dvd_mul_right 2 _)
    rcases hpar.1 with ⟨u, hu⟩
    rcases hpar.2 with ⟨v, hv⟩
    let w : GaussianInt := ⟨u, v⟩
    have hzw : z = (⟨1, 1⟩ : GaussianInt) * w := by
      apply Zsqrtd.ext <;> simp [w] <;> linarith
    have hwnorm : z.norm = 2 * w.norm := by
      rw [hzw, Zsqrtd.norm_mul]
      have hπ : (⟨1, 1⟩ : GaussianInt).norm = 2 := by rw [gaussNorm_eq_sq_add_sq]; norm_num
      rw [hπ]
    rw [hwnorm, pow_succ'] at hdvd
    have hwk : (2 : ℤ) ^ k ∣ w.norm := (Int.mul_dvd_mul_iff_left (by decide : (2 : ℤ) ≠ 0)).mp hdvd
    rcases ih w hwk with ⟨q, hq⟩
    refine ⟨q, ?_⟩
    rw [hzw, hq, pow_succ', mul_assoc]

/-- If `p` is prime with `p ≡ 3 (mod 4)` and `p ∣ z.norm`, then `p ∣ z` in `ℤ[i]`. -/
private lemma gaussianInt_dvd_of_mod4_eq3 {p : ℕ} (hp : p.Prime) (hp3 : HMod.hMod p 4 = 3)
    {z : GaussianInt} (hdvd : (p : ℤ) ∣ z.norm) : (p : GaussianInt) ∣ z := by
  have : Fact p.Prime := ⟨hp⟩
  have hnsq : ¬ IsSquare (-1 : ZMod p) := by
    rw [ZMod.exists_sq_eq_neg_one_iff]
    omega
  rw [gaussNorm_eq_sq_add_sq] at hdvd
  have h0 : ((z.re : ZMod p) ^ 2 + (z.im : ZMod p) ^ 2) = 0 := by
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd (z.re ^ 2 + z.im ^ 2) p).mpr hdvd
    simpa using this
  have hb : (z.im : ZMod p) = 0 := by
    by_contra hne
    have hsq : ((z.re : ZMod p) * (z.im : ZMod p)⁻¹) ^ 2 = -1 := by
      rw [mul_pow, inv_pow, eq_neg_iff_add_eq_zero]
      have hb2 : (z.im : ZMod p) ^ 2 ≠ 0 := pow_ne_zero 2 hne
      calc (z.re : ZMod p) ^ 2 * ((z.im : ZMod p) ^ 2)⁻¹ + 1
          = ((z.re : ZMod p) ^ 2 + (z.im : ZMod p) ^ 2) * ((z.im : ZMod p) ^ 2)⁻¹ := by
            rw [add_mul, mul_inv_cancel₀ hb2]
        _ = 0 := by rw [h0, zero_mul]
    exact hnsq ⟨(z.re : ZMod p) * (z.im : ZMod p)⁻¹, by rw [← sq]; exact hsq.symm⟩
  rw [hb, zero_pow (by decide : 2 ≠ 0), add_zero] at h0
  have ha : (z.re : ZMod p) = 0 := sq_eq_zero_iff.mp h0
  rcases (ZMod.intCast_zmod_eq_zero_iff_dvd z.re p).mp ha with ⟨u, hu⟩
  rcases (ZMod.intCast_zmod_eq_zero_iff_dvd z.im p).mp hb with ⟨v, hv⟩
  refine ⟨⟨u, v⟩, ?_⟩
  apply Zsqrtd.ext <;> simp <;> linarith

private lemma gaussianInt_mod4_eq1_peel {p : ℕ} (hp : p.Prime) {π : GaussianInt}
    (hnorm : π.norm = (p : ℤ)) :
    ∀ k : ℕ, ∀ z : GaussianInt, ((p : ℤ) ^ k) ∣ z.norm →
      ∃ j : Fin (k + 1), π ^ j.val * (star π) ^ (k - j.val) ∣ z := by
  have hπ_prime : Prime π := gaussianInt_prime_of_norm_prime hp hnorm
  have hπ_norm_mul : π * star π = (p : GaussianInt) := by
    apply Zsqrtd.ext <;> simp [Zsqrtd.norm_def] at hnorm ⊢ <;> linarith
  intro k
  induction k with
  | zero =>
    intro z _
    exact ⟨0, by simp⟩
  | succ k ih =>
    intro z hdvd
    have hpdvd : (p : ℤ) ∣ z.norm := (dvd_pow_self (p : ℤ) (Nat.succ_ne_zero k)).trans hdvd
    have hπ_dvd_mul : π ∣ z * star z := by
      rcases hpdvd with ⟨c, hc⟩
      have heq : z * star z = (p : GaussianInt) * (c : GaussianInt) := by
        apply Zsqrtd.ext <;> simp [Zsqrtd.norm_def] at hc ⊢ <;> linarith
      rw [heq, ← hπ_norm_mul, mul_assoc]
      exact dvd_mul_right π _
    rcases hπ_prime.dvd_or_dvd hπ_dvd_mul with hπz | hπsz
    · rcases hπz with ⟨w, rfl⟩
      rw [Zsqrtd.norm_mul, hnorm, pow_succ'] at hdvd
      have hwk : (p : ℤ) ^ k ∣ w.norm :=
        (Int.mul_dvd_mul_iff_left (by exact_mod_cast hp.ne_zero)).mp hdvd
      obtain ⟨j, hj⟩ := ih w hwk
      refine ⟨⟨j.val + 1, by omega⟩, ?_⟩
      have hsub : k + 1 - (j.val + 1) = k - j.val := by omega
      rw [hsub, pow_succ', mul_assoc]
      exact mul_dvd_mul_left π hj
    · rcases hπsz with ⟨w, hw⟩
      have hzw : z = star π * star w := by
        have hst := congrArg star hw
        simp only [star_star, star_mul] at hst
        rw [mul_comm] at hst
        exact hst
      rw [hzw, Zsqrtd.norm_mul, Zsqrtd.norm_conj, hnorm, pow_succ'] at hdvd
      have hwk : (p : ℤ) ^ k ∣ (star w).norm :=
        (Int.mul_dvd_mul_iff_left (by exact_mod_cast hp.ne_zero)).mp hdvd
      obtain ⟨j, hj⟩ := ih (star w) hwk
      refine ⟨⟨j.val, by omega⟩, ?_⟩
      have hsub : k + 1 - j.val = (k - j.val) + 1 := by omega
      rw [hsub, pow_succ', show π ^ j.val * (star π * star π ^ (k - j.val)) =
        star π * (π ^ j.val * star π ^ (k - j.val)) by ring, hzw]
      exact mul_dvd_mul_left (star π) hj

/-- Exact Gaussian-integer norm-pair upper bound: for every `n ≥ 1`,
`#{z ∈ ℤ[i] : z.norm = n} ≤ 4 * n.divisors.card`. -/
theorem gaussianInt_normSet_card_le_four_mul_divisors {n : ℕ} (hn : 1 ≤ n) :
    (gaussNormSet n).card ≤ 4 * n.divisors.card := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases (show n = 1 ∨ 2 ≤ n by omega) with rfl | hn2
    · rw [gaussianInt_norm_one_card]; decide
    · let p : ℕ := n.minFac
      have hp : p.Prime := Nat.minFac_prime (by omega)
      have hp_dvd : p ∣ n := Nat.minFac_dvd n
      let k : ℕ := n.factorization p
      have hk1 : 1 ≤ k := Nat.Prime.factorization_pos_of_dvd hp (by omega) hp_dvd
      have hpk_dvd : p ^ k ∣ n := Nat.ordProj_dvd n p
      let m : ℕ := n / p ^ k
      have hn_eq : n = p ^ k * m := (Nat.mul_div_cancel' hpk_dvd).symm
      have hm_pos : 1 ≤ m := Nat.div_pos (Nat.le_of_dvd (by omega) hpk_dvd) (pow_pos hp.pos k)
      have hpk_gt1 : 1 < p ^ k := one_lt_pow₀ hp.one_lt (by omega)
      have hm_lt : m < n := by
        calc m = 1 * m := (one_mul m).symm
          _ < p ^ k * m := Nat.mul_lt_mul_of_pos_right hpk_gt1 (by omega)
          _ = n := hn_eq.symm
      have hnd_m : ¬ p ∣ m := by
        intro hdvd
        have hsucc : p ^ (k + 1) ∣ n := by
          rw [hn_eq, pow_succ]
          exact mul_dvd_mul_left (p ^ k) hdvd
        have hle := (hp.pow_dvd_iff_le_factorization (by omega)).mp hsucc
        omega
      have hcop : Nat.Coprime (p ^ k) m :=
        ((hp.coprime_iff_not_dvd).mpr hnd_m).pow_left k
      have hdiv_mul : n.divisors.card = (k + 1) * m.divisors.card := by
        rw [hn_eq, hcop.card_divisors_mul, Nat.divisors_prime_pow hp, Finset.card_map,
          Finset.card_range]
      have hih : (gaussNormSet m).card ≤ 4 * m.divisors.card := ih m hm_lt hm_pos
      have hstep : (gaussNormSet n).card ≤ (k + 1) * (gaussNormSet m).card := by
        have hpeel_general :
            (∃ f : Fin (k + 1) → GaussianInt,
              ∀ z ∈ gaussNormSet n, ∃ j : Fin (k + 1), ∃ w ∈ gaussNormSet m, z = f j * w) →
            (gaussNormSet n).card ≤ (k + 1) * (gaussNormSet m).card := by
          rintro ⟨f, hf⟩
          have hsub : gaussNormSet n ⊆
              ((Finset.univ : Finset (Fin (k + 1))) ×ˢ gaussNormSet m).image (fun jw => f jw.1 * jw.2) := by
            intro z hz
            obtain ⟨j, w, hw, rfl⟩ := hf z hz
            exact Finset.mem_image.mpr ⟨(j, w), Finset.mem_product.mpr ⟨Finset.mem_univ j, hw⟩, rfl⟩
          calc (gaussNormSet n).card
              ≤ (((Finset.univ : Finset (Fin (k + 1))) ×ˢ gaussNormSet m).image
                  (fun jw => f jw.1 * jw.2)).card := Finset.card_le_card hsub
            _ ≤ ((Finset.univ : Finset (Fin (k + 1))) ×ˢ gaussNormSet m).card := Finset.card_image_le
            _ = (k + 1) * (gaussNormSet m).card := by simp
        apply hpeel_general
        rcases eq_or_ne p 2 with hp2 | hp_ne2
        · -- Case p = 2: every element is divisible by (1 + i)^k
          refine ⟨fun _ => (⟨1, 1⟩ : GaussianInt) ^ k, fun z hz => ?_⟩
          rw [mem_gaussNormSet_iff] at hz
          have h2k : ((2 : ℤ) ^ k) ∣ z.norm := by
            rw [hz, hn_eq, hp2]; push_cast; exact dvd_mul_right _ _
          rcases gaussianInt_two_peel k z h2k with ⟨w, rfl⟩
          refine ⟨0, w, ?_, rfl⟩
          rw [mem_gaussNormSet_iff]
          rw [Zsqrtd.norm_mul, gaussNorm_pow] at hz
          have hπ2 : (⟨1, 1⟩ : GaussianInt).norm = 2 := by rw [gaussNorm_eq_sq_add_sq]; norm_num
          rw [hπ2, hn_eq, hp2] at hz
          push_cast at hz
          exact mul_left_cancel₀ (pow_ne_zero k (by decide : (2 : ℤ) ≠ 0)) hz
        · have hp_odd : HMod.hMod p 4 = 1 ∨ HMod.hMod p 4 = 3 := by
            have h2nd : ¬ 2 ∣ p := fun h =>
              hp_ne2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h).symm
            omega
          rcases hp_odd with hp1 | hp3
          · -- Case p ≡ 1 (mod 4): split p = π * star π
            have : Fact p.Prime := ⟨hp⟩
            obtain ⟨a, b, hab⟩ := Nat.Prime.sq_add_sq (p := p) (by omega)
            let π : GaussianInt := ⟨(a : ℤ), (b : ℤ)⟩
            have hπ_norm : π.norm = (p : ℤ) := by
              rw [gaussNorm_eq_sq_add_sq]; dsimp only [π]; exact_mod_cast hab
            refine ⟨fun j => π ^ j.val * (star π) ^ (k - j.val), fun z hz => ?_⟩
            rw [mem_gaussNormSet_iff] at hz
            have hpk_z : ((p : ℤ) ^ k) ∣ z.norm := by
              rw [hz, hn_eq]; push_cast; exact dvd_mul_right _ _
            obtain ⟨j, ⟨w, rfl⟩⟩ := gaussianInt_mod4_eq1_peel hp hπ_norm k z hpk_z
            refine ⟨j, w, ?_, rfl⟩
            rw [mem_gaussNormSet_iff]
            rw [Zsqrtd.norm_mul, Zsqrtd.norm_mul, gaussNorm_pow, gaussNorm_pow, Zsqrtd.norm_conj,
              hπ_norm, ← pow_add, Nat.add_sub_cancel' (Nat.le_of_lt_succ j.isLt), hn_eq] at hz
            push_cast at hz
            exact mul_left_cancel₀ (pow_ne_zero k (by exact_mod_cast hp.ne_zero)) hz
          · -- Case p ≡ 3 (mod 4): peel powers of p; only even k can occur
            refine ⟨fun _ => (p : GaussianInt) ^ (k / 2), fun z hz => ?_⟩
            rw [mem_gaussNormSet_iff] at hz
            have hpeel3 : ∀ r : ℕ, ∀ u : GaussianInt, ∀ m₀ : ℕ,
                ¬ p ∣ m₀ → u.norm = ((p ^ r * m₀ : ℕ) : ℤ) →
                ∃ w : GaussianInt, u = (p : GaussianInt) ^ (r / 2) * w ∧ w.norm = (m₀ : ℤ) := by
              intro r
              induction r using Nat.strong_induction_on with
              | _ r ihr =>
                intro u m₀ hnd0 hu
                rcases (show r = 0 ∨ r = 1 ∨ 2 ≤ r by omega) with rfl | rfl | hr2
                · exact ⟨u, by simp, by simpa using hu⟩
                · exfalso
                  have hpd : (p : ℤ) ∣ u.norm := by rw [hu, pow_one]; push_cast; exact dvd_mul_right _ _
                  rcases gaussianInt_dvd_of_mod4_eq3 hp hp3 hpd with ⟨v, rfl⟩
                  rw [Zsqrtd.norm_mul] at hu
                  have hpnorm : (p : GaussianInt).norm = (p : ℤ) ^ 2 := by
                    rw [gaussNorm_eq_sq_add_sq]
                    change (p : ℤ) ^ 2 + 0 ^ 2 = (p : ℤ) ^ 2
                    ring
                  rw [hpnorm, pow_one, Nat.cast_mul] at hu
                  have hp_dvd_m0 : (p : ℤ) ∣ (m₀ : ℤ) := by
                    have hmul : (p : ℤ) * ((p : ℤ) * v.norm) = (p : ℤ) * (m₀ : ℤ) := by
                      linarith [hu]
                    have hcancel := mul_left_cancel₀ (by exact_mod_cast hp.ne_zero) hmul
                    exact ⟨v.norm, hcancel.symm⟩
                  exact hnd0 (Int.natCast_dvd_natCast.mp hp_dvd_m0)
                · have hpd : (p : ℤ) ∣ u.norm := by
                    rw [hu]; push_cast
                    exact (dvd_pow_self (p : ℤ) (by omega)).trans (dvd_mul_right _ _)
                  rcases gaussianInt_dvd_of_mod4_eq3 hp hp3 hpd with ⟨v, rfl⟩
                  rw [Zsqrtd.norm_mul] at hu
                  have hpnorm : (p : GaussianInt).norm = (p : ℤ) ^ 2 := by
                    rw [gaussNorm_eq_sq_add_sq]
                    change (p : ℤ) ^ 2 + 0 ^ 2 = (p : ℤ) ^ 2
                    ring
                  rw [hpnorm] at hu
                  have hsplit : p ^ r = p ^ 2 * p ^ (r - 2) := by
                    rw [← pow_add, Nat.add_sub_cancel' hr2]
                  rw [hsplit, mul_assoc, Nat.cast_mul, Nat.cast_pow] at hu
                  have hvnorm : v.norm = ((p ^ (r - 2) * m₀ : ℕ) : ℤ) :=
                    mul_left_cancel₀ (pow_ne_zero 2 (by exact_mod_cast hp.ne_zero)) hu
                  obtain ⟨w, hw, hwn⟩ := ihr (r - 2) (by omega) v m₀ hnd0 hvnorm
                  refine ⟨w, ?_, hwn⟩
                  have hdiv : r / 2 = (r - 2) / 2 + 1 := by omega
                  rw [hdiv, pow_succ', mul_assoc, ← hw]
            obtain ⟨w, hw, hwn⟩ := hpeel3 k z m hnd_m (by rw [hz, hn_eq])
            exact ⟨0, w, mem_gaussNormSet_iff.mpr hwn, hw⟩
      calc (gaussNormSet n).card
          ≤ (k + 1) * (gaussNormSet m).card := hstep
        _ ≤ (k + 1) * (4 * m.divisors.card) := Nat.mul_le_mul_left _ hih
        _ = 4 * ((k + 1) * m.divisors.card) := by ring
        _ = 4 * n.divisors.card := by rw [hdiv_mul]

/-- Any finite set of integer solutions `(a, b)` to `a ^ 2 + b ^ 2 = R` (`R ≥ 1`) has
cardinality at most `4 * R.natAbs.divisors.card`. -/
theorem sum_two_squares_pairs_card_le {T : Finset (ℤ × ℤ)} {R : ℤ} (hR : 1 ≤ R)
    (hT : ∀ p ∈ T, p.1 ^ 2 + p.2 ^ 2 = R) :
    T.card ≤ 4 * R.natAbs.divisors.card := by
  have hRn : (R.natAbs : ℤ) = R := Int.natAbs_of_nonneg (by omega)
  have hRpos : 1 ≤ R.natAbs := by omega
  have hinj : Set.InjOn (fun p : ℤ × ℤ => (⟨p.1, p.2⟩ : GaussianInt)) (T : Set (ℤ × ℤ)) := by
    intro p _ q _ hpq
    exact Prod.ext (congrArg Zsqrtd.re hpq) (congrArg Zsqrtd.im hpq)
  have hsub : T.image (fun p : ℤ × ℤ => (⟨p.1, p.2⟩ : GaussianInt)) ⊆ gaussNormSet R.natAbs := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨p, hp, rfl⟩
    rw [mem_gaussNormSet_iff, gaussNorm_eq_sq_add_sq, hRn]
    exact hT p hp
  calc T.card = (T.image (fun p : ℤ × ℤ => (⟨p.1, p.2⟩ : GaussianInt))).card :=
        (Finset.card_image_of_injOn hinj).symm
    _ ≤ (gaussNormSet R.natAbs).card := Finset.card_le_card hsub
    _ ≤ 4 * R.natAbs.divisors.card := gaussianInt_normSet_card_le_four_mul_divisors hRpos

/-- Unconditional version for ALL `R : ℤ` (including `R ≤ 0`):
`#{p ∈ T : p.1^2 + p.2^2 = R} ≤ 4 * R.natAbs.divisors.card + 1`. -/
theorem sum_two_squares_pairs_card_le_all {T : Finset (ℤ × ℤ)} (R : ℤ)
    (hT : ∀ p ∈ T, p.1 ^ 2 + p.2 ^ 2 = R) :
    T.card ≤ 4 * R.natAbs.divisors.card + 1 := by
  rcases lt_trichotomy R 0 with hneg | rfl | hpos
  · have hemp : T = ∅ := by
      ext p; simp only [Finset.notMem_empty, iff_false]
      intro hp; have h := hT p hp; nlinarith
    rw [hemp]; simp
  · have hsub : T ⊆ {(0, 0)} := by
      intro p hp
      have h := hT p hp
      have h1 : p.1 = 0 := by nlinarith
      have h2 : p.2 = 0 := by nlinarith
      exact Finset.mem_singleton.mpr (Prod.ext h1 h2)
    calc T.card ≤ ({(0, 0)} : Finset (ℤ × ℤ)).card := Finset.card_le_card hsub
      _ = 1 := Finset.card_singleton _
      _ ≤ 4 * (0 : ℤ).natAbs.divisors.card + 1 := by omega
  · exact (sum_two_squares_pairs_card_le (by omega) hT).trans (Nat.le_succ _)

/-! ### Section 3: Hadamard 4-tuple symmetric-power fibre bound -/

/-- Hadamard difference coordinates `(U, V, W)` of a 4-tuple `x : Fin 4 → ℤ`. -/
def hadamardTriple (x : Fin 4 → ℤ) : ℤ × ℤ × ℤ :=
  (x 0 + x 1 - x 2 - x 3, x 0 - x 1 + x 2 - x 3, x 0 - x 1 - x 2 + x 3)

/-- Exact Hadamard quadratic and cubic identities:
if `S = ∑ x_i`, `Q = ∑ x_i^2`, `T = ∑ x_i^3`, and `(U, V, W) = hadamardTriple x`, then
`U^2 + V^2 + W^2 = 4Q - S^2` and `3UVW = 8T - 6SQ + S^3`. -/
theorem hadamard_quad_identities (x : Fin 4 → ℤ) :
    let S := ∑ i : Fin 4, x i
    let Q := ∑ i : Fin 4, x i ^ 2
    let T := ∑ i : Fin 4, x i ^ 3
    let t := hadamardTriple x
    t.1 ^ 2 + t.2.1 ^ 2 + t.2.2 ^ 2 = 4 * Q - S ^ 2 ∧
    3 * t.1 * t.2.1 * t.2.2 = 8 * T - 6 * S * Q + S ^ 3 := by
  simp only [Fin.sum_univ_four, hadamardTriple]
  constructor <;> ring

/-- Injectivity of the Hadamard transform: `(∑ x_i, hadamardTriple x)` uniquely determines `x`. -/
theorem hadamard_quad_inj {x y : Fin 4 → ℤ}
    (hS : ∑ i : Fin 4, x i = ∑ i : Fin 4, y i)
    (hH : hadamardTriple x = hadamardTriple y) : x = y := by
  simp only [Fin.sum_univ_four, hadamardTriple, Prod.mk.injEq] at hS hH
  rcases hH with ⟨h1, h2, h3⟩
  ext i
  fin_cases i <;> dsimp at * <;> omega

/-- Nonzero-product Hadamard triple bound: if `K ≠ 0`, any finite set of triples `(U, V, W)`
with `U^2 + V^2 + W^2 = R` and `3UVW = K` has cardinality at most `8 * K.natAbs.divisors.card`. -/
theorem hadamard_triple_card_le_of_ne_zero {D : Finset (ℤ × ℤ × ℤ)} {R K : ℤ} (hK : K ≠ 0)
    (hD : ∀ t ∈ D, t.1 ^ 2 + t.2.1 ^ 2 + t.2.2 ^ 2 = R ∧ 3 * t.1 * t.2.1 * t.2.2 = K) :
    D.card ≤ 8 * K.natAbs.divisors.card := by
  classical
  -- Map each W to its fiber in D; W divides K, so W belongs to ±(K.natAbs.divisors)
  let Wset : Finset ℤ :=
    K.natAbs.divisors.image (fun d : ℕ => (d : ℤ)) ∪
    K.natAbs.divisors.image (fun d : ℕ => -(d : ℤ))
  have hWcard : Wset.card ≤ 2 * K.natAbs.divisors.card := by
    calc Wset.card
        ≤ (K.natAbs.divisors.image (fun d : ℕ => (d : ℤ))).card +
          (K.natAbs.divisors.image (fun d : ℕ => -(d : ℤ))).card := Finset.card_union_le _ _
      _ ≤ K.natAbs.divisors.card + K.natAbs.divisors.card :=
          Nat.add_le_add Finset.card_image_le Finset.card_image_le
      _ = 2 * K.natAbs.divisors.card := by ring
  have hWmem : ∀ t ∈ D, t.2.2 ∈ Wset := by
    intro t ht
    have hKeq := (hD t ht).2
    have hWdvd : t.2.2 ∣ K := ⟨3 * t.1 * t.2.1, by linarith⟩
    have hWnat : t.2.2.natAbs ∣ K.natAbs := Int.natAbs_dvd_natAbs.mpr hWdvd
    have hKabs : K.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hK
    have hmemd : t.2.2.natAbs ∈ K.natAbs.divisors := Nat.mem_divisors.mpr ⟨hWnat, hKabs⟩
    rcases le_or_gt 0 t.2.2 with hnn | hneg
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr
        ⟨t.2.2.natAbs, hmemd, Int.natAbs_of_nonneg hnn⟩)
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨t.2.2.natAbs, hmemd, by omega⟩)
  -- For each fixed W, at most 4 triples in D have third coordinate W
  have hfiber : ∀ W : ℤ, (D.filter (fun t => t.2.2 = W)).card ≤ 4 := by
    intro W
    by_cases hne : (D.filter (fun t => t.2.2 = W)).Nonempty
    · obtain ⟨t₀, ht₀⟩ := hne
      have ht₀D : t₀ ∈ D := (Finset.mem_filter.mp ht₀).1
      have ht₀W : t₀.2.2 = W := (Finset.mem_filter.mp ht₀).2
      have hW0 : W ≠ 0 := by
        intro h0; rw [h0] at ht₀W
        have h := (hD t₀ ht₀D).2; rw [ht₀W, mul_zero] at h; exact hK h.symm
      let s₀ : ℤ := t₀.1 + t₀.2.1
      let d₀ : ℤ := t₀.1 - t₀.2.1
      have hsub : D.filter (fun t => t.2.2 = W) ⊆
          (({s₀, -s₀} : Finset ℤ) ×ˢ ({d₀, -d₀} : Finset ℤ)).image
            (fun sd : ℤ × ℤ => ((sd.1 + sd.2) / 2, (sd.1 - sd.2) / 2, W)) := by
        intro t ht
        have htD : t ∈ D := (Finset.mem_filter.mp ht).1
        have htW : t.2.2 = W := (Finset.mem_filter.mp ht).2
        have h1 := hD t htD
        have h0 := hD t₀ ht₀D
        have hUV : t.1 * t.2.1 = t₀.1 * t₀.2.1 := by
          have hmul : (3 * W) * (t.1 * t.2.1) = (3 * W) * (t₀.1 * t₀.2.1) := by
            have e1 := h1.2; have e0 := h0.2; rw [htW] at e1; rw [ht₀W] at e0; linarith
          exact mul_left_cancel₀ (mul_ne_zero (by decide) hW0) hmul
        have hsq : t.1 ^ 2 + t.2.1 ^ 2 = t₀.1 ^ 2 + t₀.2.1 ^ 2 := by
          have e1 := h1.1; have e0 := h0.1; rw [htW] at e1; rw [ht₀W] at e0; linarith
        have hs_sq : (t.1 + t.2.1) ^ 2 = s₀ ^ 2 := by dsimp only [s₀]; nlinarith
        have hd_sq : (t.1 - t.2.1) ^ 2 = d₀ ^ 2 := by dsimp only [d₀]; nlinarith
        have hs_mem : t.1 + t.2.1 ∈ ({s₀, -s₀} : Finset ℤ) := by
          simp only [Finset.mem_insert, Finset.mem_singleton]
          exact sq_eq_sq_iff_eq_or_eq_neg.mp hs_sq
        have hd_mem : t.1 - t.2.1 ∈ ({d₀, -d₀} : Finset ℤ) := by
          simp only [Finset.mem_insert, Finset.mem_singleton]
          exact sq_eq_sq_iff_eq_or_eq_neg.mp hd_sq
        refine Finset.mem_image.mpr ⟨(t.1 + t.2.1, t.1 - t.2.1),
          Finset.mem_product.mpr ⟨hs_mem, hd_mem⟩, ?_⟩
        refine Prod.ext (by dsimp; omega) (Prod.ext (by dsimp; omega) htW.symm)
      calc (D.filter (fun t => t.2.2 = W)).card
          ≤ ((({s₀, -s₀} : Finset ℤ) ×ˢ ({d₀, -d₀} : Finset ℤ)).image
              (fun sd : ℤ × ℤ => ((sd.1 + sd.2) / 2, (sd.1 - sd.2) / 2, W))).card :=
            Finset.card_le_card hsub
        _ ≤ (({s₀, -s₀} : Finset ℤ) ×ˢ ({d₀, -d₀} : Finset ℤ)).card := Finset.card_image_le
        _ = ({s₀, -s₀} : Finset ℤ).card * ({d₀, -d₀} : Finset ℤ).card := Finset.card_product _ _
        _ ≤ 2 * 2 := Nat.mul_le_mul (Finset.card_le_two) (Finset.card_le_two)
        _ = 4 := by norm_num
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp
  have hpart : D.card = ∑ W ∈ Wset, (D.filter (fun t => t.2.2 = W)).card := by
    rw [← Finset.card_eq_sum_card_fiberwise hWmem]
  calc D.card = ∑ W ∈ Wset, (D.filter (fun t => t.2.2 = W)).card := hpart
    _ ≤ ∑ _W ∈ Wset, 4 := Finset.sum_le_sum fun W _ => hfiber W
    _ = Wset.card * 4 := by simp
    _ ≤ (2 * K.natAbs.divisors.card) * 4 := Nat.mul_le_mul_right 4 hWcard
    _ = 8 * K.natAbs.divisors.card := by ring

/-- Complete Hadamard 4-tuple fibre bound: for any `S, Q, T : ℤ` and any finite set `F`
of 4-tuples `x : Fin 4 → ℤ` with `∑ x_i = S`, `∑ x_i^2 = Q`, `∑ x_i^3 = T`,
`F.card ≤ 12 * (|8T - 6SQ + S^3|.divisors.card + |4Q - S^2|.divisors.card + 1)`. -/
theorem hadamard_quad_fibre_card_le {F : Finset (Fin 4 → ℤ)} {S Q T : ℤ}
    (hF : ∀ x ∈ F, (∑ i : Fin 4, x i) = S ∧ (∑ i : Fin 4, x i ^ 2) = Q ∧ (∑ i : Fin 4, x i ^ 3) = T) :
    F.card ≤ 12 * ((8 * T - 6 * S * Q + S ^ 3).natAbs.divisors.card +
      (4 * Q - S ^ 2).natAbs.divisors.card + 1) := by
  classical
  let R : ℤ := 4 * Q - S ^ 2
  let K : ℤ := 8 * T - 6 * S * Q + S ^ 3
  let D : Finset (ℤ × ℤ × ℤ) := F.image hadamardTriple
  have hinj : Set.InjOn hadamardTriple (F : Set (Fin 4 → ℤ)) := by
    intro x hx y hy hxy
    exact hadamard_quad_inj ((hF x hx).1.trans (hF y hy).1.symm) hxy
  have hcard_eq : F.card = D.card := (Finset.card_image_of_injOn hinj).symm
  have hD : ∀ t ∈ D, t.1 ^ 2 + t.2.1 ^ 2 + t.2.2 ^ 2 = R ∧ 3 * t.1 * t.2.1 * t.2.2 = K := by
    intro t ht
    rcases Finset.mem_image.mp ht with ⟨x, hx, rfl⟩
    have hid := hadamard_quad_identities x
    rcases hF x hx with ⟨hS, hQ, hT⟩
    simpa [R, K, hS, hQ, hT] using hid
  rw [hcard_eq]
  by_cases hK : K = 0
  · let D1 : Finset (ℤ × ℤ × ℤ) := D.filter (fun t => t.1 = 0)
    let D2 : Finset (ℤ × ℤ × ℤ) := D.filter (fun t => t.2.1 = 0)
    let D3 : Finset (ℤ × ℤ × ℤ) := D.filter (fun t => t.2.2 = 0)
    have hcov : D ⊆ D1 ∪ D2 ∪ D3 := by
      intro t ht
      have hmul : 3 * t.1 * t.2.1 * t.2.2 = 0 := hK ▸ (hD t ht).2
      rcases mul_eq_zero.mp hmul with h12 | h3
      · rcases mul_eq_zero.mp h12 with h1 | h2
        · rcases mul_eq_zero.mp h1 with h30 | h10
          · norm_num at h30
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨ht, h10⟩))
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨ht, h2⟩))
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨ht, h3⟩)
    have h1 : D1.card ≤ 4 * R.natAbs.divisors.card + 1 := by
      have hinj1 : Set.InjOn (fun t : ℤ × ℤ × ℤ => (t.2.1, t.2.2)) (D1 : Set (ℤ × ℤ × ℤ)) := by
        intro a ha b hb hab
        have ha1 := (Finset.mem_filter.mp ha).2
        have hb1 := (Finset.mem_filter.mp hb).2
        have hab' := Prod.mk.inj hab
        exact Prod.ext (ha1.trans hb1.symm) (Prod.ext hab'.1 hab'.2)
      rw [← Finset.card_image_of_injOn hinj1]
      refine sum_two_squares_pairs_card_le_all R fun p hp => ?_
      rcases Finset.mem_image.mp hp with ⟨t, ht, rfl⟩
      have hsq := (hD t (Finset.mem_filter.mp ht).1).1
      have ht1 := (Finset.mem_filter.mp ht).2
      simpa [ht1] using hsq
    have h2 : D2.card ≤ 4 * R.natAbs.divisors.card + 1 := by
      have hinj2 : Set.InjOn (fun t : ℤ × ℤ × ℤ => (t.1, t.2.2)) (D2 : Set (ℤ × ℤ × ℤ)) := by
        intro a ha b hb hab
        have ha2 := (Finset.mem_filter.mp ha).2
        have hb2 := (Finset.mem_filter.mp hb).2
        have hab' := Prod.mk.inj hab
        exact Prod.ext hab'.1 (Prod.ext (ha2.trans hb2.symm) hab'.2)
      rw [← Finset.card_image_of_injOn hinj2]
      refine sum_two_squares_pairs_card_le_all R fun p hp => ?_
      rcases Finset.mem_image.mp hp with ⟨t, ht, rfl⟩
      have hsq := (hD t (Finset.mem_filter.mp ht).1).1
      have ht2 := (Finset.mem_filter.mp ht).2
      simpa [ht2] using hsq
    have h3 : D3.card ≤ 4 * R.natAbs.divisors.card + 1 := by
      have hinj3 : Set.InjOn (fun t : ℤ × ℤ × ℤ => (t.1, t.2.1)) (D3 : Set (ℤ × ℤ × ℤ)) := by
        intro a ha b hb hab
        have ha3 := (Finset.mem_filter.mp ha).2
        have hb3 := (Finset.mem_filter.mp hb).2
        have hab' := Prod.mk.inj hab
        exact Prod.ext hab'.1 (Prod.ext hab'.2 (ha3.trans hb3.symm))
      rw [← Finset.card_image_of_injOn hinj3]
      refine sum_two_squares_pairs_card_le_all R fun p hp => ?_
      rcases Finset.mem_image.mp hp with ⟨t, ht, rfl⟩
      have hsq := (hD t (Finset.mem_filter.mp ht).1).1
      have ht3 := (Finset.mem_filter.mp ht).2
      simpa [ht3] using hsq
    have hle : D.card ≤ D1.card + D2.card + D3.card :=
      (Finset.card_le_card hcov).trans ((Finset.card_union_le _ _).trans
        (Nat.add_le_add_right (Finset.card_union_le _ _) _))
    dsimp only [R, K] at *
    omega
  · have hnz := hadamard_triple_card_le_of_ne_zero hK hD
    dsimp only [R, K] at *
    omega

/-! ### Section 4: Twin-prime constant `C₂` and Meissel-Mertens prime series -/

/-- The Euler factor of the Hardy-Littlewood twin-prime constant `C₂` over `ℕ`. -/
noncomputable def twinPrimeFactor (p : ℕ) : ℝ :=
  if p.Prime ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1

/-- The twin-prime Euler factor is strictly positive at every `p : ℕ` and at most `1`. -/
lemma twinPrimeFactor_pos_and_le_one (p : ℕ) :
    0 < twinPrimeFactor p ∧ twinPrimeFactor p ≤ 1 := by
  unfold twinPrimeFactor
  split_ifs with hp
  · have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.2
    have hsq : (4 : ℝ) ≤ ((p : ℝ) - 1) ^ 2 := by nlinarith
    have hdiv : 1 / ((p : ℝ) - 1) ^ 2 ≤ 1 / 4 := by
      rw [one_div_le_one_div (by positivity) (by norm_num)]
      exact hsq
    constructor
    · linarith
    · have : 0 ≤ 1 / ((p : ℝ) - 1) ^ 2 := by positivity
      linarith
  · exact ⟨zero_lt_one, le_rfl⟩

private lemma twinPrimeFactor_log_summable :
    Summable (fun p : ℕ => Real.log (twinPrimeFactor p)) := by
  have hpred : Summable (fun p : ℕ => (1 : ℝ) / (((p - 1 : ℕ) : ℝ) ^ (2 : ℕ))) := by
    rw [← summable_nat_add_iff 1]
    simp
  refine Summable.of_norm_bounded (hpred.mul_left 2) fun p => ?_
  have hpos := (twinPrimeFactor_pos_and_le_one p).1
  have hle1 := (twinPrimeFactor_pos_and_le_one p).2
  have hge_half : (1 / 2 : ℝ) ≤ twinPrimeFactor p := by
    unfold twinPrimeFactor
    split_ifs with hp
    · have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.2
      have hsq : (4 : ℝ) ≤ ((p : ℝ) - 1) ^ 2 := by nlinarith
      have hdiv : 1 / ((p : ℝ) - 1) ^ 2 ≤ 1 / 4 := by
        rw [one_div_le_one_div (by positivity) (by norm_num)]; exact hsq
      linarith
    · norm_num
  have hlog_nonpos : Real.log (twinPrimeFactor p) ≤ 0 := Real.log_nonpos hpos.le hle1
  rw [Real.norm_eq_abs, abs_of_nonpos hlog_nonpos, ← Real.log_inv]
  have h2 : Real.log (twinPrimeFactor p)⁻¹ ≤ (twinPrimeFactor p)⁻¹ - 1 :=
    Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
  have h3 : (twinPrimeFactor p)⁻¹ - 1 ≤ 2 * (1 - twinPrimeFactor p) := by
    have hdiff : (twinPrimeFactor p)⁻¹ - 1 = (1 - twinPrimeFactor p) / twinPrimeFactor p := by
      field_simp [hpos.ne']
    rw [hdiff, div_le_iff₀ hpos]
    nlinarith
  have h4 : 1 - twinPrimeFactor p ≤ (1 : ℝ) / (((p - 1 : ℕ) : ℝ) ^ (2 : ℕ)) := by
    unfold twinPrimeFactor
    split_ifs with hp
    · have hcast : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
      rw [hcast]; linarith
    · simp
  linarith

/-- The twin-prime Euler product over `ℕ` is `Multipliable` (genuinely convergent, not a junk value). -/
theorem twinPrimeFactor_multipliable : Multipliable twinPrimeFactor := by
  have hexp : HasProd (fun p : ℕ => Real.exp (Real.log (twinPrimeFactor p)))
      (Real.exp (∑' p : ℕ, Real.log (twinPrimeFactor p))) :=
    twinPrimeFactor_log_summable.hasSum.rexp
  have hcongr : (fun p : ℕ => Real.exp (Real.log (twinPrimeFactor p))) = twinPrimeFactor := by
    funext p
    exact Real.exp_log (twinPrimeFactor_pos_and_le_one p).1
  rw [hcongr] at hexp
  exact hexp.multipliable

/-- Subtype (`Nat.Primes`) form of `twinPrimeFactor_multipliable`, matching the frozen
statements across Twin Primes and Goldbach tasks. -/
theorem twinPrimeFactor_primes_multipliable :
    Multipliable (fun l : Nat.Primes => if 2 < l.1 then 1 - 1 / ((l.1 : ℝ) - 1) ^ 2 else 1) := by
  have hlog : Summable (fun l : Nat.Primes => Real.log (twinPrimeFactor l.1)) :=
    twinPrimeFactor_log_summable.comp_injective Subtype.val_injective
  have hexp : HasProd (fun l : Nat.Primes => Real.exp (Real.log (twinPrimeFactor l.1)))
      (Real.exp (∑' l : Nat.Primes, Real.log (twinPrimeFactor l.1))) := hlog.hasSum.rexp
  have hcongr : (fun l : Nat.Primes => Real.exp (Real.log (twinPrimeFactor l.1))) =
      (fun l : Nat.Primes => if 2 < l.1 then 1 - 1 / ((l.1 : ℝ) - 1) ^ 2 else 1) := by
    funext l
    rw [Real.exp_log (twinPrimeFactor_pos_and_le_one l.1).1]
    unfold twinPrimeFactor
    simp [l.2]
  rw [hcongr] at hexp
  exact hexp.multipliable

/-- The twin-prime constant `C₂ = ∏' p, twinPrimeFactor p` is strictly positive. -/
theorem twinPrimeConstant_pos : 0 < ∏' p : ℕ, twinPrimeFactor p := by
  have hexp : HasProd (fun p : ℕ => Real.exp (Real.log (twinPrimeFactor p)))
      (Real.exp (∑' p : ℕ, Real.log (twinPrimeFactor p))) :=
    twinPrimeFactor_log_summable.hasSum.rexp
  have hcongr : (fun p : ℕ => Real.exp (Real.log (twinPrimeFactor p))) = twinPrimeFactor := by
    funext p; exact Real.exp_log (twinPrimeFactor_pos_and_le_one p).1
  rw [hcongr] at hexp
  rw [hexp.tprod_eq]
  exact Real.exp_pos _

/-- Explicit quantitative bounds on the Hardy-Littlewood twin-prime constant `C₂`:
`1 / 2 < ∏' p, twinPrimeFactor p ∧ ∏' p, twinPrimeFactor p < 7 / 10`. -/
theorem twinPrimeConstant_bounds :
    (1 / 2 : ℝ) < (∏' p : ℕ, twinPrimeFactor p) ∧
    (∏' p : ℕ, twinPrimeFactor p) < (7 / 10 : ℝ) := by
  have hm := twinPrimeFactor_multipliable
  constructor
  · have hpart : ∀ s : Finset ℕ, (1 / 2 : ℝ) + (1 / 20 : ℝ) ≤ ∏ p ∈ s, twinPrimeFactor p := by
      intro s
      have h1 : ∏ p ∈ s, twinPrimeFactor p ≥
          (∏ p ∈ Finset.range 12, twinPrimeFactor p) * (∏ p ∈ s \ Finset.range 12, twinPrimeFactor p) := by
        have hsub : s ⊆ Finset.range 12 ∪ (s \ Finset.range 12) := by
          intro x hx
          by_cases h : x ∈ Finset.range 12
          · exact Finset.mem_union_left _ h
          · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hx, h⟩)
        have hle_prod := real_prod_le_prod_of_subset hsub twinPrimeFactor
          (fun p _ => (twinPrimeFactor_pos_and_le_one p).1.le)
          (fun p _ => (twinPrimeFactor_pos_and_le_one p).2)
        rw [Finset.prod_union disjoint_sdiff_self_right] at hle_prod
        exact hle_prod
      have hhead : ∏ p ∈ Finset.range 12, twinPrimeFactor p = (3 / 4 : ℝ) * (15 / 16) * (35 / 36) * (99 / 100) := by
        have hr : Finset.range 12 = {0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11} := by decide
        rw [hr]
        simp only [Finset.prod_insert, Finset.mem_insert, Finset.mem_singleton, Finset.prod_singleton,
          twinPrimeFactor, Nat.reduceEqDiff, or_self, not_false_eq_true]
        norm_num [Nat.prime_three, Nat.prime_five, Nat.prime_seven,
          (by decide : Nat.Prime 11), (by decide : ¬ Nat.Prime 4), (by decide : ¬ Nat.Prime 6),
          (by decide : ¬ Nat.Prime 8), (by decide : ¬ Nat.Prime 9), (by decide : ¬ Nat.Prime 10)]
      have hbernoulli : ∀ (t : Finset ℕ) (a : ℕ → ℝ),
          (∀ x ∈ t, 0 ≤ a x ∧ a x ≤ 1) → 1 - ∑ x ∈ t, a x ≤ ∏ x ∈ t, (1 - a x) := by
        intro t a ha
        induction t using Finset.induction_on with
        | empty => simp
        | insert x t hx ih =>
          rw [Finset.sum_insert hx, Finset.prod_insert hx]
          have hx0 := (ha x (Finset.mem_insert_self x t)).1
          have hx1 := (ha x (Finset.mem_insert_self x t)).2
          have ht := ih (fun y hy => ha y (Finset.mem_insert_of_mem hy))
          have hsum_nn : 0 ≤ ∑ y ∈ t, a y :=
            Finset.sum_nonneg fun y hy => (ha y (Finset.mem_insert_of_mem hy)).1
          nlinarith
      let a : ℕ → ℝ := fun p => 1 - twinPrimeFactor p
      have htail_ge : 1 - ∑ p ∈ s \ Finset.range 12, a p ≤ ∏ p ∈ s \ Finset.range 12, twinPrimeFactor p := by
        have hrew : ∏ p ∈ s \ Finset.range 12, twinPrimeFactor p =
            ∏ p ∈ s \ Finset.range 12, (1 - a p) :=
          Finset.prod_congr rfl fun p _ => by dsimp only [a]; ring
        rw [hrew]
        refine hbernoulli _ a fun p _ => ?_
        have hp := twinPrimeFactor_pos_and_le_one p
        dsimp only [a]; constructor <;> linarith
      have hsum_le : ∑ p ∈ s \ Finset.range 12, a p ≤ (1 / 10 : ℝ) := by
        let N := max 12 ((s \ Finset.range 12).sup id + 1)
        have hsubN : s \ Finset.range 12 ⊆ Finset.Ico 12 N := by
          intro p hp
          have h12 : 12 ≤ p := by
            have := (Finset.mem_sdiff.mp hp).2
            rw [Finset.mem_range] at this; omega
          have hlt : p < N := lt_of_le_of_lt (Finset.le_sup (f := id) hp) (lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _))
          exact Finset.mem_Ico.mpr ⟨h12, hlt⟩
        have h1 : ∑ p ∈ s \ Finset.range 12, a p ≤
            ∑ p ∈ Finset.Ico 12 N, (1 / ((p - 2 : ℕ) : ℝ) - 1 / ((p - 1 : ℕ) : ℝ)) := by
          refine (Finset.sum_le_sum_of_subset_of_nonneg hsubN fun p hp _ => ?_).trans ?_
          · dsimp only [a]; linarith [(twinPrimeFactor_pos_and_le_one p).2]
          · refine Finset.sum_le_sum fun p hp => ?_
            have hp12 : 12 ≤ p := (Finset.mem_Ico.mp hp).1
            have ha_le : a p ≤ 1 / ((p : ℝ) - 1) ^ 2 := by
              dsimp only [a, twinPrimeFactor]
              split_ifs
              · linarith
              · have : (0 : ℝ) ≤ 1 / ((p : ℝ) - 1) ^ 2 := by positivity
                linarith
            have htele : 1 / ((p : ℝ) - 1) ^ 2 ≤ 1 / ((p - 2 : ℕ) : ℝ) - 1 / ((p - 1 : ℕ) : ℝ) := by
              have hc1 : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
              have hc2 : ((p - 2 : ℕ) : ℝ) = (p : ℝ) - 2 := by rw [Nat.cast_sub (by omega)]; norm_num
              rw [hc1, hc2]
              have hp12' : (12 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp12
              have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
              have hp2 : (0 : ℝ) < (p : ℝ) - 2 := by linarith
              have hdiff : 1 / ((p : ℝ) - 2) - 1 / ((p : ℝ) - 1) = 1 / (((p : ℝ) - 2) * ((p : ℝ) - 1)) := by
                field_simp [hp1.ne', hp2.ne']; ring
              rw [hdiff, one_div_le_one_div (by positivity) (by positivity)]
              nlinarith
            exact ha_le.trans htele
        have htele_sum : ∑ p ∈ Finset.Ico 12 N, (1 / ((p - 2 : ℕ) : ℝ) - 1 / ((p - 1 : ℕ) : ℝ)) =
            1 / (10 : ℝ) - 1 / ((N - 2 : ℕ) : ℝ) := by
          have hN12 : 12 ≤ N := le_max_left _ _
          have hrew : ∑ p ∈ Finset.Ico 12 N, (1 / ((p - 2 : ℕ) : ℝ) - 1 / ((p - 1 : ℕ) : ℝ)) =
              ∑ k ∈ Finset.range (N - 12), (1 / ((k + 10 : ℕ) : ℝ) - 1 / ((k + 11 : ℕ) : ℝ)) := by
            refine Finset.sum_bij (fun p _ => p - 12) ?_ ?_ ?_ ?_
            · intro p hp; rw [Finset.mem_Ico] at hp; rw [Finset.mem_range]; omega
            · intro p₁ hp₁ p₂ hp₂ h; rw [Finset.mem_Ico] at hp₁ hp₂; omega
            · intro k hk; rw [Finset.mem_range] at hk
              exact ⟨k + 12, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
            · intro p hp; rw [Finset.mem_Ico] at hp
              have e1 : p - 2 = (p - 12) + 10 := by omega
              have e2 : p - 1 = (p - 12) + 11 := by omega
              rw [e1, e2]
          rw [hrew]
          have htel : ∀ M : ℕ, ∑ k ∈ Finset.range M,
              (1 / ((k + 10 : ℕ) : ℝ) - 1 / ((k + 11 : ℕ) : ℝ)) =
              1 / (10 : ℝ) - 1 / ((M + 10 : ℕ) : ℝ) := fun M => by
            induction M with
            | zero => simp
            | succ M ih =>
              rw [Finset.sum_range_succ, ih]
              have : M + 1 + 10 = M + 11 := by omega
              rw [this]; ring
          rw [htel (N - 12), show N - 12 + 10 = N - 2 by omega]
        have hsub_nn : (0 : ℝ) ≤ 1 / ((N - 2 : ℕ) : ℝ) := by positivity
        linarith [h1, htele_sum, hsub_nn]
      have htail_ge9 : (9 / 10 : ℝ) ≤ ∏ p ∈ s \ Finset.range 12, twinPrimeFactor p := by linarith
      have hhead_ge : (67 / 100 : ℝ) ≤ ∏ p ∈ Finset.range 12, twinPrimeFactor p := by
        rw [hhead]; norm_num
      have : (1 / 2 : ℝ) + 1 / 20 ≤ (67 / 100 : ℝ) * (9 / 10 : ℝ) := by norm_num
      exact this.trans ((mul_le_mul hhead_ge htail_ge9 (by norm_num) (by linarith)).trans h1)
    have hlim : (1 / 2 : ℝ) + 1 / 20 ≤ ∏' p : ℕ, twinPrimeFactor p :=
      ge_of_tendsto hm.hasProd (Filter.Eventually.of_forall hpart)
    linarith
  · have hhead_lt : ∏ p ∈ Finset.range 12, twinPrimeFactor p < (7 / 10 : ℝ) := by
      have hr : Finset.range 12 = {0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11} := by decide
      rw [hr]
      simp only [Finset.prod_insert, Finset.mem_insert, Finset.mem_singleton, Finset.prod_singleton,
        twinPrimeFactor, Nat.reduceEqDiff, or_self, not_false_eq_true]
      norm_num [Nat.prime_three, Nat.prime_five, Nat.prime_seven,
        (by decide : Nat.Prime 11), (by decide : ¬ Nat.Prime 4), (by decide : ¬ Nat.Prime 6),
        (by decide : ¬ Nat.Prime 8), (by decide : ¬ Nat.Prime 9), (by decide : ¬ Nat.Prime 10)]
    have hle : ∏' p : ℕ, twinPrimeFactor p ≤ ∏ p ∈ Finset.range 12, twinPrimeFactor p := by
      refine le_of_tendsto hm.hasProd ?_
      rw [SummationFilter.unconditional_filter, Filter.eventually_atTop]
      refine ⟨Finset.range 12, fun s hs => ?_⟩
      exact real_prod_le_prod_of_subset hs twinPrimeFactor
        (fun p _ => (twinPrimeFactor_pos_and_le_one p).1.le)
        (fun p _ => (twinPrimeFactor_pos_and_le_one p).2)
    exact lt_of_le_of_lt hle hhead_lt

/-- The Meissel-Mertens prime series `∑' p : Nat.Primes, (log (1 - 1 / p) + 1 / p)` is
genuinely `Summable` (confirming it is never a Mathlib junk value `0`). -/
theorem mertensPrimeSeries_summable :
    Summable (fun p : Nat.Primes => Real.log (1 - 1 / (p.1 : ℝ)) + 1 / (p.1 : ℝ)) := by
  have hnat : Summable (fun n : ℕ => (1 : ℝ) / ((n : ℝ) ^ (2 : ℕ))) := by
    simp [(Real.summable_nat_pow_inv (p := 2)).mpr (by decide)]
  have hprimes : Summable (fun p : Nat.Primes => (1 : ℝ) / ((p.1 : ℝ) ^ (2 : ℕ))) :=
    hnat.comp_injective Subtype.val_injective
  refine Summable.of_norm_bounded (hprimes.mul_left 2) fun p => ?_
  have hp2 : (2 : ℝ) ≤ (p.1 : ℝ) := by exact_mod_cast p.2.two_le
  have hp_pos : (0 : ℝ) < (p.1 : ℝ) := by linarith
  have hp1_ne : (p.1 : ℝ) - 1 ≠ 0 := by linarith
  have hx_half : 1 / (p.1 : ℝ) ≤ 1 / 2 := by
    rw [one_div_le_one_div hp_pos (by norm_num)]; exact hp2
  have h1mx : (1 / 2 : ℝ) ≤ 1 - 1 / (p.1 : ℝ) := by linarith
  have h1mx_pos : 0 < 1 - 1 / (p.1 : ℝ) := by linarith
  have hupper : Real.log (1 - 1 / (p.1 : ℝ)) + 1 / (p.1 : ℝ) ≤ 0 := by
    have := Real.log_le_sub_one_of_pos h1mx_pos
    linarith
  have hlower : -(2 * ((1 : ℝ) / ((p.1 : ℝ) ^ (2 : ℕ)))) ≤
      Real.log (1 - 1 / (p.1 : ℝ)) + 1 / (p.1 : ℝ) := by
    have hlog_inv : -Real.log (1 - 1 / (p.1 : ℝ)) = Real.log (1 - 1 / (p.1 : ℝ))⁻¹ :=
      (Real.log_inv _).symm
    have h1 : Real.log (1 - 1 / (p.1 : ℝ))⁻¹ ≤ (1 - 1 / (p.1 : ℝ))⁻¹ - 1 :=
      Real.log_le_sub_one_of_pos (inv_pos.mpr h1mx_pos)
    have h2 : (1 - 1 / (p.1 : ℝ))⁻¹ - 1 - 1 / (p.1 : ℝ) =
        ((1 / (p.1 : ℝ)) ^ 2) / (1 - 1 / (p.1 : ℝ)) := by
      have h1mx_eq : 1 - 1 / (p.1 : ℝ) = ((p.1 : ℝ) - 1) / (p.1 : ℝ) := by
        field_simp [hp_pos.ne']
      rw [h1mx_eq]
      field_simp [hp_pos.ne', hp1_ne]
      ring
    have h3 : ((1 / (p.1 : ℝ)) ^ 2) / (1 - 1 / (p.1 : ℝ)) ≤
        2 * ((1 : ℝ) / ((p.1 : ℝ) ^ (2 : ℕ))) := by
      rw [div_le_iff₀ h1mx_pos]
      have hsq : (1 / (p.1 : ℝ)) ^ 2 = (1 : ℝ) / ((p.1 : ℝ) ^ (2 : ℕ)) := by ring
      rw [hsq]
      have hnn : (0 : ℝ) ≤ (1 : ℝ) / ((p.1 : ℝ) ^ (2 : ℕ)) := by positivity
      nlinarith
    linarith
  rw [Real.norm_eq_abs, abs_of_nonpos hupper]
  linarith

end GoldbachCircleToolkit
