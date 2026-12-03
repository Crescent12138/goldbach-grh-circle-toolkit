/-
Copyright (c) 2026 ntzhouhao-code. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

等差数列分块 ψ 增量、精确商值筛删元、高次素数幂基数双射与二幂移位上带截断工具模块：
1. 等差剩余类分块 `apPsi_block_step`：由单块素数计数与真素数幂权重夹逼 `ψ(u; q, a) - ψ(l; q, a)`。
2. 精确商值筛单步恒等式 `quotient_sieve_weighted_step`：对任意可加幺半群权（含计数与对数权），
   按素数 `p` 筛除合数恰等价于扣除商值集合 `cofactors` 上 `f (p * m)` 之总和。
3. 真素数幂基数双射 `proper_prime_power_census` 与通用阶乘互素素性判据
   `prime_iff_coprime_factorial`（适用于任意门槛 `B < n < (B + 1)^2`）。
4. 二幂移位上带删减幂次节省 `dyadic_band_trim_rpow_budget`、正剩余见证提取
   `exists_good_pos_of_bad_mass_lt`、对称非对角和折叠 `twice_sum_increasing_eq_offDiag`
   与平移素数命中单射到定差素数对 `shifted_prime_hits_card_le_pairs`。

Explicit arithmetic-progression block psi increment bounds, exact weighted
quotient-sieve deletion, proper prime-power base census, factorial coprimality
primality reflection, and dyadic power-shift band trimming tools.

Attribution: independently authored pure-Mathlib Lean 4.36.0 toolkit module
(zero upstream Conjectures.* dependencies; strictly standard axioms
[propext, Classical.choice, Quot.sound]).
Static-guard clean: no double quotes, no guillemets, no percent operator.
-/
import Mathlib

section ApBlockSieveTrimKitSection

open Finset
open scoped BigOperators

namespace GoldbachCircleToolkit

/-! ## Section 1: AP Block Psi Increment Bounds -/

/-- Integers in `[0, x]` congruent to `a` modulo `q`. -/
def apInitialClass (q a x : ℕ) : Finset ℕ :=
  (range (x + 1)).filter (fun n => Nat.mod n q = Nat.mod a q)

/-- Integers in `(l, u]` congruent to `a` modulo `q`. -/
def apBlock (q a l u : ℕ) : Finset ℕ :=
  (Ioc l u).filter (fun n => Nat.mod n q = Nat.mod a q)

/-- Explicit arithmetic-progression Chebyshev sum `ψ(x; q, a)`. -/
noncomputable def apPsi (q a x : ℕ) : ℝ :=
  ∑ n ∈ apInitialClass q a x, ArithmeticFunction.vonMangoldt n

/-- Number of primes in a finite block `b`. -/
def blockPrimeCount (b : Finset ℕ) : ℕ :=
  (b.filter Nat.Prime).card

/-- Total von Mangoldt weight contributed by proper prime powers in `b`. -/
noncomputable def blockProperPowerMass (b : Finset ℕ) : ℝ := by
  classical
  exact ∑ n ∈ b.filter (fun n => ¬ n.Prime ∧ IsPrimePow n),
    ArithmeticFunction.vonMangoldt n

private lemma apBlock_split_mass (b : Finset ℕ) :
    (∑ n ∈ b, ArithmeticFunction.vonMangoldt n) =
      (∑ n ∈ b.filter Nat.Prime, Real.log (n : ℝ)) + blockProperPowerMass b := by
  classical
  rw [← sum_filter_add_sum_filter_not b Nat.Prime (fun n => ArithmeticFunction.vonMangoldt n)]
  congr 1
  · exact sum_congr rfl fun n hn =>
      ArithmeticFunction.vonMangoldt_apply_prime (mem_filter.mp hn).2
  · symm
    apply sum_subset
    · intro n hn
      obtain ⟨hb, hp, _⟩ := mem_filter.mp hn
      exact mem_filter.mpr ⟨hb, hp⟩
    · intro n hn hout
      by_contra hz
      obtain ⟨hb, hp⟩ := mem_filter.mp hn
      exact hout (mem_filter.mpr ⟨hb, hp, ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hz⟩)

/-- **AP block psi increment bounds.** On any interval `(l, u]` with `0 < l ≤ u`, the
increment `ψ(u; q, a) - ψ(l; q, a)` is trapped between
`properPowerMass + primeCount * log l` and `properPowerMass + primeCount * log u`. -/
theorem apPsi_block_step {q a l u : ℕ} (hl : 0 < l) (hlu : l ≤ u) :
    let b := apBlock q a l u
    apPsi q a l + blockProperPowerMass b + (blockPrimeCount b : ℝ) * Real.log l ≤ apPsi q a u ∧
    apPsi q a u ≤ apPsi q a l + blockProperPowerMass b + (blockPrimeCount b : ℝ) * Real.log u := by
  classical
  let b := apBlock q a l u
  have hs : apInitialClass q a u = apInitialClass q a l ∪ b := by
    ext n
    simp only [apInitialClass, b, apBlock, mem_union, mem_filter, mem_range, mem_Ioc]
    omega
  have hd : Disjoint (apInitialClass q a l) b := by
    apply disjoint_left.mpr
    intro n hn hm
    have h₁ := mem_range.mp (mem_filter.mp hn).1
    have h₂ := (mem_Ioc.mp (mem_filter.mp hm).1).1
    omega
  have hmass : apPsi q a u = apPsi q a l +
      ((∑ n ∈ b.filter Nat.Prime, Real.log (n : ℝ)) + blockProperPowerMass b) := by
    unfold apPsi
    rw [hs, sum_union hd, apBlock_split_mass b]
  have lower :
      (blockPrimeCount b : ℝ) * Real.log l ≤ ∑ n ∈ b.filter Nat.Prime, Real.log (n : ℝ) := by
    calc
      _ = ∑ _n ∈ b.filter Nat.Prime, Real.log (l : ℝ) := by simp [blockPrimeCount]
      _ ≤ _ := by
        apply sum_le_sum
        intro n hn
        have hln := (mem_Ioc.mp (mem_filter.mp (mem_filter.mp hn).1).1).1
        exact Real.log_le_log (by exact_mod_cast hl) (by exact_mod_cast hln.le)
  have upper :
      (∑ n ∈ b.filter Nat.Prime, Real.log (n : ℝ)) ≤ (blockPrimeCount b : ℝ) * Real.log u := by
    calc
      _ ≤ ∑ _n ∈ b.filter Nat.Prime, Real.log (u : ℝ) := by
        apply sum_le_sum
        intro n hn
        obtain ⟨hln, hnu⟩ := mem_Ioc.mp (mem_filter.mp (mem_filter.mp hn).1).1
        exact Real.log_le_log (by exact_mod_cast hl.trans hln) (by exact_mod_cast hnu)
      _ = _ := by simp [blockPrimeCount]
  change _ ≤ apPsi q a u ∧ apPsi q a u ≤ _
  rw [hmass]
  exact ⟨by linarith only [lower], by linarith only [upper]⟩

/-! ## Section 2: Exact Quotient-Sieve Weighted Step Identity -/

/-- A natural number survives the sieve at level `p` if it is prime or has least prime factor `≥ p`. -/
def sieveSurvives (p n : ℕ) : Prop :=
  n.Prime ∨ p ≤ n.minFac

private theorem sieve_removed_iff {p n : ℕ} (hp : p.Prime) (hn : 2 ≤ n) :
    sieveSurvives p n ∧ ¬ sieveSurvives (p + 1) n ↔
      ∃ m, n = p * m ∧ p ≤ m ∧ p ≤ m.minFac := by
  constructor
  · rintro ⟨h, hnxt⟩
    have hnp : ¬ n.Prime := fun h' => hnxt (Or.inl h')
    have hmin : n.minFac = p := by
      have h₁ := h.resolve_left hnp
      have h₂ : ¬ p + 1 ≤ n.minFac := fun h' => hnxt (Or.inr h')
      omega
    have hdiv := Nat.minFac_dvd n
    rw [hmin] at hdiv
    obtain ⟨m, he⟩ := hdiv
    have hm : 2 ≤ m := by
      by_contra! hsmall
      interval_cases m <;> simp_all
    have hmdiv : m ∣ n := he ▸ dvd_mul_left m p
    have hc := Nat.minFac_le_of_dvd hm hmdiv
    have hf := Nat.minFac_le_of_dvd (Nat.minFac_prime (by omega : m ≠ 1)).two_le
      ((Nat.minFac_dvd m).trans hmdiv)
    exact ⟨m, he, hmin ▸ hc, hmin ▸ hf⟩
  · rintro ⟨m, rfl, hpm, hm⟩
    have hmp : 2 ≤ m := hp.two_le.trans hpm
    have hnp := Nat.not_prime_mul hp.ne_one (by omega : m ≠ 1)
    have hmin : (p * m).minFac = p := by
      apply le_antisymm (Nat.minFac_le_of_dvd hp.two_le (dvd_mul_right p m))
      have hf : p * m = 1 ∨ p ≤ (p * m).minFac := Nat.le_minFac.mpr (by
        intro r hr hd
        rcases hr.dvd_mul.mp hd with h | h
        · exact le_of_eq ((Nat.dvd_prime hp).mp h |>.resolve_left hr.ne_one).symm
        · exact hm.trans (Nat.minFac_le_of_dvd hr.two_le h))
      exact hf.resolve_left (by omega)
    exact ⟨Or.inr hmin.ge, fun h => (by have := h.resolve_left hnp; omega)⟩

/-- Cofactor characterization for quotient-sieve deletion at `x / p`. -/
theorem quotient_sieve_cofactor_iff {p m : ℕ} (hm : 2 ≤ m) :
    sieveSurvives p m ∧ ¬ (m.Prime ∧ m < p) ↔ p ≤ m ∧ p ≤ m.minFac := by
  constructor
  · rintro ⟨h, ho⟩
    rcases h with h | h
    · have hpm : p ≤ m := le_of_not_gt (fun hlt => ho ⟨h, hlt⟩)
      exact ⟨hpm, by simpa only [h.minFac_eq] using hpm⟩
    · exact ⟨h.trans (Nat.minFac_le (by omega)), h⟩
  · rintro ⟨hpm, h⟩
    exact ⟨Or.inr h, fun h' => (not_lt_of_ge hpm) h'.2⟩

/-- Surviving integers in `[2, x]` congruent to `a` modulo `q` at sieve level `p`. -/
noncomputable def sieveLive (p q a x : ℕ) : Finset ℕ := by
  classical
  exact (Icc 2 x).filter (fun n => sieveSurvives p n ∧ Nat.mod n q = Nat.mod a q)

/-- Cofactors `m ∈ [p, x / p]` with `m.minFac ≥ p` and `p * m ≡ a (mod q)`. -/
def sieveCofactors (p q a x : ℕ) : Finset ℕ :=
  (Icc p (x / p)).filter (fun m => p ≤ m.minFac ∧ Nat.mod (p * m) q = Nat.mod a q)

/-- **Exact quotient-sieve weighted deletion identity.** For any `AddCommMonoid`-valued
weight `f` (covering counts, log weights, or tuples), advancing the sieve past prime `p`
removes each composite `p * m` with `m ∈ sieveCofactors p q a x` exactly once. -/
theorem quotient_sieve_weighted_step {M : Type*} [AddCommMonoid M] (f : ℕ → M)
    {p : ℕ} (hp : p.Prime) (q a x : ℕ) :
    (∑ n ∈ sieveLive p q a x, f n) =
      (∑ n ∈ sieveLive (p + 1) q a x, f n) +
        ∑ m ∈ sieveCofactors p q a x, f (p * m) := by
  classical
  let newSet := sieveLive (p + 1) q a x
  let removed := (sieveCofactors p q a x).image (fun m => p * m)
  have image_iff (n : ℕ) : n ∈ removed ↔
      2 ≤ n ∧ n ≤ x ∧ Nat.mod n q = Nat.mod a q ∧
        sieveSurvives p n ∧ ¬ sieveSurvives (p + 1) n := by
    constructor
    · intro hn
      obtain ⟨m, hm, rfl⟩ := mem_image.mp hn
      obtain ⟨hi, hmin, hres⟩ := mem_filter.mp hm
      obtain ⟨hpm, hmx⟩ := mem_Icc.mp hi
      have hn₂ : 2 ≤ p * m := (hp.two_le.trans hpm).trans
        (Nat.le_mul_of_pos_left _ hp.pos)
      exact ⟨hn₂, by simpa [mul_comm] using (Nat.le_div_iff_mul_le hp.pos).mp hmx, hres,
        (sieve_removed_iff hp hn₂).mpr ⟨m, rfl, hpm, hmin⟩⟩
    · rintro ⟨h₂, hx, hres, hold, hnew⟩
      obtain ⟨m, rfl, hp₁, hp₂⟩ := (sieve_removed_iff hp h₂).mp ⟨hold, hnew⟩
      have hmx : m ≤ x / p :=
        (Nat.le_div_iff_mul_le hp.pos).mpr (by simpa [mul_comm] using hx)
      exact mem_image.mpr ⟨m, mem_filter.mpr ⟨mem_Icc.mpr ⟨hp₁, hmx⟩, hp₂, hres⟩, rfl⟩
  have weak {n : ℕ} (h : sieveSurvives (p + 1) n) : sieveSurvives p n :=
    h.imp_right (by omega)
  have hset : sieveLive p q a x = newSet ∪ removed := by
    ext n
    simp only [mem_union, image_iff, newSet, sieveLive, mem_filter, mem_Icc]
    constructor
    · rintro ⟨⟨hl, hu⟩, ho, hr⟩
      by_cases h : sieveSurvives (p + 1) n
      · exact Or.inl ⟨⟨hl, hu⟩, h, hr⟩
      · exact Or.inr ⟨hl, hu, hr, ho, h⟩
    · rintro (⟨h, h', hr⟩ | ⟨hl, hu, hr, ho, _⟩)
      · exact ⟨h, weak h', hr⟩
      · exact ⟨⟨hl, hu⟩, ho, hr⟩
  have hd : Disjoint newSet removed := disjoint_left.mpr (by
    intro n hn hr
    exact (image_iff n |>.mp hr).2.2.2.2 (mem_filter.mp hn).2.1)
  rw [hset, sum_union hd]
  congr 1
  apply sum_image
  intro m _ m' _ he
  exact Nat.eq_of_mul_eq_mul_left hp.pos he

/-! ## Section 3: Proper Prime-Power Base Census & Factorial Primality Reflection -/

/-- Prime bases `p ∈ (lo k, hi k]` whose `k`-th power satisfies `accept`. -/
def primePowerBaseSet (lo hi : ℕ → ℕ) (accept : ℕ → Prop) [DecidablePred accept] (k : ℕ) :
    Finset ℕ :=
  (Ioc (lo k) (hi k)).filter (fun p => p.Prime ∧ accept (p ^ k))

/-- **Proper prime-power base census.** Given exact integer `k`-th root brackets `(lo k, hi k]`
for `2 ≤ k < M` with `u < 2^M`, the count of proper prime powers in `(l, u]` satisfying `accept`
equals the sum over `k` of the corresponding prime-base counts. -/
theorem proper_prime_power_census {l u M : ℕ} (lo hi : ℕ → ℕ)
    (accept : ℕ → Prop) [DecidablePred accept]
    (hmax : u < 2 ^ M)
    (bounds : ∀ k ∈ Ico 2 M, (lo k) ^ k ≤ l ∧ l < (lo k + 1) ^ k ∧
      (hi k) ^ k ≤ u ∧ u < (hi k + 1) ^ k) :
    ((Ioc l u).filter (fun n => ¬ n.Prime ∧ IsPrimePow n ∧ accept n)).card =
      ∑ k ∈ Ico 2 M, (primePowerBaseSet lo hi accept k).card := by
  classical
  let pairs : Finset (Σ _k : ℕ, ℕ) := (Ico 2 M).sigma (primePowerBaseSet lo hi accept)
  let value := fun z : (Σ _k : ℕ, ℕ) => z.2 ^ z.1
  have hs : (Ioc l u).filter (fun n => ¬ n.Prime ∧ IsPrimePow n ∧ accept n) =
      pairs.image value := by
    ext n
    constructor
    · intro hn
      obtain ⟨hn, hnp, hpp, ha⟩ := mem_filter.mp hn
      obtain ⟨hln, hnu⟩ := mem_Ioc.mp hn
      obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff _).mp hpp
      have hk2 : 2 ≤ k := by
        by_contra! he
        have : k = 1 := by omega
        exact hnp (by simpa [this] using hp)
      have hkm : k < M := by
        by_contra! he
        have := (Nat.pow_le_pow_right (by decide : 0 < 2) he).trans
          (Nat.pow_le_pow_left hp.two_le k)
        omega
      have hki := mem_Ico.mpr ⟨hk2, hkm⟩
      obtain ⟨hl, _, _, hu⟩ := bounds k hki
      have hlp : lo k < p := by
        by_contra! he
        exact (not_lt_of_ge ((Nat.pow_le_pow_left he k).trans hl)) hln
      have hpu : p ≤ hi k := by
        by_contra! he
        have := Nat.pow_le_pow_left (by omega : hi k + 1 ≤ p) k
        omega
      exact mem_image.mpr
        ⟨⟨k, p⟩, mem_sigma.mpr ⟨hki, mem_filter.mpr ⟨mem_Ioc.mpr ⟨hlp, hpu⟩, hp, ha⟩⟩, rfl⟩
    · intro hn
      obtain ⟨⟨k, p⟩, hz, rfl⟩ := mem_image.mp hn
      obtain ⟨hk, hm⟩ := mem_sigma.mp hz
      obtain ⟨hpi, hp, ha⟩ := mem_filter.mp hm
      obtain ⟨hpl, hpu⟩ := mem_Ioc.mp hpi
      obtain ⟨_, hl, hu, _⟩ := bounds k hk
      have hk2 : 2 ≤ k := (mem_Ico.mp hk).1
      exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hl.trans_le (Nat.pow_le_pow_left hpl k),
        (Nat.pow_le_pow_left hpu k).trans hu⟩,
        Nat.Prime.not_prime_pow hk2,
        (isPrimePow_nat_iff _).mpr ⟨p, k, hp, by omega, rfl⟩, ha⟩
  have hinj : Set.InjOn value ↑pairs := by
    rintro ⟨k, p⟩ hx ⟨j, r⟩ hy he
    obtain ⟨hk, hm⟩ := mem_sigma.mp hx
    obtain ⟨_, hn⟩ := mem_sigma.mp hy
    have hp : p.Prime := (mem_filter.mp hm).2.1
    have hr : r.Prime := (mem_filter.mp hn).2.1
    have hk2 : 2 ≤ k := (mem_Ico.mp hk).1
    change p ^ k = r ^ j at he
    have hdiv : p ∣ r ^ j := he ▸ dvd_pow_self p (by omega : k ≠ 0)
    have hpr : p = r := Nat.prime_eq_prime_of_dvd_pow hp hr hdiv
    subst r
    have hkj := Nat.pow_right_injective hp.two_le he
    subst j
    rfl
  rw [hs, card_image_of_injOn hinj]
  exact card_sigma _ _

/-- Number of primes in `(l, u]`. -/
def intervalPrimeCount (l u : ℕ) : ℕ :=
  ((Ioc l u).filter Nat.Prime).card

/-- Additivity of prime counts across adjacent half-open intervals. -/
theorem intervalPrimeCount_add {l m u : ℕ} (hl : l ≤ m) (hu : m ≤ u) :
    intervalPrimeCount l u = intervalPrimeCount l m + intervalPrimeCount m u := by
  let a := (Ioc l m).filter Nat.Prime
  let b := (Ioc m u).filter Nat.Prime
  have eq : (Ioc l u).filter Nat.Prime = a ∪ b := by
    ext n
    simp only [a, b, mem_filter, mem_Ioc, mem_union]
    constructor
    · rintro ⟨⟨h₁, h₂⟩, hp⟩
      by_cases h : n ≤ m
      · exact Or.inl ⟨⟨h₁, h⟩, hp⟩
      · exact Or.inr ⟨⟨lt_of_not_ge h, h₂⟩, hp⟩
    · rintro (⟨⟨h₁, h₂⟩, hp⟩ | ⟨⟨h₁, h₂⟩, hp⟩)
      · exact ⟨⟨h₁, h₂.trans hu⟩, hp⟩
      · exact ⟨⟨hl.trans_lt h₁, h₂⟩, hp⟩
  have hd : Disjoint a b := disjoint_left.mpr (by
    intro n ha hb
    exact (not_lt_of_ge (mem_Ioc.mp (mem_filter.mp ha).1).2)
      (mem_Ioc.mp (mem_filter.mp hb).1).1)
  unfold intervalPrimeCount
  rw [eq, card_union_of_disjoint hd]

/-- **Factorial coprimality primality criterion.** For ANY threshold `B ≥ 1` and any integer
`n` with `B < n < (B + 1)^2`, `n` is prime iff `n.Coprime B.factorial`. -/
theorem prime_iff_coprime_factorial {B n : ℕ} (hB : 1 ≤ B) (hlo : B < n)
    (hhi : n < (B + 1) ^ 2) :
    n.Prime ↔ n.Coprime (Nat.factorial B) := by
  constructor
  · exact fun hp => hp.coprime_factorial_of_lt hlo
  · intro hc
    refine Nat.prime_def_le_sqrt.mpr ⟨by omega, ?_⟩
    intro m hm hroot hdiv
    have h := Nat.sqrt_lt'.mpr hhi
    have hfac := Nat.dvd_factorial (by omega : 0 < m) (by omega : m ≤ B)
    have : m ∣ 1 := hc ▸ Nat.dvd_gcd hdiv hfac
    exact (by have := Nat.eq_one_of_dvd_one this; omega)

/-- Reflects `intervalPrimeCount l u` to a `gcd`-with-factorial count whenever
`1 ≤ B ≤ l` and `u < (B + 1)^2`. -/
theorem intervalPrimeCount_eq_coprime_factorial {B l u F : ℕ}
    (hB : 1 ≤ B) (hl : B ≤ l) (hu : u < (B + 1) ^ 2) (hF : F = Nat.factorial B) :
    intervalPrimeCount l u = ((Ioc l u).filter (fun n => Nat.gcd n F = 1)).card := by
  unfold intervalPrimeCount
  congr 1
  apply filter_congr
  intro n hn
  have hi := mem_Ioc.mp hn
  rw [hF]
  exact prime_iff_coprime_factorial hB (hl.trans_lt hi.1) (hi.2.trans_lt hu)

/-! ## Section 4: Dyadic Power-Shift Band Trimming & Shifted Prime-Pair Injection -/

/-- **Dyadic power-shift band trimming.** Removing the top `l / D + (c + 1)` exponents from
a `K`-tuple of positive powers of `2` (with `K ≤ 2^c` and `2^(4 l) ≤ N`) yields the strict
sub-quarter power saving `≤ N^((D - 1) / (4 D))`. -/
theorem dyadic_band_trim_rpow_budget {K c D l N : ℕ}
    (hK : K ≤ 2 ^ c) (hD : 1 < D) (hl : l / D + (c + 1) ≤ l)
    (hpow : (2 : ℕ) ^ (4 * l) ≤ N) (a : Fin K → ℕ)
    (ha : ∀ i, a i + 1 ≤ l - (l / D + (c + 1))) :
    ((∑ i : Fin K, (2 : ℕ) ^ (a i + 1) : ℕ) : ℝ) ≤
      (N : ℝ) ^ (((D : ℝ) - 1) / (4 * D)) := by
  let m := l / D + 1
  have hm : m ≤ l := by dsimp [m]; omega
  have hDm : l ≤ D * m := (Nat.lt_mul_div_succ l (by omega : 0 < D)).le
  have hsum : (∑ i : Fin K, (2 : ℕ) ^ (a i + 1)) ≤ K * 2 ^ (l - (l / D + (c + 1))) := by
    calc
      _ ≤ ∑ _i : Fin K, (2 : ℕ) ^ (l - (l / D + (c + 1))) :=
        Finset.sum_le_sum (fun i _ => Nat.pow_le_pow_right (by decide) (ha i))
      _ = _ := by simp
  have hlen : c + (l - (l / D + (c + 1))) = l - m := by dsimp [m]; omega
  have hshift : (∑ i : Fin K, (2 : ℕ) ^ (a i + 1)) ≤ 2 ^ (l - m) := by
    calc
      _ ≤ K * 2 ^ (l - (l / D + (c + 1))) := hsum
      _ ≤ 2 ^ c * 2 ^ (l - (l / D + (c + 1))) := Nat.mul_le_mul_right _ hK
      _ = _ := by rw [← pow_add, hlen]
  let e : ℝ := ((D : ℝ) - 1) / (4 * D)
  have hDr : (1 : ℝ) < (D : ℝ) := by exact_mod_cast hD
  have he : 0 ≤ e := div_nonneg (by linarith) (by positivity)
  have hDmr : (l : ℝ) ≤ (D : ℝ) * (m : ℝ) := by exact_mod_cast hDm
  have hexp : ((l - m : ℕ) : ℝ) ≤ ((4 * l : ℕ) : ℝ) * e := by
    dsimp [e]
    rw [Nat.cast_sub hm, mul_div_assoc', le_div_iff₀ (by positivity)]
    push_cast
    nlinarith only [hDmr]
  calc
    _ ≤ (2 : ℝ) ^ (l - m : ℕ) := by exact_mod_cast hshift
    _ = (2 : ℝ) ^ ((l - m : ℕ) : ℝ) := (Real.rpow_natCast _ _).symm
    _ ≤ (2 : ℝ) ^ (((4 * l : ℕ) : ℝ) * e) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
    _ = ((2 : ℝ) ^ (4 * l : ℕ)) ^ e := Real.rpow_natCast_mul (by norm_num) _ _
    _ ≤ _ := Real.rpow_le_rpow (by positivity) (by exact_mod_cast hpow) he

/-- If the total weight on `bad` indices is strictly smaller than the full sum, there exists
a non-bad index with strictly positive weight. -/
theorem exists_good_pos_of_bad_mass_lt {ι : Type*} [Fintype ι] (bad : ι → Prop)
    [DecidablePred bad] (w : ι → ℝ)
    (h : (∑ i, if bad i then w i else 0) < ∑ i, w i) :
    ∃ i, ¬ bad i ∧ 0 < w i := by
  by_contra! hn
  apply not_le.mpr h
  apply sum_le_sum
  intro i _
  by_cases hi : bad i
  · simp [hi]
  · simpa [hi] using hn i hi

/-- Twice the strictly increasing sum of a symmetric function equals its off-diagonal double sum. -/
theorem twice_sum_increasing_eq_offDiag (I : Finset ℕ) (f : ℕ → ℕ → ℝ)
    (hs : ∀ i j, f i j = f j i) :
    2 * (∑ u ∈ (I.product I).filter (fun u => u.1 < u.2), f u.1 u.2) =
      ∑ i ∈ I, ∑ j ∈ I.erase i, f i j := by
  classical
  let A := ∑ i ∈ I, ∑ j ∈ I, if i < j then f i j else 0
  let B := ∑ i ∈ I, ∑ j ∈ I, if j < i then f i j else 0
  have htri : (∑ u ∈ (I.product I).filter (fun u => u.1 < u.2), f u.1 u.2) = A := by
    rw [sum_filter]
    exact sum_product I I (fun u : ℕ × ℕ => if u.1 < u.2 then f u.1 u.2 else 0)
  have hflip : A = B := by
    calc
      A = ∑ j ∈ I, ∑ i ∈ I, if i < j then f i j else 0 := sum_comm
      _ = B := by
        apply sum_congr rfl
        intro i _
        apply sum_congr rfl
        intro j _
        by_cases h : j < i <;> simp [h, hs j i]
  rw [htri, two_mul]
  calc
    A + A = A + B := congrArg (A + ·) hflip
    _ = _ := by
      dsimp only [A, B]
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro i _
      rw [← sum_add_distrib]
      have hf : I.filter (fun j => j ≠ i) = I.erase i := by ext j; simp [and_comm]
      rw [← hf, sum_filter]
      apply sum_congr rfl
      intro j _
      rcases lt_trichotomy i j with h | h | h
      · simp [h, h.ne', not_lt.mpr h.le]
      · subst j; simp
      · simp [h, h.ne, not_lt.mpr h.le]

/-- **Shifted prime-hit injection.** For `a ≤ b`, simultaneous hits `x < H` with both
`x - a` and `x - b` prime inject into prime pairs `(y, y + (b - a))` in `[1, H]`. -/
theorem shifted_prime_hits_card_le_pairs {H a b : ℕ} (hab : a ≤ b) :
    ((range H).filter (fun x => (x - a).Prime ∧ (x - b).Prime)).card ≤
      ((Icc 1 H).filter (fun y => y.Prime ∧ (y + (b - a)).Prime ∧ y + (b - a) ≤ H)).card := by
  apply card_le_card_of_injOn (fun x : ℕ => x - b)
  · intro x hx
    obtain ⟨hxH, ha, hb⟩ := mem_filter.mp hx
    have hlt := mem_range.mp hxH
    have hp := hb.pos
    have heq : x - b + (b - a) = x - a := by omega
    change x - b ∈ (Icc 1 H).filter _
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hp, (Nat.sub_le _ _).trans hlt.le⟩,
      hb, heq.symm ▸ ha, heq.trans_le ((Nat.sub_le _ _).trans hlt.le)⟩
  · intro x hx y hy hxy
    change x - b = y - b at hxy
    have hp := (mem_filter.mp hx).2.2.pos
    have hq := (mem_filter.mp hy).2.2.pos
    omega

end GoldbachCircleToolkit

end ApBlockSieveTrimKitSection
