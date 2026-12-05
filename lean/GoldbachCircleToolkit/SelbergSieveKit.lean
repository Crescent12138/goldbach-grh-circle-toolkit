/-
Copyright (c) 2026 the goldbach-proofs-resources contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Selberg upper bound sieve toolkit module.

This module instantiates the abstract Selberg sieve of
`Mathlib.NumberTheory.SelbergSieve` for the standard problem: counting integers
coprime to a squarefree modulus, on a prefix `[0, N]` and on an interval
`[a, b]`, with one dimensional and k dimensional densities.

Contents:

1. `fundamental_lemma` and `fundamental_lemma_Icc`: the fundamental lemma of the
   sieve, counting integers coprime to a squarefree modulus up to N and in an
   interval.
2. `stdSieveK`, `mainSum_moebius_K`: the k dimensional sieve with density
   `k to the power omega(d)` over `d` and main term a product of `1 - k/p`.
3. `selberg_sieve_bound`, `errSum_lambdaSquared_le`: the Selberg Lambda squared
   upper bound with an explicit main term and an explicit error term.
4. `prod_one_sub_inv_eq_totient_div`, `sum_moebius_div_eq_prod`,
   `inner_sum_moebius`: the arithmetic identities the sieve needs.
5. `pairSiftedSum`, `pair_sum_expand`, `sum_coprime_pairs_prod_primes`,
   `card_pair_count_eq`: the beginning of a two dimensional (pair) sieve, up to
   the local factor `prod (1 - 2/p)`.

Attribution: independently authored pure-Mathlib Lean 4.36.0 toolkit module
(zero upstream Conjectures dependencies; strictly standard axioms
[propext, Classical.choice, Quot.sound]).
-/
import Mathlib

section SelbergSieveKitSection

open Finset
open scoped BigOperators
open scoped ArithmeticFunction.Moebius

namespace GoldbachCircleToolkit

namespace SelbergSieve

/-!
# Foundation for sieve estimates

Step 1 (done): `isUpperMoebius_moebius` — the Möbius function is an upper Möbius
function in the sense of Mathlib's Selberg sieve.

Step 2 (this file): the *standard* sieve problem — all integers up to `N`, with
weights `1`, sifted by the primes dividing a squarefree `M`, with `nu d = 1/d`.

Once the instance is available, Mathlib's
`siftedSum_le_mainSum_errSum_of_upperMoebius` gives the fundamental lemma.

Pitfalls recorded while building this:
* `ArithmeticFunction R` is `ZeroHom ℕ R`, so `1` is `δ₁`, not the constant
  function; the constant-one arithmetic function is `ζ`.
* `nu` must be a `ZeroHom`, so the reciprocal has to send `0` to `0`.
-/

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius


/-- The Möbius function is an upper Möbius function. -/
theorem isUpperMoebius_moebius :
    BoundingSieve.IsUpperMoebius (fun d => (ArithmeticFunction.moebius d : ℝ)) := by
  intro n
  rcases eq_or_ne n 0 with rfl | hn
  · simp [Nat.divisors_zero]
  · rcases eq_or_ne n 1 with rfl | hn1
    · simp [Nat.divisors_one]
    · have hne : n.primeFactors.Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro h
        rw [Nat.primeFactors_eq_empty] at h
        tauto
      have hmult :
          ((ArithmeticFunction.zeta : ArithmeticFunction ℕ) : ArithmeticFunction ℝ).IsMultiplicative :=
        ArithmeticFunction.isMultiplicative_zeta.natCast
      have h := ArithmeticFunction.IsMultiplicative.prodPrimeFactors_one_sub
        ((ArithmeticFunction.zeta : ArithmeticFunction ℕ) : ArithmeticFunction ℝ) hmult hn
      have h0 : ∏ p ∈ n.primeFactors,
          (1 - ((ArithmeticFunction.zeta : ArithmeticFunction ℕ) : ArithmeticFunction ℝ) p) = 0 := by
        obtain ⟨p, hp⟩ := hne
        refine Finset.prod_eq_zero hp ?_
        have hp0 : p ≠ 0 := (Nat.prime_of_mem_primeFactors hp).ne_zero
        simp [ArithmeticFunction.zeta_apply, hp0]
      rw [h0] at h
      have hsum : ∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℝ) = 0 := by
        refine (Finset.sum_congr rfl ?_).trans h.symm
        intro d hd
        have hd0 : d ≠ 0 := (Nat.pos_of_mem_divisors hd).ne'
        simp [hd0]
      simp [hn1, hsum]

/-- The reciprocal arithmetic function: `d ↦ 1/d`, with `0 ↦ 0`. -/
noncomputable def recipAF : ArithmeticFunction ℝ where
  toFun d := if d = 0 then 0 else (d : ℝ)⁻¹
  map_zero' := by simp

@[simp] theorem recipAF_apply (d : ℕ) :
    recipAF d = if d = 0 then 0 else (d : ℝ)⁻¹ := rfl

theorem recipAF_isMultiplicative : recipAF.IsMultiplicative := by
  refine ⟨?_, ?_⟩
  · simp [recipAF]
  · intro m n hmn
    rcases eq_or_ne m 0 with rfl | hm
    · have hn1 : n = 1 := (Nat.coprime_zero_left n).mp hmn
      subst hn1
      simp [recipAF]
    rcases eq_or_ne n 0 with rfl | hn
    · have hm1 : m = 1 := (Nat.coprime_zero_right m).mp hmn
      subst hm1
      simp [recipAF]
    · rw [recipAF_apply, if_neg (by positivity : ¬ (m * n = 0)), recipAF_apply, if_neg hm,
        recipAF_apply, if_neg hn]
      push_cast
      exact mul_inv (m : ℝ) (n : ℝ)

/-- The standard sieve problem: the integers `0, …, N` with weight `1`, sifted by
the primes dividing a squarefree `M`, with `nu d = 1/d`. -/
noncomputable def stdSieve (N M : ℕ) (hM : Squarefree M) : BoundingSieve where
  support := Finset.range (N + 1)
  prodPrimes := M
  prodPrimes_squarefree := hM
  weights := fun _ => 1
  weights_nonneg := fun _ => zero_le_one
  totalMass := (N : ℝ) + 1
  nu := recipAF
  nu_mult := recipAF_isMultiplicative
  nu_pos_of_prime := by
    intro p hp hpM
    rw [recipAF_apply, if_neg hp.ne_zero]
    exact inv_pos.mpr (by exact_mod_cast hp.pos)
  nu_lt_one_of_prime := by
    intro p hp hpM
    rw [recipAF_apply, if_neg hp.ne_zero]
    rw [inv_lt_one_iff₀]
    right
    exact_mod_cast hp.one_lt


/-- The main term of the standard sieve is the Euler product ∏ (1 - 1/p). -/
theorem mainSum_moebius (N M : ℕ) (hM : Squarefree M) :
    (stdSieve N M hM).mainSum (fun d => (ArithmeticFunction.moebius d : ℝ))
      = ∏ p ∈ M.primeFactors, (1 - (p : ℝ)⁻¹) := by
  have h := ArithmeticFunction.IsMultiplicative.prodPrimeFactors_one_sub
    recipAF recipAF_isMultiplicative hM.ne_zero
  show ∑ d ∈ M.divisors, (ArithmeticFunction.moebius d : ℝ) * recipAF d
      = ∏ p ∈ M.primeFactors, (1 - (p : ℝ)⁻¹)
  rw [← h]
  refine Finset.prod_congr rfl ?_
  intro p hp
  rw [recipAF_apply, if_neg (Nat.prime_of_mem_primeFactors hp).ne_zero]


/-- The number of multiples of d in {0, …, N} is N / d + 1. -/
theorem card_multiples (N d : ℕ) (hd : 0 < d) :
    ((Finset.range (N + 1)).filter (fun n => d ∣ n)).card = N / d + 1 := by
  have himg : (Finset.range (N / d + 1)).image (fun k => d * k)
      = (Finset.range (N + 1)).filter (fun n => d ∣ n) := by
    ext n
    simp only [Finset.mem_image, Finset.mem_range, Finset.mem_filter]
    constructor
    · rintro ⟨k, hk, rfl⟩
      refine ⟨?_, dvd_mul_right d k⟩
      have h1 : d * k ≤ d * (N / d) := Nat.mul_le_mul_left d (by omega)
      have h2 : d * (N / d) ≤ N := by
        calc d * (N / d) = (N / d) * d := Nat.mul_comm d (N / d)
          _ ≤ N := Nat.div_mul_le_self N d
      omega
    · rintro ⟨hn, ⟨k, rfl⟩⟩
      have hk : d * k ≤ N := by omega
      have hkle : k ≤ N / d := by
        rw [Nat.le_div_iff_mul_le hd]
        calc k * d = d * k := Nat.mul_comm k d
          _ ≤ N := hk
      exact ⟨k, by omega, rfl⟩
  rw [← himg, Finset.card_image_of_injective]
  · simp
  · intro a b hab
    exact Nat.eq_of_mul_eq_mul_left hd hab



/-- The remainder of the standard sieve is at most one in absolute value. -/
theorem rem_abs_le_one (N d : ℕ) (hd : 0 < d) :
    |((N / d : ℕ) : ℝ) + 1 - ((N : ℝ) + 1) / (d : ℝ)| ≤ 1 := by
  have hd' : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hkey : (N : ℝ) + 1 ≤ (((N / d : ℕ) : ℝ) + 1) * (d : ℝ) := by
    have h := Nat.lt_mul_div_succ N hd
    have hnat : N + 1 ≤ d * (N / d + 1) := by omega
    have hcast : ((d * (N / d + 1) : ℕ) : ℝ)
        = (d : ℝ) * ((N / d : ℕ) : ℝ) + (d : ℝ) := by push_cast; ring
    have hle : ((N : ℝ) + 1) ≤ ((d * (N / d + 1) : ℕ) : ℝ) := by exact_mod_cast hnat
    rw [hcast] at hle
    nlinarith
  have h3 : ((N : ℝ) + 1) / (d : ℝ) ≤ ((N / d : ℕ) : ℝ) + 1 := by
    rw [div_le_iff₀ hd']
    exact hkey
  have h4 : ((N / d : ℕ) : ℝ) ≤ ((N : ℝ) + 1) / (d : ℝ) := by
    have h5 : ((N / d : ℕ) : ℝ) ≤ (N : ℝ) / (d : ℝ) := Nat.cast_div_le (m := N) (n := d)
    have h6 : (N : ℝ) / (d : ℝ) ≤ ((N : ℝ) + 1) / (d : ℝ) := by
      apply div_le_div_of_nonneg_right _ hd'.le
      linarith
    linarith
  rw [abs_le]
  constructor <;> linarith


/-- The multiplicity sum of the standard sieve counts the multiples of d. -/
theorem multSum_eq (N M : ℕ) (hM : Squarefree M) (d : ℕ) (hd : 0 < d) :
    (stdSieve N M hM).multSum d = ((N / d : ℕ) : ℝ) + 1 := by
  have h1 : (stdSieve N M hM).multSum d
      = ∑ n ∈ Finset.range (N + 1), (if d ∣ n then (1 : ℝ) else 0) := rfl
  rw [h1, Finset.sum_boole, card_multiples N d hd]
  push_cast
  ring

/-- The remainder of the standard sieve, computed explicitly. -/
theorem rem_eq (N M : ℕ) (hM : Squarefree M) (d : ℕ) (hd : 0 < d) :
    (stdSieve N M hM).rem d
      = ((N / d : ℕ) : ℝ) + 1 - ((N : ℝ) + 1) / (d : ℝ) := by
  rw [BoundingSieve.rem, multSum_eq N M hM d hd]
  have hnu : (stdSieve N M hM).nu d = (d : ℝ)⁻¹ := by
    simp [stdSieve, recipAF_apply, hd.ne']
  have htot : (stdSieve N M hM).totalMass = (N : ℝ) + 1 := rfl
  rw [hnu, htot, inv_mul_eq_div]

/-- The error term is at most the number of divisors of the sifted modulus. -/
theorem errSum_le (N M : ℕ) (hM : Squarefree M) :
    (stdSieve N M hM).errSum (fun d => (ArithmeticFunction.moebius d : ℝ))
      ≤ (M.divisors.card : ℝ) := by
  rw [BoundingSieve.errSum]
  have hterm : ∀ d ∈ M.divisors,
      |(ArithmeticFunction.moebius d : ℝ)| * |(stdSieve N M hM).rem d| ≤ 1 := by
    intro d hd
    have hdvd : d ∣ M := (Nat.mem_divisors.mp hd).1
    have hMpos : 0 < M := Nat.pos_of_ne_zero hM.ne_zero
    have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hdvd hMpos
    have hmu : |(ArithmeticFunction.moebius d : ℝ)| ≤ 1 := by
      have h := ArithmeticFunction.abs_moebius_le_one (n := d)
      have h' : ((|ArithmeticFunction.moebius d| : ℤ) : ℝ) ≤ ((1 : ℤ) : ℝ) := by
        exact_mod_cast h
      rwa [Int.cast_abs, Int.cast_one] at h'
    have hrem : |(stdSieve N M hM).rem d| ≤ 1 := by
      rw [rem_eq N M hM d hdpos]
      exact rem_abs_le_one N d hdpos
    calc |(ArithmeticFunction.moebius d : ℝ)| * |(stdSieve N M hM).rem d|
        ≤ 1 * 1 := mul_le_mul hmu hrem (abs_nonneg _) zero_le_one
      _ = 1 := by norm_num
  calc ∑ d ∈ M.divisors, |(ArithmeticFunction.moebius d : ℝ)| * |(stdSieve N M hM).rem d|
      ≤ ∑ _d ∈ M.divisors, (1 : ℝ) := Finset.sum_le_sum hterm
    _ = (M.divisors.card : ℝ) := by simp


/-- **Fundamental lemma of the sieve** (Möbius form): the number of integers

 ≤ N coprime to a squarefree M is at most the Euler product plus the
divisor-count error term. -/
theorem fundamental_lemma (N M : ℕ) (hM : Squarefree M) :
    ((Finset.range (N + 1)).filter (fun n => Nat.Coprime n M)).card
      ≤ (N + 1) * ∏ p ∈ M.primeFactors, (1 - (p : ℝ)⁻¹) + M.divisors.card := by
  have h := BoundingSieve.siftedSum_le_mainSum_errSum_of_upperMoebius
    (s := stdSieve N M hM) (fun d => (ArithmeticFunction.moebius d : ℝ)) isUpperMoebius_moebius
  rw [mainSum_moebius N M hM] at h
  have hs : (stdSieve N M hM).siftedSum
      = (((Finset.range (N + 1)).filter (fun n => Nat.Coprime n M)).card : ℝ) := by
    have h1 : (stdSieve N M hM).siftedSum
        = ∑ n ∈ Finset.range (N + 1), (if Nat.Coprime M n then (1 : ℝ) else 0) := rfl
    have hset : (Finset.range (N + 1)).filter (fun n => Nat.Coprime M n)
        = (Finset.range (N + 1)).filter (fun n => Nat.Coprime n M) := by
      ext n
      simp [Nat.coprime_comm]
    rw [h1, Finset.sum_boole, hset]
  rw [hs] at h
  have htot : (stdSieve N M hM).totalMass = (N : ℝ) + 1 := rfl
  rw [htot] at h
  have he : (stdSieve N M hM).errSum (fun d => (ArithmeticFunction.moebius d : ℝ))
      ≤ (M.divisors.card : ℝ) := errSum_le N M hM
  have hbound : (((Finset.range (N + 1)).filter (fun n => Nat.Coprime n M)).card : ℝ)
      ≤ ((N : ℝ) + 1) * ∏ p ∈ M.primeFactors, (1 - (p : ℝ)⁻¹) + (M.divisors.card : ℝ) := by
    calc (((Finset.range (N + 1)).filter (fun n => Nat.Coprime n M)).card : ℝ)
        ≤ ((N : ℝ) + 1) * ∏ p ∈ M.primeFactors, (1 - (p : ℝ)⁻¹)
            + (stdSieve N M hM).errSum (fun d => (ArithmeticFunction.moebius d : ℝ)) := h
      _ ≤ ((N : ℝ) + 1) * ∏ p ∈ M.primeFactors, (1 - (p : ℝ)⁻¹) + (M.divisors.card : ℝ) := by
          linarith
  exact hbound


/-- [a, b] as a difference of two initial segments. -/
theorem Icc_eq_range_sdiff (a b : ℕ) :
    Finset.Icc a b = Finset.range (b + 1) \ Finset.range a := by
  ext n
  simp only [Finset.mem_Icc, Finset.mem_range, Finset.mem_sdiff]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by omega, by omega⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by omega, by omega⟩

/-- The number of multiples of d in [a, b] (with 1 ≤ a). -/
theorem card_multiples_Icc (a b d : ℕ) (hd : 0 < d) (ha : 1 ≤ a) :
    ((Finset.Icc a b).filter (fun n => d ∣ n)).card = b / d - (a - 1) / d := by
  have himg : (Finset.Ioc ((a - 1) / d) (b / d)).image (fun k => d * k)
      = (Finset.Icc a b).filter (fun n => d ∣ n) := by
    ext n
    simp only [Finset.mem_image, Finset.mem_Ioc, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨k, ⟨hk1, hk2⟩, rfl⟩
      have h1 : a ≤ d * k := by
        have h : a - 1 < k * d := (Nat.div_lt_iff_lt_mul (k := d) (x := a - 1) (y := k) hd).mp hk1
        have h' : a - 1 < d * k := by
          calc a - 1 < k * d := h
            _ = d * k := Nat.mul_comm k d
        omega
      have h2 : d * k ≤ b := by
        have h : k * d ≤ b := (Nat.le_div_iff_mul_le (k := d) (x := k) (y := b) hd).mp hk2
        calc d * k = k * d := Nat.mul_comm d k
          _ ≤ b := h
      exact ⟨⟨h1, h2⟩, dvd_mul_right d k⟩
    · rintro ⟨⟨h1, h2⟩, ⟨k, rfl⟩⟩
      have hk1 : (a - 1) / d < k := by
        rw [Nat.div_lt_iff_lt_mul hd]
        calc a - 1 < d * k := by omega
          _ = k * d := Nat.mul_comm d k
      have hk2 : k ≤ b / d := by
        rw [Nat.le_div_iff_mul_le hd]
        calc k * d = d * k := Nat.mul_comm k d
          _ ≤ b := h2
      exact ⟨k, ⟨hk1, hk2⟩, rfl⟩
  rw [← himg, Finset.card_image_of_injective, Nat.card_Ioc]
  intro x y hxy
  exact Nat.eq_of_mul_eq_mul_left hd hxy

/-- The standard sieve problem on the interval [a, b]. -/
noncomputable def stdSieveIcc (a b M : ℕ) (hM : Squarefree M) : BoundingSieve where
  support := Finset.Icc a b
  prodPrimes := M
  prodPrimes_squarefree := hM
  weights := fun _ => 1
  weights_nonneg := fun _ => zero_le_one
  totalMass := ((b - a : ℕ) : ℝ) + 1
  nu := recipAF
  nu_mult := recipAF_isMultiplicative
  nu_pos_of_prime := by
    intro p hp hpM
    rw [recipAF_apply, if_neg hp.ne_zero]
    exact inv_pos.mpr (by exact_mod_cast hp.pos)
  nu_lt_one_of_prime := by
    intro p hp hpM
    rw [recipAF_apply, if_neg hp.ne_zero]
    rw [inv_lt_one_iff₀]
    right
    exact_mod_cast hp.one_lt

/-- The multiplicity sum of the interval sieve counts multiples in [a, b]. -/
theorem multSum_Icc_eq (a b M : ℕ) (hM : Squarefree M) (ha : 1 ≤ a)
    (d : ℕ) (hd : 0 < d) :
    (stdSieveIcc a b M hM).multSum d = ((b / d - (a - 1) / d : ℕ) : ℝ) := by
  have h1 : (stdSieveIcc a b M hM).multSum d
      = ∑ n ∈ Finset.Icc a b, (if d ∣ n then (1 : ℝ) else 0) := rfl
  rw [h1, Finset.sum_boole, card_multiples_Icc a b d hd ha]

/-- The `k`-dimensional sieve density `d ↦ k^{ω(d)} / d` (with `0 ↦ 0`). -/
noncomputable def recipPowAF (k : ℕ) : ArithmeticFunction ℝ where
  toFun d := if d = 0 then 0 else (k : ℝ) ^ d.primeFactors.card / (d : ℝ)
  map_zero' := by simp

@[simp] theorem recipPowAF_apply (k d : ℕ) :
    recipPowAF k d = if d = 0 then 0 else (k : ℝ) ^ d.primeFactors.card / (d : ℝ) := rfl

theorem recipPowAF_isMultiplicative (k : ℕ) : (recipPowAF k).IsMultiplicative := by
  refine ⟨?_, ?_⟩
  · simp [recipPowAF]
  · intro m n hmn
    rcases eq_or_ne m 0 with rfl | hm
    · have hn1 : n = 1 := (Nat.coprime_zero_left n).mp hmn
      subst hn1
      simp [recipPowAF]
    rcases eq_or_ne n 0 with rfl | hn
    · have hm1 : m = 1 := (Nat.coprime_zero_right m).mp hmn
      subst hm1
      simp [recipPowAF]
    · have hmn0 : m * n ≠ 0 := Nat.mul_ne_zero hm hn
      rw [recipPowAF_apply, if_neg hmn0, recipPowAF_apply, if_neg hm,
        recipPowAF_apply, if_neg hn]
      have hω : (m * n).primeFactors.card
          = m.primeFactors.card + n.primeFactors.card := by
        rw [Nat.Coprime.primeFactors_mul hmn,
          Finset.card_union_of_disjoint (Nat.Coprime.disjoint_primeFactors hmn)]
      rw [hω, pow_add]
      push_cast
      field_simp

/-- The `k`-dimensional standard sieve problem.

`hk` (`k < p` for every sifted prime) is exactly the condition that makes the
density `k/p` lie strictly between `0` and `1`; for `k = 2` it forces the
modulus to be odd, which is the parity obstruction familiar from prime-pair
problems. -/
noncomputable def stdSieveK (k N M : ℕ) (hk0 : 0 < k) (hM : Squarefree M)
    (hk : ∀ p ∈ M.primeFactors, k < p) : BoundingSieve where
  support := Finset.range (N + 1)
  prodPrimes := M
  prodPrimes_squarefree := hM
  weights := fun _ => 1
  weights_nonneg := fun _ => zero_le_one
  totalMass := (N : ℝ) + 1
  nu := recipPowAF k
  nu_mult := recipPowAF_isMultiplicative k
  nu_pos_of_prime := by
    intro p hp hpM
    have hp0 : p ≠ 0 := hp.ne_zero
    rw [recipPowAF_apply, if_neg hp0]
    have hcard : p.primeFactors.card = 1 := by
      rw [Nat.Prime.primeFactors hp]
      simp
    rw [hcard, pow_one]
    positivity
  nu_lt_one_of_prime := by
    intro p hp hpM
    have hp0 : p ≠ 0 := hp.ne_zero
    rw [recipPowAF_apply, if_neg hp0]
    have hcard : p.primeFactors.card = 1 := by
      rw [Nat.Prime.primeFactors hp]
      simp
    rw [hcard, pow_one]
    rw [div_lt_one (by exact_mod_cast hp.pos)]
    exact_mod_cast hk p (Nat.mem_primeFactors.mpr ⟨hp, hpM, hM.ne_zero⟩)

/-- The main term of the `k`-dimensional sieve is `∏ (1 - k/p)`. -/
theorem mainSum_moebius_K (k N M : ℕ) (hk0 : 0 < k) (hM : Squarefree M)
    (hk : ∀ p ∈ M.primeFactors, k < p) :
    (stdSieveK k N M hk0 hM hk).mainSum (fun d => (ArithmeticFunction.moebius d : ℝ))
      = ∏ p ∈ M.primeFactors, (1 - (k : ℝ) / (p : ℝ)) := by
  have h := ArithmeticFunction.IsMultiplicative.prodPrimeFactors_one_sub
    (recipPowAF k) (recipPowAF_isMultiplicative k) hM.ne_zero
  show ∑ d ∈ M.divisors, (ArithmeticFunction.moebius d : ℝ) * recipPowAF k d
      = ∏ p ∈ M.primeFactors, (1 - (k : ℝ) / (p : ℝ))
  rw [← h]
  refine Finset.prod_congr rfl ?_
  intro p hp
  have hp0 : p ≠ 0 := (Nat.prime_of_mem_primeFactors hp).ne_zero
  rw [recipPowAF_apply, if_neg hp0]
  have hcard : p.primeFactors.card = 1 := by
    rw [Nat.Prime.primeFactors (Nat.prime_of_mem_primeFactors hp)]
    simp
  rw [hcard, pow_one]

/-- The remainder of the interval sieve is at most two in absolute value. -/
theorem rem_abs_le_two_Icc (a b M : ℕ) (hM : Squarefree M) (ha : 1 ≤ a) (hab : a ≤ b)
    (d : ℕ) (hd : 0 < d) :
    |(stdSieveIcc a b M hM).rem d| ≤ 2 := by
  have hd' : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  rw [BoundingSieve.rem, multSum_Icc_eq a b M hM ha d hd]
  have hnu : (stdSieveIcc a b M hM).nu d = (d : ℝ)⁻¹ := by
    simp [stdSieveIcc, recipAF_apply, hd.ne']
  have htot : (stdSieveIcc a b M hM).totalMass = ((b - a : ℕ) : ℝ) + 1 := rfl
  rw [hnu, htot, inv_mul_eq_div]
  set B : ℕ := b / d with hB
  set A : ℕ := (a - 1) / d with hA
  -- ℕ facts about the two floors
  have hB1 : B * d ≤ b := Nat.div_mul_le_self b d
  have hB2 : b < d * (B + 1) := by
    have := Nat.lt_mul_div_succ b hd
    simpa [hB, mul_comm] using this
  have hA1 : A * d ≤ a - 1 := Nat.div_mul_le_self (a - 1) d
  have hA2 : a - 1 < d * (A + 1) := by
    have := Nat.lt_mul_div_succ (a - 1) hd
    simpa [hA, mul_comm] using this
  have hA_le_B : A ≤ B := by
    apply Nat.div_le_div_right
    omega
  -- cast them to ℝ
  have hB1' : (B : ℝ) * (d : ℝ) ≤ (b : ℝ) := by exact_mod_cast hB1
  have hB2' : (b : ℝ) < (d : ℝ) * ((B : ℝ) + 1) := by exact_mod_cast hB2
  have hA1' : (A : ℝ) * (d : ℝ) ≤ ((a - 1 : ℕ) : ℝ) := by exact_mod_cast hA1
  have hA2' : ((a - 1 : ℕ) : ℝ) < (d : ℝ) * ((A : ℝ) + 1) := by exact_mod_cast hA2
  have hBt : (B : ℝ) - (A : ℝ) = ((B - A : ℕ) : ℝ) := by
    push_cast [hA_le_B]
    ring
  have hL : ((b - (a - 1) : ℕ) : ℝ) = ((b - a : ℕ) : ℝ) + 1 := by
    have : b - a + 1 = b - (a - 1) := by omega
    rw [← this]
    push_cast
    ring
  -- two-sided bound on `(B - A) * d`
  have hup : ((B : ℝ) - (A : ℝ)) * (d : ℝ) ≤ ((b - a : ℕ) : ℝ) + 1 + (d : ℝ) := by
    have h1 : (B : ℝ) * (d : ℝ) - (A : ℝ) * (d : ℝ) ≤ ((b - a : ℕ) : ℝ) + 1 + (d : ℝ) := by
      have h2 : (A : ℝ) * (d : ℝ) > ((a - 1 : ℕ) : ℝ) - (d : ℝ) := by linarith
      have h3 : ((b : ℝ)) - ((a - 1 : ℕ) : ℝ) = ((b - a : ℕ) : ℝ) + 1 := by
        have h1 : a - 1 ≤ b := by omega
        rw [← Nat.cast_sub h1]
        congr 1
      linarith
    calc ((B : ℝ) - (A : ℝ)) * (d : ℝ)
        = (B : ℝ) * (d : ℝ) - (A : ℝ) * (d : ℝ) := by ring
      _ ≤ _ := h1
  have hlow : ((b - a : ℕ) : ℝ) + 1 - (d : ℝ) < ((B : ℝ) - (A : ℝ)) * (d : ℝ) := by
    have h2 : (B : ℝ) * (d : ℝ) > (b : ℝ) - (d : ℝ) := by linarith
    have h3 : ((b : ℝ)) - ((a - 1 : ℕ) : ℝ) = ((b - a : ℕ) : ℝ) + 1 := by
      have h1 : a - 1 ≤ b := by omega
      rw [← Nat.cast_sub h1]
      congr 1
    have h4 : (A : ℝ) * (d : ℝ) ≤ ((a - 1 : ℕ) : ℝ) := hA1'
    calc ((B : ℝ) - (A : ℝ)) * (d : ℝ)
        = (B : ℝ) * (d : ℝ) - (A : ℝ) * (d : ℝ) := by ring
      _ > ((b : ℝ) - (d : ℝ)) - ((a - 1 : ℕ) : ℝ) := by linarith
      _ = ((b - a : ℕ) : ℝ) + 1 - (d : ℝ) := by linarith [h3]
  have hmain : |((B : ℝ) - (A : ℝ)) - (((b - a : ℕ) : ℝ) + 1) / (d : ℝ)| ≤ 2 := by
    have hX : ((b - a : ℕ) : ℝ) + 1 - (d : ℝ) < ((B : ℝ) - (A : ℝ)) * (d : ℝ) := hlow
    have hY : ((B : ℝ) - (A : ℝ)) * (d : ℝ) ≤ ((b - a : ℕ) : ℝ) + 1 + (d : ℝ) := hup
    rw [abs_le]
    constructor
    · have h1 : ((b - a : ℕ) : ℝ) + 1 - (d : ℝ) < ((B : ℝ) - (A : ℝ)) * (d : ℝ) := hlow
      have h2 : ((((b - a : ℕ) : ℝ) + 1) - (d : ℝ)) / (d : ℝ)
          < ((B : ℝ) - (A : ℝ)) := by
        rw [div_lt_iff₀ hd']
        linarith
      have h3 : ((((b - a : ℕ) : ℝ) + 1) / (d : ℝ)) - 1
          < ((B : ℝ) - (A : ℝ)) := by
        have : ((((b - a : ℕ) : ℝ) + 1) - (d : ℝ)) / (d : ℝ)
            = ((((b - a : ℕ) : ℝ) + 1) / (d : ℝ)) - 1 := by
          field_simp
        rwa [this] at h2
      linarith
    · have h2 : ((B : ℝ) - (A : ℝ)) * (d : ℝ) ≤ ((((b - a : ℕ) : ℝ) + 1) + (d : ℝ)) := hY
      have h3 : ((B : ℝ) - (A : ℝ)) ≤ ((((b - a : ℕ) : ℝ) + 1) + (d : ℝ)) / (d : ℝ) := by
        rw [le_div_iff₀ hd']
        linarith
      have h4 : ((((b - a : ℕ) : ℝ) + 1) + (d : ℝ)) / (d : ℝ)
          = (((b - a : ℕ) : ℝ) + 1) / (d : ℝ) + 1 := by
        field_simp
      linarith
  rwa [hBt] at hmain

/-- The main term of the interval sieve is the same Euler product. -/
theorem mainSum_moebius_Icc (a b M : ℕ) (hM : Squarefree M) (ha : 1 ≤ a) (hab : a ≤ b) :
    (stdSieveIcc a b M hM).mainSum (fun d => (ArithmeticFunction.moebius d : ℝ))
      = ∏ p ∈ M.primeFactors, (1 - (p : ℝ)⁻¹) := by
  have h := ArithmeticFunction.IsMultiplicative.prodPrimeFactors_one_sub
    recipAF recipAF_isMultiplicative hM.ne_zero
  show ∑ d ∈ M.divisors, (ArithmeticFunction.moebius d : ℝ) * recipAF d
      = ∏ p ∈ M.primeFactors, (1 - (p : ℝ)⁻¹)
  rw [← h]
  refine Finset.prod_congr rfl ?_
  intro p hp
  rw [recipAF_apply, if_neg (Nat.prime_of_mem_primeFactors hp).ne_zero]

/-- The error term of the interval sieve is at most twice the divisor count. -/
theorem errSum_le_Icc (a b M : ℕ) (hM : Squarefree M) (ha : 1 ≤ a) (hab : a ≤ b) :
    (stdSieveIcc a b M hM).errSum (fun d => (ArithmeticFunction.moebius d : ℝ))
      ≤ 2 * (M.divisors.card : ℝ) := by
  rw [BoundingSieve.errSum]
  have hterm : ∀ d ∈ M.divisors,
      |(ArithmeticFunction.moebius d : ℝ)| * |(stdSieveIcc a b M hM).rem d| ≤ 2 := by
    intro d hd
    have hdvd : d ∣ M := (Nat.mem_divisors.mp hd).1
    have hMpos : 0 < M := Nat.pos_of_ne_zero hM.ne_zero
    have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hdvd hMpos
    have hmu : |(ArithmeticFunction.moebius d : ℝ)| ≤ 1 := by
      have h := ArithmeticFunction.abs_moebius_le_one (n := d)
      have h' : ((|ArithmeticFunction.moebius d| : ℤ) : ℝ) ≤ ((1 : ℤ) : ℝ) := by
        exact_mod_cast h
      rwa [Int.cast_abs, Int.cast_one] at h'
    have hrem : |(stdSieveIcc a b M hM).rem d| ≤ 2 :=
      rem_abs_le_two_Icc a b M hM ha hab d hdpos
    calc |(ArithmeticFunction.moebius d : ℝ)| * |(stdSieveIcc a b M hM).rem d|
        ≤ 1 * 2 := mul_le_mul hmu hrem (abs_nonneg _) zero_le_one
      _ = 2 := by norm_num
  calc ∑ d ∈ M.divisors, |(ArithmeticFunction.moebius d : ℝ)| * |(stdSieveIcc a b M hM).rem d|
      ≤ ∑ _d ∈ M.divisors, (2 : ℝ) := Finset.sum_le_sum hterm
    _ = 2 * (M.divisors.card : ℝ) := by
        simp [Finset.sum_const, mul_comm, mul_left_comm]

/-- **Fundamental lemma on an interval**: the number of integers `n ∈ [a, b]`
coprime to a squarefree `M` is at most the Euler product plus twice the divisor
count. -/
theorem fundamental_lemma_Icc (a b M : ℕ) (hM : Squarefree M) (ha : 1 ≤ a) (hab : a ≤ b) :
    ((Finset.Icc a b).filter (fun n => Nat.Coprime n M)).card
      ≤ ((b - a : ℕ) + 1) * ∏ p ∈ M.primeFactors, (1 - (p : ℝ)⁻¹)
        + 2 * M.divisors.card := by
  have h := BoundingSieve.siftedSum_le_mainSum_errSum_of_upperMoebius
    (s := stdSieveIcc a b M hM) (fun d => (ArithmeticFunction.moebius d : ℝ))
    isUpperMoebius_moebius
  rw [mainSum_moebius_Icc a b M hM ha hab] at h
  have hs : (stdSieveIcc a b M hM).siftedSum
      = (((Finset.Icc a b).filter (fun n => Nat.Coprime n M)).card : ℝ) := by
    have h1 : (stdSieveIcc a b M hM).siftedSum
        = ∑ n ∈ Finset.Icc a b, (if Nat.Coprime M n then (1 : ℝ) else 0) := rfl
    have hset : (Finset.Icc a b).filter (fun n => Nat.Coprime M n)
        = (Finset.Icc a b).filter (fun n => Nat.Coprime n M) := by
      ext n
      simp [Nat.coprime_comm]
    rw [h1, Finset.sum_boole, hset]
  rw [hs] at h
  have htot : (stdSieveIcc a b M hM).totalMass = ((b - a : ℕ) : ℝ) + 1 := rfl
  rw [htot] at h
  have he : (stdSieveIcc a b M hM).errSum (fun d => (ArithmeticFunction.moebius d : ℝ))
      ≤ 2 * (M.divisors.card : ℝ) := errSum_le_Icc a b M hM ha hab
  have hbound : (((Finset.Icc a b).filter (fun n => Nat.Coprime n M)).card : ℝ)
      ≤ (((b - a : ℕ) : ℝ) + 1) * ∏ p ∈ M.primeFactors, (1 - (p : ℝ)⁻¹)
        + 2 * (M.divisors.card : ℝ) := by
    calc (((Finset.Icc a b).filter (fun n => Nat.Coprime n M)).card : ℝ)
        ≤ (((b - a : ℕ) : ℝ) + 1) * ∏ p ∈ M.primeFactors, (1 - (p : ℝ)⁻¹)
            + (stdSieveIcc a b M hM).errSum (fun d => (ArithmeticFunction.moebius d : ℝ)) := h
      _ ≤ (((b - a : ℕ) : ℝ) + 1) * ∏ p ∈ M.primeFactors, (1 - (p : ℝ)⁻¹)
            + 2 * (M.divisors.card : ℝ) := by linarith
  exact hbound

/-- The `k`-dimensional standard sieve on the interval `[a, b]`. -/
noncomputable def stdSieveKIcc (k a b M : ℕ) (hk0 : 0 < k) (hM : Squarefree M)
    (hk : ∀ p ∈ M.primeFactors, k < p) : BoundingSieve where
  support := Finset.Icc a b
  prodPrimes := M
  prodPrimes_squarefree := hM
  weights := fun _ => 1
  weights_nonneg := fun _ => zero_le_one
  totalMass := ((b - a : ℕ) : ℝ) + 1
  nu := recipPowAF k
  nu_mult := recipPowAF_isMultiplicative k
  nu_pos_of_prime := by
    intro p hp hpM
    have hp0 : p ≠ 0 := hp.ne_zero
    rw [recipPowAF_apply, if_neg hp0]
    have hcard : p.primeFactors.card = 1 := by
      rw [Nat.Prime.primeFactors hp]
      simp
    rw [hcard, pow_one]
    positivity
  nu_lt_one_of_prime := by
    intro p hp hpM
    have hp0 : p ≠ 0 := hp.ne_zero
    rw [recipPowAF_apply, if_neg hp0]
    have hcard : p.primeFactors.card = 1 := by
      rw [Nat.Prime.primeFactors hp]
      simp
    rw [hcard, pow_one]
    rw [div_lt_one (by exact_mod_cast hp.pos)]
    exact_mod_cast hk p (Nat.mem_primeFactors.mpr ⟨hp, hpM, hM.ne_zero⟩)

/-- The main term of the `k`-dimensional interval sieve. -/
theorem mainSum_moebius_KIcc (k a b M : ℕ) (hk0 : 0 < k) (hM : Squarefree M)
    (hk : ∀ p ∈ M.primeFactors, k < p) (ha : 1 ≤ a) (hab : a ≤ b) :
    (stdSieveKIcc k a b M hk0 hM hk).mainSum
        (fun d => (ArithmeticFunction.moebius d : ℝ))
      = ∏ p ∈ M.primeFactors, (1 - (k : ℝ) / (p : ℝ)) := by
  have h := ArithmeticFunction.IsMultiplicative.prodPrimeFactors_one_sub
    (recipPowAF k) (recipPowAF_isMultiplicative k) hM.ne_zero
  show ∑ d ∈ M.divisors, (ArithmeticFunction.moebius d : ℝ) * recipPowAF k d
      = ∏ p ∈ M.primeFactors, (1 - (k : ℝ) / (p : ℝ))
  rw [← h]
  refine Finset.prod_congr rfl ?_
  intro p hp
  have hp0 : p ≠ 0 := (Nat.prime_of_mem_primeFactors hp).ne_zero
  rw [recipPowAF_apply, if_neg hp0]
  have hcard : p.primeFactors.card = 1 := by
    rw [Nat.Prime.primeFactors (Nat.prime_of_mem_primeFactors hp)]
    simp
  rw [hcard, pow_one]

/-- The Selberg upper-bound sieve with arbitrary weights for the k-dimensional
prefix problem: any weight family w with w 1 = 1 yields an upper bound in
terms of the diagonalised main term and the error term. -/
theorem selberg_bound_K (k N M : ℕ) (hk0 : 0 < k) (hM : Squarefree M)
    (hk : ∀ p ∈ M.primeFactors, k < p) (w : ℕ → ℝ) (hw : w 1 = 1) :
    (stdSieveK k N M hk0 hM hk).siftedSum
      ≤ (stdSieveK k N M hk0 hM hk).totalMass
          * (stdSieveK k N M hk0 hM hk).mainSum (BoundingSieve.lambdaSquared w)
        + (stdSieveK k N M hk0 hM hk).errSum (BoundingSieve.lambdaSquared w) :=
  BoundingSieve.siftedSum_le_mainSum_errSum_of_upperMoebius _
    (BoundingSieve.upperMoebius_lambdaSquared w hw)

/-- The diagonalised Selberg main term for the k-dimensional prefix problem. -/
theorem selberg_mainSum_K (k N M : ℕ) (hk0 : 0 < k) (hM : Squarefree M)
    (hk : ∀ p ∈ M.primeFactors, k < p) (w : ℕ → ℝ) :
    (stdSieveK k N M hk0 hM hk).mainSum (BoundingSieve.lambdaSquared w)
      = ∑ l ∈ M.divisors, ((stdSieveK k N M hk0 hM hk).selbergTerms l)⁻¹
          * (∑ d ∈ M.divisors,
              if l ∣ d then (stdSieveK k N M hk0 hM hk).nu d * w d else 0) ^ 2 :=
  BoundingSieve.mainSum_lambdaSquared_eq_sum_mul_sum_sq w

/-- `φ` is multiplicative over a product of prime powers with distinct primes. -/
theorem totient_prod_pow (s : Finset ℕ) (e : ℕ → ℕ) (hs : ∀ p ∈ s, Nat.Prime p) :
    Nat.totient (∏ p ∈ s, p ^ e p) = ∏ p ∈ s, Nat.totient (p ^ e p) := by
  induction s using Finset.induction with
  | empty => simp
  | insert p s hp ih =>
    rw [Finset.prod_insert hp, Finset.prod_insert hp]
    have hps : Nat.Prime p := hs p (Finset.mem_insert_self p s)
    have hs' : ∀ q ∈ s, Nat.Prime q := fun q hq => hs q (Finset.mem_insert_of_mem hq)
    have hcop : (p ^ e p).Coprime (∏ q ∈ s, q ^ e q) := by
      refine Nat.Coprime.prod_right (fun q hq => ?_)
      have hq' : Nat.Prime q := hs' q hq
      have hne : p ≠ q := by
        intro h
        subst h
        exact hp hq
      have hc : p.Coprime q := by
        rw [Nat.Prime.coprime_iff_not_dvd hps]
        intro hd
        have hd' : q = p :=
          (Nat.Prime.dvd_iff_eq hq' (by have h2 := hps.two_le; omega : p ≠ 1)).mp hd
        exact hne hd'.symm
      exact Nat.Coprime.pow (e p) (e q) hc
    rw [Nat.totient_mul hcop, ih hs']

/-- **Euler product for the totient**, integer form:
`φ(l) * ∏_{p | l} p = l * ∏_{p | l} (p - 1)`. -/
theorem totient_mul_prod (l : ℕ) (hl : l ≠ 0) :
    Nat.totient l * ∏ p ∈ l.primeFactors, p
      = l * ∏ p ∈ l.primeFactors, (p - 1) := by
  classical
  have hprimes : ∀ p ∈ l.primeFactors, Nat.Prime p :=
    fun p hp => Nat.prime_of_mem_primeFactors hp
  have hφ := totient_prod_pow l.primeFactors (fun p => l.factorization p) hprimes
  have hfac := Nat.prod_primeFactors_pow_factorization hl
  have hstep : ∀ p ∈ l.primeFactors,
      Nat.totient (p ^ l.factorization p) * p = p ^ l.factorization p * (p - 1) := by
    intro p hp
    have hpp : Nat.Prime p := hprimes p hp
    have hdvd : p ∣ l := Nat.dvd_of_mem_primeFactors hp
    have he : 1 ≤ l.factorization p :=
      (Nat.Prime.dvd_iff_one_le_factorization hpp hl).mp hdvd
    obtain ⟨e, heq⟩ : ∃ e, l.factorization p = e + 1 := ⟨l.factorization p - 1, by omega⟩
    rw [heq, Nat.totient_prime_pow_succ hpp e]
    rw [pow_succ]
    ring
  have ht : Nat.totient l
      = ∏ p ∈ l.primeFactors, Nat.totient (p ^ l.factorization p) := by
    conv_lhs => rw [hfac]
    exact hφ
  calc Nat.totient l * ∏ p ∈ l.primeFactors, p
      = (∏ p ∈ l.primeFactors, Nat.totient (p ^ l.factorization p))
          * ∏ p ∈ l.primeFactors, p := by rw [ht]
    _ = ∏ p ∈ l.primeFactors,
          (Nat.totient (p ^ l.factorization p) * p) := by
        rw [Finset.prod_mul_distrib]
    _ = ∏ p ∈ l.primeFactors, (p ^ l.factorization p * (p - 1)) :=
        Finset.prod_congr rfl (fun p hp => hstep p hp)
    _ = (∏ p ∈ l.primeFactors, p ^ l.factorization p)
          * ∏ p ∈ l.primeFactors, (p - 1) := by
        rw [Finset.prod_mul_distrib]
    _ = l * ∏ p ∈ l.primeFactors, (p - 1) := by rw [← hfac]

/-- **Euler product for the totient**, real form: `∏_{p | l} (1 - 1/p) = φ(l)/l`. -/
theorem prod_one_sub_inv_eq_totient_div (l : ℕ) (hl : l ≠ 0) :
    ∏ p ∈ l.primeFactors, (1 - (p : ℝ)⁻¹) = (Nat.totient l : ℝ) / (l : ℝ) := by
  classical
  have hprimes : ∀ p ∈ l.primeFactors, Nat.Prime p :=
    fun p hp => Nat.prime_of_mem_primeFactors hp
  have h := totient_mul_prod l hl
  have h' : (Nat.totient l : ℝ) * ∏ p ∈ l.primeFactors, (p : ℝ)
      = (l : ℝ) * ∏ p ∈ l.primeFactors, ((p : ℝ) - 1) := by
    have hcast : ((Nat.totient l * ∏ p ∈ l.primeFactors, p : ℕ) : ℝ)
        = (Nat.totient l : ℝ) * ∏ p ∈ l.primeFactors, (p : ℝ) := by
      push_cast
      ring
    have hcast2 : ((l * ∏ p ∈ l.primeFactors, (p - 1) : ℕ) : ℝ)
        = (l : ℝ) * ∏ p ∈ l.primeFactors, ((p : ℝ) - 1) := by
      rw [Nat.cast_mul, Nat.cast_prod]
      congr 1
      refine Finset.prod_congr rfl ?_
      intro p hp
      have hp1 : 1 ≤ p := (hprimes p hp).one_lt.le
      push_cast [hp1]
      ring
    rw [← hcast, ← hcast2, h]
  have hlR : (l : ℝ) ≠ 0 := by exact_mod_cast hl
  have hprod : (∏ p ∈ l.primeFactors, (p : ℝ)) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr (fun p hp => ?_)
    have hpp : Nat.Prime p := hprimes p hp
    exact_mod_cast hpp.ne_zero
  have h2 : (Nat.totient l : ℝ) / (l : ℝ)
      = (∏ p ∈ l.primeFactors, ((p : ℝ) - 1)) / (∏ p ∈ l.primeFactors, (p : ℝ)) := by
    rw [div_eq_div_iff hlR hprod]
    linarith [h']
  rw [h2, ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl ?_
  intro p hp
  have hp0 : (p : ℝ) ≠ 0 := by
    have hpp : Nat.Prime p := hprimes p hp
    exact_mod_cast hpp.ne_zero
  field_simp

/-- The Selberg terms of the standard sieve are the reciprocal totients:
\s.selbergTerms l = 1/φ(l)\. -/
theorem selbergTerms_eq_inv_totient (N M : ℕ) (hM : Squarefree M) (l : ℕ) (hl : l ≠ 0) :
    (stdSieve N M hM).selbergTerms l = (Nat.totient l : ℝ)⁻¹ := by
  rw [BoundingSieve.selbergTerms_apply]
  change recipAF l * ∏ p ∈ l.primeFactors, (1 - recipAF p)⁻¹ = (Nat.totient l : ℝ)⁻¹
  have hnu : recipAF l = (l : ℝ)⁻¹ := by rw [recipAF_apply, if_neg hl]
  have hbase : ∏ p ∈ l.primeFactors, (1 - recipAF p) = (Nat.totient l : ℝ) / (l : ℝ) := by
    rw [← prod_one_sub_inv_eq_totient_div l hl]
    refine Finset.prod_congr rfl ?_
    intro p hp
    have hpp : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
    rw [recipAF_apply, if_neg hpp.ne_zero]
  have hprod : ∏ p ∈ l.primeFactors, (1 - recipAF p)⁻¹
      = ((Nat.totient l : ℝ) / (l : ℝ))⁻¹ := by
    rw [Finset.prod_inv_distrib, hbase]
  rw [hnu, hprod]
  have hφpos : (0 : ℝ) < (Nat.totient l : ℝ) := by
    have := Nat.totient_pos.mpr (Nat.pos_of_ne_zero hl)
    exact_mod_cast this
  have hlR : (l : ℝ) ≠ 0 := by exact_mod_cast hl
  field_simp

/-- The Selberg main term in its classical form: the diagonalised main term of
the standard sieve, with the Selberg terms evaluated as reciprocal totients. -/
theorem selberg_mainSum_explicit (N M : ℕ) (hM : Squarefree M) (w : ℕ → ℝ) :
    (stdSieve N M hM).mainSum (BoundingSieve.lambdaSquared w)
      = ∑ l ∈ M.divisors, (Nat.totient l : ℝ)
          * (∑ d ∈ M.divisors,
              if l ∣ d then (stdSieve N M hM).nu d * w d else 0) ^ 2 := by
  rw [BoundingSieve.mainSum_lambdaSquared_eq_sum_mul_sum_sq]
  refine Finset.sum_congr rfl ?_
  intro l hl
  have hdvd : l ∣ M := (Nat.mem_divisors.mp hl).1
  have hl0 : l ≠ 0 := (Nat.pos_of_dvd_of_pos hdvd (Nat.pos_of_ne_zero hM.ne_zero)).ne'
  rw [selbergTerms_eq_inv_totient N M hM l hl0, inv_inv]
  simp only [stdSieve]

/-- The sum of `μ(d)/d` over the divisors of `m` equals the Euler product. -/
theorem sum_moebius_div_eq_prod (m : ℕ) (hm : m ≠ 0) :
    ∑ d ∈ m.divisors, (ArithmeticFunction.moebius d : ℝ) / (d : ℝ)
      = ∏ p ∈ m.primeFactors, (1 - (p : ℝ)⁻¹) := by
  have h := ArithmeticFunction.IsMultiplicative.prodPrimeFactors_one_sub
    recipAF recipAF_isMultiplicative hm
  have hL : ∑ d ∈ m.divisors, (ArithmeticFunction.moebius d : ℝ) / (d : ℝ)
      = ∑ d ∈ m.divisors, (ArithmeticFunction.moebius d : ℝ) * recipAF d := by
    refine Finset.sum_congr rfl ?_
    intro d hd
    have hd0 : d ≠ 0 :=
      (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hd).1 (Nat.pos_of_ne_zero hm)).ne'
    rw [recipAF_apply, if_neg hd0]
    ring
  have hR : ∏ p ∈ m.primeFactors, (1 - recipAF p)
      = ∏ p ∈ m.primeFactors, (1 - (p : ℝ)⁻¹) := by
    refine Finset.prod_congr rfl ?_
    intro p hp
    rw [recipAF_apply, if_neg (Nat.prime_of_mem_primeFactors hp).ne_zero]
  rw [hL, ← h, hR]



/-- The divisors of `M` that are multiples of `l` are exactly `l` times the
divisors of `M / l` (for `l ∣ M`). -/
theorem divisors_filter_dvd_image (M l : ℕ) (hl : l ∣ M) :
    M.divisors.filter (fun d => l ∣ d) = (M / l).divisors.image (fun e => l * e) := by
  ext d
  simp only [Finset.mem_filter, Finset.mem_image, Nat.mem_divisors]
  constructor
  · rintro ⟨⟨hdM, hM0⟩, hld⟩
    obtain ⟨e, rfl⟩ := hld
    refine ⟨e, ⟨(Nat.dvd_div_iff_mul_dvd hl).mpr hdM, ?_⟩, rfl⟩
    intro h0
    apply hM0
    calc M = M / l * l := (Nat.div_mul_cancel hl).symm
      _ = 0 * l := by rw [h0]
      _ = 0 := by ring
  · rintro ⟨e, ⟨he, he0⟩, rfl⟩
    have hne : M ≠ 0 := by
      intro h0
      exact he0 (by rw [h0, Nat.zero_div])
    exact ⟨⟨Nat.mul_dvd_of_dvd_div hl he, hne⟩, dvd_mul_right l e⟩





/-- The Selberg inner sum: summing `μ(d)/d` over the divisors of `M` that are
multiples of `l` gives `(μ(l)/l) * ∏_{p | M/l} (1 - 1/p)`. -/
theorem inner_sum_moebius (M : ℕ) (hM : Squarefree M) {l : ℕ} (hl : l ∣ M) :
    ∑ d ∈ M.divisors, (if l ∣ d then (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) else 0)
      = (ArithmeticFunction.moebius l : ℝ) / (l : ℝ)
          * ∏ p ∈ (M / l).primeFactors, (1 - (p : ℝ)⁻¹) := by
  have hM0 : M ≠ 0 := hM.ne_zero
  have hl0 : l ≠ 0 := (Nat.pos_of_dvd_of_pos hl (Nat.pos_of_ne_zero hM0)).ne'
  have hMl0 : M / l ≠ 0 := by
    intro h0
    apply hM0
    calc M = M / l * l := (Nat.div_mul_cancel hl).symm
      _ = 0 * l := by rw [h0]
      _ = 0 := by ring
  have hlpos : 0 < l := Nat.pos_of_ne_zero hl0
  rw [← Finset.sum_filter]
  rw [divisors_filter_dvd_image M l hl]
  rw [Finset.sum_image (fun a _ b _ hab =>
    Nat.eq_of_mul_eq_mul_left hlpos hab)]
  have hfactor : ∀ e ∈ (M / l).divisors,
      (ArithmeticFunction.moebius (l * e) : ℝ) / ((l * e : ℕ) : ℝ)
        = ((ArithmeticFunction.moebius l : ℝ) / (l : ℝ))
            * ((ArithmeticFunction.moebius e : ℝ) / (e : ℝ)) := by
    intro e he
    have heM : e ∣ M / l := (Nat.mem_divisors.mp he).1
    have hle : l * e ∣ M := Nat.mul_dvd_of_dvd_div hl heM
    have hcop : l.Coprime e := by
      have hsq : Squarefree (l * e) := hM.squarefree_of_dvd hle
      exact Nat.coprime_of_squarefree_mul hsq
    have he0 : e ≠ 0 := (Nat.pos_of_dvd_of_pos heM (Nat.pos_of_ne_zero hMl0)).ne'
    rw [ArithmeticFunction.isMultiplicative_moebius.2 hcop]
    push_cast
    field_simp
  calc ∑ e ∈ (M / l).divisors,
        (ArithmeticFunction.moebius (l * e) : ℝ) / ((l * e : ℕ) : ℝ)
      = ∑ e ∈ (M / l).divisors,
          ((ArithmeticFunction.moebius l : ℝ) / (l : ℝ))
            * ((ArithmeticFunction.moebius e : ℝ) / (e : ℝ)) :=
        Finset.sum_congr rfl hfactor
    _ = ((ArithmeticFunction.moebius l : ℝ) / (l : ℝ))
          * ∑ e ∈ (M / l).divisors, (ArithmeticFunction.moebius e : ℝ) / (e : ℝ) := by
        rw [Finset.mul_sum]
    _ = ((ArithmeticFunction.moebius l : ℝ) / (l : ℝ))
          * ∏ p ∈ (M / l).primeFactors, (1 - (p : ℝ)⁻¹) := by
        rw [sum_moebius_div_eq_prod (M / l) hMl0]



/-- **Selberg sieve bound for the standard problem**, fully explicit main term:
for any weight family `w` with `w 1 = 1`, the sifted count is at most the
diagonalised Selberg main term plus the error term. -/
theorem selberg_sieve_bound (N M : ℕ) (hM : Squarefree M) (w : ℕ → ℝ) (hw : w 1 = 1) :
    (stdSieve N M hM).siftedSum
      ≤ (stdSieve N M hM).totalMass
          * (∑ l ∈ M.divisors, (Nat.totient l : ℝ)
              * (∑ d ∈ M.divisors,
                  if l ∣ d then (stdSieve N M hM).nu d * w d else 0) ^ 2)
        + (stdSieve N M hM).errSum (BoundingSieve.lambdaSquared w) := by
  have h := BoundingSieve.siftedSum_le_mainSum_errSum_of_upperMoebius
    (s := stdSieve N M hM) (BoundingSieve.lambdaSquared w)
    (BoundingSieve.upperMoebius_lambdaSquared w hw)
  rwa [selberg_mainSum_explicit N M hM w] at h

/-- The error term of the Selberg sieve is bounded by the total mass of the
`Λ²` weights (using `|rem d| ≤ 1`). -/
theorem errSum_lambdaSquared_le (N M : ℕ) (hM : Squarefree M) (w : ℕ → ℝ) :
    (stdSieve N M hM).errSum (BoundingSieve.lambdaSquared w)
      ≤ ∑ d ∈ M.divisors, |BoundingSieve.lambdaSquared w d| := by
  rw [BoundingSieve.errSum]
  refine Finset.sum_le_sum ?_
  intro d hd
  have hdvd : d ∣ M := (Nat.mem_divisors.mp hd).1
  have hMpos : 0 < M := Nat.pos_of_ne_zero hM.ne_zero
  have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hdvd hMpos
  have hrem : |(stdSieve N M hM).rem d| ≤ 1 := by
    rw [rem_eq N M hM d hdpos]
    exact rem_abs_le_one N d hdpos
  calc |BoundingSieve.lambdaSquared w d| * |(stdSieve N M hM).rem d|
      ≤ |BoundingSieve.lambdaSquared w d| * 1 := by
        apply mul_le_mul_of_nonneg_left hrem
        exact abs_nonneg _
    _ = |BoundingSieve.lambdaSquared w d| := by ring



/-- The divisor sum of a multiplicative function factorises over coprime factors. -/
theorem sum_divisors_mul_of_coprime (f : ℕ → ℝ)
    (hmul : ∀ a b, a.Coprime b → f (a * b) = f a * f b)
    (m n : ℕ) (hmn : m.Coprime n) :
    ∑ d ∈ (m * n).divisors, f d
      = (∑ a ∈ m.divisors, f a) * (∑ b ∈ n.divisors, f b) := by
  classical
  rw [Nat.divisors_mul, Finset.mul_def]
  rw [Finset.sum_image]
  · rw [Finset.sum_product, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl ?_
    intro a ha
    refine Finset.sum_congr rfl ?_
    intro b hb
    have ham : a ∣ m := (Nat.mem_divisors.mp ha).1
    have hbn : b ∣ n := (Nat.mem_divisors.mp hb).1
    have hcab : a.Coprime b := (hmn.coprime_dvd_left ham).coprime_dvd_right hbn
    change f (a * b) = f a * f b
    exact hmul a b hcab
  · intro p hp q hq hpq
    obtain ⟨a, b⟩ := p
    obtain ⟨a', b'⟩ := q
    obtain ⟨ham, hbn⟩ := Finset.mem_product.mp hp
    obtain ⟨ha'm, hb'n⟩ := Finset.mem_product.mp hq
    simp only at hpq
    have hda : a ∣ m := (Nat.mem_divisors.mp ham).1
    have hdbn : b ∣ n := (Nat.mem_divisors.mp hbn).1
    have hda' : a' ∣ m := (Nat.mem_divisors.mp ha'm).1
    have hdb'n : b' ∣ n := (Nat.mem_divisors.mp hb'n).1
    have hm0 : m ≠ 0 := (Nat.mem_divisors.mp ham).2
    have hcop1 : a.Coprime b' := (hmn.coprime_dvd_left hda).coprime_dvd_right hdb'n
    have hcop2 : a'.Coprime b := (hmn.coprime_dvd_left hda').coprime_dvd_right hdbn
    have h_a_dvd : a ∣ a' := by
      apply hcop1.dvd_of_dvd_mul_right
      rw [← hpq]
      exact dvd_mul_right a b
    have h_a'_dvd : a' ∣ a := by
      apply hcop2.dvd_of_dvd_mul_right
      rw [hpq]
      exact dvd_mul_right a' b'
    have haa : a = a' := Nat.dvd_antisymm h_a_dvd h_a'_dvd
    have ha0 : a ≠ 0 := by
      rintro rfl
      exact hm0 (Nat.zero_dvd.mp hda)
    have hb_eq : b = b' := by
      apply Nat.mul_left_cancel (Nat.pos_of_ne_zero ha0)
      calc a * b = a' * b' := hpq
        _ = a * b' := by rw [haa]
    rw [Prod.mk.injEq]
    exact ⟨haa, hb_eq⟩





/-- The Möbius divisor sum is `1` at `m = 1` and `0` otherwise. -/
theorem sum_moebius_divisors_eq_ite (m : ℕ) (hm : m ≠ 0) :
    ∑ d ∈ m.divisors, (ArithmeticFunction.moebius d : ℝ) = if m = 1 then 1 else 0 := by
  rcases eq_or_ne m 1 with h1 | h1
  · subst h1
    simp
  · rw [if_neg h1]
    have hne : m.primeFactors.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro h
      rw [Nat.primeFactors_eq_empty] at h
      tauto
    have hmult :
        ((ArithmeticFunction.zeta : ArithmeticFunction ℕ) : ArithmeticFunction ℝ).IsMultiplicative :=
      ArithmeticFunction.isMultiplicative_zeta.natCast
    have h := ArithmeticFunction.IsMultiplicative.prodPrimeFactors_one_sub
      ((ArithmeticFunction.zeta : ArithmeticFunction ℕ) : ArithmeticFunction ℝ) hmult hm
    have h0 : ∏ p ∈ m.primeFactors,
        (1 - ((ArithmeticFunction.zeta : ArithmeticFunction ℕ) : ArithmeticFunction ℝ) p) = 0 := by
      obtain ⟨p, hp⟩ := hne
      refine Finset.prod_eq_zero hp ?_
      have hp0 : p ≠ 0 := (Nat.prime_of_mem_primeFactors hp).ne_zero
      simp [ArithmeticFunction.zeta_apply, hp0]
    rw [h0] at h
    have hsum : ∑ d ∈ m.divisors, (ArithmeticFunction.moebius d : ℝ) = 0 := by
      refine (Finset.sum_congr rfl ?_).trans h.symm
      intro d hd
      have hd0 : d ≠ 0 := (Nat.pos_of_mem_divisors hd).ne'
      simp [hd0]
    exact hsum



/-- The coprimality indicator as a Möbius sum over the divisors of `M`. -/
theorem coprime_indicator (u M : ℕ) (hM : M ≠ 0) :
    (if Nat.Coprime u M then (1 : ℝ) else 0)
      = ∑ d ∈ M.divisors, if d ∣ u then (ArithmeticFunction.moebius d : ℝ) else 0 := by
  have hg0 : u.gcd M ≠ 0 := (Nat.gcd_pos_of_pos_right u (Nat.pos_of_ne_zero hM)).ne'
  have hset : M.divisors.filter (fun d => d ∣ u) = (u.gcd M).divisors := by
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨hdM, _⟩, hdu⟩
      exact ⟨Nat.dvd_gcd hdu hdM, hg0⟩
    · rintro ⟨hdg, _⟩
      have h := Nat.dvd_gcd_iff.mp hdg
      exact ⟨⟨h.2, hM⟩, h.1⟩
  rw [← Finset.sum_filter, hset, sum_moebius_divisors_eq_ite _ hg0]

/-- The pair sifted sum: `u` and `n - u` both coprime to `M`. -/
noncomputable def pairSiftedSum (n M : ℕ) : ℝ :=
  ∑ u ∈ Finset.range (n + 1),
    (if Nat.Coprime u M then (1 : ℝ) else 0) *
      (if Nat.Coprime (n - u) M then (1 : ℝ) else 0)

/-- **Two-dimensional Möbius expansion** of the pair sifted sum. -/
theorem pair_sum_expand (n M : ℕ) (hM : M ≠ 0) :
    pairSiftedSum n M
      = ∑ d ∈ M.divisors, ∑ e ∈ M.divisors,
          (ArithmeticFunction.moebius d : ℝ) * (ArithmeticFunction.moebius e : ℝ)
            * (∑ u ∈ Finset.range (n + 1),
                (if d ∣ u ∧ e ∣ (n - u) then (1 : ℝ) else 0)) := by
  classical
  unfold pairSiftedSum
  have h1 : ∀ u ∈ Finset.range (n + 1),
      (if Nat.Coprime u M then (1 : ℝ) else 0) * (if Nat.Coprime (n - u) M then (1 : ℝ) else 0)
      = (∑ d ∈ M.divisors, if d ∣ u then (ArithmeticFunction.moebius d : ℝ) else 0)
        * (∑ e ∈ M.divisors,
            if e ∣ (n - u) then (ArithmeticFunction.moebius e : ℝ) else 0) := by
    intro u _
    rw [coprime_indicator u M hM, coprime_indicator (n - u) M hM]
  rw [Finset.sum_congr rfl h1]
  have h2 : ∀ u ∈ Finset.range (n + 1),
      (∑ d ∈ M.divisors, if d ∣ u then (ArithmeticFunction.moebius d : ℝ) else 0)
        * (∑ e ∈ M.divisors,
            if e ∣ (n - u) then (ArithmeticFunction.moebius e : ℝ) else 0)
      = ∑ d ∈ M.divisors, ∑ e ∈ M.divisors,
          ((if d ∣ u then (ArithmeticFunction.moebius d : ℝ) else 0)
            * (if e ∣ (n - u) then (ArithmeticFunction.moebius e : ℝ) else 0)) := by
    intro u _
    rw [Finset.sum_mul_sum]
  rw [Finset.sum_congr rfl h2]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro d hd
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro e he
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro u hu
  by_cases hdu : d ∣ u
  · by_cases heu : e ∣ (n - u)
    · rw [if_pos hdu, if_pos heu, if_pos ⟨hdu, heu⟩]
      ring
    · rw [if_pos hdu, if_neg heu, if_neg (fun h => heu h.2)]
      ring
  · have hne : ¬ (d ∣ u ∧ e ∣ (n - u)) := fun h => hdu h.1
    rw [if_neg hdu, if_neg hne]
    ring



/-- The number of `u ≤ n` with `d ∣ u` and `e ∣ (n - u)` is at most `n/(d*e) + 1`
for coprime `d`, `e` (the solutions form an arithmetic progression of step `d*e`). -/
theorem card_pair_count_le (n d e : ℕ) (hd : 0 < d) (he : 0 < e) (hcop : d.Coprime e) :
    ((Finset.range (n + 1)).filter (fun u => d ∣ u ∧ e ∣ (n - u))).card
      ≤ n / (d * e) + 1 := by
  classical
  have hde : 0 < d * e := Nat.mul_pos hd he
  set S := (Finset.range (n + 1)).filter (fun u => d ∣ u ∧ e ∣ (n - u)) with hS
  have hinj : Set.InjOn (fun u => u / (d * e)) (↑S : Set ℕ) := by
    intro u hu v hv huv
    simp only [Finset.mem_coe, hS, Finset.mem_filter, Finset.mem_range] at hu hv
    obtain ⟨hu_n, hu_d, hu_e⟩ := hu
    obtain ⟨hv_n, hv_d, hv_e⟩ := hv
    have hu_le : u ≤ n := by omega
    have hv_le : v ≤ n := by omega
    have hdv : d ∣ u - v := Nat.dvd_sub hu_d hv_d
    have hev : e ∣ u - v := by
      have h := Nat.dvd_sub hv_e hu_e
      have heq : (n - v) - (n - u) = u - v := by omega
      rwa [heq] at h
    have hdU : d ∣ v - u := Nat.dvd_sub hv_d hu_d
    have heU : e ∣ v - u := by
      have h := Nat.dvd_sub hu_e hv_e
      have heq : (n - u) - (n - v) = v - u := by omega
      rwa [heq] at h
    rcases le_total v u with hle | hle
    · have hde_uv : d * e ∣ u - v := hcop.mul_dvd_of_dvd_of_dvd hdv hev
      obtain ⟨k, hk⟩ := hde_uv
      have hvu : u = v + (d * e) * k := by
        have h1 : u - v + v = u := Nat.sub_add_cancel hle
        rw [hk] at h1
        omega
      have hdiv : u / (d * e) = v / (d * e) + k := by
        conv_lhs => rw [hvu]
        exact Nat.add_mul_div_left v k hde
      have hkk : v / (d * e) + k = v / (d * e) := by
        rw [← hdiv]
        exact huv
      have hk0 : k = 0 := by omega
      subst hk0
      simpa using hvu
    · have hde_vu : d * e ∣ v - u := hcop.mul_dvd_of_dvd_of_dvd hdU heU
      obtain ⟨k, hk⟩ := hde_vu
      have huv2 : v = u + (d * e) * k := by
        have h1 : v - u + u = v := Nat.sub_add_cancel hle
        rw [hk] at h1
        omega
      have hdiv : v / (d * e) = u / (d * e) + k := by
        conv_lhs => rw [huv2]
        exact Nat.add_mul_div_left u k hde
      have hkk : u / (d * e) + k = u / (d * e) := by
        rw [← hdiv]
        exact huv.symm
      have hk0 : k = 0 := by omega
      subst hk0
      omega
  have hsub : S.image (fun u => u / (d * e)) ⊆ Finset.range (n / (d * e) + 1) := by
    intro x hx
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
    simp only [hS, Finset.mem_filter, Finset.mem_range] at hu
    simp only [Finset.mem_range]
    have hu' : u ≤ n := by omega
    exact Nat.lt_succ_of_le (Nat.div_le_div_right hu')
  calc S.card = (S.image (fun u => u / (d * e))).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.range (n / (d * e) + 1)).card := Finset.card_le_card hsub
    _ = n / (d * e) + 1 := Finset.card_range _





/-- The divisors of `p * M` (with `p` prime, `p ∤ M`, `M ≠ 0`) split into the
divisors of `M` and `p` times the divisors of `M`. -/
theorem divisors_prime_mul (p M : ℕ) (hp : Nat.Prime p) (hpm : ¬ p ∣ M) (hM : M ≠ 0) :
    (p * M).divisors = M.divisors ∪ M.divisors.image (fun d => p * d) := by
  classical
  have hp0 : p ≠ 0 := hp.ne_zero
  have hpM0 : p * M ≠ 0 := Nat.mul_ne_zero hp0 hM
  ext d
  simp only [Finset.mem_union, Finset.mem_image, Nat.mem_divisors]
  constructor
  · rintro ⟨hdvd, _⟩
    obtain ⟨k, hk⟩ := hdvd
    have hpk_dk : p ∣ d * k := by rw [← hk]; exact dvd_mul_right p M
    rcases hp.dvd_mul.mp hpk_dk with hpd | hpk
    · obtain ⟨e, rfl⟩ := hpd
      have h2 : p * e ∣ p * M := ⟨k, hk⟩
      have heM : e ∣ M := (Nat.mul_dvd_mul_iff_left (Nat.pos_of_ne_zero hp0)).mp h2
      exact Or.inr ⟨e, ⟨heM, hM⟩, rfl⟩
    · obtain ⟨k', hk'⟩ := hpk
      have heq : p * M = p * (d * k') := by
        rw [hk'] at hk
        calc p * M = d * (p * k') := hk
          _ = p * (d * k') := by ring
      have hM_eq : M = d * k' := Nat.mul_left_cancel (Nat.pos_of_ne_zero hp0) heq
      exact Or.inl ⟨hM_eq ▸ dvd_mul_right d k', hM⟩
  · rintro (⟨hdM, _⟩ | ⟨e, ⟨heM, _⟩, rfl⟩)
    · exact ⟨dvd_mul_of_dvd_right hdM p, hpM0⟩
    · exact ⟨Nat.mul_dvd_mul_left p heM, hpM0⟩



/-- The two pieces of the divisor decomposition are disjoint. -/
theorem disjoint_divisors_prime_mul (p M : ℕ) (hp : Nat.Prime p) (hpm : ¬ p ∣ M) (hM : M ≠ 0) :
    Disjoint M.divisors (M.divisors.image (fun d => p * d)) := by
  classical
  refine Finset.disjoint_left.mpr ?_
  intro d hd1 hd2
  simp only [Finset.mem_image] at hd2
  obtain ⟨e, he, hpe⟩ := hd2
  have hdvd : d ∣ M := (Nat.mem_divisors.mp hd1).1
  have hpd : p ∣ d := by
    rw [← hpe]
    exact dvd_mul_right p e
  exact hpm (hpd.trans hdvd)



/-- The Möbius-over-`d` weights are multiplicative on coprime arguments. -/
theorem moebius_div_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a.Coprime b) :
    (ArithmeticFunction.moebius (a * b) : ℝ) / ((a * b : ℕ) : ℝ)
      = ((ArithmeticFunction.moebius a : ℝ) / (a : ℝ))
        * ((ArithmeticFunction.moebius b : ℝ) / (b : ℝ)) := by
  have hab0 : a * b ≠ 0 := Nat.mul_ne_zero ha hb
  rw [ArithmeticFunction.isMultiplicative_moebius.2 hab]
  push_cast
  field_simp

/-- `1` is a divisor even for degenerate `M`. -/
theorem moebius_div_one :
    (ArithmeticFunction.moebius 1 : ℝ) / ((1 : ℕ) : ℝ) = 1 := by
  simp





/-- Two multiples of a prime `p > 1` are never coprime. -/
theorem not_coprime_mul_prime (p d e : ℕ) (hp : 1 < p) : ¬ (p * d).Coprime (p * e) := by
  intro h
  have hg : (p * d).gcd (p * e) = 1 := h
  rw [Nat.gcd_mul_left] at hg
  have hdvd : p ∣ 1 := ⟨d.gcd e, hg.symm⟩
  have hp1 : p = 1 := Nat.dvd_one.mp hdvd
  omega

/-- The `(p,d) (p,e)` block of the two-dimensional expansion vanishes. -/
theorem pair_block_BB (p M : ℕ) (hp : 1 < p) :
    ∑ d ∈ M.divisors, ∑ e ∈ M.divisors,
        (if (p * d).Coprime (p * e) then
          ((ArithmeticFunction.moebius (p * d) : ℝ) / ((p * d : ℕ) : ℝ))
            * ((ArithmeticFunction.moebius (p * e) : ℝ) / ((p * e : ℕ) : ℝ)) else 0)
      = 0 := by
  refine Finset.sum_eq_zero ?_
  intro d _
  refine Finset.sum_eq_zero ?_
  intro e _
  rw [if_neg (not_coprime_mul_prime p d e hp)]



/-- The `(d, p·e)` block of the two-dimensional expansion equals `f(p)` times the
diagonal block. -/
theorem pair_block_AB (p M : ℕ) (hp : Nat.Prime p) (hpM : ¬ p ∣ M)
    (hM0 : M ≠ 0) :
    ∑ d ∈ M.divisors, ∑ e ∈ M.divisors,
        (if d.Coprime (p * e) then
          ((ArithmeticFunction.moebius d : ℝ) / (d : ℝ))
            * ((ArithmeticFunction.moebius (p * e) : ℝ) / ((p * e : ℕ) : ℝ)) else 0)
      = ((ArithmeticFunction.moebius p : ℝ) / (p : ℝ))
        * ∑ d ∈ M.divisors, ∑ e ∈ M.divisors,
            (if d.Coprime e then
              ((ArithmeticFunction.moebius d : ℝ) / (d : ℝ))
                * ((ArithmeticFunction.moebius e : ℝ) / (e : ℝ)) else 0) := by
  classical
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro d hd
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro e he
  have hdM : d ∣ M := (Nat.mem_divisors.mp hd).1
  have heM : e ∣ M := (Nat.mem_divisors.mp he).1
  have he0 : e ≠ 0 := ((Nat.pos_of_dvd_of_pos heM (Nat.pos_of_ne_zero hM0))).ne'
  have hp0 : p ≠ 0 := hp.ne_zero
  have hpe0 : p * e ≠ 0 := Nat.mul_ne_zero hp0 he0
  have hcp_e : p.Coprime e := by
    rw [Nat.Prime.coprime_iff_not_dvd hp]
    intro hdvd
    exact hpM (hdvd.trans heM)
  have hcp_d : p.Coprime d := by
    rw [Nat.Prime.coprime_iff_not_dvd hp]
    intro hdvd
    exact hpM (hdvd.trans hdM)
  have hf : ((ArithmeticFunction.moebius (p * e) : ℝ) / ((p * e : ℕ) : ℝ))
      = ((ArithmeticFunction.moebius p : ℝ) / (p : ℝ))
        * ((ArithmeticFunction.moebius e : ℝ) / (e : ℝ)) :=
    moebius_div_mul hp0 he0 hcp_e

  by_cases h : d.Coprime e
  · have h2 : d.Coprime (p * e) := (Nat.coprime_mul_iff_right).mpr ⟨hcp_d.symm, h⟩
    rw [if_pos h2, if_pos h, hf]
    ring
  · have h2 : ¬ d.Coprime (p * e) := fun hh => h ((Nat.coprime_mul_iff_right.mp hh).2)
    rw [if_neg h2, if_neg h]
    ring

/-- The `(p·d, e)` block, by symmetry with the `(d, p·e)` block. -/
theorem pair_block_BA (p M : ℕ) (hp : Nat.Prime p) (hpM : ¬ p ∣ M) (hM0 : M ≠ 0) :
    ∑ d ∈ M.divisors, ∑ e ∈ M.divisors,
        (if (p * d).Coprime e then
          ((ArithmeticFunction.moebius (p * d) : ℝ) / ((p * d : ℕ) : ℝ))
            * ((ArithmeticFunction.moebius e : ℝ) / (e : ℝ)) else 0)
      = ((ArithmeticFunction.moebius p : ℝ) / (p : ℝ))
        * ∑ d ∈ M.divisors, ∑ e ∈ M.divisors,
            (if d.Coprime e then
              ((ArithmeticFunction.moebius d : ℝ) / (d : ℝ))
                * ((ArithmeticFunction.moebius e : ℝ) / (e : ℝ)) else 0) := by
  classical
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro d hd
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro e he
  have hdM : d ∣ M := (Nat.mem_divisors.mp hd).1
  have heM : e ∣ M := (Nat.mem_divisors.mp he).1
  have hd0 : d ≠ 0 := ((Nat.pos_of_dvd_of_pos hdM (Nat.pos_of_ne_zero hM0))).ne'
  have hp0 : p ≠ 0 := hp.ne_zero
  have hcp_e : p.Coprime e := by
    rw [Nat.Prime.coprime_iff_not_dvd hp]
    intro hdvd
    exact hpM (hdvd.trans heM)
  have hcp_d : p.Coprime d := by
    rw [Nat.Prime.coprime_iff_not_dvd hp]
    intro hdvd
    exact hpM (hdvd.trans hdM)
  have hf : ((ArithmeticFunction.moebius (p * d) : ℝ) / ((p * d : ℕ) : ℝ))
      = ((ArithmeticFunction.moebius p : ℝ) / (p : ℝ))
        * ((ArithmeticFunction.moebius d : ℝ) / (d : ℝ)) :=
    moebius_div_mul hp0 hd0 hcp_d
  by_cases h : d.Coprime e
  · have h2 : (p * d).Coprime e := (Nat.coprime_mul_iff_left).mpr ⟨hcp_e, h⟩
    rw [if_pos h2, if_pos h, hf]
    ring
  · have h2 : ¬ (p * d).Coprime e := fun hh => h ((Nat.coprime_mul_iff_left.mp hh).2)
    rw [if_neg h2, if_neg h]
    ring

/-- Splitting the two-dimensional sum over the divisors of `p * M` into four blocks. -/
theorem pair_expand_blocks (p M : ℕ) (hp : Nat.Prime p) (hpM : ¬ p ∣ M) (hM0 : M ≠ 0) :
    (∑ d ∈ (M.divisors ∪ M.divisors.image (fun d => p * d)),
        ∑ e ∈ (M.divisors ∪ M.divisors.image (fun d => p * d)),
          (if d.Coprime e then
            ((ArithmeticFunction.moebius d : ℝ) / (d : ℝ))
              * ((ArithmeticFunction.moebius e : ℝ) / (e : ℝ)) else 0))
      = ((∑ d ∈ M.divisors, ∑ e ∈ M.divisors,
            (if d.Coprime e then
              ((ArithmeticFunction.moebius d : ℝ) / (d : ℝ))
                * ((ArithmeticFunction.moebius e : ℝ) / (e : ℝ)) else 0))
        + (∑ d ∈ M.divisors, ∑ e ∈ M.divisors,
            (if d.Coprime (p * e) then
              ((ArithmeticFunction.moebius d : ℝ) / (d : ℝ))
                * ((ArithmeticFunction.moebius (p * e) : ℝ) / ((p * e : ℕ) : ℝ)) else 0)))
        + ((∑ d ∈ M.divisors, ∑ e ∈ M.divisors,
            (if (p * d).Coprime e then
              ((ArithmeticFunction.moebius (p * d) : ℝ) / ((p * d : ℕ) : ℝ))
                * ((ArithmeticFunction.moebius e : ℝ) / (e : ℝ)) else 0))
        + (∑ d ∈ M.divisors, ∑ e ∈ M.divisors,
            (if (p * d).Coprime (p * e) then
              ((ArithmeticFunction.moebius (p * d) : ℝ) / ((p * d : ℕ) : ℝ))
                * ((ArithmeticFunction.moebius (p * e) : ℝ) / ((p * e : ℕ) : ℝ)) else 0))) := by
  classical
  have hdisj := disjoint_divisors_prime_mul p M hp hpM hM0
  have hinj : ∀ a ∈ M.divisors, ∀ b ∈ M.divisors, p * a = p * b → a = b :=
    fun a _ b _ h => Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hp.ne_zero) h
  rw [Finset.sum_union hdisj]
  simp only [Finset.sum_union hdisj]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  simp only [Finset.sum_image hinj]

/-- The two-dimensional sieve local factor: `∏(1 − 2/p)`. -/
theorem sum_coprime_pairs_prod_primes (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p) :
    ∑ d ∈ (s.prod (fun p => p)).divisors, ∑ e ∈ (s.prod (fun p => p)).divisors,
        (if d.Coprime e then
          ((ArithmeticFunction.moebius d : ℝ) / (d : ℝ))
            * ((ArithmeticFunction.moebius e : ℝ) / (e : ℝ)) else 0)
      = ∏ p ∈ s, (1 - 2 / (p : ℝ)) := by
  classical
  induction s using Finset.induction with
  | empty => simp [Nat.divisors_one]
  | insert p s hp ih =>
    rw [Finset.prod_insert hp, Finset.prod_insert hp]
    set M := s.prod (fun q => q) with hMdef
    have hps : Nat.Prime p := hs p (Finset.mem_insert_self p s)
    have hs' : ∀ q ∈ s, Nat.Prime q := fun q hq => hs q (Finset.mem_insert_of_mem hq)
    have hM0 : M ≠ 0 := by
      rw [hMdef]
      exact Finset.prod_ne_zero_iff.mpr (fun q hq => (hs' q hq).ne_zero)
    have hpM : ¬ p ∣ M := by
      rw [hMdef]
      intro hd
      have hmem : p ∈ s := by
        rw [← Nat.primeFactors_prod hs']
        exact Nat.mem_primeFactors.mpr ⟨hps, hd,
          Finset.prod_ne_zero_iff.mpr (fun q hq => (hs' q hq).ne_zero)⟩
      exact hp hmem
    rw [divisors_prime_mul p M hps hpM hM0]
    rw [pair_expand_blocks p M hps hpM hM0]
    rw [pair_block_AB p M hps hpM hM0, pair_block_BA p M hps hpM hM0,
      pair_block_BB p M hps.one_lt]
    rw [ih hs']
    -- now: AA + f(p)*AA + f(p)*AA + 0 = (1 - 2/p) * AA
    have hfp : ((ArithmeticFunction.moebius p : ℝ) / (p : ℝ)) = -(1 / (p : ℝ)) := by
      rw [ArithmeticFunction.moebius_apply_prime hps]
      push_cast
      ring
    rw [hfp]
    ring

/-- If `gcd(d,e)` does not divide `n`, the pair count vanishes: there is no `u`
with `d ∣ u` and `e ∣ (n - u)`. -/
theorem pair_count_eq_zero {n d e : ℕ} (h : ¬ (d.gcd e) ∣ n) :
    ((Finset.range (n + 1)).filter (fun u => d ∣ u ∧ e ∣ (n - u))).card = 0 := by
  classical
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro u hu
  simp only [Finset.mem_range] at hu
  rintro ⟨hdu, heu⟩
  apply h
  have h1 : d.gcd e ∣ u := (Nat.gcd_dvd_left d e).trans hdu
  have h2 : d.gcd e ∣ n - u := (Nat.gcd_dvd_right d e).trans heu
  have h3 : d.gcd e ∣ (n - u) + u := Nat.dvd_add h2 h1
  rwa [Nat.sub_add_cancel (by omega : u ≤ n)] at h3



/-- A CRT representative: `c < d*e`, `c ≡ 0 (mod d)`, `c ≡ n (mod e)`. -/
noncomputable def crtRep (n d e : ℕ) (hcop : d.Coprime e) : ℕ :=
  (Nat.chineseRemainder hcop 0 n).val % (d * e)

theorem crtRep_lt (n d e : ℕ) (hcop : d.Coprime e) (hde : 0 < d * e) :
    crtRep n d e hcop < d * e :=
  Nat.mod_lt _ hde

theorem crtRep_modEq_de (n d e : ℕ) (hcop : d.Coprime e) :
    crtRep n d e hcop ≡ (Nat.chineseRemainder hcop 0 n).val [MOD d * e] :=
  Nat.mod_modEq _ _

theorem crtRep_dvd_d (n d e : ℕ) (hcop : d.Coprime e) :
    d ∣ crtRep n d e hcop := by
  rw [← Nat.modEq_zero_iff_dvd]
  have h1 : (Nat.chineseRemainder hcop 0 n).val ≡ 0 [MOD d] :=
    (Nat.chineseRemainder hcop 0 n).property.1
  have h2 : crtRep n d e hcop ≡ (Nat.chineseRemainder hcop 0 n).val [MOD d] :=
    Nat.ModEq.of_dvd (dvd_mul_right d e) (crtRep_modEq_de n d e hcop)
  exact h2.trans h1

theorem crtRep_modEq_e (n d e : ℕ) (hcop : d.Coprime e) :
    crtRep n d e hcop ≡ n [MOD e] := by
  have h1 : (Nat.chineseRemainder hcop 0 n).val ≡ n [MOD e] :=
    (Nat.chineseRemainder hcop 0 n).property.2
  have h2 : crtRep n d e hcop ≡ (Nat.chineseRemainder hcop 0 n).val [MOD e] :=
    Nat.ModEq.of_dvd (dvd_mul_left e d) (crtRep_modEq_de n d e hcop)
  exact h2.trans h1



/-- The solution set of `d ∣ u`, `e ∣ (n - u)` is the residue class of `crtRep`
modulo `d * e`. -/
theorem pair_count_set_eq (n d e : ℕ) (hd : 0 < d) (he : 0 < e) (hcop : d.Coprime e) :
    (Finset.range (n + 1)).filter (fun u => d ∣ u ∧ e ∣ (n - u))
      = (Finset.range (n + 1)).filter
          (fun u => u ≡ crtRep n d e hcop [MOD d * e]) := by
  classical
  have hde : 0 < d * e := Nat.mul_pos hd he
  set c := crtRep n d e hcop with hc
  have hc_d : c ≡ 0 [MOD d] := (Nat.modEq_zero_iff_dvd).mpr (crtRep_dvd_d n d e hcop)
  have hc_e : c ≡ n [MOD e] := crtRep_modEq_e n d e hcop
  have key : ∀ u ∈ Finset.range (n + 1),
      (d ∣ u ∧ e ∣ (n - u)) ↔ (u ≡ c [MOD d * e]) := by
    intro u hu
    have hu_le : u ≤ n := by simpa using hu
    constructor
    · rintro ⟨hdu, heu⟩
      have hu_d : u ≡ 0 [MOD d] := (Nat.modEq_zero_iff_dvd).mpr hdu
      have hu_e : u ≡ n [MOD e] := by
        rw [Nat.modEq_iff_dvd]
        have h : (e : ℤ) ∣ ((n - u : ℕ) : ℤ) := by exact_mod_cast heu
        rw [← Nat.cast_sub hu_le]
        exact h
      have h1 : u ≡ c [MOD d] := hu_d.trans hc_d.symm
      have h2 : u ≡ c [MOD e] := hu_e.trans hc_e.symm
      exact (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨h1, h2⟩
    · intro hcu
      have hd' : u ≡ c [MOD d] := hcu.of_dvd (dvd_mul_right d e)
      have he' : u ≡ c [MOD e] := hcu.of_dvd (dvd_mul_left e d)
      refine ⟨?_, ?_⟩
      · exact (Nat.modEq_zero_iff_dvd).mp (hd'.trans hc_d)
      · have h : u ≡ n [MOD e] := he'.trans hc_e
        rw [Nat.modEq_iff_dvd] at h
        have h' : (e : ℤ) ∣ ((n - u : ℕ) : ℤ) := by
          rwa [← Nat.cast_sub hu_le] at h
        exact_mod_cast h'
  ext u
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hu, hS⟩
    exact ⟨hu, (key u hu).mp hS⟩
  · rintro ⟨hu, hR⟩
    exact ⟨hu, (key u hu).mpr hR⟩

/-- The number of `u ≤ n` in a fixed residue class `c (mod m)` is `(n - c)/m + 1`
(for `c < m` and `c ≤ n`). -/
theorem card_modEq_range (n c m : ℕ) (hm : 0 < m) (hc_lt : c < m) (hc : c ≤ n) :
    ((Finset.range (n + 1)).filter (fun u => u ≡ c [MOD m])).card
      = (n - c) / m + 1 := by
  classical
  -- every `u` in the class equals `c + k*m`
  have key : ∀ u, u ≡ c [MOD m] → u = c + (u / m) * m := by
    intro u hu
    have h1 : u % m = c := by rw [hu, Nat.mod_eq_of_lt hc_lt]
    calc u = m * (u / m) + u % m := (Nat.div_add_mod u m).symm
      _ = m * (u / m) + c := by rw [h1]
      _ = c + (u / m) * m := by ring
  -- shift the class by `c` to get the multiples of `m`
  have hset : (Finset.range (n + 1)).filter (fun u => u ≡ c [MOD m])
      = ((Finset.range (n - c + 1)).filter (fun x => m ∣ x)).image (fun x => x + c) := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨hu, hmod⟩
      have hu_le : u ≤ n := by omega
      have hu_eq : u = c + (u / m) * m := key u hmod
      have hc_le : c ≤ u := by omega
      refine ⟨u - c, ⟨?_, ?_⟩, by omega⟩
      · omega
      · have h1 : (m : ℤ) ∣ (c : ℤ) - (u : ℤ) := Nat.modEq_iff_dvd.mp hmod
        have h2 : (m : ℤ) ∣ (u : ℤ) - (c : ℤ) := by
          have := dvd_neg.mpr h1
          simpa using this
        have h3 : (m : ℤ) ∣ ((u - c : ℕ) : ℤ) := by
          rwa [Nat.cast_sub hc_le]
        exact_mod_cast h3
    · rintro ⟨x, ⟨hx, hdvd⟩, rfl⟩
      refine ⟨by omega, ?_⟩
      have h1 : (m : ℤ) ∣ (x : ℤ) := by exact_mod_cast hdvd
      rw [Nat.modEq_iff_dvd]
      have hx' : (c : ℤ) - ((x + c : ℕ) : ℤ) = -(x : ℤ) := by push_cast; ring
      rw [hx']
      exact dvd_neg.mpr h1
  rw [hset, Finset.card_image_of_injective]
  · exact card_multiples (n - c) m hm
  · intro a b hab
    simp only [Nat.add_right_cancel_iff] at hab
    exact hab

/-- The pair count equals `(n - c)/m + 1` when the CRT representative is `≤ n`. -/
theorem card_pair_count_eq (n d e : ℕ) (hd : 0 < d) (he : 0 < e) (hcop : d.Coprime e)
    (hc : crtRep n d e hcop ≤ n) :
    (((Finset.range (n + 1)).filter (fun u => d ∣ u ∧ e ∣ (n - u))).card : ℕ)
      = (n - crtRep n d e hcop) / (d * e) + 1 := by
  classical
  have hde : 0 < d * e := Nat.mul_pos hd he
  rw [pair_count_set_eq n d e hd he hcop, card_modEq_range n (crtRep n d e hcop) (d * e) hde
    (crtRep_lt n d e hcop hde) hc]

/-- The pair count is `0` when the CRT representative exceeds `n`. -/
theorem card_pair_count_eq_zero (n d e : ℕ) (hd : 0 < d) (he : 0 < e) (hcop : d.Coprime e)
    (hc : n < crtRep n d e hcop) :
    ((Finset.range (n + 1)).filter (fun u => d ∣ u ∧ e ∣ (n - u))).card = 0 := by
  classical
  have hde : 0 < d * e := Nat.mul_pos hd he
  rw [pair_count_set_eq n d e hd he hcop]
  refine Finset.card_eq_zero.mpr ?_
  rw [Finset.filter_eq_empty_iff]
  intro u hu
  simp only [Finset.mem_range] at hu
  intro hmod
  -- u ≡ c (mod de) with c < de forces u ≥ c
  have h1 : u % (d * e) = crtRep n d e hcop := by
    rw [hmod, Nat.mod_eq_of_lt (crtRep_lt n d e hcop hde)]
  have h2 : u = crtRep n d e hcop + (u / (d * e)) * (d * e) := by
    calc u = (d * e) * (u / (d * e)) + u % (d * e) := (Nat.div_add_mod u (d * e)).symm
      _ = (d * e) * (u / (d * e)) + crtRep n d e hcop := by rw [h1]
      _ = crtRep n d e hcop + (u / (d * e)) * (d * e) := by ring
  omega
end SelbergSieve

end GoldbachCircleToolkit

end SelbergSieveKitSection
