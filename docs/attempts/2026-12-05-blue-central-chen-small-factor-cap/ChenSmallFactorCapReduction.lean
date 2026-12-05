/-
Conditional reduction for the task

  L-goldbach-blue-central-chen-small-factor-cap
  (module Conjectures.Goldbach.BlueCentralChenSmallFactorCap)

Claim under test (frozen text, reproduced verbatim by `conditional_reduction` below):

  S(N) := number of primes p with
            N <= 4 p <= 3 N,
            q := minFac (N - p) prime,
            (N - p) / q prime,
            N < q ^ 6,  q ^ 4 <= N,
  satisfies  S(N) <= (5/8) * C0 * D(N) * N / (log N)^2  for all large even N,
  where C0 = tprod over p:Nat of (if p prime and 2 < p then 1 - 1/(p-1)^2 else 1)
        D(N) = prod over p in primeFactors N with 2 < p of ((p-1)/(p-2)).

This file does NOT prove the claim.  It isolates the two analytic inputs and proves
that they imply the frozen proposition:

  (A) COUNT  a uniform upper bound for the cofactor fibre of a fixed least prime
             factor q, with the model main term C0 * D(N) * N / (q * (log N)^2)
             and constant 3/2:
               fiber(N,q) <= (3/2) * C0 * D(N) * N / (q * (log N)^2).
             This is a two-prime (semiprime) upper-bound sieve estimate; the
             numerical value measured by the accompanying probe is about 1.16,
             so the constant 3/2 leaves about 29 percent of room.

  (B) HARMONIC  the prime-harmonic mass of the band is at most 5/12:
               sum over primes q with N < q^6, q^4 <= N of 1/q <= 5/12.
             The true limit is log(3/2) = 0.405465..., so 5/12 = 0.416667... holds
             for all sufficiently large N (Mertens' theorem for reciprocal primes).

Conclusion: S(N) <= (3/2)(5/12) C0 D(N) N/(log N)^2 = (5/8) C0 D(N) N/(log N)^2.

Nothing is assumed about parity; the `Even N` binder of the frozen statement is
carried along unchanged.
-/
import Mathlib

open scoped BigOperators

namespace ChenSmallFactorCapReduction

/-- The twin-prime constant exactly as frozen in the task statement. -/
noncomputable def twinConst : ℝ :=
  ∏' p : ℕ, if p.Prime ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1

/-- The local factor D(N) exactly as frozen in the task statement. -/
noncomputable def localFactor (N : ℕ) : ℝ :=
  ∏ p ∈ N.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2)

/-- The frozen target set S. -/
noncomputable def targetSet (N : ℕ) : Finset ℕ :=
  (Finset.range (N + 1)).filter (fun p =>
    let q := (N - p).minFac
    p.Prime ∧ N ≤ 4 * p ∧ 4 * p ≤ 3 * N ∧ q.Prime ∧ Nat.Prime ((N - p) / q) ∧
      N < q ^ 6 ∧ q ^ 4 ≤ N)

/-- Cofactor fibre of a fixed candidate least prime factor q. -/
noncomputable def fiber (N q : ℕ) : Finset ℕ :=
  (Finset.range (N + 1)).filter (fun r =>
    r.Prime ∧ (N - q * r).Prime ∧ N ≤ 4 * (N - q * r) ∧ 4 * (N - q * r) ≤ 3 * N)

/-- Admissible band of least prime factors. -/
def band (N : ℕ) : Finset ℕ :=
  (Finset.range (N + 1)).filter (fun q => q.Prime ∧ N < q ^ 6 ∧ q ^ 4 ≤ N)

theorem twinConst_nonneg : 0 ≤ twinConst := by
  unfold twinConst
  refine tprod_nonneg (fun p => ?_)
  by_cases hp : p.Prime ∧ 2 < p
  · rw [if_pos hp]
    have hp2 : 2 ≤ p := hp.1.two_le
    have h3 : 3 ≤ p := by omega
    have h3r : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast h3
    have h2 : (2 : ℝ) ≤ (p : ℝ) - 1 := by linarith
    have hsq : (1 : ℝ) ≤ ((p : ℝ) - 1) ^ 2 := by nlinarith
    have hpos : (0 : ℝ) < ((p : ℝ) - 1) ^ 2 := by linarith
    have hdiv : 1 / ((p : ℝ) - 1) ^ 2 ≤ 1 := by
      rw [div_le_one hpos]
      exact hsq
    linarith
  · rw [if_neg hp]
    norm_num

theorem localFactor_nonneg (N : ℕ) : 0 ≤ localFactor N := by
  unfold localFactor
  refine Finset.prod_nonneg (fun p hp => ?_)
  rw [Finset.mem_filter] at hp
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp.1
  have hp2 : 2 < p := hp.2
  have h1 : (0 : ℝ) < (p : ℝ) - 1 := by
    have : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hpp.one_lt
    linarith
  have h2 : (0 : ℝ) < (p : ℝ) - 2 := by
    have : (2 : ℝ) < (p : ℝ) := by exact_mod_cast hp2
    linarith
  exact div_nonneg h1.le h2.le

/-- Every point of the target set is obtained from a band prime q by evaluating the
fibre map r ↦ N - q * r. -/
theorem targetSet_subset (N : ℕ) (hN : 4 ≤ N) :
    targetSet N ⊆ (band N).biUnion (fun q => (fiber N q).image (fun r => N - q * r)) := by
  classical
  intro p hp
  rw [targetSet, Finset.mem_filter, Finset.mem_range] at hp
  obtain ⟨hp_lt, hp⟩ := hp
  dsimp only at hp
  obtain ⟨hpp, h4, h43, hqp, hco, hq6, hq4⟩ := hp
  set q := (N - p).minFac
  set r := (N - p) / q
  have hpN : p < N := by
    -- p >= 2 and 4 p <= 3 N with N >= 4
    have hp2 : 2 ≤ p := hpp.two_le
    omega
  have hqr : q * r = N - p := by
    exact Nat.mul_div_cancel' (Nat.minFac_dvd (N - p))
  have hpq : N - q * r = p := by
    rw [hqr]
    exact Nat.sub_sub_self hpN.le
  have hr_le : r ≤ N := by
    have h1 : r ≤ N - p := Nat.div_le_self (N - p) q
    omega
  have hq_le : q ≤ N := by
    have hq1 : 1 ≤ q := hqp.one_le
    have h14 : q ^ 1 ≤ q ^ 4 := Nat.pow_le_pow_right hq1 (by norm_num)
    have : q ^ 1 = q := pow_one q
    omega
  rw [Finset.mem_biUnion]
  refine ⟨q, ?_, ?_⟩
  · rw [band, Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, hqp, hq6, hq4⟩
  · rw [Finset.mem_image]
    refine ⟨r, ?_, hpq⟩
    rw [fiber, Finset.mem_filter, Finset.mem_range]
    refine ⟨by omega, hco, ?_, ?_, ?_⟩
    · rw [hpq]; exact hpp
    · rw [hpq]; exact h4
    · rw [hpq]; exact h43

/-- Counting step: the target set is bounded by the sum of the cofactor fibres. -/
theorem targetSet_card_le_sum (N : ℕ) (hN : 4 ≤ N) :
    (targetSet N).card ≤ ∑ q ∈ band N, (fiber N q).card := by
  classical
  calc (targetSet N).card
      ≤ ((band N).biUnion (fun q => (fiber N q).image (fun r => N - q * r))).card :=
        Finset.card_le_card (targetSet_subset N hN)
    _ ≤ ∑ q ∈ band N, ((fiber N q).image (fun r => N - q * r)).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ q ∈ band N, (fiber N q).card := by
        refine Finset.sum_le_sum (fun q _ => ?_)
        exact Finset.card_image_le

/-- Main conditional reduction: count hypothesis (A) plus harmonic hypothesis (B)
give the frozen bound. -/
theorem reduction_core
    (hcount : ∃ NA : ℕ, ∀ N : ℕ, NA ≤ N → Even N → ∀ q : ℕ, q.Prime → N < q ^ 6 → q ^ 4 ≤ N →
      ((fiber N q).card : ℝ) ≤
        (3 / 2) * twinConst * localFactor N * (N : ℝ) / ((q : ℝ) * (Real.log (N : ℝ)) ^ 2))
    (hharm : ∃ NB : ℕ, ∀ N : ℕ, NB ≤ N → (∑ q ∈ band N, (1 : ℝ) / (q : ℝ)) ≤ 5 / 12) :
    ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ N ≥ N₀, Even N →
      ((targetSet N).card : ℝ) ≤
        (5 / 8) * twinConst * localFactor N * (N : ℝ) / (Real.log (N : ℝ)) ^ 2 := by
  classical
  obtain ⟨NA, hA⟩ := hcount
  obtain ⟨NB, hB⟩ := hharm
  refine ⟨max (max NA NB) 4, le_max_right _ _, ?_⟩
  intro N hN hEven
  have hNA : NA ≤ N := le_trans (le_trans (le_max_left NA NB) (le_max_left _ _)) hN
  have hNB : NB ≤ N := le_trans (le_trans (le_max_right NA NB) (le_max_left _ _)) hN
  have hN4 : 4 ≤ N := le_trans (le_max_right _ _) hN
  set L : ℝ := Real.log (N : ℝ) with hLdef
  have hNpos : (0 : ℝ) < (N : ℝ) := by
    have : (0 : ℕ) < N := by omega
    exact_mod_cast this
  have hLpos : 0 < L := by
    rw [hLdef]
    refine Real.log_pos ?_
    have : (1 : ℝ) < (N : ℝ) := by
      have h2 : (2 : ℕ) ≤ N := by omega
      have h2r : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast h2
      linarith
    exact this
  have hL2pos : (0 : ℝ) < L ^ 2 := by positivity
  -- step 1: cardinal bound
  have hcard : (targetSet N).card ≤ ∑ q ∈ band N, (fiber N q).card :=
    targetSet_card_le_sum N hN4
  have hcardR : ((targetSet N).card : ℝ) ≤ ∑ q ∈ band N, ((fiber N q).card : ℝ) := by
    have := hcard
    exact_mod_cast this
  -- step 2: apply the count hypothesis termwise
  have hstep : ∑ q ∈ band N, ((fiber N q).card : ℝ) ≤
      ∑ q ∈ band N, (3 / 2) * twinConst * localFactor N * (N : ℝ) /
        ((q : ℝ) * L ^ 2) := by
    refine Finset.sum_le_sum (fun q hq => ?_)
    rw [band, Finset.mem_filter, Finset.mem_range] at hq
    obtain ⟨-, hqp, hq6, hq4⟩ := hq
    have hq' := hA N hNA hEven q hqp hq6 hq4
    rw [← hLdef] at hq'
    exact hq'
  -- step 3: factor out the constant
  have hfac : ∑ q ∈ band N, (3 / 2) * twinConst * localFactor N * (N : ℝ) /
        ((q : ℝ) * L ^ 2) =
      ((3 / 2) * twinConst * localFactor N * (N : ℝ) / L ^ 2) *
        (∑ q ∈ band N, (1 : ℝ) / (q : ℝ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun q hq => ?_)
    rw [band, Finset.mem_filter, Finset.mem_range] at hq
    obtain ⟨-, hqp, -⟩ := hq
    have hqpos : (0 : ℝ) < (q : ℝ) := by
      have : 0 < q := hqp.pos
      exact_mod_cast this
    field_simp
  -- step 4: the constant is nonnegative
  have hKnonneg : 0 ≤ (3 / 2) * twinConst * localFactor N * (N : ℝ) / L ^ 2 := by
    have ht : 0 ≤ twinConst := twinConst_nonneg
    have hd : 0 ≤ localFactor N := localFactor_nonneg N
    have hfrac : 0 ≤ (N : ℝ) / L ^ 2 := div_nonneg hNpos.le hL2pos.le
    have : 0 ≤ (3 / 2 : ℝ) * twinConst * localFactor N := by positivity
    calc (0 : ℝ) ≤ (3 / 2 : ℝ) * twinConst * localFactor N * ((N : ℝ) / L ^ 2) :=
          mul_nonneg this hfrac
      _ = (3 / 2) * twinConst * localFactor N * (N : ℝ) / L ^ 2 := by ring
  -- step 5: put the harmonic bound in
  have hharmN : (∑ q ∈ band N, (1 : ℝ) / (q : ℝ)) ≤ 5 / 12 := hB N hNB
  have hstep2 : ((3 / 2) * twinConst * localFactor N * (N : ℝ) / L ^ 2) *
      (∑ q ∈ band N, (1 : ℝ) / (q : ℝ)) ≤
      ((3 / 2) * twinConst * localFactor N * (N : ℝ) / L ^ 2) * (5 / 12) :=
    mul_le_mul_of_nonneg_left hharmN hKnonneg
  -- step 6: close
  have hfinal : ((3 / 2) * twinConst * localFactor N * (N : ℝ) / L ^ 2) * (5 / 12) =
      (5 / 8) * twinConst * localFactor N * (N : ℝ) / L ^ 2 := by
    field_simp
    ring
  rw [hLdef] at hfinal ⊢
  calc ((targetSet N).card : ℝ)
      ≤ ∑ q ∈ band N, ((fiber N q).card : ℝ) := hcardR
    _ ≤ ∑ q ∈ band N, (3 / 2) * twinConst * localFactor N * (N : ℝ) /
          ((q : ℝ) * Real.log (N : ℝ) ^ 2) := hstep
    _ = ((3 / 2) * twinConst * localFactor N * (N : ℝ) / (Real.log (N : ℝ)) ^ 2) *
          (∑ q ∈ band N, (1 : ℝ) / (q : ℝ)) := hfac
    _ ≤ ((3 / 2) * twinConst * localFactor N * (N : ℝ) / (Real.log (N : ℝ)) ^ 2) * (5 / 12) :=
          hstep2
    _ = (5 / 8) * twinConst * localFactor N * (N : ℝ) / (Real.log (N : ℝ)) ^ 2 := hfinal

/-- The frozen proposition of the task, derived from the two analytic inputs. -/
theorem conditional_reduction
    (hcount : ∃ NA : ℕ, ∀ N : ℕ, NA ≤ N → Even N → ∀ q : ℕ, q.Prime → N < q ^ 6 → q ^ 4 ≤ N →
      ((fiber N q).card : ℝ) ≤
        (3 / 2) * twinConst * localFactor N * (N : ℝ) / ((q : ℝ) * (Real.log (N : ℝ)) ^ 2))
    (hharm : ∃ NB : ℕ, ∀ N : ℕ, NB ≤ N → (∑ q ∈ band N, (1 : ℝ) / (q : ℝ)) ≤ 5 / 12) :
    by
    classical
    exact
      let C₀ : ℝ := ∏' p : ℕ, if p.Prime ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1
      ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ N ≥ N₀, Even N →
        let S := (Finset.range (N + 1)).filter (fun p =>
          let q := (N - p).minFac
          p.Prime ∧ N ≤ 4 * p ∧ 4 * p ≤ 3 * N ∧ q.Prime ∧ Nat.Prime ((N - p) / q) ∧
            N < q ^ 6 ∧ q ^ 4 ≤ N)
        let D : ℝ := ∏ p ∈ N.primeFactors.filter (fun p => 2 < p),
          ((p : ℝ) - 1) / ((p : ℝ) - 2)
        (S.card : ℝ) ≤ (5 / 8 : ℝ) * C₀ * D * (N : ℝ) / (Real.log (N : ℝ)) ^ 2 := by
  obtain ⟨N₀, hN₀⟩ := reduction_core hcount hharm
  exact ⟨N₀, hN₀⟩

end ChenSmallFactorCapReduction
