/-
Copyright (c) 2026 wjc1207. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Logarithmic divisor depth and mixed finite differences.

This module provides reusable alternating finite-difference identities on a
finite index set, and applies them to the Möbius logarithmic-depth divisor sum.
If a natural number is squarefree and has at least three distinct prime factors,
that sum vanishes.  The result records mixed cancellation across all divisors;
it is not an assertion about any fixed cutoff, prime distribution, or support
fraction.  No GRH, short-window prime theorem, or external axiom is used.

Attribution: independently packaged by @wjc1207 from this general finite-difference
analysis, with Kimi assistance.  Pure Mathlib only.
-/
import Mathlib

/-!
# Finite differences behind logarithmic depth conservation

For a squarefree integer with at least three distinct prime factors, the
logarithmically depth-integrated Vaughan tail is a third mixed finite
difference of a bilinear function. This file proves the relevant general
finite-difference identities. The arithmetic interpretation and the still
open fixed-cutoff estimate are documented separately.
-/

open scoped BigOperators
open Finset

namespace GoldbachCircleToolkit.DepthConservation

variable {ι : Type*} [DecidableEq ι]

/-- The signed logarithmic-depth divisor sum.  Its definition is finite,
contains every divisor and makes no choice of a cutoff. -/
noncomputable def depthSum (n : ℕ) : ℝ :=
  ∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℝ) *
    Real.log (n / d : ℕ) * Real.log d

/-- Zeroth alternating finite difference over a finite set. -/
noncomputable def altConst (s : Finset ι) : ℝ :=
  ∑ D ∈ s.powerset, (-1 : ℝ) ^ D.card

/-- First alternating finite difference of a linear functional. -/
noncomputable def altLinear (s : Finset ι) (a : ι → ℝ) : ℝ :=
  ∑ D ∈ s.powerset, (-1 : ℝ) ^ D.card * ∑ i ∈ D, a i

/-- Mixed alternating finite difference of a product of two linear forms. -/
noncomputable def altBilinear (s : Finset ι) (a b : ι → ℝ) : ℝ :=
  ∑ D ∈ s.powerset,
    (-1 : ℝ) ^ D.card * (∑ i ∈ D, a i) * (∑ j ∈ D, b j)

/-- A nonempty zeroth alternating difference vanishes. -/
theorem altConst_eq_zero {s : Finset ι} (hs : s.Nonempty) :
    altConst s = 0 := by
  have h := Finset.sum_powerset_neg_one_pow_card_of_nonempty (x := s) hs
  have hr := congrArg (fun z : ℤ => (z : ℝ)) h
  simpa only [altConst, Int.cast_sum, Int.cast_pow, Int.cast_neg, Int.cast_one,
    Int.cast_zero] using hr

/-- Insertion recurrence for the first finite difference. -/
theorem altLinear_insert {x : ι} {s : Finset ι} (hx : x ∉ s) (a : ι → ℝ) :
    altLinear (insert x s) a = -a x * altConst s := by
  classical
  unfold altLinear altConst
  rw [Finset.sum_powerset_insert hx]
  have hterm (D : Finset ι) (hD : D ∈ s.powerset) :
      (-1 : ℝ) ^ (insert x D).card * ∑ i ∈ insert x D, a i =
        -(((-1 : ℝ) ^ D.card * a x) +
          ((-1 : ℝ) ^ D.card * ∑ i ∈ D, a i)) := by
    have hxD : x ∉ D := fun h => hx (Finset.mem_powerset.mp hD h)
    rw [Finset.card_insert_of_notMem hxD, Finset.sum_insert hxD, pow_succ]
    ring
  rw [Finset.sum_congr rfl hterm]
  rw [Finset.sum_neg_distrib, Finset.sum_add_distrib, ← Finset.sum_mul]
  ring

/-- Every first difference on at least two indices vanishes. -/
theorem altLinear_eq_zero_of_two_le_card {s : Finset ι}
    (hs : 2 ≤ s.card) (a : ι → ℝ) : altLinear s a = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp at hs
  | @insert x s hx ih =>
      rw [altLinear_insert hx]
      have hs0 : s.Nonempty := by
        rw [Finset.card_insert_of_notMem hx] at hs
        exact Finset.card_pos.mp (by omega)
      rw [altConst_eq_zero hs0, mul_zero]

/-- Insertion recurrence for the mixed second finite difference. -/
theorem altBilinear_insert {x : ι} {s : Finset ι} (hx : x ∉ s)
    (a b : ι → ℝ) :
    altBilinear (insert x s) a b =
      -(a x * b x) * altConst s - a x * altLinear s b -
        b x * altLinear s a := by
  classical
  unfold altBilinear altLinear altConst
  rw [Finset.sum_powerset_insert hx]
  have hterm (D : Finset ι) (hD : D ∈ s.powerset) :
      (-1 : ℝ) ^ (insert x D).card *
          (∑ i ∈ insert x D, a i) * (∑ j ∈ insert x D, b j) =
        -(((-1 : ℝ) ^ D.card * a x * b x) +
          ((-1 : ℝ) ^ D.card * a x * ∑ j ∈ D, b j) +
          ((-1 : ℝ) ^ D.card * b x * ∑ i ∈ D, a i) +
          ((-1 : ℝ) ^ D.card * (∑ i ∈ D, a i) * ∑ j ∈ D, b j)) := by
    have hxD : x ∉ D := fun h => hx (Finset.mem_powerset.mp hD h)
    rw [Finset.card_insert_of_notMem hxD, Finset.sum_insert hxD,
      Finset.sum_insert hxD, pow_succ]
    ring
  rw [Finset.sum_congr rfl hterm]
  simp only [Finset.sum_add_distrib, Finset.sum_neg_distrib]
  have hb :
      (∑ D ∈ s.powerset, (-1 : ℝ) ^ D.card * a x * ∑ j ∈ D, b j) =
        a x * (∑ D ∈ s.powerset, (-1 : ℝ) ^ D.card * ∑ j ∈ D, b j) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro D hD
    ring
  have ha :
      (∑ D ∈ s.powerset, (-1 : ℝ) ^ D.card * b x * ∑ i ∈ D, a i) =
        b x * (∑ D ∈ s.powerset, (-1 : ℝ) ^ D.card * ∑ i ∈ D, a i) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro D hD
    ring
  rw [← Finset.sum_mul, ← Finset.sum_mul, hb, ha]
  ring

/-- The mixed second difference is zero from three indices onwards. -/
theorem altBilinear_eq_zero_of_three_le_card {s : Finset ι}
    (hs : 3 ≤ s.card) (a b : ι → ℝ) : altBilinear s a b = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp at hs
  | @insert x s hx ih =>
      have hs2 : 2 ≤ s.card := by
        rw [Finset.card_insert_of_notMem hx] at hs
        omega
      have hs0 : s.Nonempty := Finset.card_pos.mp (by omega)
      rw [altBilinear_insert hx, altConst_eq_zero hs0,
        altLinear_eq_zero_of_two_le_card hs2,
        altLinear_eq_zero_of_two_le_card hs2]
      ring

/-- The one-index evaluation of the mixed difference. -/
theorem altBilinear_singleton (x : ι) (a b : ι → ℝ) :
    altBilinear {x} a b = -(a x * b x) := by
  classical
  have h := altBilinear_insert (x := x) (s := (∅ : Finset ι)) (by simp) a b
  simpa [altConst, altLinear] using h

/-- On a squarefree integer with at least three distinct prime factors, the
full logarithmic-depth alternating divisor sum vanishes. -/
theorem squarefree_depthSum_eq_zero_of_three_le_card {n : ℕ}
    (hn : Squarefree n) (hcard : 3 ≤ n.primeFactors.card) :
    depthSum n = 0 := by
  classical
  change (∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℝ) *
    Real.log (n / d : ℕ) * Real.log d) = 0
  rw [← Nat.divisors_filter_squarefree_of_squarefree hn,
    Nat.sum_divisors_filter_squarefree hn.ne_zero, Nat.factors_eq]
  calc
    (∑ D ∈ n.primeFactors.powerset,
        (ArithmeticFunction.moebius D.val.prod : ℝ) *
          Real.log (n / D.val.prod : ℕ) * Real.log D.val.prod) =
        ∑ D ∈ n.primeFactors.powerset,
          (Real.log n * ((-1 : ℝ) ^ D.card * ∑ p ∈ D, Real.log p) -
            ((-1 : ℝ) ^ D.card * (∑ p ∈ D, Real.log p) *
              (∑ q ∈ D, Real.log q))) := by
      apply Finset.sum_congr rfl
      intro D hD
      have hDsub : D ⊆ n.primeFactors := Finset.mem_powerset.mp hD
      have hprime : ∀ p ∈ D, p.Prime := fun p hp =>
        Nat.prime_of_mem_primeFactors (hDsub hp)
      have hmu : (ArithmeticFunction.moebius D.val.prod : ℝ) =
          (-1 : ℝ) ^ D.card := by
        rw [D.prod_val]
        let f : ArithmeticFunction ℝ := ArithmeticFunction.moebius
        change f (∏ p ∈ D, p) = (-1 : ℝ) ^ D.card
        have hf : f.IsMultiplicative := by
          dsimp [f]
          exact ArithmeticFunction.isMultiplicative_moebius.intCast
        rw [hf.map_prod_of_prime D hprime]
        calc
          (∏ p ∈ D, f p) = ∏ _p ∈ D, (-1 : ℝ) := by
            apply Finset.prod_congr rfl
            intro p hp
            simp [f, ArithmeticFunction.intCoe_apply,
              ArithmeticFunction.moebius_apply_prime (hprime p hp)]
          _ = (-1 : ℝ) ^ D.card := by simp
      have hprodpos : 0 < ∏ p ∈ D, p :=
        Finset.prod_pos (fun p hp => (hprime p hp).pos)
      have hdnonzero : D.val.prod ≠ 0 := by
        rw [D.prod_val]
        exact hprodpos.ne'
      have hdreal : (D.val.prod : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hdnonzero
      have hnreal : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne_zero
      have hlogprod : Real.log D.val.prod = ∑ p ∈ D, Real.log p := by
        rw [D.prod_val, Nat.cast_prod,
          Real.log_prod (fun p hp => by exact_mod_cast (hprime p hp).ne_zero)]
        simp only [id_eq]
      have hlogquot : Real.log (n / D.val.prod : ℕ) =
          Real.log n - ∑ p ∈ D, Real.log p := by
        rw [Nat.cast_div (by
          rw [D.prod_val, ← Nat.prod_primeFactors_of_squarefree hn]
          exact Finset.prod_dvd_prod_of_subset D n.primeFactors id hDsub) hdreal,
          Real.log_div hnreal hdreal, hlogprod]
      rw [hmu, hlogquot, hlogprod]
      ring
    _ = Real.log n * altLinear n.primeFactors (fun p => Real.log p) -
        altBilinear n.primeFactors (fun p => Real.log p) (fun p => Real.log p) := by
      simp only [altLinear, altBilinear, Finset.mul_sum, Finset.sum_sub_distrib]
    _ = 0 := by
      have htwo : 2 ≤ n.primeFactors.card := by omega
      rw [altLinear_eq_zero_of_two_le_card htwo,
        altBilinear_eq_zero_of_three_le_card hcard]
      ring

end GoldbachCircleToolkit.DepthConservation
