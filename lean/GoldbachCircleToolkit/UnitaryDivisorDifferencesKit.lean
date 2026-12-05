import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
/-! 用完整质数幂的子集装配有限差分与带中心项的互补半和。 ZanyDReam 工作区的 Lean 实现；来源见归属卡。 -/

namespace GoldbachCircleToolkit
section
/-! Alternating polynomial sums and reflection on a finite family of marked factors. -/

open scoped BigOperators
open Polynomial

namespace UnitaryDivisorDifferences

variable {I : Type*} [DecidableEq I]

/-- The alternating subset sum with an arbitrary real displacement on each label. -/
noncomputable def alternating (D : Finset I) (w : I → ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∑ S ∈ D.powerset, (-1 : ℝ) ^ S.card * f (x + ∑ i ∈ S, w i)

/-- Inserting a free label takes one backward difference with that label's own step. -/
theorem alternating_insert (D : Finset I) (w : I → ℝ) (f : ℝ → ℝ) (x : ℝ)
    {i : I} (hi : i ∉ D) :
    alternating (insert i D) w f x =
      alternating D w (fun y => f y - f (y + w i)) x := by
  unfold alternating
  rw [Finset.sum_powerset_insert hi, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun S hS => ?_
  have hiS : i ∉ S := fun hm => hi ((Finset.mem_powerset.mp hS) hm)
  rw [Finset.card_insert_of_notMem hiS, Finset.sum_insert hiS, pow_succ]
  have harg : x + (w i + ∑ j ∈ S, w j) = x + (∑ j ∈ S, w j) + w i := by ring
  rw [harg]
  ring

private theorem degree_sub_shift_lt (P : ℝ[X]) (hP : P ≠ 0) (t : ℝ) :
    (P - P.comp (X + C t)).degree < P.degree := by
  have hlead : (P.comp (X + C t)).leadingCoeff = P.leadingCoeff := by
    rw [leadingCoeff_comp (by simp), (monic_X_add_C t).leadingCoeff,
      one_pow, mul_one]
  have hcomp : P.comp (X + C t) ≠ 0 := by
    intro hz
    rw [hz, leadingCoeff_zero] at hlead
    exact hP (leadingCoeff_eq_zero.mp hlead.symm)
  have hdegree : P.degree = (P.comp (X + C t)).degree := by
    rw [degree_eq_natDegree hP, degree_eq_natDegree hcomp, natDegree_comp, natDegree_X_add_C, mul_one]
  exact degree_sub_lt_left hdegree hP hlead.symm

/-- More free labels than the polynomial degree force the full alternating
sum to vanish, even when the label displacements are unequal. -/
theorem alternating_polynomial_eq_zero (D : Finset I) (w : I → ℝ) (P : ℝ[X]) (x : ℝ)
    (hP : P.natDegree < D.card) : alternating D w P.eval x = 0 := by
  induction D using Finset.induction_on generalizing P with
  | empty => simp at hP
  | insert i D hi ih =>
    let Q := P - P.comp (X + C (w i))
    have heval : (fun y => P.eval y - P.eval (y + w i)) = Q.eval := by
      funext y
      simp [Q]
    rw [alternating_insert D w P.eval x hi, heval]
    by_cases hQ : Q = 0
    · simp [hQ, alternating]
    · have hPn : P ≠ 0 := by
        intro hz
        exact hQ (by simp [Q, hz])
      have hdeg := degree_sub_shift_lt P hPn (w i)
      change Q.degree < P.degree at hdeg
      rw [degree_eq_natDegree hQ, degree_eq_natDegree hPn] at hdeg
      have hnat : Q.natDegree < P.natDegree := by exact_mod_cast hdeg
      rw [Finset.card_insert_of_notMem hi] at hP
      exact ih Q (hnat.trans_le (Nat.lt_succ_iff.mp hP))

/-- Center the subset's sum so that the complement reflects it about zero. -/
noncomputable def centeredMark (D : Finset I) (w : I → ℝ) (S : Finset I) : ℝ :=
  2 * (∑ i ∈ S, w i) - ∑ i ∈ D, w i

/-- The centered marks also annihilate all polynomials below the label count. -/
theorem signed_centered_polynomial_eq_zero (D : Finset I) (w : I → ℝ) (P : ℝ[X])
    (hP : P.natDegree < D.card) :
    (∑ S ∈ D.powerset, (-1 : ℝ) ^ S.card * P.eval (centeredMark D w S)) = 0 := by
  have h := alternating_polynomial_eq_zero D (fun i => 2 * w i) P (-(∑ i ∈ D, w i)) hP
  simpa only [alternating, centeredMark, ← Finset.mul_sum, sub_eq_add_neg,
    add_comm (-(∑ i ∈ D, w i))] using h

theorem centeredMark_complement (D : Finset I) (w : I → ℝ) {S : Finset I} (hS : S ⊆ D) :
    centeredMark D w (D \ S) = -centeredMark D w S := by
  have hsplit := Finset.sum_sdiff hS (f := w)
  unfold centeredMark
  linarith only [hsplit]

/-- If the test's reflection sign agrees with the ambient parity, the full
signed summand stays unchanged under taking complements. -/
theorem signed_test_complement (D : Finset I) (w : I → ℝ) (f : ℝ → ℝ)
    (hparity : ∀ y, f (-y) = (-1 : ℝ) ^ D.card * f y) {S : Finset I} (hS : S ⊆ D) :
    (-1 : ℝ) ^ (D \ S).card * f (centeredMark D w (D \ S)) =
      (-1 : ℝ) ^ S.card * f (centeredMark D w S) := by
  have hcards : (D \ S).card + S.card = D.card := by
    rw [Finset.card_sdiff_of_subset hS, Nat.sub_add_cancel (Finset.card_le_card hS)]
  have hsign : (-1 : ℝ) ^ D.card = (-1 : ℝ) ^ (D \ S).card * (-1 : ℝ) ^ S.card := by
    rw [← pow_add, hcards]
  rw [centeredMark_complement D w hS, hparity, hsign, ← mul_assoc, ← mul_assoc, ← mul_pow]
  simp

/-- Complement pairs place one term in each strict half. The central terms
are kept explicitly so the identity also applies if some marks tie. -/
theorem sum_eq_twice_negative_add_center (D : Finset I) (g F : Finset I → ℝ)
    (hg : ∀ S ⊆ D, g (D \ S) = -g S) (hF : ∀ S ⊆ D, F (D \ S) = F S) :
    (∑ S ∈ D.powerset, F S) =
      2 * (∑ S ∈ D.powerset.filter (fun S => g S < 0), F S) +
        ∑ S ∈ D.powerset.filter (fun S => g S = 0), F S := by
  have hhalf : (∑ S ∈ D.powerset.filter (fun S => 0 < g S), F S) =
      ∑ S ∈ D.powerset.filter (fun S => g S < 0), F S := by
    refine Finset.sum_bij' (fun S _ => D \ S) (fun S _ => D \ S) ?_ ?_ ?_ ?_ ?_
    · intro S hS
      obtain ⟨hS, hside⟩ := Finset.mem_filter.mp hS
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.sdiff_subset, ?_⟩
      rw [hg S (Finset.mem_powerset.mp hS)]
      exact neg_neg_of_pos hside
    · intro S hS
      obtain ⟨hS, hside⟩ := Finset.mem_filter.mp hS
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.sdiff_subset, ?_⟩
      rw [hg S (Finset.mem_powerset.mp hS)]
      exact neg_pos_of_neg hside
    · intro S hS
      exact Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1)
    · intro S hS
      exact Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1)
    · intro S hS
      exact (hF S (Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1)).symm
  have hsplit : (∑ S ∈ D.powerset, F S) =
      (∑ S ∈ D.powerset.filter (fun S => g S < 0), F S) +
        (∑ S ∈ D.powerset.filter (fun S => g S = 0), F S) +
          ∑ S ∈ D.powerset.filter (fun S => 0 < g S), F S := by
    simp_rw [Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun S _ => ?_
    rcases lt_trichotomy (g S) 0 with hs | hs | hs
    · simp [hs, hs.ne, not_lt_of_ge hs.le]
    · simp [hs]
    · simp [hs, hs.ne', not_lt_of_ge hs.le]
  rw [hsplit, hhalf]
  ring

/-- Same-parity tests on the centered marks have twice the strict lower
half-sum, plus the part on the central mark. -/
theorem signed_test_half_sum (D : Finset I) (w : I → ℝ) (f : ℝ → ℝ)
    (hparity : ∀ y, f (-y) = (-1 : ℝ) ^ D.card * f y) :
    (∑ S ∈ D.powerset, (-1 : ℝ) ^ S.card * f (centeredMark D w S)) =
      2 * (∑ S ∈ D.powerset.filter (fun S => centeredMark D w S < 0),
        (-1 : ℝ) ^ S.card * f (centeredMark D w S)) +
      ∑ S ∈ D.powerset.filter (fun S => centeredMark D w S = 0),
        (-1 : ℝ) ^ S.card * f (centeredMark D w S) :=
  sum_eq_twice_negative_add_center D (centeredMark D w) _
    (fun _ hS => centeredMark_complement D w hS)
    (fun _ hS => signed_test_complement D w f hparity hS)

/-- The product assigns a whole prime power to each selected prime label. -/
def primePowerProduct (N : ℕ) (S : Finset ℕ) : ℕ :=
  ∏ p ∈ S, p ^ N.factorization p

/-- The selected whole prime powers and the complementary whole powers
constitute a coprime split of a nonzero integer. -/
theorem primePowerProduct_subset_split {N : ℕ} (hN : N ≠ 0) {S : Finset ℕ}
    (hS : S ⊆ N.primeFactors) :
    primePowerProduct N S * primePowerProduct N (N.primeFactors \ S) = N ∧
      (primePowerProduct N S).Coprime (primePowerProduct N (N.primeFactors \ S)) := by
  constructor
  · unfold primePowerProduct
    rw [mul_comm, Finset.prod_sdiff hS]
    exact (Nat.prod_primeFactors_pow_factorization hN).symm
  · apply Nat.coprime_prod_left_iff.mpr
    intro p hp
    apply Nat.coprime_prod_right_iff.mpr
    intro q hq
    obtain ⟨hqN, hqS⟩ := Finset.mem_sdiff.mp hq
    exact Nat.coprime_pow_primes _ _ (Nat.prime_of_mem_primeFactors (hS hp))
      (Nat.prime_of_mem_primeFactors hqN) (fun hpq => hqS (hpq ▸ hp))

private theorem primePowerProduct_primeFactors_of_coprime {d e : ℕ}
    (hd : d ≠ 0) (he : e ≠ 0) (hde : d.Coprime e) :
    primePowerProduct (d * e) d.primeFactors = d := by
  calc
    _ = ∏ p ∈ d.primeFactors, p ^ d.factorization p := by
      unfold primePowerProduct
      refine Finset.prod_congr rfl fun p hp => ?_
      have hnmem : p ∉ e.primeFactors := fun hpe =>
        Finset.disjoint_left.mp hde.disjoint_primeFactors hp hpe
      have hz : e.factorization p = 0 := Finsupp.notMem_support_iff.mp (by simpa using hnmem)
      rw [Nat.factorization_mul hd he, Finsupp.add_apply, hz, add_zero]
    _ = d := (Nat.prod_primeFactors_pow_factorization hd).symm

/-- Conversely, a coprime factorization chooses one subset of whole prime
powers and assigns all remaining prime powers to the other factor. -/
theorem coprime_factors_eq_primePower_subsets {d e : ℕ} (hd : d ≠ 0) (he : e ≠ 0)
    (hde : d.Coprime e) :
    ∃ S ⊆ (d * e).primeFactors, primePowerProduct (d * e) S = d ∧
      primePowerProduct (d * e) ((d * e).primeFactors \ S) = e := by
  refine ⟨d.primeFactors, ?_, primePowerProduct_primeFactors_of_coprime hd he hde, ?_⟩
  · rw [Nat.primeFactors_mul hd he]
    exact Finset.subset_union_left
  · rw [Nat.primeFactors_mul hd he, Finset.union_sdiff_cancel_left hde.disjoint_primeFactors]
    simpa only [mul_comm e d] using primePowerProduct_primeFactors_of_coprime he hd hde.symm

/-- The real displacement is the logarithm of the whole selected prime power. -/
theorem log_primePowerProduct_eq_sum (N : ℕ) {S : Finset ℕ} (hS : S ⊆ N.primeFactors) :
    Real.log (primePowerProduct N S : ℝ) =
      ∑ p ∈ S, Real.log ((p ^ N.factorization p : ℕ) : ℝ) := by
  unfold primePowerProduct
  rw [Nat.cast_prod]
  exact Real.log_prod fun p hp => Nat.cast_ne_zero.mpr
    (pow_ne_zero _ (Nat.prime_of_mem_primeFactors (hS hp)).ne_zero)

/-- Direct application of finite differences to logarithms of the coprime
divisors indexed by the whole prime powers. -/
theorem alternating_log_primePower_eq_zero (N : ℕ) (P : ℝ[X]) (x : ℝ)
    (hP : P.natDegree < N.primeFactors.card) :
    (∑ S ∈ N.primeFactors.powerset, (-1 : ℝ) ^ S.card *
      P.eval (x + Real.log (primePowerProduct N S : ℝ))) = 0 := by
  calc
    _ = alternating N.primeFactors (fun p => Real.log ((p ^ N.factorization p : ℕ) : ℝ)) P.eval x := by
      unfold alternating
      refine Finset.sum_congr rfl fun S hS => ?_
      rw [log_primePowerProduct_eq_sum N (Finset.mem_powerset.mp hS)]
    _ = _ := alternating_polynomial_eq_zero _ _ P x hP

end UnitaryDivisorDifferences
end
end GoldbachCircleToolkit
