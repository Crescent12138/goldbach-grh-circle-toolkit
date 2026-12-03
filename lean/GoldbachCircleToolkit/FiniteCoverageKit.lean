/-
Copyright (c) 2026 Tsuihanxx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Moment bounds for the number of finite weights above a threshold, an exact
pairwise-square formula for the support bound, and its equality criterion.
-/
import Mathlib

open scoped BigOperators

namespace GoldbachCircleToolkit.FiniteCoverage

/-- Lower-bound the number of weights above a threshold using the first two moments. -/
theorem threshold_coverage_bound {α : Type*} (s : Finset α) (r : α → ℝ) (t : ℝ) :
    (max 0 ((∑ i ∈ s, r i) - t * (s.card : ℝ))) ^ 2 ≤
      ((s.filter (fun i => t < r i)).card : ℝ) *
        ((∑ i ∈ s, (r i) ^ 2) - 2 * t * (∑ i ∈ s, r i) + t ^ 2 * (s.card : ℝ)) := by
  classical
  let u : Finset α := s.filter (fun i => t < r i)
  let z : α → ℝ := fun i => r i - t

  have hu_mem (i : α) : i ∈ u ↔ i ∈ s ∧ t < r i := by
    simp only [u, Finset.mem_filter]
  have hu_subset : u ⊆ s := by
    intro i hi
    exact ((hu_mem i).mp hi).1
  have hu_sum_nonneg : (0 : ℝ) ≤ ∑ i ∈ u, z i := by
    apply Finset.sum_nonneg
    intro i hi
    change (0 : ℝ) ≤ r i - t
    exact sub_nonneg.mpr (le_of_lt ((hu_mem i).mp hi).2)

  have hsum_le : (∑ i ∈ s, z i) ≤ ∑ i ∈ u, z i := by
    calc
      (∑ i ∈ s, z i) ≤
          (∑ i ∈ s, (if t < r i then z i else (0 : ℝ))) := by
        apply Finset.sum_le_sum
        intro i _
        by_cases h : t < r i
        · simp [h]
        · rw [ite_eq_right h]
          change r i - t ≤ (0 : ℝ)
          exact sub_nonpos.mpr (le_of_not_gt h)
      _ = (∑ i ∈ u, z i) := by
        simp only [u, Finset.sum_filter]

  have hmax_le : max (0 : ℝ) (∑ i ∈ s, z i) ≤ ∑ i ∈ u, z i :=
    max_le hu_sum_nonneg hsum_le
  have hmax_nonneg : (0 : ℝ) ≤ max (0 : ℝ) (∑ i ∈ s, z i) :=
    le_max_left _ _
  have hmax_sq :
      (max (0 : ℝ) (∑ i ∈ s, z i)) ^ 2 ≤ (∑ i ∈ u, z i) ^ 2 := by
    simpa only [pow_two] using
      (mul_le_mul hmax_le hmax_le hmax_nonneg hu_sum_nonneg)
  have hcheb :
      (∑ i ∈ u, z i) ^ 2 ≤ (u.card : ℝ) * (∑ i ∈ u, (z i) ^ 2) :=
    sq_sum_le_card_mul_sum_sq (s := u) (f := z)
  have hsq_sum_le : (∑ i ∈ u, (z i) ^ 2) ≤ ∑ i ∈ s, (z i) ^ 2 := by
    apply Finset.sum_le_sum_of_subset_of_nonneg hu_subset
    intro i _ _
    exact sq_nonneg (z i)
  have hcard_nonneg : (0 : ℝ) ≤ (u.card : ℝ) := by positivity
  have hbound :
      (max (0 : ℝ) (∑ i ∈ s, z i)) ^ 2 ≤
        (u.card : ℝ) * (∑ i ∈ s, (z i) ^ 2) :=
    hmax_sq.trans (hcheb.trans (mul_le_mul_of_nonneg_left hsq_sum_le hcard_nonneg))

  have hsum_const (c : ℝ) : (∑ _i ∈ s, c) = c * (s.card : ℝ) := by
    simpa only [Finset.sum_const, nsmul_eq_mul] using (mul_comm (s.card : ℝ) c)
  have hfirst : (∑ i ∈ s, z i) = (∑ i ∈ s, r i) - t * (s.card : ℝ) := by
    simp only [z, Finset.sum_sub_distrib, hsum_const]
  have hsecond :
      (∑ i ∈ s, (z i) ^ 2) =
        (∑ i ∈ s, (r i) ^ 2) - 2 * t * (∑ i ∈ s, r i) + t ^ 2 * (s.card : ℝ) := by
    calc
      (∑ i ∈ s, (z i) ^ 2) =
          (∑ i ∈ s, ((r i) ^ 2 - (2 : ℝ) * t * r i + t ^ 2)) := by
        apply Finset.sum_congr rfl
        intro i _
        change (r i - t) ^ 2 = (r i) ^ 2 - (2 : ℝ) * t * r i + t ^ 2
        ring
      _ = (∑ i ∈ s, (r i) ^ 2) - 2 * t * (∑ i ∈ s, r i) +
          t ^ 2 * (s.card : ℝ) := by
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, hsum_const, Finset.mul_sum]
  simpa only [u, hfirst, hsecond] using hbound

/-- Specialize to the support of nonnegative weights. -/
theorem positive_coverage_bound {α : Type*} (s : Finset α) (r : α → ℝ)
    (hr : ∀ i ∈ s, 0 ≤ r i) :
    (∑ i ∈ s, r i) ^ 2 ≤
      ((s.filter (fun i => 0 < r i)).card : ℝ) * ∑ i ∈ s, (r i) ^ 2 := by
  have hsum_nonneg : (0 : ℝ) ≤ ∑ i ∈ s, r i := Finset.sum_nonneg hr
  simpa only [pow_two, mul_zero, zero_mul, sub_zero, add_zero, max_eq_right hsum_nonneg] using
    (threshold_coverage_bound s r (0 : ℝ))

/-- Express the slack in the squared-sum support bound as half the sum of squared pairwise differences. -/
theorem double_support_slack_eq_pairwise_squares {α : Type*} (s : Finset α) (r : α → ℝ) :
    2 * (((s.filter (fun i => r i ≠ 0)).card : ℝ) *
      (∑ i ∈ s, (r i) ^ 2) - (∑ i ∈ s, r i) ^ 2) =
    ∑ i ∈ s.filter (fun i => r i ≠ 0), ∑ j ∈ s.filter (fun j => r j ≠ 0),
      (r i - r j) ^ 2 := by
  let u := s.filter (fun i => r i ≠ 0)
  have hsum : (∑ i ∈ u, r i) = ∑ i ∈ s, r i := by
    simp only [u, Finset.sum_filter]
    refine Finset.sum_congr rfl ?_
    intro i hi
    by_cases h : r i = 0 <;> simp [h]
  have hsum_sq : (∑ i ∈ u, (r i) ^ 2) = ∑ i ∈ s, (r i) ^ 2 := by
    simp only [u, Finset.sum_filter]
    refine Finset.sum_congr rfl ?_
    intro i hi
    by_cases h : r i = 0 <;> simp [h, pow_two]
  change 2 * ((u.card : ℝ) * (∑ i ∈ s, (r i) ^ 2) - (∑ i ∈ s, r i) ^ 2) =
    ∑ i ∈ u, ∑ j ∈ u, (r i - r j) ^ 2
  rw [← hsum, ← hsum_sq]
  let n : ℝ := (u.card : ℝ)
  let m : ℝ := ∑ i ∈ u, r i
  let q : ℝ := ∑ i ∈ u, (r i) ^ 2
  change 2 * (n * q - m ^ 2) = ∑ i ∈ u, ∑ j ∈ u, (r i - r j) ^ 2
  have hconst (x : ℝ) : (∑ _i ∈ u, x) = n * x := by
    simp only [Finset.sum_const, nsmul_eq_mul, n]
  have hrow (i : α) :
      (∑ j ∈ u, (r i - r j) ^ 2) = n * (r i) ^ 2 + q - r i * (2 * m) := by
    calc
      (∑ j ∈ u, (r i - r j) ^ 2) =
          ∑ j ∈ u, ((r i) ^ 2 + (r j) ^ 2 - r i * (2 * r j)) := by
        refine Finset.sum_congr rfl ?_
        intro j hj
        ring
      _ = n * (r i) ^ 2 + q - r i * (2 * m) := by
        simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, hconst, q, m,
          Finset.mul_sum]
  have hscaled_sq : (∑ i ∈ u, n * (r i) ^ 2) = n * q := by
    simp only [q, Finset.mul_sum]
  have hcross : (∑ i ∈ u, r i * (2 * m)) = m * (2 * m) := by
    change (∑ i ∈ u, r i * (2 * m)) = (∑ i ∈ u, r i) * (2 * m)
    rw [Finset.sum_mul]
  calc
    2 * (n * q - m ^ 2) = n * q + n * q - m * (2 * m) := by ring
    _ = ∑ i ∈ u, (n * (r i) ^ 2 + q - r i * (2 * m)) := by
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, hscaled_sq, hconst, hcross]
    _ = ∑ i ∈ u, ∑ j ∈ u, (r i - r j) ^ 2 := by
      refine Finset.sum_congr rfl ?_
      intro i hi
      exact (hrow i).symm

/-- Equality in the support bound is equivalent to constant weights on the nonzero support. -/
theorem support_bound_eq_iff_constant {α : Type*} (s : Finset α) (r : α → ℝ) :
    ((s.filter (fun i => r i ≠ 0)).card : ℝ) * (∑ i ∈ s, (r i) ^ 2) =
        (∑ i ∈ s, r i) ^ 2 ↔
      ∀ i ∈ s, ∀ j ∈ s, r i ≠ 0 → r j ≠ 0 → r i = r j := by
  let u := s.filter (fun i => r i ≠ 0)
  let A : ℝ := (u.card : ℝ) * (∑ i ∈ s, (r i) ^ 2)
  let B : ℝ := (∑ i ∈ s, r i) ^ 2
  change A = B ↔ ∀ i ∈ s, ∀ j ∈ s, r i ≠ 0 → r j ≠ 0 → r i = r j
  have hu (i : α) : i ∈ u ↔ i ∈ s ∧ r i ≠ 0 := by
    simp only [u, Finset.mem_filter]
  have hslack : 2 * (A - B) = ∑ i ∈ u, ∑ j ∈ u, (r i - r j) ^ 2 :=
    double_support_slack_eq_pairwise_squares s r
  constructor
  · classical
    intro h i hi j hj hri hrj
    have hiu : i ∈ u := (hu i).mpr ⟨hi, hri⟩
    have hju : j ∈ u := (hu j).mpr ⟨hj, hrj⟩
    have hzero : (∑ a ∈ u, ∑ b ∈ u, (r a - r b) ^ 2) = 0 := by
      simpa only [h, sub_self, mul_zero] using hslack.symm
    have hentry_nonneg : ∀ b ∈ u, 0 ≤ (r i - r b) ^ 2 :=
      fun b _ => sq_nonneg (r i - r b)
    have hrow_nonneg : ∀ a ∈ u, 0 ≤ ∑ b ∈ u, (r a - r b) ^ 2 := by
      intro a ha
      exact Finset.sum_nonneg (fun b _ => sq_nonneg (r a - r b))
    have hentry_le := Finset.single_le_sum hentry_nonneg hju
    have hrow_le := Finset.single_le_sum hrow_nonneg hiu
    have hnonpos : (r i - r j) ^ 2 ≤ 0 := by
      simpa only [hzero] using le_trans hentry_le hrow_le
    have hsquare : (r i - r j) ^ 2 = 0 := le_antisymm hnonpos (sq_nonneg _)
    rw [pow_two] at hsquare
    exact sub_eq_zero.mp ((mul_eq_zero.mp hsquare).elim id id)
  · intro h
    have hzero : (∑ i ∈ u, ∑ j ∈ u, (r i - r j) ^ 2) = 0 := by
      calc
        (∑ i ∈ u, ∑ j ∈ u, (r i - r j) ^ 2) =
            ∑ i ∈ u, ∑ j ∈ u, (0 : ℝ) := by
          refine Finset.sum_congr rfl ?_
          intro i hi
          refine Finset.sum_congr rfl ?_
          intro j hj
          obtain ⟨his, hri⟩ := (hu i).mp hi
          obtain ⟨hjs, hrj⟩ := (hu j).mp hj
          simp [h i his j hjs hri hrj, pow_two]
        _ = 0 := by simp
    have hmul : (2 : ℝ) * (A - B) = 0 := hslack.trans hzero
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left (by norm_num))

end GoldbachCircleToolkit.FiniteCoverage
