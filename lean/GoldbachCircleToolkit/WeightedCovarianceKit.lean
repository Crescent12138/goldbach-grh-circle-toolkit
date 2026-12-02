/-
Copyright (c) 2026 LiLiuSpectralResearch (LLSR). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Pure-Mathlib Lean 4.36.0 toolkit for weighted covariance, unknown common-shift
cancellation, and finite-window tail energy lower bounds:
- `weighted_centering_identity`: completing the square around the weighted mean
- `weighted_pairwise_variance_identity`: centered variance as ordered pairwise differences
- `weighted_unknown_shift_lower` & `weighted_unknown_shift_attains`: unknown-shift
  cancellation lower bound and exact attainment at `p = -weightedMean S w c`
- `weighted_covariance_quadratic_lower` & `weighted_covariance_dot_quadratic_lower`:
  directional quadratic-form Loewner lower bounds for any real test vector
- `weighted_covariance_translation_invariant`: translation invariance
- `weighted_energy_subwindow_lower`: subwindow lower bound with nonnegative omitted terms
- `weighted_increment_lower`: unknown initial-value energy lower bound from increments

Mathematical source: LLSR-SPEC-03-ATLAS (Proof.md Steps 19-21) /
CGandGameEngineLearner/goldbach-proofs#7446.
-/
import Mathlib

namespace GoldbachCircleToolkit.WeightedCovariance

open Finset
open scoped BigOperators RealInnerProductSpace

/-- Total weight `W = ∑ i ∈ S, w i`. -/
def totalWeight {ι : Type*} (S : Finset ι) (w : ι → ℝ) : ℝ :=
  ∑ i ∈ S, w i

/-- Weighted mean `c̄ = (∑ i ∈ S, w i)⁻¹ • ∑ i ∈ S, w i • c i`. -/
noncomputable def weightedMean {ι E : Type*} [AddCommMonoid E] [Module ℝ E]
    (S : Finset ι) (w : ι → ℝ) (c : ι → E) : E :=
  (totalWeight S w)⁻¹ • ∑ i ∈ S, w i • c i

/-- Shifted weighted squared energy `∑ i ∈ S, w i * ‖p + c i‖ ^ 2`. -/
noncomputable def weightedEnergy {ι E : Type*} [NormedAddCommGroup E]
    (S : Finset ι) (w : ι → ℝ) (c : ι → E) (p : E) : ℝ :=
  ∑ i ∈ S, w i * ‖p + c i‖ ^ 2

/-- Ordered-pair weighted covariance energy `(2 * W)⁻¹ * ∑ i ∈ S, ∑ j ∈ S, w i * w j * ‖c i - c j‖ ^ 2`. -/
noncomputable def weightedCovarianceEnergy {ι E : Type*} [NormedAddCommGroup E]
    (S : Finset ι) (w : ι → ℝ) (c : ι → E) : ℝ :=
  (2 * totalWeight S w)⁻¹ * ∑ i ∈ S, ∑ j ∈ S, w i * w j * ‖c i - c j‖ ^ 2

private theorem sum_weighted_sub_mean_eq_zero {ι E : Type*}
    [AddCommGroup E] [Module ℝ E]
    (S : Finset ι) (w : ι → ℝ) (c : ι → E) (hW : totalWeight S w ≠ 0) :
    (∑ i ∈ S, w i • (c i - weightedMean S w c)) = 0 := by
  have hsplit : (∑ i ∈ S, w i • (c i - weightedMean S w c)) =
      (∑ i ∈ S, w i • c i) - (∑ i ∈ S, w i • weightedMean S w c) := by
    simp [smul_sub, Finset.sum_sub_distrib]
  rw [hsplit, ← Finset.sum_smul]
  change (∑ i ∈ S, w i • c i) - totalWeight S w • ((totalWeight S w)⁻¹ • ∑ i ∈ S, w i • c i) = 0
  rw [smul_smul, mul_inv_cancel₀ hW, one_smul, sub_self]

/-- Core Theorem A: Weighted completing-the-square identity around the weighted mean
in an arbitrary real inner product space. -/
theorem weighted_centering_identity {ι E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (S : Finset ι) (w : ι → ℝ) (c : ι → E) (p : E) (hW : totalWeight S w ≠ 0) :
    weightedEnergy S w c p =
      totalWeight S w * ‖p + weightedMean S w c‖ ^ 2 +
        ∑ i ∈ S, w i * ‖c i - weightedMean S w c‖ ^ 2 := by
  unfold weightedEnergy
  set m := weightedMean S w c
  have hdecomp : ∀ i ∈ S,
      w i * ‖p + c i‖ ^ 2 =
        w i * ‖p + m‖ ^ 2 + 2 * ⟪p + m, w i • (c i - m)⟫ + w i * ‖c i - m‖ ^ 2 := by
    intro i _
    have hvec : p + c i = (p + m) + (c i - m) := by abel
    rw [hvec, norm_add_sq_real, real_inner_smul_right]
    ring
  rw [Finset.sum_congr rfl hdecomp, Finset.sum_add_distrib, Finset.sum_add_distrib]
  have h1 : (∑ i ∈ S, w i * ‖p + m‖ ^ 2) = totalWeight S w * ‖p + m‖ ^ 2 := by
    rw [← Finset.sum_mul]
    rfl
  have h2 : (∑ i ∈ S, 2 * ⟪p + m, w i • (c i - m)⟫) = 0 := by
    rw [← Finset.mul_sum, ← inner_sum]
    rw [sum_weighted_sub_mean_eq_zero S w c hW, inner_zero_right, mul_zero]
  rw [h1, h2, add_zero]

/-- Core Theorem B: Centered weighted variance equals the ordered pairwise
difference energy `(2 * W)⁻¹ * ∑ i ∈ S, ∑ j ∈ S, w i * w j * ‖c i - c j‖ ^ 2`. -/
theorem weighted_pairwise_variance_identity {ι E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (S : Finset ι) (w : ι → ℝ) (c : ι → E) (hW : totalWeight S w ≠ 0) :
    (∑ i ∈ S, w i * ‖c i - weightedMean S w c‖ ^ 2) =
      weightedCovarianceEnergy S w c := by
  unfold weightedCovarianceEnergy
  set m := weightedMean S w c
  have hpair : ∀ i ∈ S, ∀ j ∈ S,
      w i * w j * ‖c i - c j‖ ^ 2 =
        (w i * ‖c i - m‖ ^ 2) * w j - 2 * ⟪w i • (c i - m), w j • (c j - m)⟫ +
          w i * (w j * ‖c j - m‖ ^ 2) := by
    intro i _ j _
    have hvec : c i - c j = (c i - m) - (c j - m) := by abel
    rw [hvec, norm_sub_sq_real, real_inner_smul_left, real_inner_smul_right]
    ring
  have hsum : (∑ i ∈ S, ∑ j ∈ S, w i * w j * ‖c i - c j‖ ^ 2) =
      2 * totalWeight S w * (∑ i ∈ S, w i * ‖c i - m‖ ^ 2) := by
    calc
      (∑ i ∈ S, ∑ j ∈ S, w i * w j * ‖c i - c j‖ ^ 2)
          = ∑ i ∈ S, ∑ j ∈ S,
              ((w i * ‖c i - m‖ ^ 2) * w j - 2 * ⟪w i • (c i - m), w j • (c j - m)⟫ +
                w i * (w j * ‖c j - m‖ ^ 2)) := by
            refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => hpair i hi j hj
      _ = (∑ i ∈ S, ∑ j ∈ S, ((w i * ‖c i - m‖ ^ 2) * w j - 2 * ⟪w i • (c i - m), w j • (c j - m)⟫)) +
            (∑ i ∈ S, ∑ j ∈ S, w i * (w j * ‖c j - m‖ ^ 2)) := by
            simp_rw [Finset.sum_add_distrib]
      _ = ((∑ i ∈ S, ∑ j ∈ S, (w i * ‖c i - m‖ ^ 2) * w j) -
            (∑ i ∈ S, ∑ j ∈ S, 2 * ⟪w i • (c i - m), w j • (c j - m)⟫)) +
            (∑ i ∈ S, ∑ j ∈ S, w i * (w j * ‖c j - m‖ ^ 2)) := by
            simp_rw [Finset.sum_sub_distrib]
      _ = ((∑ i ∈ S, w i * ‖c i - m‖ ^ 2) * totalWeight S w - 0) +
            totalWeight S w * (∑ j ∈ S, w j * ‖c j - m‖ ^ 2) := by
            have ha : (∑ i ∈ S, ∑ j ∈ S, (w i * ‖c i - m‖ ^ 2) * w j) =
                (∑ i ∈ S, w i * ‖c i - m‖ ^ 2) * totalWeight S w := by
              simp_rw [← Finset.mul_sum]
              rw [← Finset.sum_mul]
              rfl
            have hb : (∑ i ∈ S, ∑ j ∈ S, 2 * ⟪w i • (c i - m), w j • (c j - m)⟫) = 0 := by
              simp_rw [← Finset.mul_sum, ← inner_sum]
              rw [sum_weighted_sub_mean_eq_zero S w c hW]
              simp
            have hc : (∑ i ∈ S, ∑ j ∈ S, w i * (w j * ‖c j - m‖ ^ 2)) =
                totalWeight S w * (∑ j ∈ S, w j * ‖c j - m‖ ^ 2) := by
              simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
              rfl
            rw [ha, hb, hc]
      _ = 2 * totalWeight S w * (∑ i ∈ S, w i * ‖c i - m‖ ^ 2) := by ring
  rw [hsum, ← mul_assoc, inv_mul_cancel₀ (mul_ne_zero two_ne_zero hW), one_mul]

/-- Unordered-pair (`Finset.range n`) form of the pairwise variance identity. -/
theorem weighted_pairwise_variance_range_eq {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (n : ℕ) (w : ℕ → ℝ) (c : ℕ → E) (hW : totalWeight (range n) w ≠ 0) :
    (∑ i ∈ range n, w i * ‖c i - weightedMean (range n) w c‖ ^ 2) =
      (totalWeight (range n) w)⁻¹ *
        ∑ i ∈ range n, ∑ j ∈ range i, w i * w j * ‖c i - c j‖ ^ 2 := by
  rw [weighted_pairwise_variance_identity (range n) w c hW]
  unfold weightedCovarianceEnergy
  have hdiag : ∀ i ∈ range n,
      (∑ j ∈ range n, w i * w j * ‖c i - c j‖ ^ 2) =
        (∑ j ∈ range i, w i * w j * ‖c i - c j‖ ^ 2) +
          (∑ j ∈ Ico (i + 1) n, w i * w j * ‖c i - c j‖ ^ 2) := by
    intro i hi
    have hin : i < n := mem_range.mp hi
    have hsplit1 : range n = range (i + 1) ∪ Ico (i + 1) n := by
      ext k
      simp only [mem_union, mem_range, mem_Ico]
      omega
    have hdisj1 : Disjoint (range (i + 1)) (Ico (i + 1) n) := by
      rw [Finset.disjoint_left]
      intro k hk1 hk2
      rw [mem_range] at hk1
      rw [mem_Ico] at hk2
      omega
    rw [hsplit1, Finset.sum_union hdisj1, Finset.sum_range_succ, sub_self, norm_zero,
      sq, mul_zero, mul_zero, add_zero]
  have hupper :
      (∑ i ∈ range n, ∑ j ∈ Ico (i + 1) n, w i * w j * ‖c i - c j‖ ^ 2) =
        ∑ i ∈ range n, ∑ j ∈ range i, w i * w j * ‖c i - c j‖ ^ 2 := by
    have hswap :
        (∑ i ∈ range n, ∑ j ∈ Ico (i + 1) n, w i * w j * ‖c i - c j‖ ^ 2) =
          ∑ j ∈ range n, ∑ i ∈ range j, w i * w j * ‖c i - c j‖ ^ 2 := by
      have h1 : ∀ i ∈ range n,
          (∑ j ∈ Ico (i + 1) n, w i * w j * ‖c i - c j‖ ^ 2) =
            ∑ j ∈ range n, (if i < j then w i * w j * ‖c i - c j‖ ^ 2 else 0) := by
        intro i _
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun j _ => rfl
        ext j
        simp only [mem_Ico, mem_filter, mem_range]
        omega
      have h2 : ∀ j ∈ range n,
          (∑ i ∈ range j, w i * w j * ‖c i - c j‖ ^ 2) =
            ∑ i ∈ range n, (if i < j then w i * w j * ‖c i - c j‖ ^ 2 else 0) := by
        intro j hj
        have hjn : j < n := mem_range.mp hj
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun i _ => rfl
        ext i
        simp only [mem_filter, mem_range]
        omega
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      exact Finset.sum_congr rfl fun j hj => (h2 j hj).symm
    rw [hswap]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    rw [norm_sub_rev]
    ring
  rw [Finset.sum_congr rfl hdiag, Finset.sum_add_distrib, hupper, ← two_mul]
  have hW' : (2 : ℝ) * totalWeight (range n) w ≠ 0 := mul_ne_zero two_ne_zero hW
  field_simp [hW, hW']

/-- Core Theorem C: Unknown common-shift cancellation lower bound.
For nonnegative weights with positive total weight, the shifted energy is bounded below
by the pairwise covariance energy regardless of the unknown shift `p`. -/
theorem weighted_unknown_shift_lower {ι E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (S : Finset ι) (w : ι → ℝ) (c : ι → E) (p : E)
    (hW : 0 < totalWeight S w) :
    weightedCovarianceEnergy S w c ≤ weightedEnergy S w c p := by
  rw [weighted_centering_identity S w c p hW.ne', weighted_pairwise_variance_identity S w c hW.ne']
  have hnonneg : 0 ≤ totalWeight S w * ‖p + weightedMean S w c‖ ^ 2 :=
    mul_nonneg hW.le (sq_nonneg _)
  linarith

/-- Core Theorem C (attainment): Equality holds when `p = -weightedMean S w c`. -/
theorem weighted_unknown_shift_attains {ι E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (S : Finset ι) (w : ι → ℝ) (c : ι → E) (hW : totalWeight S w ≠ 0) :
    weightedEnergy S w c (-weightedMean S w c) = weightedCovarianceEnergy S w c := by
  rw [weighted_centering_identity S w c (-weightedMean S w c) hW,
    weighted_pairwise_variance_identity S w c hW, neg_add_cancel, norm_zero, sq,
    mul_zero, mul_zero, zero_add]

/-- Core Theorem D (directional quadratic-form Loewner lower bound):
For every real test vector `a : E` and every unknown common shift `p : E`,
`∑ i ∈ S, w i * ⟪a, p + c i⟫^2 ≥ (2W)⁻¹ ∑ i, j, w i * w j * ⟪a, c i - c j⟫^2`. -/
theorem weighted_covariance_quadratic_lower {ι E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (S : Finset ι) (w : ι → ℝ) (c : ι → E) (p a : E)
    (hW : 0 < totalWeight S w) :
    (2 * totalWeight S w)⁻¹ * ∑ i ∈ S, ∑ j ∈ S, w i * w j * (⟪a, c i - c j⟫) ^ 2 ≤
      ∑ i ∈ S, w i * (⟪a, p + c i⟫) ^ 2 := by
  have h := weighted_unknown_shift_lower S w (fun i => ⟪a, c i⟫) ⟪a, p⟫ hW
  unfold weightedCovarianceEnergy weightedEnergy at h
  have hL :
      (∑ i ∈ S, ∑ j ∈ S, w i * w j * ‖⟪a, c i⟫ - ⟪a, c j⟫‖ ^ 2) =
        ∑ i ∈ S, ∑ j ∈ S, w i * w j * (⟪a, c i - c j⟫) ^ 2 := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [← inner_sub_right, Real.norm_eq_abs, sq_abs]
  have hR :
      (∑ i ∈ S, w i * ‖⟪a, p⟫ + ⟪a, c i⟫‖ ^ 2) =
        ∑ i ∈ S, w i * (⟪a, p + c i⟫) ^ 2 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← inner_add_right, Real.norm_eq_abs, sq_abs]
  rw [hL, hR] at h
  exact h

/-- Explicit `Fin d → ℝ` dot-product form of Core Theorem D. -/
theorem weighted_covariance_dot_quadratic_lower {ι : Type*} (d : ℕ)
    (S : Finset ι) (w : ι → ℝ) (c : ι → (Fin d → ℝ)) (p a : Fin d → ℝ)
    (hW : 0 < totalWeight S w) :
    (2 * totalWeight S w)⁻¹ *
        ∑ i ∈ S, ∑ j ∈ S, w i * w j * (∑ k : Fin d, a k * (c i k - c j k)) ^ 2 ≤
      ∑ i ∈ S, w i * (∑ k : Fin d, a k * (p k + c i k)) ^ 2 := by
  have h := weighted_unknown_shift_lower S w
    (fun i => ∑ k : Fin d, a k * c i k) (∑ k : Fin d, a k * p k) hW
  unfold weightedCovarianceEnergy weightedEnergy at h
  have hL :
      (∑ i ∈ S, ∑ j ∈ S, w i * w j * ‖(∑ k : Fin d, a k * c i k) - (∑ k : Fin d, a k * c j k)‖ ^ 2) =
        ∑ i ∈ S, ∑ j ∈ S, w i * w j * (∑ k : Fin d, a k * (c i k - c j k)) ^ 2 := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [Real.norm_eq_abs, sq_abs, ← Finset.sum_sub_distrib]
    congr 2
    refine Finset.sum_congr rfl fun k _ => by ring
  have hR :
      (∑ i ∈ S, w i * ‖(∑ k : Fin d, a k * p k) + (∑ k : Fin d, a k * c i k)‖ ^ 2) =
        ∑ i ∈ S, w i * (∑ k : Fin d, a k * (p k + c i k)) ^ 2 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Real.norm_eq_abs, sq_abs, ← Finset.sum_add_distrib]
    congr 2
    refine Finset.sum_congr rfl fun k _ => by ring
  rw [hL, hR] at h
  exact h

/-- Enhancement E: Translation invariance of weighted covariance energy. -/
theorem weighted_covariance_translation_invariant {ι E : Type*}
    [NormedAddCommGroup E]
    (S : Finset ι) (w : ι → ℝ) (c : ι → E) (v : E) :
    weightedCovarianceEnergy S w (fun i => c i + v) = weightedCovarianceEnergy S w c := by
  unfold weightedCovarianceEnergy
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have hsub : (c i + v) - (c j + v) = c i - c j := by abel
  rw [hsub]

/-- Enhancement F: Subwindow lower bound when omitted weights are nonnegative. -/
theorem weighted_energy_subwindow_lower {ι E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (T S : Finset ι) (hTS : T ⊆ S) (w : ι → ℝ) (c : ι → E) (p : E)
    (hw : ∀ i ∈ S, 0 ≤ w i) (hWT : 0 < totalWeight T w) :
    weightedCovarianceEnergy T w c ≤ weightedEnergy S w c p := by
  calc
    weightedCovarianceEnergy T w c ≤ weightedEnergy T w c p :=
      weighted_unknown_shift_lower T w c p hWT
    _ ≤ weightedEnergy S w c p := by
      refine Finset.sum_le_sum_of_subset_of_nonneg hTS ?_
      intro i hi _
      exact mul_nonneg (hw i hi) (sq_nonneg _)

/-- Prefix sum of increments `d 0 + ... + d (k - 1)`. -/
def incrementPrefix {E : Type*} [AddCommMonoid E] (d : ℕ → E) (k : ℕ) : E :=
  ∑ m ∈ range k, d m

theorem increment_recurrence_eq_prefix {E : Type*} [AddCommMonoid E]
    (c d : ℕ → E) (hc0 : c 0 = 0) (hstep : ∀ k, c (k + 1) = c k + d k) (k : ℕ) :
    c k = incrementPrefix d k := by
  induction k with
  | zero =>
    simp [incrementPrefix, hc0]
  | succ m ih =>
    rw [hstep m, ih]
    simp [incrementPrefix, Finset.sum_range_succ]

/-- Enhancement G: Energy lower bound from arbitrary finite increments `d_k`
with `c 0 = 0` and `c (k + 1) = c k + d k`. -/
theorem weighted_increment_lower {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (n : ℕ) (w : ℕ → ℝ) (c d : ℕ → E) (p : E)
    (hc0 : c 0 = 0) (hstep : ∀ k, c (k + 1) = c k + d k)
    (hW : 0 < totalWeight (range n) w) :
    weightedCovarianceEnergy (range n) w (incrementPrefix d) ≤
      weightedEnergy (range n) w c p := by
  have hc : ∀ k, c k = incrementPrefix d k := increment_recurrence_eq_prefix c d hc0 hstep
  have heq : weightedEnergy (range n) w c p = weightedEnergy (range n) w (incrementPrefix d) p := by
    unfold weightedEnergy
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hc k]
  rw [heq]
  exact weighted_unknown_shift_lower (range n) w (incrementPrefix d) p hW

end GoldbachCircleToolkit.WeightedCovariance
