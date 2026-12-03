/-
Copyright (c) 2026 Flatseafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib

/-!
# Chebyshev Operator Stability, Even-Moment Gram, and Krylov Residual Propagation

Pure-Mathlib Lean 4.36.0 module formalizing:
1. Scalar Chebyshev bounds `|T_n(x)| ≤ 1` and `|U_n(x)| ≤ n + 1` on `|x| ≤ 1`,
   transferred to bounded self-adjoint contractions via continuous functional calculus.
2. Non-commutative Chebyshev stability `‖T_n(A) - T_n(B)‖ ≤ n^2 * ‖A - B‖`.
3. Even-moment Gram identity `J† ∘L T_{2n}(A) ∘L J = 2 • ((T_n(A) ∘L J)† ∘L (T_n(A) ∘L J)) - J† ∘L J`.
4. Exact forced recurrence residual propagation for both vectors and bounded-map blocks.
-/

open scoped InnerProduct ComplexOrder BigOperators
open ContinuousLinearMap Polynomial.Chebyshev

namespace GoldbachCircleToolkit.ChebyshevOperator

section ScalarBounds

/-- First-kind Chebyshev polynomial bound on `[-1, 1]`: `|(T ℝ n).eval x| ≤ 1`. -/
theorem abs_chebyshevT_eval_le_one (n : ℤ) {x : ℝ} (hx : |x| ≤ 1) :
    |(Polynomial.Chebyshev.T ℝ n).eval x| ≤ 1 := by
  have hx' := abs_le.mp hx
  rw [← Real.cos_arccos hx'.1 hx'.2, Polynomial.Chebyshev.T_real_cos]
  exact Real.abs_cos_le_one _

/-- Second-kind Chebyshev polynomial bound on `[-1, 1]`: `|(U ℝ n).eval x| ≤ n + 1`.
Proved by two-step induction using the division-free identity `U_{n+2} = 2 T_{n+2} + U_n`. -/
theorem abs_chebyshevU_eval_le (n : ℕ) {x : ℝ} (hx : |x| ≤ 1) :
    |(Polynomial.Chebyshev.U ℝ (n : ℤ)).eval x| ≤ (n : ℝ) + 1 := by
  induction n using Nat.twoStepInduction with
  | zero =>
    simp [Polynomial.Chebyshev.U_zero]
  | one =>
    simp only [Nat.cast_one, Polynomial.Chebyshev.U_one, Polynomial.eval_mul,
      Polynomial.eval_ofNat, Polynomial.eval_X, abs_mul]
    have h2 : |(2 : ℝ)| = 2 := by norm_num
    rw [h2]
    linarith
  | more k ih0 _ih1 =>
    have hrec : Polynomial.Chebyshev.U ℝ (((k + 2 : ℕ) : ℤ)) =
        2 * Polynomial.Chebyshev.T ℝ (((k + 2 : ℕ) : ℤ)) +
          Polynomial.Chebyshev.U ℝ (k : ℤ) := by
      push_cast
      exact Polynomial.Chebyshev.U_eq_two_mul_T_add_U ℝ (k : ℤ)
    rw [hrec, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat]
    have hT := abs_chebyshevT_eval_le_one (((k : ℤ) + 2)) hx
    have htri : |2 * (Polynomial.Chebyshev.T ℝ ((k : ℤ) + 2)).eval x +
          (Polynomial.Chebyshev.U ℝ (k : ℤ)).eval x| ≤
        2 * |(Polynomial.Chebyshev.T ℝ ((k : ℤ) + 2)).eval x| +
          |(Polynomial.Chebyshev.U ℝ (k : ℤ)).eval x| := by
      calc _ ≤ |2 * (Polynomial.Chebyshev.T ℝ ((k : ℤ) + 2)).eval x| +
              |(Polynomial.Chebyshev.U ℝ (k : ℤ)).eval x| := abs_add_le _ _
        _ = 2 * |(Polynomial.Chebyshev.T ℝ ((k : ℤ) + 2)).eval x| +
              |(Polynomial.Chebyshev.U ℝ (k : ℤ)).eval x| := by
            have h2 : |(2 : ℝ)| = 2 := by norm_num
            rw [abs_mul, h2]
    push_cast at htri ih0 ⊢
    linarith

end ScalarBounds

section OperatorNormBounds

variable {H K : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- First-kind Chebyshev polynomial applied to a bounded operator. -/
noncomputable def chebOpT (A : H →L[ℂ] H) (n : ℤ) : H →L[ℂ] H :=
  Polynomial.aeval A (Polynomial.Chebyshev.T ℝ n)

/-- Second-kind Chebyshev polynomial applied to a bounded operator. -/
noncomputable def chebOpU (A : H →L[ℂ] H) (n : ℤ) : H →L[ℂ] H :=
  Polynomial.aeval A (Polynomial.Chebyshev.U ℝ n)

/-- Compression of an operator `A : H →L[ℂ] H` by a cross-space map `J : K →L[ℂ] H`. -/
noncomputable def compressOp (J : K →L[ℂ] H) (A : H →L[ℂ] H) : K →L[ℂ] K :=
  J† ∘L A ∘L J

theorem isSelfAdjoint_smul_real {A : H →L[ℂ] H} (hA : IsSelfAdjoint A) (r : ℝ) :
    IsSelfAdjoint (r • A) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff'] at hA
  rw [ContinuousLinearMap.isSelfAdjoint_iff', eq_comm, ContinuousLinearMap.eq_adjoint_iff]
  intro u v
  simp only [smul_apply, ← Complex.coe_smul, inner_smul_left, inner_smul_right,
    Complex.conj_ofReal]
  congr 1
  rw [← ContinuousLinearMap.adjoint_inner_right, hA]

private theorem isSelfAdjoint_aeval_real (A : H →L[ℂ] H) (hA : IsSelfAdjoint A)
    (q : Polynomial ℝ) : IsSelfAdjoint (Polynomial.aeval A q) := by
  rw [← cfc_polynomial q A, IsSelfAdjoint, ← cfc_star]
  simp

theorem isSelfAdjoint_chebOpT (A : H →L[ℂ] H) (hA : IsSelfAdjoint A) (n : ℤ) :
    IsSelfAdjoint (chebOpT A n) :=
  isSelfAdjoint_aeval_real A hA (Polynomial.Chebyshev.T ℝ n)

theorem norm_chebOpT_le_one (A : H →L[ℂ] H) (hA : IsSelfAdjoint A) (hAn : ‖A‖ ≤ 1) (n : ℤ) :
    ‖chebOpT A n‖ ≤ 1 := by
  unfold chebOpT
  rw [← cfc_polynomial (Polynomial.Chebyshev.T ℝ n) A]
  apply norm_cfc_le (by norm_num)
  intro x hx
  have hspec : |x| ≤ 1 := by
    simpa [Real.norm_eq_abs] using
      (IsometricContinuousFunctionalCalculus.norm_spectrum_le A hx hA).trans hAn
  simpa [Real.norm_eq_abs] using abs_chebyshevT_eval_le_one n hspec

theorem norm_chebOpU_le (A : H →L[ℂ] H) (hA : IsSelfAdjoint A) (hAn : ‖A‖ ≤ 1) (n : ℕ) :
    ‖chebOpU A (n : ℤ)‖ ≤ (n : ℝ) + 1 := by
  unfold chebOpU
  rw [← cfc_polynomial (Polynomial.Chebyshev.U ℝ (n : ℤ)) A]
  apply norm_cfc_le (by positivity)
  intro x hx
  have hspec : |x| ≤ 1 := by
    simpa [Real.norm_eq_abs] using
      (IsometricContinuousFunctionalCalculus.norm_spectrum_le A hx hA).trans hAn
  simpa [Real.norm_eq_abs] using abs_chebyshevU_eval_le n hspec

end OperatorNormBounds

section NoncommStability

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
@[simp] theorem chebOpT_zero (A : H →L[ℂ] H) : chebOpT A 0 = 1 := by
  simp [chebOpT, Polynomial.Chebyshev.T_zero]

omit [CompleteSpace H] in
@[simp] theorem chebOpT_one (A : H →L[ℂ] H) : chebOpT A 1 = A := by
  simp [chebOpT, Polynomial.Chebyshev.T_one]

omit [CompleteSpace H] in
theorem chebOpT_add_two (A : H →L[ℂ] H) (n : ℤ) :
    chebOpT A (n + 2) = (2 : ℝ) • (A * chebOpT A (n + 1)) - chebOpT A n := by
  unfold chebOpT
  rw [Polynomial.Chebyshev.T_add_two ℝ n, map_sub, map_mul, map_mul]
  simp [Algebra.smul_def, map_ofNat, mul_assoc]

omit [CompleteSpace H] in
@[simp] theorem chebOpU_zero (A : H →L[ℂ] H) : chebOpU A 0 = 1 := by
  simp [chebOpU, Polynomial.Chebyshev.U_zero]

omit [CompleteSpace H] in
@[simp] theorem chebOpU_one (A : H →L[ℂ] H) : chebOpU A 1 = (2 : ℝ) • A := by
  unfold chebOpU
  rw [Polynomial.Chebyshev.U_one ℝ, map_mul]
  simp [Algebra.smul_def, map_ofNat]

omit [CompleteSpace H] in
theorem chebOpU_add_two (A : H →L[ℂ] H) (n : ℤ) :
    chebOpU A (n + 2) = (2 : ℝ) • (A * chebOpU A (n + 1)) - chebOpU A n := by
  unfold chebOpU
  rw [Polynomial.Chebyshev.U_add_two ℝ n, map_sub, map_mul, map_mul]
  simp [Algebra.smul_def, map_ofNat, mul_assoc]

omit [CompleteSpace H] in
/-- Non-commutative difference recurrence for `D_n = T_n(A) - T_n(B)`:
`D_{n+2} = 2 A D_{n+1} - D_n + 2 (A - B) T_{n+1}(B)`. -/
theorem chebOpT_diff_recurrence (A B : H →L[ℂ] H) (n : ℕ) :
    chebOpT A ((n + 2 : ℕ) : ℤ) - chebOpT B ((n + 2 : ℕ) : ℤ) =
      (2 : ℝ) • (A * (chebOpT A ((n + 1 : ℕ) : ℤ) - chebOpT B ((n + 1 : ℕ) : ℤ))) -
        (chebOpT A (n : ℤ) - chebOpT B (n : ℤ)) +
        (2 : ℝ) • ((A - B) * chebOpT B ((n + 1 : ℕ) : ℤ)) := by
  have hA := chebOpT_add_two A (n : ℤ)
  have hB := chebOpT_add_two B (n : ℤ)
  push_cast at hA hB ⊢
  rw [hA, hB]
  simp only [mul_sub, sub_mul, smul_sub]
  abel

omit [CompleteSpace H] in
/-- Non-commutative telescoping expansion for `n ≥ 1`:
`T_n(A) - T_n(B) = U_{n-1}(A)(A - B) + 2 ∑_{j=1}^{n-1} U_{n-1-j}(A)(A - B) T_j(B)`. -/
theorem chebOpT_diff_expansion (A B : H →L[ℂ] H) (n : ℕ) (hn : 1 ≤ n) :
    chebOpT A (n : ℤ) - chebOpT B (n : ℤ) =
      chebOpU A ((n - 1 : ℕ) : ℤ) * (A - B) +
        (2 : ℝ) • ∑ j ∈ Finset.Ico 1 n,
          chebOpU A ((n - 1 - j : ℕ) : ℤ) * (A - B) * chebOpT B (j : ℤ) := by
  induction n using Nat.twoStepInduction with
  | zero => omega
  | one => simp
  | more k _ih0 ih1 =>
    rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hkpos
    · -- k = 0, so n = 2
      have hrec := chebOpT_diff_recurrence A B 0
      simp only [Nat.cast_zero, chebOpT_zero, sub_self, sub_zero, Nat.cast_one,
        chebOpT_one, Nat.reduceAdd] at hrec ⊢
      rw [hrec]
      have hIco : Finset.Ico 1 2 = {1} := by decide
      rw [hIco, Finset.sum_singleton]
      simp [chebOpU_one, chebOpU_zero, chebOpT_one]
    · -- k ≥ 1
      have ih_k := ih1 (by omega)
      have ih_k1 : chebOpT A ((k + 1 : ℕ) : ℤ) - chebOpT B ((k + 1 : ℕ) : ℤ) =
          chebOpU A (k : ℤ) * (A - B) +
            (2 : ℝ) • ∑ j ∈ Finset.Ico 1 (k + 1),
              chebOpU A ((k - j : ℕ) : ℤ) * (A - B) * chebOpT B (j : ℤ) := by
        simpa using ih1 (by omega)
      -- Wait: in twoStepInduction, _ih0 is for k and ih1 is for k+1!
      -- Let's use _ih0 hkpos directly for k!
      have ih_k0 := _ih0 hkpos
      have hrec := chebOpT_diff_recurrence A B k
      rw [hrec, ih_k1, ih_k0]
      have hsplit : ∑ j ∈ Finset.Ico 1 (k + 2),
            chebOpU A ((k + 1 - j : ℕ) : ℤ) * (A - B) * chebOpT B (j : ℤ) =
          (∑ j ∈ Finset.Ico 1 (k + 1),
            chebOpU A ((k + 1 - j : ℕ) : ℤ) * (A - B) * chebOpT B (j : ℤ)) +
            chebOpU A 0 * (A - B) * chebOpT B ((k + 1 : ℕ) : ℤ) := by
        rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ k + 1)]
        simp
      have hsplit2 : ∑ j ∈ Finset.Ico 1 (k + 1),
            chebOpU A ((k - j : ℕ) : ℤ) * (A - B) * chebOpT B (j : ℤ) =
          (∑ j ∈ Finset.Ico 1 k,
            chebOpU A ((k - j : ℕ) : ℤ) * (A - B) * chebOpT B (j : ℤ)) +
            chebOpU A 0 * (A - B) * chebOpT B (k : ℤ) := by
        rw [Finset.sum_Ico_succ_top hkpos]
        simp
      -- Expand the sum for k+2 using recurrence on U_{k+1-j}(A)
      have hUsum : (2 : ℝ) • ∑ j ∈ Finset.Ico 1 (k + 1),
            chebOpU A ((k + 1 - j : ℕ) : ℤ) * (A - B) * chebOpT B (j : ℤ) =
          (2 : ℝ) • (A * ((2 : ℝ) • ∑ j ∈ Finset.Ico 1 (k + 1),
            chebOpU A ((k - j : ℕ) : ℤ) * (A - B) * chebOpT B (j : ℤ))) -
            (2 : ℝ) • ∑ j ∈ Finset.Ico 1 k,
              chebOpU A ((k - 1 - j : ℕ) : ℤ) * (A - B) * chebOpT B (j : ℤ) := by
        --Wait: for j = k, k + 1 - k = 1, U_1 = 2A; for j < k, k + 1 - j = (k - 1 - j) + 2!
        have hstep : ∀ j ∈ Finset.Ico 1 k,
            chebOpU A ((k + 1 - j : ℕ) : ℤ) =
              (2 : ℝ) • (A * chebOpU A ((k - j : ℕ) : ℤ)) -
                chebOpU A ((k - 1 - j : ℕ) : ℤ) := by
          intro j hj
          have hjk : j < k := (Finset.mem_Ico.mp hj).2
          have heq1 : (k + 1 - j : ℕ) = (k - 1 - j : ℕ) + 2 := by omega
          have heq2 : (k - j : ℕ) = (k - 1 - j : ℕ) + 1 := by omega
          rw [heq1, heq2]
          push_cast
          exact chebOpU_add_two A ((k - 1 - j : ℕ) : ℤ)
        rw [Finset.sum_Ico_succ_top hkpos]
        have htop : chebOpU A ((k + 1 - k : ℕ) : ℤ) = (2 : ℝ) • (A * chebOpU A 0) := by
          have : k + 1 - k = 1 := by omega
          rw [this, Nat.cast_one, chebOpU_one, chebOpU_zero, mul_one]
        rw [htop]
        have hcongr : ∑ j ∈ Finset.Ico 1 k,
              chebOpU A ((k + 1 - j : ℕ) : ℤ) * (A - B) * chebOpT B (j : ℤ) =
            ∑ j ∈ Finset.Ico 1 k,
              ((2 : ℝ) • (A * (chebOpU A ((k - j : ℕ) : ℤ) * (A - B) * chebOpT B (j : ℤ))) -
                chebOpU A ((k - 1 - j : ℕ) : ℤ) * (A - B) * chebOpT B (j : ℤ)) := by
          refine Finset.sum_congr rfl fun j hj => ?_
          rw [hstep j hj, sub_mul, sub_mul, smul_mul_assoc, smul_mul_assoc]
          simp only [mul_assoc]
        rw [hcongr, Finset.sum_sub_distrib, smul_add, smul_sub, ← Finset.smul_sum, ← Finset.mul_sum]
        rw [hsplit2]
        simp only [smul_add, mul_add, mul_smul_comm, smul_mul_assoc, mul_assoc]
        abel
      have hUlead : chebOpU A ((k + 1 : ℕ) : ℤ) * (A - B) =
          (2 : ℝ) • (A * (chebOpU A (k : ℤ) * (A - B))) -
            chebOpU A ((k - 1 : ℕ) : ℤ) * (A - B) := by
        have heq1 : k + 1 = (k - 1) + 2 := by omega
        have heq2 : k = (k - 1) + 1 := by omega
        nth_rw 1 [heq1]
        nth_rw 2 [heq2]
        push_cast
        rw [chebOpU_add_two A ((k - 1 : ℕ) : ℤ), sub_mul, smul_mul_assoc, mul_assoc]
      have hsub1 : k + 2 - 1 = k + 1 := by omega
      simp only [hsub1]
      rw [hsplit, smul_add, hUsum, hUlead]
      simp only [chebOpU_zero, one_mul, mul_add, smul_add, mul_smul_comm]
      abel

/-- Non-commutative Chebyshev stability bound for self-adjoint contractions `A, B`:
`‖T_n(A) - T_n(B)‖ ≤ n^2 * ‖A - B‖` for all `n : ℕ`. -/
theorem norm_chebOpT_sub_le (A B : H →L[ℂ] H)
    (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B)
    (hAn : ‖A‖ ≤ 1) (hBn : ‖B‖ ≤ 1) (n : ℕ) :
    ‖chebOpT A (n : ℤ) - chebOpT B (n : ℤ)‖ ≤ (n : ℝ) ^ 2 * ‖A - B‖ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [chebOpT_diff_expansion A B n hn]
    have h1 : ‖chebOpU A ((n - 1 : ℕ) : ℤ) * (A - B)‖ ≤ (n : ℝ) * ‖A - B‖ := by
      calc ‖chebOpU A ((n - 1 : ℕ) : ℤ) * (A - B)‖
          ≤ ‖chebOpU A ((n - 1 : ℕ) : ℤ)‖ * ‖A - B‖ := norm_mul_le _ _
        _ ≤ (((n - 1 : ℕ) : ℝ) + 1) * ‖A - B‖ := by
            gcongr
            exact norm_chebOpU_le A hA hAn (n - 1)
        _ = (n : ℝ) * ‖A - B‖ := by
            congr 1
            rw [Nat.cast_sub hn]
            ring
    have h2 : ‖(2 : ℝ) • ∑ j ∈ Finset.Ico 1 n,
          chebOpU A ((n - 1 - j : ℕ) : ℤ) * (A - B) * chebOpT B (j : ℤ)‖ ≤
        (2 : ℝ) * (∑ j ∈ Finset.Ico 1 n, ((n : ℝ) - (j : ℝ))) * ‖A - B‖ := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
      have hsum : ‖∑ j ∈ Finset.Ico 1 n,
            chebOpU A ((n - 1 - j : ℕ) : ℤ) * (A - B) * chebOpT B (j : ℤ)‖ ≤
          ∑ j ∈ Finset.Ico 1 n, ((n : ℝ) - (j : ℝ)) * ‖A - B‖ := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj => ?_)
        have hjn : j < n := (Finset.mem_Ico.mp hj).2
        have hU := norm_chebOpU_le A hA hAn (n - 1 - j)
        have hT := norm_chebOpT_le_one B hB hBn (j : ℤ)
        have hnj : (((n - 1 - j : ℕ) : ℝ) + 1) = (n : ℝ) - (j : ℝ) := by
          rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
          simp
          ring
        calc ‖chebOpU A ((n - 1 - j : ℕ) : ℤ) * (A - B) * chebOpT B (j : ℤ)‖
            ≤ ‖chebOpU A ((n - 1 - j : ℕ) : ℤ) * (A - B)‖ * ‖chebOpT B (j : ℤ)‖ := norm_mul_le _ _
          _ ≤ (‖chebOpU A ((n - 1 - j : ℕ) : ℤ)‖ * ‖A - B‖) * 1 := by
              gcongr
              exact norm_mul_le _ _
          _ ≤ ((n : ℝ) - (j : ℝ)) * ‖A - B‖ := by
              rw [mul_one, ← hnj]
              gcongr
      rw [← Finset.sum_mul] at hsum
      calc 2 * ‖∑ j ∈ Finset.Ico 1 n,
              chebOpU A ((n - 1 - j : ℕ) : ℤ) * (A - B) * chebOpT B (j : ℤ)‖
          ≤ 2 * ((∑ j ∈ Finset.Ico 1 n, ((n : ℝ) - (j : ℝ))) * ‖A - B‖) := by gcongr
        _ = 2 * (∑ j ∈ Finset.Ico 1 n, ((n : ℝ) - (j : ℝ))) * ‖A - B‖ := by ring
    have hsum_id : (n : ℝ) + 2 * ∑ j ∈ Finset.Ico 1 n, ((n : ℝ) - (j : ℝ)) = (n : ℝ) ^ 2 := by
      clear h1 h2
      induction n with
      | zero => omega
      | succ k ih =>
        rcases Nat.eq_zero_or_pos k with rfl | hk
        · simp
        · rw [Finset.sum_Ico_succ_top hk]
          have hshift : ∑ j ∈ Finset.Ico 1 k, (((k + 1 : ℕ) : ℝ) - (j : ℝ)) =
              (∑ j ∈ Finset.Ico 1 k, ((k : ℝ) - (j : ℝ))) + ((k : ℝ) - 1) := by
            have h1 : ∀ j ∈ Finset.Ico 1 k, (((k + 1 : ℕ) : ℝ) - (j : ℝ)) = ((k : ℝ) - (j : ℝ)) + 1 := by
              intro j _; push_cast; ring
            rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_const,
              Nat.card_Ico, nsmul_eq_mul, mul_one, Nat.cast_sub hk]
            simp
          rw [hshift]
          have ih' := ih hk
          push_cast at ih' ⊢
          linarith
    calc ‖chebOpU A ((n - 1 : ℕ) : ℤ) * (A - B) +
            (2 : ℝ) • ∑ j ∈ Finset.Ico 1 n,
              chebOpU A ((n - 1 - j : ℕ) : ℤ) * (A - B) * chebOpT B (j : ℤ)‖
        ≤ ‖chebOpU A ((n - 1 : ℕ) : ℤ) * (A - B)‖ +
            ‖(2 : ℝ) • ∑ j ∈ Finset.Ico 1 n,
              chebOpU A ((n - 1 - j : ℕ) : ℤ) * (A - B) * chebOpT B (j : ℤ)‖ := norm_add_le _ _
      _ ≤ (n : ℝ) * ‖A - B‖ + 2 * (∑ j ∈ Finset.Ico 1 n, ((n : ℝ) - (j : ℝ))) * ‖A - B‖ := by gcongr
      _ = ((n : ℝ) + 2 * ∑ j ∈ Finset.Ico 1 n, ((n : ℝ) - (j : ℝ))) * ‖A - B‖ := by ring
      _ = (n : ℝ) ^ 2 * ‖A - B‖ := by rw [hsum_id]

end NoncommStability

section EvenGramAndKrylov

variable {H K : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

omit [CompleteSpace H] in
/-- Even-degree operator Chebyshev identity `T_{2n}(A) = 2 * T_n(A)^2 - 1`. -/
theorem chebOpT_two_mul (A : H →L[ℂ] H) (n : ℤ) :
    chebOpT A (2 * n) = (2 : ℝ) • (chebOpT A n) ^ 2 - 1 := by
  unfold chebOpT
  have hpoly : Polynomial.Chebyshev.T ℝ (2 * n) = 2 * (Polynomial.Chebyshev.T ℝ n) ^ 2 - 1 := by
    rw [Polynomial.Chebyshev.T_mul, Polynomial.Chebyshev.T_two]
    simp [Polynomial.sub_comp, Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.X_comp]
  rw [hpoly, map_sub, map_mul, map_pow]
  simp [Algebra.smul_def, map_ofNat]

/-- Even-moment Gram identity for cross-space compression `J : K →L[ℂ] H`:
`J† ∘L T_{2n}(A) ∘L J = 2 • ((T_n(A) ∘L J)† ∘L (T_n(A) ∘L J)) - J† ∘L J`. -/
theorem compressOp_chebOpT_two_mul (A : H →L[ℂ] H) (hA : IsSelfAdjoint A)
    (J : K →L[ℂ] H) (n : ℤ) :
    compressOp J (chebOpT A (2 * n)) =
      (2 : ℝ) • ((chebOpT A n ∘L J)† ∘L (chebOpT A n ∘L J)) - J† ∘L J := by
  have hsa : (chebOpT A n)† = chebOpT A n :=
    (ContinuousLinearMap.isSelfAdjoint_iff').mp (isSelfAdjoint_chebOpT A hA n)
  rw [chebOpT_two_mul]
  ext x
  simp [compressOp, ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_comp, hsa,
    pow_two, sub_apply, smul_apply]

omit [CompleteSpace H] in
/-- Vector forced recurrence expansion:
if `e 0 = 0`, `e 1 = r 1`, and `e (n + 2) = 2 • A (e (n + 1)) - e n + r (n + 2)`, then
`e n = ∑ j ∈ Finset.Icc 1 n, (chebOpU A (n - j)) (r j)`. -/
theorem forced_recurrence_eq (A : H →L[ℂ] H) (e r : ℕ → H)
    (h0 : e 0 = 0) (h1 : e 1 = r 1)
    (hrec : ∀ n : ℕ, e (n + 2) = (2 : ℝ) • A (e (n + 1)) - e n + r (n + 2))
    (n : ℕ) :
    e n = ∑ j ∈ Finset.Icc 1 n, (chebOpU A ((n - j : ℕ) : ℤ)) (r j) := by
  induction n using Nat.twoStepInduction with
  | zero => simp [h0]
  | one => simp [h1, chebOpU_zero]
  | more k ih0 ih1 =>
    rw [hrec k, ih0, ih1]
    have hIcc : ∀ m, Finset.Icc 1 m = Finset.Ico 1 (m + 1) := fun m => by
      ext x; simp
    simp only [hIcc]
    rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ k + 2)]
    simp only [Nat.sub_self, Nat.cast_zero, chebOpU_zero, one_apply_eq_self]
    rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ k + 1)]
    conv_rhs => rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ k + 1)]
    have htop1 : (chebOpU A ((k + 2 - (k + 1) : ℕ) : ℤ)) (r (k + 1)) =
        (2 : ℝ) • A ((chebOpU A ((k + 1 - (k + 1) : ℕ) : ℤ)) (r (k + 1))) := by
      have heq : k + 2 - (k + 1) = 1 := by omega
      rw [heq, Nat.sub_self, Nat.cast_zero, chebOpU_zero, one_apply_eq_self]
      simp [chebOpU_one]
    rw [htop1]
    have hcongr : ∑ j ∈ Finset.Ico 1 (k + 1), (chebOpU A ((k + 2 - j : ℕ) : ℤ)) (r j) =
        ∑ j ∈ Finset.Ico 1 (k + 1),
          ((2 : ℝ) • A ((chebOpU A ((k + 1 - j : ℕ) : ℤ)) (r j)) -
            (chebOpU A ((k - j : ℕ) : ℤ)) (r j)) := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hj).2
      have heq1 : k + 2 - j = (k - j) + 2 := by omega
      have heq2 : k + 1 - j = (k - j) + 1 := by omega
      rw [heq1, heq2]
      push_cast
      rw [chebOpU_add_two A ((k - j : ℕ) : ℤ)]
      simp [sub_apply, smul_apply, mul_apply_eq_comp]
    rw [hcongr, Finset.sum_sub_distrib]
    simp only [map_add, map_sum, smul_add, Finset.smul_sum]
    abel

/-- Vector forced recurrence norm bound for self-adjoint contractions `A`. -/
theorem norm_forced_recurrence_le (A : H →L[ℂ] H) (hA : IsSelfAdjoint A) (hAn : ‖A‖ ≤ 1)
    (e r : ℕ → H) (h0 : e 0 = 0) (h1 : e 1 = r 1)
    (hrec : ∀ n : ℕ, e (n + 2) = (2 : ℝ) • A (e (n + 1)) - e n + r (n + 2))
    (n : ℕ) :
    ‖e n‖ ≤ ∑ j ∈ Finset.Icc 1 n, (((n - j : ℕ) : ℝ) + 1) * ‖r j‖ := by
  rw [forced_recurrence_eq A e r h0 h1 hrec n]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  calc ‖(chebOpU A ((n - j : ℕ) : ℤ)) (r j)‖
      ≤ ‖chebOpU A ((n - j : ℕ) : ℤ)‖ * ‖r j‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ (((n - j : ℕ) : ℝ) + 1) * ‖r j‖ := by
        gcongr
        exact norm_chebOpU_le A hA hAn (n - j)

omit [CompleteSpace H] [CompleteSpace K] in
/-- Bounded-map block forced recurrence expansion:
if `W 0 = 0`, `W 1 = R 1`, and `W (n + 2) = 2 • (A ∘L W (n + 1)) - W n + R (n + 2)`, then
`W n = ∑ j ∈ Finset.Icc 1 n, chebOpU A (n - j) ∘L R j`. -/
theorem block_forced_recurrence_eq (A : H →L[ℂ] H) (W R : ℕ → (K →L[ℂ] H))
    (h0 : W 0 = 0) (h1 : W 1 = R 1)
    (hrec : ∀ n : ℕ, W (n + 2) = (2 : ℝ) • (A ∘L W (n + 1)) - W n + R (n + 2))
    (n : ℕ) :
    W n = ∑ j ∈ Finset.Icc 1 n, chebOpU A ((n - j : ℕ) : ℤ) ∘L R j := by
  ext x
  have h0x : (fun m => W m x) 0 = 0 := by simp [h0]
  have h1x : (fun m => W m x) 1 = (fun m => R m x) 1 := by simp [h1]
  have hrecx : ∀ m : ℕ, (fun m => W m x) (m + 2) =
      (2 : ℝ) • A ((fun m => W m x) (m + 1)) - (fun m => W m x) m + (fun m => R m x) (m + 2) := by
    intro m
    have hm := congrArg (fun f : K →L[ℂ] H => f x) (hrec m)
    simpa [add_apply, sub_apply, smul_apply, ContinuousLinearMap.comp_apply] using hm
  have heq := forced_recurrence_eq A (fun m => W m x) (fun m => R m x) h0x h1x hrecx n
  simpa [sum_apply, ContinuousLinearMap.comp_apply] using heq

omit [CompleteSpace K] in
/-- Bounded-map block forced recurrence norm bound for self-adjoint contractions `A`. -/
theorem norm_block_forced_recurrence_le (A : H →L[ℂ] H) (hA : IsSelfAdjoint A) (hAn : ‖A‖ ≤ 1)
    (W R : ℕ → (K →L[ℂ] H)) (h0 : W 0 = 0) (h1 : W 1 = R 1)
    (hrec : ∀ n : ℕ, W (n + 2) = (2 : ℝ) • (A ∘L W (n + 1)) - W n + R (n + 2))
    (n : ℕ) :
    ‖W n‖ ≤ ∑ j ∈ Finset.Icc 1 n, (((n - j : ℕ) : ℝ) + 1) * ‖R j‖ := by
  rw [block_forced_recurrence_eq A W R h0 h1 hrec n]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  calc ‖chebOpU A ((n - j : ℕ) : ℤ) ∘L R j‖
      ≤ ‖chebOpU A ((n - j : ℕ) : ℤ)‖ * ‖R j‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ (((n - j : ℕ) : ℝ) + 1) * ‖R j‖ := by
        gcongr
        exact norm_chebOpU_le A hA hAn (n - j)

end EvenGramAndKrylov

end GoldbachCircleToolkit.ChebyshevOperator
