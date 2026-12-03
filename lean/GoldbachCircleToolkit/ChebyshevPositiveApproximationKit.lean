/-
Copyright (c) 2026 Flatseafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GoldbachCircleToolkit.ChebyshevOperatorKit
import GoldbachCircleToolkit.ChebyshevPositiveScalarKit
import GoldbachCircleToolkit.FejerSpectralEnvelopeKit
import GoldbachCircleToolkit.FejerSpectralTransferKit

/-!
# Chebyshev Positive-Part Operator Approximation Kit

Formalizes SPEC-02B §6 Theorem B3 on arbitrary complex Hilbert spaces `H, K`:
1. General Hilbert-space CFC certification for `GoldbachCircleToolkit.ChebyshevPositiveScalar.qPosScaled d R`:
   `‖GoldbachCircleToolkit.FejerSpectralEnvelope.positiveOp X - qPosOp d R X‖ ≤ R / (π * (2d + 1))` and
   `‖GoldbachCircleToolkit.FejerSpectralEnvelope.compress J (GoldbachCircleToolkit.FejerSpectralEnvelope.positiveOp X) - GoldbachCircleToolkit.FejerSpectralEnvelope.compress J (qPosOp d R X)‖ ≤ R * U / (π * (2d + 1))`.
2. Polynomial consistency `qPosOp d R Z` with finite Chebyshev operator sums.
3. Non-commutative Chebyshev stability integration via `GoldbachCircleToolkit.ChebyshevOperator.norm_chebOpT_sub_le`:
   `‖GoldbachCircleToolkit.FejerSpectralEnvelope.compress J (GoldbachCircleToolkit.FejerSpectralEnvelope.positiveOp X) - H_d‖ ≤ E_d := R * U / (π * (2d + 1)) + 8 * U * ε * d / (3 * π)`
   and two-sided Loewner enclosure `H_d - E_d • 1 ≤ G ∧ G ≤ H_d + E_d • 1`.
4. Even-moment Gram integration via `GoldbachCircleToolkit.ChebyshevOperator.compressOp_chebOpT_two_mul`:
   `chebMoment J R Y (2 * k) = 2 • ((GoldbachCircleToolkit.ChebyshevOperator.chebOpT (R⁻¹ • Y) k ∘L J)† ∘L (GoldbachCircleToolkit.ChebyshevOperator.chebOpT (R⁻¹ • Y) k ∘L J)) - Q`
   and full Gram-form certification.
5. Finite moment error propagation (`Mhat, Qhat, Chat`) giving `‖G - Hhat‖ ≤ E_d + F_d`,
   and two-sided Loewner enclosure under explicit `IsSelfAdjoint Hhat`.
-/

noncomputable section
open scoped InnerProduct ComplexOrder BigOperators
open ContinuousLinearMap

namespace GoldbachCircleToolkit.ChebyshevPositiveApproximation

section ScalarContinuity

theorem continuous_cheb (n : ℕ) : Continuous (GoldbachCircleToolkit.ChebyshevPositiveScalar.cheb n) := by
  unfold GoldbachCircleToolkit.ChebyshevPositiveScalar.cheb
  exact (Polynomial.Chebyshev.T ℝ (n : ℤ)).continuous

theorem continuous_posTerm (i : ℕ) : Continuous (GoldbachCircleToolkit.ChebyshevPositiveScalar.posTerm i) := by
  unfold GoldbachCircleToolkit.ChebyshevPositiveScalar.posTerm
  exact continuous_const.mul (continuous_cheb (2 * (i + 1)))

theorem continuous_qPos (d : ℕ) : Continuous (GoldbachCircleToolkit.ChebyshevPositiveScalar.qPos d) := by
  unfold GoldbachCircleToolkit.ChebyshevPositiveScalar.qPos
  refine ((continuous_id.div_const 2).add continuous_const).add ?_
  refine continuous_const.mul ?_
  have hsum : ∀ s : Finset ℕ, Continuous (fun y : ℝ => ∑ i ∈ s, GoldbachCircleToolkit.ChebyshevPositiveScalar.posTerm i y) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using continuous_const
    | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (continuous_posTerm a).add ih
  exact hsum (Finset.range d)

theorem continuous_qPosScaled (d : ℕ) (R : ℝ) : Continuous (GoldbachCircleToolkit.ChebyshevPositiveScalar.qPosScaled d R) := by
  unfold GoldbachCircleToolkit.ChebyshevPositiveScalar.qPosScaled
  exact continuous_const.mul ((continuous_qPos d).comp (continuous_id.div_const R))

end ScalarContinuity

section OperatorCFCAndStability

variable {H K : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- Operator CFC of the scaled direct positive-part polynomial `q_{d,R}`. -/
def qPosOp (d : ℕ) (R : ℝ) (Z : H →L[ℂ] H) : H →L[ℂ] H :=
  cfc (GoldbachCircleToolkit.ChebyshevPositiveScalar.qPosScaled d R) Z

theorem isSelfAdjoint_qPosOp (d : ℕ) (R : ℝ) (Z : H →L[ℂ] H) :
    IsSelfAdjoint (qPosOp d R Z) := by
  unfold qPosOp
  rw [IsSelfAdjoint, ← cfc_star]
  simp

theorem isSelfAdjoint_positiveOp (Z : H →L[ℂ] H) :
    IsSelfAdjoint (GoldbachCircleToolkit.FejerSpectralEnvelope.positiveOp Z) := by
  unfold GoldbachCircleToolkit.FejerSpectralEnvelope.positiveOp
  rw [IsSelfAdjoint, ← cfc_star]
  simp

/-- CFC norm error between `X_+` and `q_{d,R}(X)` on arbitrary Hilbert space `H`. -/
theorem norm_positiveOp_sub_qPosOp_le (d : ℕ) {R : ℝ} (hR : 0 < R)
    (X : H →L[ℂ] H) (hX : IsSelfAdjoint X) (hXR : ‖X‖ ≤ R) :
    ‖GoldbachCircleToolkit.FejerSpectralEnvelope.positiveOp X - qPosOp d R X‖ ≤ R / (Real.pi * (2 * (d : ℝ) + 1)) := by
  rcases subsingleton_or_nontrivial H with hH | hH
  · let _ : Subsingleton H := hH
    have h0 : GoldbachCircleToolkit.FejerSpectralEnvelope.positiveOp X - qPosOp d R X = 0 := Subsingleton.elim _ _
    rw [h0, norm_zero]
    positivity
  · let _ : Nontrivial H := hH
    have hg : Continuous (fun x : ℝ => max x 0) := continuous_id.max continuous_const
    have hq : Continuous (GoldbachCircleToolkit.ChebyshevPositiveScalar.qPosScaled d R) := continuous_qPosScaled d R
    unfold GoldbachCircleToolkit.FejerSpectralEnvelope.positiveOp qPosOp
    rw [← cfc_sub (fun x : ℝ => max x 0) (GoldbachCircleToolkit.ChebyshevPositiveScalar.qPosScaled d R) (a := X)
      hg.continuousOn hq.continuousOn]
    apply norm_cfc_le (by positivity)
    intro x hx
    have hnorm : |x| ≤ R := by
      simpa [Real.norm_eq_abs] using
        (IsometricContinuousFunctionalCalculus.norm_spectrum_le X hx hX).trans hXR
    simpa [Real.norm_eq_abs] using GoldbachCircleToolkit.ChebyshevPositiveScalar.abs_max_sub_qPosScaled_le d hR hnorm

/-- Cross-space compressed CFC norm error `‖J† X_+ J - J† q_{d,R}(X) J‖ ≤ R U / (π (2d + 1))`. -/
theorem norm_compress_positiveOp_sub_qPosOp_le (d : ℕ) {R : ℝ} (hR : 0 < R)
    (X : H →L[ℂ] H) (hX : IsSelfAdjoint X) (hXR : ‖X‖ ≤ R)
    (J : K →L[ℂ] H) {U : ℝ} (hJU : ‖J‖ ^ 2 ≤ U) :
    ‖GoldbachCircleToolkit.FejerSpectralEnvelope.compress J (GoldbachCircleToolkit.FejerSpectralEnvelope.positiveOp X) - GoldbachCircleToolkit.FejerSpectralEnvelope.compress J (qPosOp d R X)‖ ≤
      R * U / (Real.pi * (2 * (d : ℝ) + 1)) := by
  have hsub : GoldbachCircleToolkit.FejerSpectralEnvelope.compress J (GoldbachCircleToolkit.FejerSpectralEnvelope.positiveOp X) - GoldbachCircleToolkit.FejerSpectralEnvelope.compress J (qPosOp d R X) =
      GoldbachCircleToolkit.FejerSpectralEnvelope.compress J (GoldbachCircleToolkit.FejerSpectralEnvelope.positiveOp X - qPosOp d R X) := by
    ext v
    simp [GoldbachCircleToolkit.FejerSpectralEnvelope.compress, ContinuousLinearMap.comp_apply]
  rw [hsub]
  calc ‖GoldbachCircleToolkit.FejerSpectralEnvelope.compress J (GoldbachCircleToolkit.FejerSpectralEnvelope.positiveOp X - qPosOp d R X)‖
      ≤ ‖J‖ ^ 2 * ‖GoldbachCircleToolkit.FejerSpectralEnvelope.positiveOp X - qPosOp d R X‖ := GoldbachCircleToolkit.FejerSpectralTransfer.norm_compress_le J _
    _ ≤ U * (R / (Real.pi * (2 * (d : ℝ) + 1))) := by
        gcongr
        · exact (sq_nonneg ‖J‖).trans hJU
        · exact norm_positiveOp_sub_qPosOp_le d hR X hX hXR
    _ = R * U / (Real.pi * (2 * (d : ℝ) + 1)) := by ring

/-- Compressed Chebyshev moment `C_k(Z) = J† T_k(Z/R) J`. -/
def chebMoment (J : K →L[ℂ] H) (R : ℝ) (Z : H →L[ℂ] H) (k : ℤ) : K →L[ℂ] K :=
  GoldbachCircleToolkit.ChebyshevOperator.compressOp J (GoldbachCircleToolkit.ChebyshevOperator.chebOpT (R⁻¹ • Z) k)

theorem isSelfAdjoint_chebMoment (J : K →L[ℂ] H) (R : ℝ) (Z : H →L[ℂ] H) (hZ : IsSelfAdjoint Z)
    (k : ℤ) : IsSelfAdjoint (chebMoment J R Z k) := by
  unfold chebMoment GoldbachCircleToolkit.ChebyshevOperator.compressOp
  have hsa := GoldbachCircleToolkit.ChebyshevOperator.isSelfAdjoint_chebOpT (R⁻¹ • Z) (GoldbachCircleToolkit.ChebyshevOperator.isSelfAdjoint_smul_real hZ R⁻¹) k
  exact GoldbachCircleToolkit.FejerSpectralTransfer.isSelfAdjoint_compress J hsa

/-- Polynomial consistency of `qPosOp d R Z = cfc (GoldbachCircleToolkit.ChebyshevPositiveScalar.qPosScaled d R) Z` with the finite Chebyshev sum. -/
theorem qPosOp_eq_chebSum (d : ℕ) {R : ℝ} (hR : 0 < R) (Z : H →L[ℂ] H) (hZ : IsSelfAdjoint Z) :
    qPosOp d R Z =
      (1 / 2 : ℝ) • Z + (R / Real.pi) • (1 : H →L[ℂ] H) +
        (2 * R / Real.pi) • ∑ i ∈ Finset.range d,
          ((-1 : ℝ) ^ i * GoldbachCircleToolkit.ChebyshevPositiveScalar.tailCoeff 0 i) • GoldbachCircleToolkit.ChebyshevOperator.chebOpT (R⁻¹ • Z) ((2 * (i + 1) : ℕ) : ℤ) := by
  let polyQ : Polynomial ℝ :=
    Polynomial.C (R / 2 : ℝ) * (Polynomial.C R⁻¹ * Polynomial.X) +
      Polynomial.C (R / Real.pi) +
      Polynomial.C (2 * R / Real.pi) * ∑ i ∈ Finset.range d,
        Polynomial.C ((-1 : ℝ) ^ i * GoldbachCircleToolkit.ChebyshevPositiveScalar.tailCoeff 0 i) *
          (Polynomial.Chebyshev.T ℝ ((2 * (i + 1) : ℕ) : ℤ)).comp (Polynomial.C R⁻¹ * Polynomial.X)
  have eval_sum_aux : ∀ (x : ℝ) (s : Finset ℕ) (f : ℕ → Polynomial ℝ),
      Polynomial.eval x (∑ k ∈ s, f k) = ∑ k ∈ s, Polynomial.eval x (f k) := by
    intro x s f
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => simp [Finset.sum_insert ha, ih]
  have hpeval : GoldbachCircleToolkit.ChebyshevPositiveScalar.qPosScaled d R = fun x : ℝ => polyQ.eval x := by
    ext x
    simp only [GoldbachCircleToolkit.ChebyshevPositiveScalar.qPosScaled, GoldbachCircleToolkit.ChebyshevPositiveScalar.qPos, GoldbachCircleToolkit.ChebyshevPositiveScalar.posTerm, GoldbachCircleToolkit.ChebyshevPositiveScalar.cheb, polyQ, Polynomial.eval_add, Polynomial.eval_C,
      Polynomial.eval_mul, eval_sum_aux, Polynomial.eval_comp, Polynomial.eval_X, div_eq_mul_inv]
    have hRne : R ≠ 0 := hR.ne'
    rw [mul_add, mul_add, Finset.mul_sum, Finset.mul_sum]
    have h1 : R * (x * R⁻¹ * 2⁻¹) = R * 2⁻¹ * (R⁻¹ * x) := by field_simp [hRne]
    have h3 :
        (∑ x_1 ∈ Finset.range d, R * (2 * Real.pi⁻¹ *
          ((-1) ^ x_1 * GoldbachCircleToolkit.ChebyshevPositiveScalar.tailCoeff 0 x_1 * Polynomial.eval (x * R⁻¹) (Polynomial.Chebyshev.T ℝ ↑(2 * (x_1 + 1)))))) =
        ∑ x_1 ∈ Finset.range d, 2 * R * Real.pi⁻¹ *
          ((-1) ^ x_1 * GoldbachCircleToolkit.ChebyshevPositiveScalar.tailCoeff 0 x_1 * Polynomial.eval (R⁻¹ * x) (Polynomial.Chebyshev.T ℝ ↑(2 * (x_1 + 1)))) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_comm x R⁻¹]
      ring
    rw [h1, h3, one_mul, ← Finset.mul_sum]
  unfold qPosOp
  rw [hpeval, cfc_polynomial polyQ Z]
  have aeval_sum_aux : ∀ (s : Finset ℕ) (f : ℕ → Polynomial ℝ),
      Polynomial.aeval Z (∑ k ∈ s, f k) = ∑ k ∈ s, Polynomial.aeval Z (f k) := by
    intro s f
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => simp [Finset.sum_insert ha, ih]
  simp only [polyQ, map_add, map_mul, aeval_sum_aux, Polynomial.aeval_C, Polynomial.aeval_comp,
    Polynomial.aeval_X, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
  have hZ1 : (R / 2 : ℝ) • (R⁻¹ • Z) = (1 / 2 : ℝ) • Z := by
    rw [smul_smul]
    congr 1
    field_simp [hR.ne']
  rw [hZ1]
  unfold GoldbachCircleToolkit.ChebyshevOperator.chebOpT
  congr 2
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_smul]

/-- Direct positive-part estimator `H_d` using true first moment `M = J† X J`,
`Q = J† J`, and approximate even Chebyshev moments `C_{2k}(Y)`. -/
def chebPosApproxOp (d : ℕ) (R : ℝ) (X Y : H →L[ℂ] H) (J : K →L[ℂ] H) : K →L[ℂ] K :=
  (1 / 2 : ℝ) • GoldbachCircleToolkit.FejerSpectralEnvelope.compress J X + (R / Real.pi) • (J.adjoint.comp J) +
    (2 * R / Real.pi) • ∑ i ∈ Finset.range d,
      ((-1 : ℝ) ^ i * GoldbachCircleToolkit.ChebyshevPositiveScalar.tailCoeff 0 i) • chebMoment J R Y ((2 * (i + 1) : ℕ) : ℤ)

theorem isSelfAdjoint_chebPosApproxOp (d : ℕ) (R : ℝ) (X Y : H →L[ℂ] H)
    (hX : IsSelfAdjoint X) (hY : IsSelfAdjoint Y) (J : K →L[ℂ] H) :
    IsSelfAdjoint (chebPosApproxOp d R X Y J) := by
  unfold chebPosApproxOp
  have hM : IsSelfAdjoint (GoldbachCircleToolkit.FejerSpectralEnvelope.compress J X) := GoldbachCircleToolkit.FejerSpectralTransfer.isSelfAdjoint_compress J hX
  have hQ : IsSelfAdjoint (J.adjoint.comp J) := by
    rw [ContinuousLinearMap.isSelfAdjoint_iff']
    ext x
    simp [ContinuousLinearMap.adjoint_comp]
  have hS : IsSelfAdjoint (∑ i ∈ Finset.range d,
      ((-1 : ℝ) ^ i * GoldbachCircleToolkit.ChebyshevPositiveScalar.tailCoeff 0 i) • chebMoment J R Y ((2 * (i + 1) : ℕ) : ℤ)) := by
    rw [IsSelfAdjoint, star_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact (GoldbachCircleToolkit.ChebyshevOperator.isSelfAdjoint_smul_real (isSelfAdjoint_chebMoment J R Y hY _) _).star_eq
  exact ((GoldbachCircleToolkit.ChebyshevOperator.isSelfAdjoint_smul_real hM _).add (GoldbachCircleToolkit.ChebyshevOperator.isSelfAdjoint_smul_real hQ _)).add
    (GoldbachCircleToolkit.ChebyshevOperator.isSelfAdjoint_smul_real hS _)

/-- Expansion of `J† q_{d,R}(X) J` in terms of `M = J† X J`, `Q = J† J`, and `C_{2k}(X)`. -/
theorem compress_qPosOp_eq (d : ℕ) {R : ℝ} (hR : 0 < R) (X : H →L[ℂ] H) (hX : IsSelfAdjoint X)
    (J : K →L[ℂ] H) :
    GoldbachCircleToolkit.FejerSpectralEnvelope.compress J (qPosOp d R X) = chebPosApproxOp d R X X J := by
  rw [qPosOp_eq_chebSum d hR X hX]
  ext v
  simp only [chebPosApproxOp, GoldbachCircleToolkit.FejerSpectralEnvelope.compress, chebMoment, GoldbachCircleToolkit.ChebyshevOperator.compressOp, ContinuousLinearMap.comp_apply,
    add_apply, smul_apply, sum_apply, map_add, map_sum,
    ContinuousLinearMap.map_smul_of_tower, one_apply_eq_self]

/-- Termwise non-commutative Chebyshev moment stability:
`‖C_n(X) - C_n(Y)‖ ≤ U * n^2 * ε / R`. -/
theorem norm_chebMoment_sub_le {R : ℝ} (hR : 0 < R)
    (X Y : H →L[ℂ] H) (hX : IsSelfAdjoint X) (hY : IsSelfAdjoint Y)
    (hXR : ‖X‖ ≤ R) (hYR : ‖Y‖ ≤ R) {ε : ℝ} (hXY : ‖X - Y‖ ≤ ε)
    (J : K →L[ℂ] H) {U : ℝ} (hJU : ‖J‖ ^ 2 ≤ U) (n : ℕ) :
    ‖chebMoment J R X (n : ℤ) - chebMoment J R Y (n : ℤ)‖ ≤ U * (n : ℝ) ^ 2 * ε / R := by
  have hAX_sa : IsSelfAdjoint (R⁻¹ • X) := GoldbachCircleToolkit.ChebyshevOperator.isSelfAdjoint_smul_real hX R⁻¹
  have hAY_sa : IsSelfAdjoint (R⁻¹ • Y) := GoldbachCircleToolkit.ChebyshevOperator.isSelfAdjoint_smul_real hY R⁻¹
  have hAX_n : ‖R⁻¹ • X‖ ≤ 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le)]
    calc R⁻¹ * ‖X‖ ≤ R⁻¹ * R := by gcongr
      _ = 1 := inv_mul_cancel₀ hR.ne'
  have hAY_n : ‖R⁻¹ • Y‖ ≤ 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le)]
    calc R⁻¹ * ‖Y‖ ≤ R⁻¹ * R := by gcongr
      _ = 1 := inv_mul_cancel₀ hR.ne'
  have hsub : chebMoment J R X (n : ℤ) - chebMoment J R Y (n : ℤ) =
      GoldbachCircleToolkit.FejerSpectralEnvelope.compress J (GoldbachCircleToolkit.ChebyshevOperator.chebOpT (R⁻¹ • X) (n : ℤ) - GoldbachCircleToolkit.ChebyshevOperator.chebOpT (R⁻¹ • Y) (n : ℤ)) := by
    ext v
    simp [chebMoment, GoldbachCircleToolkit.ChebyshevOperator.compressOp, GoldbachCircleToolkit.FejerSpectralEnvelope.compress, ContinuousLinearMap.comp_apply]
  have hcheb := GoldbachCircleToolkit.ChebyshevOperator.norm_chebOpT_sub_le (R⁻¹ • X) (R⁻¹ • Y) hAX_sa hAY_sa hAX_n hAY_n n
  have hdiff_norm : ‖R⁻¹ • X - R⁻¹ • Y‖ ≤ ε / R := by
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le), inv_mul_eq_div]
    exact div_le_div_of_nonneg_right hXY hR.le
  rw [hsub]
  calc ‖GoldbachCircleToolkit.FejerSpectralEnvelope.compress J (GoldbachCircleToolkit.ChebyshevOperator.chebOpT (R⁻¹ • X) (n : ℤ) - GoldbachCircleToolkit.ChebyshevOperator.chebOpT (R⁻¹ • Y) (n : ℤ))‖
      ≤ ‖J‖ ^ 2 * ‖GoldbachCircleToolkit.ChebyshevOperator.chebOpT (R⁻¹ • X) (n : ℤ) - GoldbachCircleToolkit.ChebyshevOperator.chebOpT (R⁻¹ • Y) (n : ℤ)‖ := GoldbachCircleToolkit.FejerSpectralTransfer.norm_compress_le J _
    _ ≤ U * ((n : ℝ) ^ 2 * (ε / R)) := by
        gcongr
        · exact (sq_nonneg ‖J‖).trans hJU
        · exact hcheb.trans (mul_le_mul_of_nonneg_left hdiff_norm (sq_nonneg _))
    _ = U * (n : ℝ) ^ 2 * ε / R := by ring

/-- Stability error between `J† q_{d,R}(X) J` and `H_d`:
`‖J† q_{d,R}(X) J - H_d‖ ≤ 8 * U * ε * d / (3 * π)`. -/
theorem norm_compress_qPosOp_sub_chebPosApproxOp_le (d : ℕ) {R : ℝ} (hR : 0 < R)
    (X Y : H →L[ℂ] H) (hX : IsSelfAdjoint X) (hY : IsSelfAdjoint Y)
    (hXR : ‖X‖ ≤ R) (hYR : ‖Y‖ ≤ R) {ε : ℝ} (hXY : ‖X - Y‖ ≤ ε)
    (J : K →L[ℂ] H) {U : ℝ} (hJU : ‖J‖ ^ 2 ≤ U) :
    ‖GoldbachCircleToolkit.FejerSpectralEnvelope.compress J (qPosOp d R X) - chebPosApproxOp d R X Y J‖ ≤
      8 * U * ε * (d : ℝ) / (3 * Real.pi) := by
  rw [compress_qPosOp_eq d hR X hX J]
  have hdiff : chebPosApproxOp d R X X J - chebPosApproxOp d R X Y J =
      (2 * R / Real.pi) • ∑ i ∈ Finset.range d,
        ((-1 : ℝ) ^ i * GoldbachCircleToolkit.ChebyshevPositiveScalar.tailCoeff 0 i) •
          (chebMoment J R X ((2 * (i + 1) : ℕ) : ℤ) - chebMoment J R Y ((2 * (i + 1) : ℕ) : ℤ)) := by
    unfold chebPosApproxOp
    rw [add_sub_add_left_eq_sub, ← smul_sub, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_sub]
  rw [hdiff, norm_smul, Real.norm_of_nonneg (by positivity)]
  have hU_nonneg : 0 ≤ U := (sq_nonneg ‖J‖).trans hJU
  have hε_nonneg : 0 ≤ ε := (norm_nonneg (X - Y)).trans hXY
  have hsum :
      ‖∑ i ∈ Finset.range d,
        ((-1 : ℝ) ^ i * GoldbachCircleToolkit.ChebyshevPositiveScalar.tailCoeff 0 i) •
          (chebMoment J R X ((2 * (i + 1) : ℕ) : ℤ) - chebMoment J R Y ((2 * (i + 1) : ℕ) : ℤ))‖ ≤
      (4 * (d : ℝ) / 3) * (U * ε / R) := by
    calc ‖∑ i ∈ Finset.range d, _‖
        ≤ ∑ i ∈ Finset.range d,
            ‖((-1 : ℝ) ^ i * GoldbachCircleToolkit.ChebyshevPositiveScalar.tailCoeff 0 i) •
              (chebMoment J R X ((2 * (i + 1) : ℕ) : ℤ) -
                chebMoment J R Y ((2 * (i + 1) : ℕ) : ℤ))‖ := norm_sum_le _ _
      _ ≤ ∑ i ∈ Finset.range d,
            (4 * ((i : ℝ) + 1) ^ 2 * GoldbachCircleToolkit.ChebyshevPositiveScalar.tailCoeff 0 i) * (U * ε / R) := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
            abs_of_nonneg (GoldbachCircleToolkit.ChebyshevPositiveScalar.tailCoeff_nonneg 0 i)]
          have hm := norm_chebMoment_sub_le hR X Y hX hY hXR hYR hXY J hJU (2 * (i + 1))
          have hcast : ((2 * (i + 1) : ℕ) : ℝ) ^ 2 = 4 * ((i : ℝ) + 1) ^ 2 := by
            push_cast; ring
          rw [hcast] at hm
          calc GoldbachCircleToolkit.ChebyshevPositiveScalar.tailCoeff 0 i *
                ‖chebMoment J R X ((2 * (i + 1) : ℕ) : ℤ) -
                  chebMoment J R Y ((2 * (i + 1) : ℕ) : ℤ)‖
              ≤ GoldbachCircleToolkit.ChebyshevPositiveScalar.tailCoeff 0 i * (U * (4 * ((i : ℝ) + 1) ^ 2) * ε / R) :=
                mul_le_mul_of_nonneg_left hm (GoldbachCircleToolkit.ChebyshevPositiveScalar.tailCoeff_nonneg 0 i)
            _ = (4 * ((i : ℝ) + 1) ^ 2 * GoldbachCircleToolkit.ChebyshevPositiveScalar.tailCoeff 0 i) * (U * ε / R) := by ring
      _ = (∑ i ∈ Finset.range d, 4 * ((i : ℝ) + 1) ^ 2 * GoldbachCircleToolkit.ChebyshevPositiveScalar.tailCoeff 0 i) * (U * ε / R) := by
          rw [← Finset.sum_mul]
      _ ≤ (4 * (d : ℝ) / 3) * (U * ε / R) := by
          gcongr
          exact GoldbachCircleToolkit.ChebyshevPositiveScalar.stability_weight_le d
  calc (2 * R / Real.pi) * ‖∑ i ∈ Finset.range d, _‖
      ≤ (2 * R / Real.pi) * ((4 * (d : ℝ) / 3) * (U * ε / R)) := by gcongr
    _ = 8 * U * ε * (d : ℝ) / (3 * Real.pi) := by
        field_simp [hR.ne', Real.pi_ne_zero]
        ring

/-- Final norm enclosure for `G = J† X_+ J` and `H_d`:
`‖G - H_d‖ ≤ R * U / (π * (2d + 1)) + 8 * U * ε * d / (3 * π)`. -/
theorem norm_positiveOp_sub_chebPosApproxOp_le (d : ℕ) {R : ℝ} (hR : 0 < R)
    (X Y : H →L[ℂ] H) (hX : IsSelfAdjoint X) (hY : IsSelfAdjoint Y)
    (hXR : ‖X‖ ≤ R) (hYR : ‖Y‖ ≤ R) {ε : ℝ} (hXY : ‖X - Y‖ ≤ ε)
    (J : K →L[ℂ] H) {U : ℝ} (hJU : ‖J‖ ^ 2 ≤ U) :
    ‖GoldbachCircleToolkit.FejerSpectralEnvelope.compress J (GoldbachCircleToolkit.FejerSpectralEnvelope.positiveOp X) - chebPosApproxOp d R X Y J‖ ≤
      R * U / (Real.pi * (2 * (d : ℝ) + 1)) + 8 * U * ε * (d : ℝ) / (3 * Real.pi) := by
  have h1 := norm_compress_positiveOp_sub_qPosOp_le d hR X hX hXR J hJU
  have h2 := norm_compress_qPosOp_sub_chebPosApproxOp_le d hR X Y hX hY hXR hYR hXY J hJU
  calc ‖GoldbachCircleToolkit.FejerSpectralEnvelope.compress J (GoldbachCircleToolkit.FejerSpectralEnvelope.positiveOp X) - chebPosApproxOp d R X Y J‖
      = ‖(GoldbachCircleToolkit.FejerSpectralEnvelope.compress J (GoldbachCircleToolkit.FejerSpectralEnvelope.positiveOp X) - GoldbachCircleToolkit.FejerSpectralEnvelope.compress J (qPosOp d R X)) +
          (GoldbachCircleToolkit.FejerSpectralEnvelope.compress J (qPosOp d R X) - chebPosApproxOp d R X Y J)‖ := by
          congr 1; abel
    _ ≤ ‖GoldbachCircleToolkit.FejerSpectralEnvelope.compress J (GoldbachCircleToolkit.FejerSpectralEnvelope.positiveOp X) - GoldbachCircleToolkit.FejerSpectralEnvelope.compress J (qPosOp d R X)‖ +
          ‖GoldbachCircleToolkit.FejerSpectralEnvelope.compress J (qPosOp d R X) - chebPosApproxOp d R X Y J‖ := norm_add_le _ _
    _ ≤ R * U / (Real.pi * (2 * (d : ℝ) + 1)) + 8 * U * ε * (d : ℝ) / (3 * Real.pi) := by gcongr

/-- Final two-sided Loewner enclosure for `G = J† X_+ J` and `H_d`:
`H_d - E_d • 1 ≤ G ∧ G ≤ H_d + E_d • 1`. -/
theorem loewner_positiveOp_chebPosApproxOp (d : ℕ) {R : ℝ} (hR : 0 < R)
    (X Y : H →L[ℂ] H) (hX : IsSelfAdjoint X) (hY : IsSelfAdjoint Y)
    (hXR : ‖X‖ ≤ R) (hYR : ‖Y‖ ≤ R) {ε : ℝ} (hXY : ‖X - Y‖ ≤ ε)
    (J : K →L[ℂ] H) {U : ℝ} (hJU : ‖J‖ ^ 2 ≤ U) :
    let G := GoldbachCircleToolkit.FejerSpectralEnvelope.compress J (GoldbachCircleToolkit.FejerSpectralEnvelope.positiveOp X)
    let H_d := chebPosApproxOp d R X Y J
    let E_d := R * U / (Real.pi * (2 * (d : ℝ) + 1)) + 8 * U * ε * (d : ℝ) / (3 * Real.pi)
    H_d - E_d • (1 : K →L[ℂ] K) ≤ G ∧ G ≤ H_d + E_d • (1 : K →L[ℂ] K) := by
  dsimp only
  set G := GoldbachCircleToolkit.FejerSpectralEnvelope.compress J (GoldbachCircleToolkit.FejerSpectralEnvelope.positiveOp X)
  set H_d := chebPosApproxOp d R X Y J
  set E_d := R * U / (Real.pi * (2 * (d : ℝ) + 1)) + 8 * U * ε * (d : ℝ) / (3 * Real.pi)
  have hDiff_sa : IsSelfAdjoint (G - H_d) :=
    (GoldbachCircleToolkit.FejerSpectralTransfer.isSelfAdjoint_compress J (isSelfAdjoint_positiveOp X)).sub
      (isSelfAdjoint_chebPosApproxOp d R X Y hX hY J)
  have hnorm := norm_positiveOp_sub_chebPosApproxOp_le d hR X Y hX hY hXR hYR hXY J hJU
  obtain ⟨hlo, hhi⟩ := GoldbachCircleToolkit.FejerSpectralTransfer.loewner_bounds_of_isSelfAdjoint_norm_le (G - H_d) hDiff_sa hnorm
  constructor
  · have h1 : -(E_d • (1 : K →L[ℂ] K)) + H_d ≤ (G - H_d) + H_d := add_le_add hlo le_rfl
    rwa [neg_add_eq_sub, sub_add_cancel] at h1
  · have h2 : (G - H_d) + H_d ≤ E_d • (1 : K →L[ℂ] K) + H_d := add_le_add hhi le_rfl
    rwa [sub_add_cancel, add_comm (E_d • (1 : K →L[ℂ] K)) H_d] at h2

end OperatorCFCAndStability

section EvenGramAndMomentPropagation

variable {H K : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- Even-moment Gram identity imported from `ChebyshevOperatorKit.compressOp_chebOpT_two_mul`:
`chebMoment J R Y (2 * k) = 2 • ((GoldbachCircleToolkit.ChebyshevOperator.chebOpT (R⁻¹ • Y) k ∘L J)† ∘L (GoldbachCircleToolkit.ChebyshevOperator.chebOpT (R⁻¹ • Y) k ∘L J)) - J† ∘L J`. -/
theorem chebMoment_two_mul_gram (J : K →L[ℂ] H) (R : ℝ) (Y : H →L[ℂ] H) (hY : IsSelfAdjoint Y)
    (k : ℤ) :
    chebMoment J R Y (2 * k) =
      (2 : ℝ) • ((GoldbachCircleToolkit.ChebyshevOperator.chebOpT (R⁻¹ • Y) k ∘L J)† ∘L (GoldbachCircleToolkit.ChebyshevOperator.chebOpT (R⁻¹ • Y) k ∘L J)) - J† ∘L J :=
  GoldbachCircleToolkit.ChebyshevOperator.compressOp_chebOpT_two_mul (R⁻¹ • Y) (GoldbachCircleToolkit.ChebyshevOperator.isSelfAdjoint_smul_real hY R⁻¹) J k

/-- Gram-based estimator using Krylov/Chebyshev blocks `W_k = T_k(Y/R) ∘L J` directly. -/
def chebPosApproxOpGram (d : ℕ) (R : ℝ) (X Y : H →L[ℂ] H) (J : K →L[ℂ] H) : K →L[ℂ] K :=
  (1 / 2 : ℝ) • GoldbachCircleToolkit.FejerSpectralEnvelope.compress J X + (R / Real.pi) • (J.adjoint.comp J) +
    (2 * R / Real.pi) • ∑ i ∈ Finset.range d,
      ((-1 : ℝ) ^ i * GoldbachCircleToolkit.ChebyshevPositiveScalar.tailCoeff 0 i) •
        ((2 : ℝ) • ((GoldbachCircleToolkit.ChebyshevOperator.chebOpT (R⁻¹ • Y) ((i + 1 : ℕ) : ℤ) ∘L J)† ∘L
          (GoldbachCircleToolkit.ChebyshevOperator.chebOpT (R⁻¹ • Y) ((i + 1 : ℕ) : ℤ) ∘L J)) - J† ∘L J)

theorem chebPosApproxOp_eq_gram (d : ℕ) (R : ℝ) (X Y : H →L[ℂ] H) (hY : IsSelfAdjoint Y)
    (J : K →L[ℂ] H) :
    chebPosApproxOp d R X Y J = chebPosApproxOpGram d R X Y J := by
  unfold chebPosApproxOp chebPosApproxOpGram
  congr 2
  refine Finset.sum_congr rfl fun i _ => ?_
  have heq : ((2 * (i + 1) : ℕ) : ℤ) = 2 * ((i + 1 : ℕ) : ℤ) := by push_cast; ring
  rw [heq, chebMoment_two_mul_gram J R Y hY ((i + 1 : ℕ) : ℤ)]

/-- Full two-sided Loewner certification consuming the even-moment Gram representation directly. -/
theorem loewner_positiveOp_chebPosApproxOpGram (d : ℕ) {R : ℝ} (hR : 0 < R)
    (X Y : H →L[ℂ] H) (hX : IsSelfAdjoint X) (hY : IsSelfAdjoint Y)
    (hXR : ‖X‖ ≤ R) (hYR : ‖Y‖ ≤ R) {ε : ℝ} (hXY : ‖X - Y‖ ≤ ε)
    (J : K →L[ℂ] H) {U : ℝ} (hJU : ‖J‖ ^ 2 ≤ U) :
    let G := GoldbachCircleToolkit.FejerSpectralEnvelope.compress J (GoldbachCircleToolkit.FejerSpectralEnvelope.positiveOp X)
    let H_gram := chebPosApproxOpGram d R X Y J
    let E_d := R * U / (Real.pi * (2 * (d : ℝ) + 1)) + 8 * U * ε * (d : ℝ) / (3 * Real.pi)
    H_gram - E_d • (1 : K →L[ℂ] K) ≤ G ∧ G ≤ H_gram + E_d • (1 : K →L[ℂ] K) := by
  dsimp only
  rw [← chebPosApproxOp_eq_gram d R X Y hY J]
  exact loewner_positiveOp_chebPosApproxOp d hR X Y hX hY hXR hYR hXY J hJU

/-- Approximate finite-moment estimator `Hhat_d` constructed from approximate moments
`Mhat`, `Qhat`, and `Chat i ≈ C_{2(i+1)}(Y)`. -/
def approxChebPosApproxOp (d : ℕ) (R : ℝ) (Mhat Qhat : K →L[ℂ] K) (Chat : ℕ → K →L[ℂ] K) :
    K →L[ℂ] K :=
  (1 / 2 : ℝ) • Mhat + (R / Real.pi) • Qhat +
    (2 * R / Real.pi) • ∑ i ∈ Finset.range d,
      ((-1 : ℝ) ^ i * GoldbachCircleToolkit.ChebyshevPositiveScalar.tailCoeff 0 i) • Chat i

/-- Finite moment error propagation (no self-adjointness assumed on `Mhat, Qhat, Chat`):
`‖Hhat_d - H_d‖ ≤ δ_M / 2 + (R / π) * δ_Q + (2 * R / π) * ∑_{i<d} GoldbachCircleToolkit.ChebyshevPositiveScalar.tailCoeff 0 i * δ i`. -/
theorem norm_approxChebPosApproxOp_sub_le (d : ℕ) {R : ℝ} (hR : 0 < R)
    (X Y : H →L[ℂ] H) (J : K →L[ℂ] H)
    (Mhat Qhat : K →L[ℂ] K) (Chat : ℕ → K →L[ℂ] K)
    {δ_M δ_Q : ℝ} {δ : ℕ → ℝ}
    (hM : ‖Mhat - GoldbachCircleToolkit.FejerSpectralEnvelope.compress J X‖ ≤ δ_M)
    (hQ : ‖Qhat - J.adjoint.comp J‖ ≤ δ_Q)
    (hC : ∀ i ∈ Finset.range d,
      ‖Chat i - chebMoment J R Y ((2 * (i + 1) : ℕ) : ℤ)‖ ≤ δ i) :
    ‖approxChebPosApproxOp d R Mhat Qhat Chat - chebPosApproxOp d R X Y J‖ ≤
      δ_M / 2 + (R / Real.pi) * δ_Q +
        (2 * R / Real.pi) * ∑ i ∈ Finset.range d, GoldbachCircleToolkit.ChebyshevPositiveScalar.tailCoeff 0 i * δ i := by
  have hdiff : approxChebPosApproxOp d R Mhat Qhat Chat - chebPosApproxOp d R X Y J =
      (1 / 2 : ℝ) • (Mhat - GoldbachCircleToolkit.FejerSpectralEnvelope.compress J X) +
      (R / Real.pi) • (Qhat - J.adjoint.comp J) +
      (2 * R / Real.pi) • ∑ i ∈ Finset.range d,
        ((-1 : ℝ) ^ i * GoldbachCircleToolkit.ChebyshevPositiveScalar.tailCoeff 0 i) •
          (Chat i - chebMoment J R Y ((2 * (i + 1) : ℕ) : ℤ)) := by
    unfold approxChebPosApproxOp chebPosApproxOp
    have hsum :
        (∑ i ∈ Finset.range d, ((-1 : ℝ) ^ i * GoldbachCircleToolkit.ChebyshevPositiveScalar.tailCoeff 0 i) • Chat i) -
          (∑ i ∈ Finset.range d, ((-1 : ℝ) ^ i * GoldbachCircleToolkit.ChebyshevPositiveScalar.tailCoeff 0 i) •
            chebMoment J R Y ((2 * (i + 1) : ℕ) : ℤ)) =
        ∑ i ∈ Finset.range d, ((-1 : ℝ) ^ i * GoldbachCircleToolkit.ChebyshevPositiveScalar.tailCoeff 0 i) •
          (Chat i - chebMoment J R Y ((2 * (i + 1) : ℕ) : ℤ)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [smul_sub]
    rw [← hsum]
    simp only [smul_sub]
    abel
  rw [hdiff]
  have h1 : ‖(1 / 2 : ℝ) • (Mhat - GoldbachCircleToolkit.FejerSpectralEnvelope.compress J X)‖ ≤ δ_M / 2 := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
    linarith
  have h2 : ‖(R / Real.pi) • (Qhat - J.adjoint.comp J)‖ ≤ (R / Real.pi) * δ_Q := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    gcongr
  have h3 : ‖(2 * R / Real.pi) • ∑ i ∈ Finset.range d,
        ((-1 : ℝ) ^ i * GoldbachCircleToolkit.ChebyshevPositiveScalar.tailCoeff 0 i) •
          (Chat i - chebMoment J R Y ((2 * (i + 1) : ℕ) : ℤ))‖ ≤
      (2 * R / Real.pi) * ∑ i ∈ Finset.range d, GoldbachCircleToolkit.ChebyshevPositiveScalar.tailCoeff 0 i * δ i := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    gcongr
    calc ‖∑ i ∈ Finset.range d, _‖
        ≤ ∑ i ∈ Finset.range d,
            ‖((-1 : ℝ) ^ i * GoldbachCircleToolkit.ChebyshevPositiveScalar.tailCoeff 0 i) •
              (Chat i - chebMoment J R Y ((2 * (i + 1) : ℕ) : ℤ))‖ := norm_sum_le _ _
      _ ≤ ∑ i ∈ Finset.range d, GoldbachCircleToolkit.ChebyshevPositiveScalar.tailCoeff 0 i * δ i := by
          refine Finset.sum_le_sum fun i hi => ?_
          rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
            abs_of_nonneg (GoldbachCircleToolkit.ChebyshevPositiveScalar.tailCoeff_nonneg 0 i)]
          exact mul_le_mul_of_nonneg_left (hC i hi) (GoldbachCircleToolkit.ChebyshevPositiveScalar.tailCoeff_nonneg 0 i)
  calc ‖(1 / 2 : ℝ) • (Mhat - GoldbachCircleToolkit.FejerSpectralEnvelope.compress J X) + (R / Real.pi) • (Qhat - J.adjoint.comp J) +
          (2 * R / Real.pi) • ∑ i ∈ Finset.range d, _‖
      ≤ ‖(1 / 2 : ℝ) • (Mhat - GoldbachCircleToolkit.FejerSpectralEnvelope.compress J X) + (R / Real.pi) • (Qhat - J.adjoint.comp J)‖ +
          ‖(2 * R / Real.pi) • ∑ i ∈ Finset.range d, _‖ := norm_add_le _ _
    _ ≤ ‖(1 / 2 : ℝ) • (Mhat - GoldbachCircleToolkit.FejerSpectralEnvelope.compress J X)‖ + ‖(R / Real.pi) • (Qhat - J.adjoint.comp J)‖ +
          ‖(2 * R / Real.pi) • ∑ i ∈ Finset.range d, _‖ := by gcongr; exact norm_add_le _ _
    _ ≤ δ_M / 2 + (R / Real.pi) * δ_Q +
          (2 * R / Real.pi) * ∑ i ∈ Finset.range d, GoldbachCircleToolkit.ChebyshevPositiveScalar.tailCoeff 0 i * δ i := by gcongr

/-- Total norm enclosure `‖G - Hhat_d‖ ≤ E_d + F_d` (no self-adjointness assumed on `Hhat_d`). -/
theorem norm_positiveOp_sub_approxChebPosApproxOp_le (d : ℕ) {R : ℝ} (hR : 0 < R)
    (X Y : H →L[ℂ] H) (hX : IsSelfAdjoint X) (hY : IsSelfAdjoint Y)
    (hXR : ‖X‖ ≤ R) (hYR : ‖Y‖ ≤ R) {ε : ℝ} (hXY : ‖X - Y‖ ≤ ε)
    (J : K →L[ℂ] H) {U : ℝ} (hJU : ‖J‖ ^ 2 ≤ U)
    (Mhat Qhat : K →L[ℂ] K) (Chat : ℕ → K →L[ℂ] K)
    {δ_M δ_Q : ℝ} {δ : ℕ → ℝ}
    (hM : ‖Mhat - GoldbachCircleToolkit.FejerSpectralEnvelope.compress J X‖ ≤ δ_M)
    (hQ : ‖Qhat - J.adjoint.comp J‖ ≤ δ_Q)
    (hC : ∀ i ∈ Finset.range d,
      ‖Chat i - chebMoment J R Y ((2 * (i + 1) : ℕ) : ℤ)‖ ≤ δ i) :
    let E_d := R * U / (Real.pi * (2 * (d : ℝ) + 1)) + 8 * U * ε * (d : ℝ) / (3 * Real.pi)
    let F_d := δ_M / 2 + (R / Real.pi) * δ_Q +
      (2 * R / Real.pi) * ∑ i ∈ Finset.range d, GoldbachCircleToolkit.ChebyshevPositiveScalar.tailCoeff 0 i * δ i
    ‖GoldbachCircleToolkit.FejerSpectralEnvelope.compress J (GoldbachCircleToolkit.FejerSpectralEnvelope.positiveOp X) - approxChebPosApproxOp d R Mhat Qhat Chat‖ ≤ E_d + F_d := by
  dsimp only
  have hE := norm_positiveOp_sub_chebPosApproxOp_le d hR X Y hX hY hXR hYR hXY J hJU
  have hF := norm_approxChebPosApproxOp_sub_le d hR X Y J Mhat Qhat Chat hM hQ hC
  calc ‖GoldbachCircleToolkit.FejerSpectralEnvelope.compress J (GoldbachCircleToolkit.FejerSpectralEnvelope.positiveOp X) - approxChebPosApproxOp d R Mhat Qhat Chat‖
      = ‖(GoldbachCircleToolkit.FejerSpectralEnvelope.compress J (GoldbachCircleToolkit.FejerSpectralEnvelope.positiveOp X) - chebPosApproxOp d R X Y J) -
          (approxChebPosApproxOp d R Mhat Qhat Chat - chebPosApproxOp d R X Y J)‖ := by
          congr 1; abel
    _ ≤ ‖GoldbachCircleToolkit.FejerSpectralEnvelope.compress J (GoldbachCircleToolkit.FejerSpectralEnvelope.positiveOp X) - chebPosApproxOp d R X Y J‖ +
          ‖approxChebPosApproxOp d R Mhat Qhat Chat - chebPosApproxOp d R X Y J‖ := norm_sub_le _ _
    _ ≤ (R * U / (Real.pi * (2 * (d : ℝ) + 1)) + 8 * U * ε * (d : ℝ) / (3 * Real.pi)) +
          (δ_M / 2 + (R / Real.pi) * δ_Q +
            (2 * R / Real.pi) * ∑ i ∈ Finset.range d, GoldbachCircleToolkit.ChebyshevPositiveScalar.tailCoeff 0 i * δ i) := by gcongr

/-- Two-sided Loewner enclosure for `G` and approximate finite-moment estimator `Hhat_d`
under explicit self-adjointness `IsSelfAdjoint Hhat_d`. -/
theorem loewner_positiveOp_approxChebPosApproxOp (d : ℕ) {R : ℝ} (hR : 0 < R)
    (X Y : H →L[ℂ] H) (hX : IsSelfAdjoint X) (hY : IsSelfAdjoint Y)
    (hXR : ‖X‖ ≤ R) (hYR : ‖Y‖ ≤ R) {ε : ℝ} (hXY : ‖X - Y‖ ≤ ε)
    (J : K →L[ℂ] H) {U : ℝ} (hJU : ‖J‖ ^ 2 ≤ U)
    (Mhat Qhat : K →L[ℂ] K) (Chat : ℕ → K →L[ℂ] K)
    (hHhat : IsSelfAdjoint (approxChebPosApproxOp d R Mhat Qhat Chat))
    {δ_M δ_Q : ℝ} {δ : ℕ → ℝ}
    (hM : ‖Mhat - GoldbachCircleToolkit.FejerSpectralEnvelope.compress J X‖ ≤ δ_M)
    (hQ : ‖Qhat - J.adjoint.comp J‖ ≤ δ_Q)
    (hC : ∀ i ∈ Finset.range d,
      ‖Chat i - chebMoment J R Y ((2 * (i + 1) : ℕ) : ℤ)‖ ≤ δ i) :
    let G := GoldbachCircleToolkit.FejerSpectralEnvelope.compress J (GoldbachCircleToolkit.FejerSpectralEnvelope.positiveOp X)
    let Hhat := approxChebPosApproxOp d R Mhat Qhat Chat
    let E_d := R * U / (Real.pi * (2 * (d : ℝ) + 1)) + 8 * U * ε * (d : ℝ) / (3 * Real.pi)
    let F_d := δ_M / 2 + (R / Real.pi) * δ_Q +
      (2 * R / Real.pi) * ∑ i ∈ Finset.range d, GoldbachCircleToolkit.ChebyshevPositiveScalar.tailCoeff 0 i * δ i
    Hhat - (E_d + F_d) • (1 : K →L[ℂ] K) ≤ G ∧ G ≤ Hhat + (E_d + F_d) • (1 : K →L[ℂ] K) := by
  dsimp only
  set G := GoldbachCircleToolkit.FejerSpectralEnvelope.compress J (GoldbachCircleToolkit.FejerSpectralEnvelope.positiveOp X)
  set Hhat := approxChebPosApproxOp d R Mhat Qhat Chat
  set E_d := R * U / (Real.pi * (2 * (d : ℝ) + 1)) + 8 * U * ε * (d : ℝ) / (3 * Real.pi)
  set F_d := δ_M / 2 + (R / Real.pi) * δ_Q +
    (2 * R / Real.pi) * ∑ i ∈ Finset.range d, GoldbachCircleToolkit.ChebyshevPositiveScalar.tailCoeff 0 i * δ i
  have hDiff_sa : IsSelfAdjoint (G - Hhat) :=
    (GoldbachCircleToolkit.FejerSpectralTransfer.isSelfAdjoint_compress J (isSelfAdjoint_positiveOp X)).sub hHhat
  have hnorm := norm_positiveOp_sub_approxChebPosApproxOp_le d hR X Y hX hY hXR hYR hXY J hJU
    Mhat Qhat Chat hM hQ hC
  dsimp only at hnorm
  obtain ⟨hlo, hhi⟩ := GoldbachCircleToolkit.FejerSpectralTransfer.loewner_bounds_of_isSelfAdjoint_norm_le (G - Hhat) hDiff_sa hnorm
  constructor
  · have h1 : -((E_d + F_d) • (1 : K →L[ℂ] K)) + Hhat ≤ (G - Hhat) + Hhat :=
      add_le_add hlo le_rfl
    rwa [neg_add_eq_sub, sub_add_cancel] at h1
  · have h2 : (G - Hhat) + Hhat ≤ (E_d + F_d) • (1 : K →L[ℂ] K) + Hhat :=
      add_le_add hhi le_rfl
    rwa [sub_add_cancel, add_comm ((E_d + F_d) • (1 : K →L[ℂ] K)) Hhat] at h2

end EvenGramAndMomentPropagation

end GoldbachCircleToolkit.ChebyshevPositiveApproximation
