/-
Copyright (c) 2026 LiLiuSpectralResearch (LLSR). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Pure-Mathlib positive-part perturbation bounds for self-adjoint elements in a
unital complex C*-algebra with star order, and for shifted bounded self-adjoint
operators on an arbitrary complex Hilbert space:
- `norm_sqrt_sub_le`: `‖CFC.sqrt a - CFC.sqrt b‖ ≤ Real.sqrt ‖a - b‖`
- `norm_posPart_sub_le`: `‖x⁺ - y⁺‖ ≤ (ε + Real.sqrt (2 * R * ε)) / 2`
- `positiveExcessPerturbation`: Hilbert-space shifted operator interface

Mathematical source: LLSR-LEAN-01A / CGandGameEngineLearner/goldbach-proofs#7446.
-/
import Mathlib

namespace GoldbachCircleToolkit.PositiveSpectralExcess

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

private theorem sqrt_le_shift {a b : A} {d : ℝ} (hb : 0 ≤ b) (hd : 0 ≤ d)
    (hab : a ≤ b + algebraMap ℝ A d) :
    CFC.sqrt a ≤ CFC.sqrt b + algebraMap ℝ A (Real.sqrt d) := by
  let k := algebraMap ℝ A (Real.sqrt d)
  have hk : 0 ≤ k := by
    dsimp [k]
    rw [Algebra.algebraMap_eq_smul_one]
    exact smul_nonneg (Real.sqrt_nonneg _) zero_le_one
  have hk2 : k * k = algebraMap ℝ A d := by
    rw [show k * k = algebraMap ℝ A (Real.sqrt d * Real.sqrt d) from (map_mul ..).symm,
      Real.mul_self_sqrt hd]
  have hcross : 0 ≤ k * CFC.sqrt b := by
    rw [show k * CFC.sqrt b = Real.sqrt d • CFC.sqrt b from (Algebra.smul_def ..).symm]
    exact smul_nonneg (Real.sqrt_nonneg _) (CFC.sqrt_nonneg _)
  have hc := Algebra.commutes (A := A) (Real.sqrt d) (CFC.sqrt b)
  change k * CFC.sqrt b = CFC.sqrt b * k at hc
  have hsq : b + algebraMap ℝ A d ≤ (CFC.sqrt b + k) ^ 2 := by
    rw [sq, add_mul, mul_add, mul_add, ← hc, hk2, CFC.sqrt_mul_sqrt_self b hb]
    calc
      _ ≤ (b + algebraMap ℝ A d) + (k * CFC.sqrt b + k * CFC.sqrt b) :=
        le_add_of_nonneg_right (add_nonneg hcross hcross)
      _ = _ := by abel
  exact (CFC.sqrt_le_sqrt _ _ (hab.trans hsq)).trans_eq
    (CFC.sqrt_sq _ (add_nonneg (CFC.sqrt_nonneg _) hk))

/-- The square root on the positive cone is Hölder continuous with exponent one half. -/
theorem norm_sqrt_sub_le {a b : A} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ‖CFC.sqrt a - CFC.sqrt b‖ ≤ Real.sqrt ‖a - b‖ := by
  nontriviality A
  have upper {x y : A} (hx : 0 ≤ x) (hy : 0 ≤ y) :
      CFC.sqrt x - CFC.sqrt y ≤ algebraMap ℝ A (Real.sqrt ‖x - y‖) := by
    have h := IsSelfAdjoint.le_algebraMap_norm_self (x - y)
      (hx.isSelfAdjoint.sub hy.isSelfAdjoint)
    exact sub_le_iff_le_add'.2 (sqrt_le_shift hy (norm_nonneg _) (sub_le_iff_le_add'.1 h))
  have hlow := neg_le_neg (upper hb ha)
  rw [neg_sub, norm_sub_rev b a] at hlow
  have h := IsSelfAdjoint.norm_le_max_of_le_of_le hlow (upper ha hb)
  rw [norm_neg, max_self] at h
  simpa [Real.norm_of_nonneg (Real.sqrt_nonneg _)] using h

/-- Perturbation of the positive part of two self-adjoint elements. -/
theorem norm_posPart_sub_le {x y : A} (hx : IsSelfAdjoint x) (hy : IsSelfAdjoint y)
    {ε R : ℝ} (hd : ‖x - y‖ ≤ ε) (hr : max ‖x‖ ‖y‖ ≤ R) :
    ‖x⁺ - y⁺‖ ≤ (ε + Real.sqrt (2 * R * ε)) / 2 := by
  obtain ⟨hrx, hry⟩ := max_le_iff.mp hr
  have hR := (norm_nonneg x).trans hrx
  have hε := (norm_nonneg (x - y)).trans hd
  have hsq : ‖x * x - y * y‖ ≤ 2 * R * ε := calc
    _ = ‖x * (x - y) + (x - y) * y‖ := by rw [mul_sub, sub_mul]; congr 1; abel
    _ ≤ ‖x * (x - y)‖ + ‖(x - y) * y‖ := norm_add_le ..
    _ ≤ ‖x‖ * ‖x - y‖ + ‖x - y‖ * ‖y‖ := add_le_add (norm_mul_le ..) (norm_mul_le ..)
    _ ≤ R * ε + ε * R := by gcongr
    _ = _ := by ring
  have habs : ‖CFC.abs x - CFC.abs y‖ ≤ Real.sqrt (2 * R * ε) := by
    have h := norm_sqrt_sub_le (star_mul_self_nonneg x) (star_mul_self_nonneg y)
    exact h.trans (Real.sqrt_le_sqrt (by simpa [hx.star_eq, hy.star_eq] using hsq))
  have htwo : (2 : ℕ) • (x⁺ - y⁺) = (CFC.abs x - CFC.abs y) + (x - y) := by
    rw [smul_sub, ← CFC.abs_add_self x hx, ← CFC.abs_add_self y hy]
    abel
  have h := (norm_add_le (CFC.abs x - CFC.abs y) (x - y)).trans (add_le_add habs hd)
  rw [← htwo, RCLike.norm_nsmul ℝ, nsmul_eq_mul] at h
  norm_num at h
  linarith

/-- Positive spectral excess perturbation bound for bounded self-adjoint operators
on an arbitrary complex Hilbert space. -/
theorem positiveExcessPerturbation {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (S T : H →L[ℂ] H)
    (hS : IsSelfAdjoint S) (hT : IsSelfAdjoint T) (t ε R : ℝ)
    (_hε : 0 ≤ ε) (_hR : 0 ≤ R) (hd : ‖S - T‖ ≤ ε)
    (hr : max ‖S - algebraMap ℝ (H →L[ℂ] H) t‖ ‖T - algebraMap ℝ (H →L[ℂ] H) t‖ ≤ R) :
    ‖(S - algebraMap ℝ (H →L[ℂ] H) t)⁺ - (T - algebraMap ℝ (H →L[ℂ] H) t)⁺‖ ≤
      (ε + Real.sqrt (2 * R * ε)) / 2 := by
  have ht : IsSelfAdjoint (algebraMap ℝ (H →L[ℂ] H) t) := by
    rw [Algebra.algebraMap_eq_smul_one]
    simp [IsSelfAdjoint, star_smul]
  apply norm_posPart_sub_le (hS.sub ht) (hT.sub ht) _ hr
  simpa only [sub_sub_sub_cancel_right] using hd

end GoldbachCircleToolkit.PositiveSpectralExcess
