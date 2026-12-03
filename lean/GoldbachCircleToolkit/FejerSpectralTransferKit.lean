/-
Copyright (c) 2026 Flatseafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GoldbachCircleToolkit.ChebyshevOperatorKit
import GoldbachCircleToolkit.FejerSpectralEnvelopeKit

/-!
# Fejér Spectral Transfer Kit

Combines `ChebyshevOperatorKit` and `FejerSpectralEnvelopeKit` to prove:
1. Odd-weight sum `hFejer m = (m^2 + 2) / 12` (even) / `(m^2 - 1) / 12` (odd)
   and the bijection between `Finset.range (m / 2)` and odd indices in `Finset.Ico 1 m`.
2. Consistency of `GoldbachCircleToolkit.FejerSpectralEnvelope.filterOp m R Z = cfc (GoldbachCircleToolkit.FejerSpectralEnvelope.p m R) Z` with the finite Chebyshev
   operator sum `filterChebSum m R Z`.
3. Operator norm bounds `‖GoldbachCircleToolkit.FejerSpectralEnvelope.filterOp m R Z‖ ≤ 1` and stability
   `‖GoldbachCircleToolkit.FejerSpectralEnvelope.filterOp m R X - GoldbachCircleToolkit.FejerSpectralEnvelope.filterOp m R Y‖ ≤ 2 * ε * hFejer m / (Real.pi * R)`.
4. Non-commutative product perturbation `‖P X P - S Y S‖ ≤ ε * (1 + 4 * hFejer m / Real.pi)`.
5. Cross-space compression stability `‖B_X - B_Y‖ ≤ D_m` and the full two-sided
   Fejér spectral certification:
   `B_Y - D_m • 1 ≤ G ∧ G ≤ B_Y + D_m • 1 + (4 * R / (Real.pi * m)) • Q`
   retaining exact `Q = J† ∘L J`.
-/

open scoped InnerProduct ComplexOrder BigOperators
open ContinuousLinearMap

namespace GoldbachCircleToolkit.FejerSpectralTransfer

section OddWeightBridge

/-- Closed-form Fejér odd-weight sum `h_m`. -/
noncomputable def hFejer (m : ℕ) : ℝ :=
  if Even m then ((m : ℝ) ^ 2 + 2) / 12 else ((m : ℝ) ^ 2 - 1) / 12

theorem hFejer_nonneg (m : ℕ) (hm : 1 ≤ m) : 0 ≤ hFejer m := by
  unfold hFejer
  split_ifs
  · positivity
  · have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hsq : (1 : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith
    linarith

/-- Accepted `B1_OddWeightSum` identity over `Finset.range (m / 2)`. -/
theorem odd_weight_sum_range (m : ℕ) (hm : 1 ≤ m) :
    (∑ i ∈ Finset.range (m / 2),
      (2 * (i : ℝ) + 1) * (1 - (2 * (i : ℝ) + 1) / (m : ℝ))) = hFejer m := by
  unfold hFejer
  set r : ℕ := m / 2 with hr_def
  have hdiv : 2 * r + m % 2 = m := by
    have h := Nat.div_add_mod m 2
    rw [← hr_def] at h
    exact h
  have hS1 : ∀ n : ℕ, (∑ i ∈ Finset.range n, (2 * (i : ℝ) + 1)) = (n : ℝ) ^ 2 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      ring
  have hS2 : ∀ n : ℕ,
      (∑ i ∈ Finset.range n, (2 * (i : ℝ) + 1) ^ 2) = (n : ℝ) * (4 * (n : ℝ) ^ 2 - 1) / 3 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      ring
  have hterm : ∀ i : ℕ,
      (2 * (i : ℝ) + 1) * (1 - (2 * (i : ℝ) + 1) / (m : ℝ))
        = (2 * (i : ℝ) + 1) - (2 * (i : ℝ) + 1) ^ 2 / (m : ℝ) := by
    intro i
    ring
  have hsq : (∑ i ∈ Finset.range r, (2 * (i : ℝ) + 1) ^ 2 / (m : ℝ))
      = (∑ i ∈ Finset.range r, (2 * (i : ℝ) + 1) ^ 2) / (m : ℝ) := by
    simp only [div_eq_mul_inv, Finset.sum_mul]
  have hsum :
      (∑ i ∈ Finset.range r, (2 * (i : ℝ) + 1) * (1 - (2 * (i : ℝ) + 1) / (m : ℝ)))
        = (r : ℝ) ^ 2 - (r : ℝ) * (4 * (r : ℝ) ^ 2 - 1) / 3 / (m : ℝ) := by
    simp only [hterm, Finset.sum_sub_distrib, hsq, hS1, hS2]
  have hmR : (m : ℝ) ≠ 0 := by
    exact_mod_cast (show m ≠ 0 by omega)
  rcases Nat.mod_two_eq_zero_or_one m with h0 | h1
  · have hmr : m = 2 * r := by omega
    have he : Even m := ⟨r, by omega⟩
    simp only [he, ↓reduceIte, hsum]
    have hmcast : (m : ℝ) = 2 * (r : ℝ) := by
      rw [hmr]
      push_cast
      ring
    field_simp
    rw [hmcast]
    ring
  · have hmr : m = 2 * r + 1 := by omega
    have hne : ¬ Even m := by
      rw [Nat.even_iff]
      omega
    simp only [hne, ↓reduceIte, hsum]
    have hmcast : (m : ℝ) = 2 * (r : ℝ) + 1 := by
      rw [hmr]
      push_cast
      ring
    field_simp
    rw [hmcast]
    ring

/-- Sum of odd-indexed Fejér weights over `Finset.Ico 1 m` via bijection `i ↦ 2 * i + 1`. -/
theorem odd_weight_sum_Ico (m : ℕ) (hm : 1 ≤ m) :
    (∑ k ∈ (Finset.Ico 1 m).filter (fun k => k % 2 = 1),
      (k : ℝ) * (1 - (k : ℝ) / (m : ℝ))) = hFejer m := by
  rw [← odd_weight_sum_range m hm]
  symm
  refine Finset.sum_bij (fun i _ => 2 * i + 1) ?_ ?_ ?_ ?_
  · intro i hi
    have hir : i < m / 2 := Finset.mem_range.mp hi
    rw [Finset.mem_filter, Finset.mem_Ico]
    refine ⟨⟨by omega, by omega⟩, by omega⟩
  · intro i₁ _ i₂ _ h
    omega
  · intro k hk
    rw [Finset.mem_filter, Finset.mem_Ico] at hk
    refine ⟨(k - 1) / 2, Finset.mem_range.mpr (by omega), by omega⟩
  · intro i _
    push_cast
    ring

/-- Sum of `|sin((k+1) * π / 2)| * (1 - (k+1)/m) * (k+1)` over `k ∈ Finset.range m` equals `hFejer m`. -/
theorem abs_sin_weight_sum_range (m : ℕ) (hm : 1 ≤ m) :
    (∑ k ∈ Finset.range m,
      (1 - ((k : ℝ) + 1) / (m : ℝ)) * |Real.sin (((k : ℝ) + 1) * Real.pi / 2)| *
        ((k : ℝ) + 1)) = hFejer m := by
  have hshift :
      (∑ k ∈ Finset.range m,
        (1 - ((k : ℝ) + 1) / (m : ℝ)) * |Real.sin (((k : ℝ) + 1) * Real.pi / 2)| *
          ((k : ℝ) + 1)) =
      ∑ j ∈ Finset.Ico 1 (m + 1),
        (1 - (j : ℝ) / (m : ℝ)) * |Real.sin ((j : ℝ) * Real.pi / 2)| * (j : ℝ) := by
    refine Finset.sum_bij (fun k _ => k + 1) ?_ ?_ ?_ ?_
    · intro k hk
      rw [Finset.mem_Ico]
      have hk' := Finset.mem_range.mp hk
      omega
    · intro a _ b _ h; omega
    · intro j hj
      rw [Finset.mem_Ico] at hj
      refine ⟨j - 1, Finset.mem_range.mpr (by omega), by omega⟩
    · intro k _; push_cast; ring
  rw [hshift, Finset.sum_Ico_succ_top hm]
  have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  have hmtop : (1 - (m : ℝ) / (m : ℝ)) * |Real.sin ((m : ℝ) * Real.pi / 2)| * (m : ℝ) = 0 := by
    rw [div_self hmR, sub_self, zero_mul, zero_mul]
  rw [hmtop, add_zero]
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.Ico 1 m) (fun j => j % 2 = 1)]
  have heven_zero :
      (∑ j ∈ (Finset.Ico 1 m).filter (fun j => ¬ (j % 2 = 1)),
        (1 - (j : ℝ) / (m : ℝ)) * |Real.sin ((j : ℝ) * Real.pi / 2)| * (j : ℝ)) = 0 := by
    refine Finset.sum_eq_zero fun j hj => ?_
    have hj_even : j % 2 = 0 := by
      have := (Finset.mem_filter.mp hj).2
      omega
    obtain ⟨t, ht⟩ : ∃ t : ℕ, j = 2 * t := ⟨j / 2, by omega⟩
    have hsin0 : Real.sin ((j : ℝ) * Real.pi / 2) = 0 := by
      rw [ht]
      push_cast
      rw [show 2 * (t : ℝ) * Real.pi / 2 = (t : ℝ) * Real.pi by ring]
      exact Real.sin_nat_mul_pi t
    simp [hsin0]
  rw [heven_zero, add_zero, ← odd_weight_sum_Ico m hm]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj_odd : j % 2 = 1 := (Finset.mem_filter.mp hj).2
  obtain ⟨t, ht⟩ : ∃ t : ℕ, j = 2 * t + 1 := ⟨j / 2, by omega⟩
  have hsin1 : |Real.sin ((j : ℝ) * Real.pi / 2)| = 1 := by
    rw [ht]
    push_cast
    rw [show (2 * (t : ℝ) + 1) * Real.pi / 2 = Real.pi / 2 + (t : ℝ) * Real.pi by ring,
        Real.sin_add_nat_mul_pi]
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, Real.sin_pi_div_two, abs_one]
  rw [hsin1, mul_one, mul_comm]

end OddWeightBridge

section FilterConsistencyAndStability

variable {H K : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- Explicit finite Chebyshev operator sum corresponding to `GoldbachCircleToolkit.FejerSpectralEnvelope.p m R`. -/
noncomputable def filterChebSum (m : ℕ) (R : ℝ) (Z : H →L[ℂ] H) : H →L[ℂ] H :=
  (1 / 2 : ℝ) • (1 : H →L[ℂ] H) +
    (2 / Real.pi) • ∑ k ∈ Finset.range m,
      ((1 - ((k : ℝ) + 1) / (m : ℝ)) * Real.sin (((k : ℝ) + 1) * Real.pi / 2) /
        ((k : ℝ) + 1)) • GoldbachCircleToolkit.ChebyshevOperator.chebOpT (R⁻¹ • Z) ((k : ℤ) + 1)

/-- Consistency of `GoldbachCircleToolkit.FejerSpectralEnvelope.filterOp m R Z = cfc (GoldbachCircleToolkit.FejerSpectralEnvelope.p m R) Z` with the finite Chebyshev operator sum. -/
theorem filterOp_eq_filterChebSum (m : ℕ) (R : ℝ) (Z : H →L[ℂ] H) (hZ : IsSelfAdjoint Z) :
    GoldbachCircleToolkit.FejerSpectralEnvelope.filterOp m R Z = filterChebSum m R Z := by
  let q : Polynomial ℝ :=
    Polynomial.C (1 / 2 : ℝ) +
      Polynomial.C (2 / Real.pi) * ∑ k ∈ Finset.range m,
        Polynomial.C ((1 - ((k : ℝ) + 1) / (m : ℝ)) *
          Real.sin (((k : ℝ) + 1) * Real.pi / 2) / ((k : ℝ) + 1)) *
          (Polynomial.Chebyshev.T ℝ ((k : ℤ) + 1)).comp (Polynomial.C R⁻¹ * Polynomial.X)
  have eval_sum_aux : ∀ (x : ℝ) (s : Finset ℕ) (f : ℕ → Polynomial ℝ),
      Polynomial.eval x (∑ k ∈ s, f k) = ∑ k ∈ s, Polynomial.eval x (f k) := by
    intro x s f
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => simp [Finset.sum_insert ha, ih]
  have hpeval : GoldbachCircleToolkit.FejerSpectralEnvelope.p m R = fun x : ℝ => q.eval x := by
    ext x
    simp only [GoldbachCircleToolkit.FejerSpectralEnvelope.p, q, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul, eval_sum_aux]
    congr 2
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [Polynomial.eval_comp, Polynomial.eval_X, div_eq_mul_inv, mul_comm R⁻¹ x]
  unfold GoldbachCircleToolkit.FejerSpectralEnvelope.filterOp
  rw [hpeval, cfc_polynomial q Z]
  simp only [q, map_add, map_mul, map_sum, Polynomial.aeval_C, Polynomial.aeval_comp,
    Polynomial.aeval_X, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
  unfold filterChebSum GoldbachCircleToolkit.ChebyshevOperator.chebOpT
  rfl


/-- Norm bound `‖GoldbachCircleToolkit.FejerSpectralEnvelope.filterOp m R Z‖ ≤ 1` for self-adjoint `Z` with `‖Z‖ ≤ R`. -/
theorem norm_filterOp_le_one (m : ℕ) (hm : 0 < m) (R : ℝ) (hR : 0 < R)
    (Z : H →L[ℂ] H) (hZ : IsSelfAdjoint Z) (hZR : ‖Z‖ ≤ R) :
    ‖GoldbachCircleToolkit.FejerSpectralEnvelope.filterOp m R Z‖ ≤ 1 := by
  unfold GoldbachCircleToolkit.FejerSpectralEnvelope.filterOp
  apply norm_cfc_le (by norm_num)
  intro x hx
  have hnorm : |x| ≤ R := by
    simpa [Real.norm_eq_abs] using
      (IsometricContinuousFunctionalCalculus.norm_spectrum_le Z hx hZ).trans hZR
  have hsc := (GoldbachCircleToolkit.FejerSpectralEnvelope.scalar_envelope m hm R hR x hnorm)
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨by linarith [hsc.1], hsc.2.1⟩

/-- Self-adjointness of `GoldbachCircleToolkit.FejerSpectralEnvelope.filterOp m R Z`. -/
theorem isSelfAdjoint_filterOp (m : ℕ) (R : ℝ) (Z : H →L[ℂ] H) :
    IsSelfAdjoint (GoldbachCircleToolkit.FejerSpectralEnvelope.filterOp m R Z) := by
  unfold GoldbachCircleToolkit.FejerSpectralEnvelope.filterOp
  rw [IsSelfAdjoint, ← cfc_star]
  simp

/-- Stability of the Fejér filter operator under non-commuting perturbations:
`‖GoldbachCircleToolkit.FejerSpectralEnvelope.filterOp m R X - GoldbachCircleToolkit.FejerSpectralEnvelope.filterOp m R Y‖ ≤ 2 * ε * hFejer m / (Real.pi * R)`. -/
theorem norm_filterOp_sub_le (m : ℕ) (hm : 1 ≤ m) (R : ℝ) (hR : 0 < R)
    (X Y : H →L[ℂ] H) (hX : IsSelfAdjoint X) (hY : IsSelfAdjoint Y)
    (hXR : ‖X‖ ≤ R) (hYR : ‖Y‖ ≤ R) {ε : ℝ} (hXY : ‖X - Y‖ ≤ ε) :
    ‖GoldbachCircleToolkit.FejerSpectralEnvelope.filterOp m R X - GoldbachCircleToolkit.FejerSpectralEnvelope.filterOp m R Y‖ ≤ 2 * ε * hFejer m / (Real.pi * R) := by
  rw [filterOp_eq_filterChebSum m R X hX, filterOp_eq_filterChebSum m R Y hY]
  unfold filterChebSum
  have hdiff :
      ((1 / 2 : ℝ) • (1 : H →L[ℂ] H) +
        (2 / Real.pi) • ∑ k ∈ Finset.range m,
          ((1 - ((k : ℝ) + 1) / (m : ℝ)) * Real.sin (((k : ℝ) + 1) * Real.pi / 2) /
            ((k : ℝ) + 1)) • GoldbachCircleToolkit.ChebyshevOperator.chebOpT (R⁻¹ • X) ((k : ℤ) + 1)) -
      ((1 / 2 : ℝ) • (1 : H →L[ℂ] H) +
        (2 / Real.pi) • ∑ k ∈ Finset.range m,
          ((1 - ((k : ℝ) + 1) / (m : ℝ)) * Real.sin (((k : ℝ) + 1) * Real.pi / 2) /
            ((k : ℝ) + 1)) • GoldbachCircleToolkit.ChebyshevOperator.chebOpT (R⁻¹ • Y) ((k : ℤ) + 1)) =
      (2 / Real.pi) • ∑ k ∈ Finset.range m,
        ((1 - ((k : ℝ) + 1) / (m : ℝ)) * Real.sin (((k : ℝ) + 1) * Real.pi / 2) /
          ((k : ℝ) + 1)) • (GoldbachCircleToolkit.ChebyshevOperator.chebOpT (R⁻¹ • X) ((k : ℤ) + 1) - GoldbachCircleToolkit.ChebyshevOperator.chebOpT (R⁻¹ • Y) ((k : ℤ) + 1)) := by
    rw [add_sub_add_left_eq_sub, ← smul_sub, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [smul_sub]
  rw [hdiff, norm_smul, Real.norm_of_nonneg (by positivity)]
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
  have hAX_sub : ‖R⁻¹ • X - R⁻¹ • Y‖ ≤ ε / R := by
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le), inv_mul_eq_div]
    exact div_le_div_of_nonneg_right hXY hR.le
  have hsum :
      ‖∑ k ∈ Finset.range m,
        ((1 - ((k : ℝ) + 1) / (m : ℝ)) * Real.sin (((k : ℝ) + 1) * Real.pi / 2) /
          ((k : ℝ) + 1)) • (GoldbachCircleToolkit.ChebyshevOperator.chebOpT (R⁻¹ • X) ((k : ℤ) + 1) - GoldbachCircleToolkit.ChebyshevOperator.chebOpT (R⁻¹ • Y) ((k : ℤ) + 1))‖ ≤
      hFejer m * (ε / R) := by
    calc ‖∑ k ∈ Finset.range m, _‖
        ≤ ∑ k ∈ Finset.range m,
            ‖((1 - ((k : ℝ) + 1) / (m : ℝ)) * Real.sin (((k : ℝ) + 1) * Real.pi / 2) /
              ((k : ℝ) + 1)) • (GoldbachCircleToolkit.ChebyshevOperator.chebOpT (R⁻¹ • X) ((k : ℤ) + 1) - GoldbachCircleToolkit.ChebyshevOperator.chebOpT (R⁻¹ • Y) ((k : ℤ) + 1))‖ :=
          norm_sum_le _ _
      _ ≤ ∑ k ∈ Finset.range m,
            ((1 - ((k : ℝ) + 1) / (m : ℝ)) * |Real.sin (((k : ℝ) + 1) * Real.pi / 2)| *
              ((k : ℝ) + 1)) * (ε / R) := by
          refine Finset.sum_le_sum fun k hk => ?_
          have hkm : k + 1 ≤ m := Finset.mem_range.mp hk
          have h1nonneg : 0 ≤ 1 - ((k : ℝ) + 1) / (m : ℝ) := by
            have : ((k : ℝ) + 1) ≤ (m : ℝ) := by exact_mod_cast hkm
            have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
            rw [sub_nonneg, div_le_one hmpos]
            exact this
          have hkpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
          rw [norm_smul, Real.norm_eq_abs, abs_div, abs_mul,
            abs_of_nonneg h1nonneg, abs_of_pos hkpos]
          have hcheb := GoldbachCircleToolkit.ChebyshevOperator.norm_chebOpT_sub_le (R⁻¹ • X) (R⁻¹ • Y) hAX_sa hAY_sa hAX_n hAY_n (k + 1)
          have hcheb' : ‖GoldbachCircleToolkit.ChebyshevOperator.chebOpT (R⁻¹ • X) ((k : ℤ) + 1) - GoldbachCircleToolkit.ChebyshevOperator.chebOpT (R⁻¹ • Y) ((k : ℤ) + 1)‖ ≤
              ((k : ℝ) + 1) ^ 2 * (ε / R) := by
            push_cast at hcheb
            calc _ ≤ ((k : ℝ) + 1) ^ 2 * ‖R⁻¹ • X - R⁻¹ • Y‖ := hcheb
              _ ≤ ((k : ℝ) + 1) ^ 2 * (ε / R) := by gcongr
          calc (1 - ((k : ℝ) + 1) / (m : ℝ)) * |Real.sin (((k : ℝ) + 1) * Real.pi / 2)| /
                ((k : ℝ) + 1) *
                ‖GoldbachCircleToolkit.ChebyshevOperator.chebOpT (R⁻¹ • X) ((k : ℤ) + 1) - GoldbachCircleToolkit.ChebyshevOperator.chebOpT (R⁻¹ • Y) ((k : ℤ) + 1)‖
              ≤ (1 - ((k : ℝ) + 1) / (m : ℝ)) * |Real.sin (((k : ℝ) + 1) * Real.pi / 2)| /
                  ((k : ℝ) + 1) * (((k : ℝ) + 1) ^ 2 * (ε / R)) := by gcongr
            _ = (1 - ((k : ℝ) + 1) / (m : ℝ)) * |Real.sin (((k : ℝ) + 1) * Real.pi / 2)| *
                  ((k : ℝ) + 1) * (ε / R) := by
                field_simp [hkpos.ne']
      _ = hFejer m * (ε / R) := by
          rw [← Finset.sum_mul, abs_sin_weight_sum_range m hm]
  calc (2 / Real.pi) * ‖∑ k ∈ Finset.range m, _‖
      ≤ (2 / Real.pi) * (hFejer m * (ε / R)) := by gcongr
    _ = 2 * ε * hFejer m / (Real.pi * R) := by ring

end FilterConsistencyAndStability

section ProductAndLoewnerTransfer

variable {H K : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

omit [CompleteSpace H] in
/-- Non-commutative telescoping identity for `P X P - S Y S`. -/
theorem filter_prod_sub_eq (P S X Y : H →L[ℂ] H) :
    P * X * P - S * Y * S = (P - S) * X * P + S * (X - Y) * P + S * Y * (P - S) := by
  simp only [sub_mul, mul_sub]
  abel

/-- Non-commutative product perturbation bound:
`‖GoldbachCircleToolkit.FejerSpectralEnvelope.filterOp m R X * X * GoldbachCircleToolkit.FejerSpectralEnvelope.filterOp m R X - GoldbachCircleToolkit.FejerSpectralEnvelope.filterOp m R Y * Y * GoldbachCircleToolkit.FejerSpectralEnvelope.filterOp m R Y‖ ≤ ε * (1 + 4 * hFejer m / Real.pi)`. -/
theorem norm_filter_prod_sub_le (m : ℕ) (hm : 1 ≤ m) (R : ℝ) (hR : 0 < R)
    (X Y : H →L[ℂ] H) (hX : IsSelfAdjoint X) (hY : IsSelfAdjoint Y)
    (hXR : ‖X‖ ≤ R) (hYR : ‖Y‖ ≤ R) {ε : ℝ} (hXY : ‖X - Y‖ ≤ ε) :
    let P := GoldbachCircleToolkit.FejerSpectralEnvelope.filterOp m R X
    let S := GoldbachCircleToolkit.FejerSpectralEnvelope.filterOp m R Y
    ‖P * X * P - S * Y * S‖ ≤ ε * (1 + 4 * hFejer m / Real.pi) := by
  dsimp only
  set P := GoldbachCircleToolkit.FejerSpectralEnvelope.filterOp m R X
  set S := GoldbachCircleToolkit.FejerSpectralEnvelope.filterOp m R Y
  have hP : ‖P‖ ≤ 1 := norm_filterOp_le_one m (by omega) R hR X hX hXR
  have hS : ‖S‖ ≤ 1 := norm_filterOp_le_one m (by omega) R hR Y hY hYR
  have hPS : ‖P - S‖ ≤ 2 * ε * hFejer m / (Real.pi * R) :=
    norm_filterOp_sub_le m hm R hR X Y hX hY hXR hYR hXY
  have hPS_nonneg : 0 ≤ 2 * ε * hFejer m / (Real.pi * R) := (norm_nonneg (P - S)).trans hPS
  rw [filter_prod_sub_eq P S X Y]
  have h1 : ‖(P - S) * X * P‖ ≤ (2 * ε * hFejer m / (Real.pi * R)) * R := by
    calc ‖(P - S) * X * P‖
        ≤ ‖(P - S) * X‖ * ‖P‖ := norm_mul_le _ _
      _ ≤ (‖P - S‖ * ‖X‖) * 1 := by gcongr; exact norm_mul_le _ _
      _ ≤ (2 * ε * hFejer m / (Real.pi * R)) * R := by rw [mul_one]; gcongr
  have h2 : ‖S * (X - Y) * P‖ ≤ ε := by
    calc ‖S * (X - Y) * P‖
        ≤ ‖S * (X - Y)‖ * ‖P‖ := norm_mul_le _ _
      _ ≤ (‖S‖ * ‖X - Y‖) * 1 := by gcongr; exact norm_mul_le _ _
      _ ≤ (1 * ε) * 1 := by gcongr
      _ = ε := by ring
  have h3 : ‖S * Y * (P - S)‖ ≤ R * (2 * ε * hFejer m / (Real.pi * R)) := by
    calc ‖S * Y * (P - S)‖
        ≤ ‖S * Y‖ * ‖P - S‖ := norm_mul_le _ _
      _ ≤ (‖S‖ * ‖Y‖) * ‖P - S‖ := by gcongr; exact norm_mul_le _ _
      _ ≤ (1 * R) * (2 * ε * hFejer m / (Real.pi * R)) := by gcongr
      _ = R * (2 * ε * hFejer m / (Real.pi * R)) := by ring
  have hsum_eq : (2 * ε * hFejer m / (Real.pi * R)) * R + ε + R * (2 * ε * hFejer m / (Real.pi * R)) =
      ε * (1 + 4 * hFejer m / Real.pi) := by
    field_simp [hR.ne', Real.pi_ne_zero]
    ring
  calc ‖(P - S) * X * P + S * (X - Y) * P + S * Y * (P - S)‖
      ≤ ‖(P - S) * X * P + S * (X - Y) * P‖ + ‖S * Y * (P - S)‖ := norm_add_le _ _
    _ ≤ ‖(P - S) * X * P‖ + ‖S * (X - Y) * P‖ + ‖S * Y * (P - S)‖ := by gcongr; exact norm_add_le _ _
    _ ≤ (2 * ε * hFejer m / (Real.pi * R)) * R + ε + R * (2 * ε * hFejer m / (Real.pi * R)) := by gcongr
    _ = ε * (1 + 4 * hFejer m / Real.pi) := hsum_eq

/-- Compression norm bound `‖GoldbachCircleToolkit.FejerSpectralEnvelope.compress J A‖ ≤ ‖J‖^2 * ‖A‖`. -/
theorem norm_compress_le (J : K →L[ℂ] H) (A : H →L[ℂ] H) :
    ‖GoldbachCircleToolkit.FejerSpectralEnvelope.compress J A‖ ≤ ‖J‖ ^ 2 * ‖A‖ := by
  unfold GoldbachCircleToolkit.FejerSpectralEnvelope.compress
  calc ‖J.adjoint.comp (A.comp J)‖
      ≤ ‖J.adjoint‖ * ‖A.comp J‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖J‖ * (‖A‖ * ‖J‖) := by
        rw [LinearIsometryEquiv.norm_map]
        gcongr
        exact ContinuousLinearMap.opNorm_comp_le _ _
    _ = ‖J‖ ^ 2 * ‖A‖ := by ring

/-- Self-adjointness of `GoldbachCircleToolkit.FejerSpectralEnvelope.compress J A` when `A` is self-adjoint. -/
theorem isSelfAdjoint_compress (J : K →L[ℂ] H) {A : H →L[ℂ] H} (hA : IsSelfAdjoint A) :
    IsSelfAdjoint (GoldbachCircleToolkit.FejerSpectralEnvelope.compress J A) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff'] at hA ⊢
  ext x
  simp [GoldbachCircleToolkit.FejerSpectralEnvelope.compress, ContinuousLinearMap.adjoint_comp, hA, ContinuousLinearMap.comp_assoc]

/-- Self-adjointness of `P * X * P` when `P` and `X` are self-adjoint. -/
theorem isSelfAdjoint_conj_sq {P X : H →L[ℂ] H} (hP : IsSelfAdjoint P) (hX : IsSelfAdjoint X) :
    IsSelfAdjoint (P * X * P) := by
  rw [IsSelfAdjoint, star_mul, star_mul, hP.star_eq, hX.star_eq, mul_assoc]

/-- Loewner bound from operator norm for self-adjoint operators:
if `IsSelfAdjoint T` and `‖T‖ ≤ d`, then `-d • 1 ≤ T` and `T ≤ d • 1`. -/
theorem loewner_bounds_of_isSelfAdjoint_norm_le (T : K →L[ℂ] K) (hT : IsSelfAdjoint T)
    {d : ℝ} (hd : ‖T‖ ≤ d) :
    -(d • (1 : K →L[ℂ] K)) ≤ T ∧ T ≤ d • (1 : K →L[ℂ] K) := by
  rcases subsingleton_or_nontrivial K with hK | hK
  · let _ : Subsingleton K := hK
    have hT0 : T = 0 := Subsingleton.elim _ _
    have h10 : (1 : K →L[ℂ] K) = 0 := Subsingleton.elim _ _
    simp [hT0, h10]
  · let _ : Nontrivial K := hK
    let f_lo : ℝ → ℝ := fun _ => -d
    let f_id : ℝ → ℝ := fun x => x
    let f_hi : ℝ → ℝ := fun _ => d
    have hf_lo : Continuous f_lo := continuous_const
    have hf_id : Continuous f_id := continuous_id
    have hf_hi : Continuous f_hi := continuous_const
    have hlo : cfc f_lo T ≤ cfc f_id T := by
      refine cfc_mono (fun x hx => ?_) hf_lo.continuousOn hf_id.continuousOn
      have hxnorm : |x| ≤ d := by
        rw [← Real.norm_eq_abs]
        exact (spectrum.norm_le_norm_of_mem hx).trans hd
      exact neg_le_of_abs_le hxnorm
    have hhi : cfc f_id T ≤ cfc f_hi T := by
      refine cfc_mono (fun x hx => ?_) hf_id.continuousOn hf_hi.continuousOn
      have hxnorm : |x| ≤ d := by
        rw [← Real.norm_eq_abs]
        exact (spectrum.norm_le_norm_of_mem hx).trans hd
      exact (abs_le.mp hxnorm).2
    rw [cfc_const (-d) T hT, cfc_id' ℝ T hT, Algebra.algebraMap_eq_smul_one, neg_smul] at hlo
    rw [cfc_const d T hT, cfc_id' ℝ T hT, Algebra.algebraMap_eq_smul_one] at hhi
    exact ⟨hlo, hhi⟩

/-- Full two-sided Fejér spectral certification under non-commuting operator approximation,
retaining exact `Q = J† ∘L J`:
`B_Y - D_m • 1 ≤ G ∧ G ≤ B_Y + D_m • 1 + (4 * R / (Real.pi * m)) • Q`. -/
theorem fejer_two_sided_certification (m : ℕ) (hm : 1 ≤ m) (R : ℝ) (hR : 0 < R)
    (X Y : H →L[ℂ] H) (hX : IsSelfAdjoint X) (hY : IsSelfAdjoint Y)
    (hXR : ‖X‖ ≤ R) (hYR : ‖Y‖ ≤ R) {ε : ℝ} (hXY : ‖X - Y‖ ≤ ε)
    (J : K →L[ℂ] H) {U : ℝ} (hJU : ‖J‖ ^ 2 ≤ U) :
    let S := GoldbachCircleToolkit.FejerSpectralEnvelope.filterOp m R Y
    let B_Y := GoldbachCircleToolkit.FejerSpectralEnvelope.compress J (S * Y * S)
    let G := GoldbachCircleToolkit.FejerSpectralEnvelope.compress J (GoldbachCircleToolkit.FejerSpectralEnvelope.positiveOp X)
    let Q := J.adjoint.comp J
    let D_m := U * ε * (1 + 4 * hFejer m / Real.pi)
    B_Y - D_m • (1 : K →L[ℂ] K) ≤ G ∧
      G ≤ B_Y + D_m • (1 : K →L[ℂ] K) + (4 * R / (Real.pi * (m : ℝ))) • Q := by
  dsimp only
  set P := GoldbachCircleToolkit.FejerSpectralEnvelope.filterOp m R X
  set S := GoldbachCircleToolkit.FejerSpectralEnvelope.filterOp m R Y
  set B_X := GoldbachCircleToolkit.FejerSpectralEnvelope.compress J (P * X * P)
  set B_Y := GoldbachCircleToolkit.FejerSpectralEnvelope.compress J (S * Y * S)
  set G := GoldbachCircleToolkit.FejerSpectralEnvelope.compress J (GoldbachCircleToolkit.FejerSpectralEnvelope.positiveOp X)
  set Q := J.adjoint.comp J
  set D_m := U * ε * (1 + 4 * hFejer m / Real.pi)
  have h_env := GoldbachCircleToolkit.FejerSpectralEnvelope.operator_envelope m (by omega) R hR X hX hXR J
  dsimp only at h_env
  have hP_sa : IsSelfAdjoint P := isSelfAdjoint_filterOp m R X
  have hS_sa : IsSelfAdjoint S := isSelfAdjoint_filterOp m R Y
  have hDiff_sa : IsSelfAdjoint (B_X - B_Y) :=
    (isSelfAdjoint_compress J (isSelfAdjoint_conj_sq hP_sa hX)).sub
      (isSelfAdjoint_compress J (isSelfAdjoint_conj_sq hS_sa hY))
  have hprod_norm := norm_filter_prod_sub_le m hm R hR X Y hX hY hXR hYR hXY
  dsimp only at hprod_norm
  have hε_nonneg : 0 ≤ ε := (norm_nonneg (X - Y)).trans hXY
  have hh_nonneg : 0 ≤ 1 + 4 * hFejer m / Real.pi := by
    have := hFejer_nonneg m hm
    positivity
  have hdiff_eq : B_X - B_Y = GoldbachCircleToolkit.FejerSpectralEnvelope.compress J (P * X * P - S * Y * S) := by
    ext x
    simp [B_X, B_Y, GoldbachCircleToolkit.FejerSpectralEnvelope.compress, ContinuousLinearMap.comp_apply]
  have hdiff_norm : ‖B_X - B_Y‖ ≤ D_m := by
    rw [hdiff_eq]
    calc ‖GoldbachCircleToolkit.FejerSpectralEnvelope.compress J (P * X * P - S * Y * S)‖
        ≤ ‖J‖ ^ 2 * ‖P * X * P - S * Y * S‖ := norm_compress_le J _
      _ ≤ U * (ε * (1 + 4 * hFejer m / Real.pi)) := by
          gcongr
          exact (sq_nonneg ‖J‖).trans hJU
      _ = D_m := by ring
  obtain ⟨hlo, hhi⟩ := loewner_bounds_of_isSelfAdjoint_norm_le (B_X - B_Y) hDiff_sa hdiff_norm
  have hBY_le_BX : B_Y - D_m • (1 : K →L[ℂ] K) ≤ B_X := by
    have := add_le_add_right hlo B_Y
    simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using this
  have hBX_le_BY : B_X ≤ B_Y + D_m • (1 : K →L[ℂ] K) := by
    have := add_le_add_right hhi B_Y
    simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using this
  refine ⟨hBY_le_BX.trans h_env.1, h_env.2.trans ?_⟩
  have hBX_add : B_X + (4 * R / (Real.pi * (m : ℝ))) • Q ≤
      B_Y + D_m • (1 : K →L[ℂ] K) + (4 * R / (Real.pi * (m : ℝ))) • Q :=
    add_le_add hBX_le_BY le_rfl
  simpa [B_X, P, Q] using hBX_add

end ProductAndLoewnerTransfer

end GoldbachCircleToolkit.FejerSpectralTransfer
