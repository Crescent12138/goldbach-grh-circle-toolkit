/-
Copyright (c) 2026 waw129420-tech. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

GoldbachCircleToolkit.ZetaZeroDensityKit: Riemann ζ 函数 Re(s)=2 下界、Jensen 圆盘几何、一阶 Euler–Maclaurin 公式、整函数 ξ(s) 及无条件局部 O(log T) 与全局 O(T log T) 零点密度界
-/
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.JensenFormula
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.NumberTheory.LSeries.ZetaZeros
import Mathlib.Tactic

open Complex Metric Finset Filter Topology

namespace ZetaZeroDensityFoundation

/-! ### Part 1: Unconditional Lower Bound `‖ζ(2 + i T)‖ ≥ 1 / 4` -/

/-- Elementary telescoping sum `∑' k : ℕ, 1 / ((k + 2 : ℝ) * (k + 3)) = 1 / 2`. -/
private lemma hasSum_inv_mul_succ_shift :
    HasSum (fun k : ℕ => (1 : ℝ) / ((k + 2 : ℝ) * (k + 3 : ℝ))) (1 / 2) := by
  have hterm : ∀ k : ℕ,
      (1 : ℝ) / ((k + 2 : ℝ) * (k + 3 : ℝ)) = 1 / (k + 2 : ℝ) - 1 / (k + 3 : ℝ) := by
    intro k
    have h1 : (k + 2 : ℝ) ≠ 0 := by positivity
    have h2 : (k + 3 : ℝ) ≠ 0 := by positivity
    field_simp [h1, h2]
    ring
  simp_rw [hterm]
  rw [hasSum_iff_tendsto_nat_of_nonneg]
  · have hpart : ∀ n : ℕ,
        (∑ k ∈ Finset.range n, ((1 : ℝ) / (k + 2 : ℝ) - 1 / (k + 3 : ℝ))) =
          1 / 2 - 1 / (n + 2 : ℝ) := by
      intro n
      induction n with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, ih]
        push_cast
        ring
    simp_rw [hpart]
    have hinv : Tendsto (fun n : ℕ => (1 : ℝ) / (n + 2 : ℝ)) atTop (𝓝 0) := by
      have hden : Tendsto (fun n : ℕ => (n : ℝ) + 2) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
      exact tendsto_const_nhds.div_atTop hden
    have hsub : Tendsto (fun n : ℕ => (1 / 2 : ℝ) - 1 / (n + 2 : ℝ)) atTop (𝓝 ((1 / 2 : ℝ) - 0)) :=
      tendsto_const_nhds.sub hinv
    rwa [sub_zero] at hsub
  · intro k
    have h1 : (0 : ℝ) < (k + 2 : ℝ) := by positivity
    have h2 : (k + 2 : ℝ) ≤ (k + 3 : ℝ) := by linarith
    have : (1 : ℝ) / (k + 3 : ℝ) ≤ 1 / (k + 2 : ℝ) := one_div_le_one_div_of_le h1 h2
    linarith

/-- Elementary upper bound `∑' k : ℕ, 1 / (k + 2 : ℝ)^2 ≤ 3 / 4`. -/
private lemma tsum_inv_sq_shift_le :
    (∑' k : ℕ, (1 : ℝ) / ((k + 2 : ℝ) ^ 2)) ≤ 3 / 4 := by
  have hsum_sq : Summable (fun k : ℕ => (1 : ℝ) / ((k + 2 : ℝ) ^ 2)) := by
    have h := (Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2)).comp_injective
      (add_left_injective 2)
    refine h.congr fun k => ?_
    simp [Function.comp, one_div]
  have hpeel : (∑' k : ℕ, (1 : ℝ) / ((k + 2 : ℝ) ^ 2)) =
      1 / 4 + ∑' k : ℕ, (1 : ℝ) / ((k + 3 : ℝ) ^ 2) := by
    rw [hsum_sq.tsum_eq_zero_add]
    congr 1
    · norm_num
    · congr 1; ext k; push_cast; ring_nf
  rw [hpeel]
  have hsum_tail : Summable (fun k : ℕ => (1 : ℝ) / ((k + 3 : ℝ) ^ 2)) := by
    have h := (Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2)).comp_injective
      (add_left_injective 3)
    refine h.congr fun k => ?_
    simp [Function.comp, one_div]
  have hle_tele : (∑' k : ℕ, (1 : ℝ) / ((k + 3 : ℝ) ^ 2)) ≤
      ∑' k : ℕ, (1 : ℝ) / ((k + 2 : ℝ) * (k + 3 : ℝ)) := by
    refine hsum_tail.tsum_le_tsum (fun k => ?_) hasSum_inv_mul_succ_shift.summable
    have h1 : (0 : ℝ) < (k + 2 : ℝ) * (k + 3 : ℝ) := by positivity
    have h2 : (k + 2 : ℝ) * (k + 3 : ℝ) ≤ (k + 3 : ℝ) ^ 2 := by nlinarith
    exact one_div_le_one_div_of_le h1 h2
  rw [hasSum_inv_mul_succ_shift.tsum_eq] at hle_tele
  linarith

/-- Unconditional lower bound `1 / 4 ≤ ‖riemannZeta (2 + I * T)‖` for every `T : ℝ`. -/
theorem riemannZeta_norm_ge_quarter_re_two (T : ℝ) :
    (1 / 4 : ℝ) ≤ ‖riemannZeta ((2 : ℂ) + Complex.I * (T : ℂ))‖ := by
  set s : ℂ := (2 : ℂ) + Complex.I * (T : ℂ)
  have hs_re : s.re = 2 := by simp [s]
  have hs1 : 1 < s.re := by linarith
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow hs1]
  have hnorm_term : ∀ n : ℕ, ‖(1 : ℂ) / ((n : ℂ) + 1) ^ s‖ = 1 / ((n + 1 : ℝ) ^ 2) := by
    intro n
    have hn_pos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
    rw [norm_div, norm_one]
    have hcpow : ‖((n : ℂ) + 1) ^ s‖ = (n + 1 : ℝ) ^ s.re := by
      have : ((n : ℂ) + 1) = ((n + 1 : ℝ) : ℂ) := by push_cast; rfl
      rw [this, Complex.norm_cpow_eq_rpow_re_of_pos hn_pos]
    rw [hcpow, hs_re, Real.rpow_two]
  have hsummable_real : Summable (fun n : ℕ => (1 : ℝ) / ((n + 1 : ℝ) ^ 2)) := by
    have h := (Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2)).comp_injective
      (add_left_injective 1)
    refine h.congr fun n => ?_
    simp [Function.comp, one_div]
  have hsummable : Summable (fun n : ℕ => (1 : ℂ) / ((n : ℂ) + 1) ^ s) :=
    Summable.of_norm (hsummable_real.congr fun n => (hnorm_term n).symm)
  rw [hsummable.tsum_eq_zero_add]
  have h0 : (1 : ℂ) / (((0 : ℕ) : ℂ) + 1) ^ s = 1 := by simp
  rw [h0]
  have htail_summable : Summable (fun n : ℕ => (1 : ℂ) / (((n + 1 : ℕ) : ℂ) + 1) ^ s) :=
    hsummable.comp_injective (add_left_injective 1)
  have htail_norm : ‖∑' n : ℕ, (1 : ℂ) / (((n + 1 : ℕ) : ℂ) + 1) ^ s‖ ≤ 3 / 4 := by
    calc ‖∑' n : ℕ, (1 : ℂ) / (((n + 1 : ℕ) : ℂ) + 1) ^ s‖
        ≤ ∑' n : ℕ, ‖(1 : ℂ) / (((n + 1 : ℕ) : ℂ) + 1) ^ s‖ :=
          norm_tsum_le_tsum_norm htail_summable.norm
      _ = ∑' n : ℕ, (1 : ℝ) / ((n + 2 : ℝ) ^ 2) := by
          congr 1; ext n
          rw [hnorm_term (n + 1)]
          push_cast; ring_nf
      _ ≤ 3 / 4 := tsum_inv_sq_shift_le
  have hrev : ‖(1 : ℂ)‖ - ‖∑' n : ℕ, (1 : ℂ) / (((n + 1 : ℕ) : ℂ) + 1) ^ s‖ ≤
      ‖(1 : ℂ) + ∑' n : ℕ, (1 : ℂ) / (((n + 1 : ℕ) : ℂ) + 1) ^ s‖ := by
    have h := norm_sub_norm_le (1 : ℂ) (-(∑' n : ℕ, (1 : ℂ) / (((n + 1 : ℕ) : ℂ) + 1) ^ s))
    simpa [sub_neg_eq_add, norm_neg] using h
  simp only [norm_one] at hrev
  linarith

lemma riemannZeta_ne_zero_re_two (T : ℝ) :
    riemannZeta ((2 : ℂ) + Complex.I * (T : ℂ)) ≠ 0 := by
  intro h
  have hge := riemannZeta_norm_ge_quarter_re_two T
  rw [h, norm_zero] at hge
  norm_num at hge

/-! ### Part 2: Jensen Disk Geometry & Analyticity of `riemannZeta` -/

/-- For `T ≥ 4`, the closed disk `closedBall (2 + I * T) 3` avoids the pole `s = 1`,
    so `riemannZeta` is analytic on a neighborhood of every point in the disk. -/
theorem riemannZeta_analyticOnNhd_jensen_ball {T : ℝ} (hT : 4 ≤ T) :
    AnalyticOnNhd ℂ riemannZeta (closedBall ((2 : ℂ) + Complex.I * (T : ℂ)) 3) := by
  intro z hz
  have hz_ne_one : z ≠ 1 := by
    intro h1
    rw [h1, Metric.mem_closedBall, Complex.dist_eq] at hz
    have him : |((1 : ℂ) - ((2 : ℂ) + Complex.I * (T : ℂ))).im| ≤
        ‖(1 : ℂ) - ((2 : ℂ) + Complex.I * (T : ℂ))‖ := Complex.abs_im_le_norm _
    have him_eq : ((1 : ℂ) - ((2 : ℂ) + Complex.I * (T : ℂ))).im = -T := by simp
    rw [him_eq, abs_neg, abs_of_nonneg (by linarith)] at him
    linarith
  have hopen : IsOpen ({1}ᶜ : Set ℂ) := isOpen_compl_singleton
  have hdiff : DifferentiableOn ℂ riemannZeta ({1}ᶜ : Set ℂ) :=
    fun w hw => (differentiableAt_riemannZeta (Set.mem_compl_singleton_iff.mp hw)).differentiableWithinAt
  exact hdiff.analyticAt (hopen.mem_nhds hz_ne_one)

/-- The entire unit critical-strip box `[0, 1] × [T, T + 1]` is contained in
    `closedBall (2 + I * T) (5 / 2)`. -/
theorem critical_strip_box_subset_jensen_ball (T : ℝ) {z : ℂ}
    (hre0 : 0 ≤ z.re) (hre1 : z.re ≤ 1) (him0 : T ≤ z.im) (him1 : z.im ≤ T + 1) :
    z ∈ closedBall ((2 : ℂ) + Complex.I * (T : ℂ)) (5 / 2) := by
  rw [Metric.mem_closedBall, Complex.dist_eq]
  have hsq : ‖z - ((2 : ℂ) + Complex.I * (T : ℂ))‖ ^ 2 ≤ (5 / 2 : ℝ) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    have hre : (z - ((2 : ℂ) + Complex.I * (T : ℂ))).re = z.re - 2 := by simp
    have him : (z - ((2 : ℂ) + Complex.I * (T : ℂ))).im = z.im - T := by simp
    rw [hre, him]
    nlinarith
  nlinarith [norm_nonneg (z - ((2 : ℂ) + Complex.I * (T : ℂ)))]

/-! ### Part 3: Riemann–von Mangoldt Local & Global Zero-Density Bounds via Mathlib's Jensen Inequality -/

/-- **Jensen Zero-Multiplicity Bound on `[0, 1] × [T, T + 1]`**:
    For `T ≥ 4` and any `M ≥ 1` bounding `‖riemannZeta z‖ ≤ M` on `sphere (2 + I * T) 3`,
    the total zero multiplicity of `riemannZeta` in `closedBall (2 + I * T) (5 / 2)` is at most
    `Real.log (4 * M) / Real.log (6 / 5)`. -/
theorem jensen_zeta_unit_strip_zero_count {T M : ℝ} (hT : 4 ≤ T) (hM : 1 ≤ M)
    (hbound : ∀ z ∈ sphere ((2 : ℂ) + Complex.I * (T : ℂ)) 3, ‖riemannZeta z‖ ≤ M) :
    ((∑ᶠ u, MeromorphicOn.divisor riemannZeta
      (closedBall ((2 : ℂ) + Complex.I * (T : ℂ)) (5 / 2)) u : ℤ) : ℝ) ≤
      Real.log (4 * M) / Real.log (6 / 5) := by
  have han : AnalyticOnNhd ℂ riemannZeta (closedBall ((2 : ℂ) + Complex.I * (T : ℂ)) |(3 : ℝ)|) := by
    simpa [abs_of_pos (by norm_num : (0 : ℝ) < 3)] using riemannZeta_analyticOnNhd_jensen_ball hT
  have hne : riemannZeta ((2 : ℂ) + Complex.I * (T : ℂ)) ≠ 0 := riemannZeta_ne_zero_re_two T
  have hjensen := han.sum_divisor_le (r := (5 / 2 : ℝ)) (R := (3 : ℝ)) (M := M)
    (by norm_num) (by norm_num) hM hne
    (by simpa [abs_of_pos (by norm_num : (0 : ℝ) < 3)] using hbound)
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 5 / 2)] at hjensen
  have hratio : (3 : ℝ) / (5 / 2 : ℝ) = 6 / 5 := by norm_num
  rw [hratio] at hjensen
  have hge := riemannZeta_norm_ge_quarter_re_two T
  have hnorm_pos : 0 < ‖riemannZeta ((2 : ℂ) + Complex.I * (T : ℂ))‖ := by linarith
  have hdiv_le : M / ‖riemannZeta ((2 : ℂ) + Complex.I * (T : ℂ))‖ ≤ 4 * M := by
    rw [div_le_iff₀ hnorm_pos]
    nlinarith
  have hlog_le : Real.log (M / ‖riemannZeta ((2 : ℂ) + Complex.I * (T : ℂ))‖) ≤ Real.log (4 * M) :=
    Real.log_le_log (div_pos (by linarith) hnorm_pos) hdiv_le
  have hlog65 : 0 < Real.log (6 / 5 : ℝ) := Real.log_pos (by norm_num)
  exact le_trans hjensen (div_le_div_of_nonneg_right hlog_le (le_of_lt hlog65))

/-- **Polynomial-Growth Specialization (`O(log T)` Local Zero Density)**:
    If `‖riemannZeta z‖ ≤ C * T ^ A` on `sphere (2 + I * T) 3` (`T ≥ 4, C ≥ 1, A ≥ 0`),
    then the total zero multiplicity in `closedBall (2 + I * T) (5 / 2)` is at most
    `(A * Real.log T + Real.log (4 * C)) / Real.log (6 / 5)`. -/
theorem jensen_zeta_unit_strip_poly_bound {T C A : ℝ} (hT : 4 ≤ T) (hC : 1 ≤ C) (hA : 0 ≤ A)
    (hbound : ∀ z ∈ sphere ((2 : ℂ) + Complex.I * (T : ℂ)) 3, ‖riemannZeta z‖ ≤ C * T ^ A) :
    ((∑ᶠ u, MeromorphicOn.divisor riemannZeta
      (closedBall ((2 : ℂ) + Complex.I * (T : ℂ)) (5 / 2)) u : ℤ) : ℝ) ≤
      (A * Real.log T + Real.log (4 * C)) / Real.log (6 / 5) := by
  have hTpos : 0 < T := by linarith
  have hTA : 1 ≤ T ^ A := Real.one_le_rpow (by linarith) hA
  have hM : 1 ≤ C * T ^ A := by nlinarith
  have hbase := jensen_zeta_unit_strip_zero_count hT hM hbound
  have hlog_eq : Real.log (4 * (C * T ^ A)) = A * Real.log T + Real.log (4 * C) := by
    have hmul : 4 * (C * T ^ A) = (4 * C) * T ^ A := by ring
    rw [hmul, Real.log_mul (by linarith) (ne_of_gt (Real.rpow_pos_of_pos hTpos A)),
      Real.log_rpow hTpos]
    ring
  rwa [hlog_eq] at hbase

/-- The set of critical-line zero ordinates of `riemannZeta` in `[a, b]`. -/
def criticalLineZerosIn (a b : ℝ) : Set ℝ :=
  {γ : ℝ | a ≤ γ ∧ γ ≤ b ∧ riemannZeta ((1 / 2 : ℂ) + Complex.I * (γ : ℂ)) = 0}

theorem criticalLineZerosIn_finite (a b : ℝ) : (criticalLineZerosIn a b).Finite := by
  let φ : ℝ → ℂ := fun γ => (1 / 2 : ℂ) + Complex.I * (γ : ℂ)
  have hφ_cont : Continuous φ :=
    continuous_const.add (continuous_const.mul Complex.continuous_ofReal)
  have hφ_inj : Function.Injective φ := by
    intro γ₁ γ₂ h
    have h1 : Complex.I * (γ₁ : ℂ) = Complex.I * (γ₂ : ℂ) := add_left_cancel h
    exact Complex.ofReal_injective (mul_left_cancel₀ Complex.I_ne_zero h1)
  have hcomp : IsCompact (φ '' Set.Icc a b) := isCompact_Icc.image hφ_cont
  have hfin : ((φ '' Set.Icc a b) ∩ riemannZetaZeros).Finite :=
    hcomp.inter_riemannZetaZeros_finite
  have hsub : φ '' criticalLineZerosIn a b ⊆ (φ '' Set.Icc a b) ∩ riemannZetaZeros := by
    rintro z ⟨γ, ⟨ha, hb, hz⟩, rfl⟩
    exact ⟨⟨γ, ⟨ha, hb⟩, rfl⟩, hz⟩
  exact Set.Finite.of_finite_image (hfin.subset hsub) hφ_inj.injOn

/-- Finite set of critical-line zero ordinates of `riemannZeta` in `[a, b]`. -/
noncomputable def criticalLineZerosFinset (a b : ℝ) : Finset ℝ :=
  (criticalLineZerosIn_finite a b).toFinset

/-- **Riemann–von Mangoldt Local Cardinality Bound**:
    For `T ≥ 4` and any `M ≥ 1` bounding `‖riemannZeta z‖ ≤ M` on `sphere (2 + I * T) 3`,
    the number of distinct critical-line zeros of `riemannZeta` in `[T, T + 1]` is at most
    `Real.log (4 * M) / Real.log (6 / 5)`. -/
theorem riemann_von_mangoldt_local_card_le {T M : ℝ} (hT : 4 ≤ T) (hM : 1 ≤ M)
    (hbound : ∀ z ∈ sphere ((2 : ℂ) + Complex.I * (T : ℂ)) 3, ‖riemannZeta z‖ ≤ M) :
    ((criticalLineZerosFinset T (T + 1)).card : ℝ) ≤
      Real.log (4 * M) / Real.log (6 / 5) := by
  let c : ℂ := (2 : ℂ) + Complex.I * (T : ℂ)
  let B : Set ℂ := closedBall c (5 / 2)
  let D : Function.locallyFinsuppWithin B ℤ := MeromorphicOn.divisor riemannZeta B
  let φ : ℝ → ℂ := fun γ => (1 / 2 : ℂ) + Complex.I * (γ : ℂ)
  have hφ_inj : Function.Injective φ := by
    intro γ₁ γ₂ h
    have h1 : Complex.I * (γ₁ : ℂ) = Complex.I * (γ₂ : ℂ) := add_left_cancel h
    exact Complex.ofReal_injective (mul_left_cancel₀ Complex.I_ne_zero h1)
  have han3 : AnalyticOnNhd ℂ riemannZeta (closedBall c 3) :=
    riemannZeta_analyticOnNhd_jensen_ball hT
  have hanB : AnalyticOnNhd ℂ riemannZeta B :=
    han3.mono (closedBall_subset_closedBall (by norm_num))
  -- Every point in B has D u ≥ 0 (analytic function has nonnegative divisor)
  have hD_nonneg : ∀ u : ℂ, 0 ≤ D u := by
    intro u
    by_cases hu : u ∈ B
    · change 0 ≤ (MeromorphicOn.divisor riemannZeta B) u
      rw [MeromorphicOn.AnalyticOnNhd.divisor_apply hanB hu]
      cases analyticOrderAt riemannZeta u <;> simp
    · rw [D.apply_eq_zero_of_notMem hu]
  -- Every critical-line zero in [T, T + 1] maps into B and has D (φ γ) ≥ 1
  have hD_ge_one : ∀ γ ∈ criticalLineZerosFinset T (T + 1), (1 : ℤ) ≤ D (φ γ) := by
    intro γ hγ
    have hmem : T ≤ γ ∧ γ ≤ T + 1 ∧ riemannZeta (φ γ) = 0 := by
      simpa [criticalLineZerosFinset, criticalLineZerosIn, φ] using hγ
    have hφB : φ γ ∈ B := by
      refine critical_strip_box_subset_jensen_ball T (by simp [φ]) (by simp [φ]; norm_num) (by simp [φ, hmem.1]) (by simp [φ, hmem.2.1])
    change (1 : ℤ) ≤ (MeromorphicOn.divisor riemannZeta B) (φ γ)
    rw [MeromorphicOn.AnalyticOnNhd.divisor_apply hanB hφB]
    have han_pt : AnalyticAt ℂ riemannZeta (φ γ) := hanB (φ γ) hφB
    have hnot_zero : ¬ riemannZeta =ᶠ[𝓝 (φ γ)] 0 := by
      intro hzero
      have hconn : IsConnected (({1}ᶜ : Set ℂ)) := isConnected_compl_singleton_of_one_lt_rank (by simp) 1
      have hdiff_compl : DifferentiableOn ℂ riemannZeta ({1}ᶜ : Set ℂ) :=
        fun w hw => (differentiableAt_riemannZeta (Set.mem_compl_singleton_iff.mp hw)).differentiableWithinAt
      have han_compl : AnalyticOnNhd ℂ riemannZeta ({1}ᶜ : Set ℂ) :=
        fun w hw => hdiff_compl.analyticAt (isOpen_compl_singleton.mem_nhds hw)
      have hφ_ne1 : φ γ ≠ 1 := by
        intro h1
        have hre := congrArg Complex.re h1
        simp [φ] at hre
      have heq0 : Set.EqOn riemannZeta 0 ({1}ᶜ : Set ℂ) :=
        han_compl.eqOn_zero_of_preconnected_of_eventuallyEq_zero hconn.isPreconnected hφ_ne1 hzero
      have hc_ne1 : c ∈ ({1}ᶜ : Set ℂ) := by
        intro h1
        have hre := congrArg Complex.re h1
        simp [c] at hre
      exact riemannZeta_ne_zero_re_two T (heq0 hc_ne1)
    have hord_ne_top : analyticOrderAt riemannZeta (φ γ) ≠ ⊤ :=
      analyticOrderAt_eq_top.not.mpr hnot_zero
    have hord_ne_zero : analyticOrderAt riemannZeta (φ γ) ≠ 0 := by
      intro h0
      exact ((han_pt.analyticOrderAt_eq_zero).mp h0) hmem.2.2
    cases h : analyticOrderAt riemannZeta (φ γ) with
    | top => exact absurd h hord_ne_top
    | coe n =>
      simp only [ENat.map_natCast, WithTop.untop₀_coe]
      by_contra hlt
      have hn0 : n = 0 := by omega
      subst hn0
      exact hord_ne_zero h
  have hsupp_fin : (Function.support (D : ℂ → ℤ)).Finite :=
    D.finiteSupport (isCompact_closedBall c (5 / 2))
  let S_img : Finset ℂ := (criticalLineZerosFinset T (T + 1)).image φ
  have hcard_eq : (criticalLineZerosFinset T (T + 1)).card = S_img.card :=
    (Finset.card_image_of_injective _ hφ_inj).symm
  have hS_le_finsum : (S_img.card : ℤ) ≤ ∑ᶠ u, D u := by
    have hsub : (S_img : Set ℂ) ⊆ Function.support (D : ℂ → ℤ) := by
      intro z hz
      rcases Finset.mem_image.mp hz with ⟨γ, hγ, rfl⟩
      have hge := hD_ge_one γ hγ
      exact ne_of_gt (lt_of_lt_of_le zero_lt_one hge)
    have h1 : (S_img.card : ℤ) ≤ ∑ u ∈ S_img, D u := by
      calc (S_img.card : ℤ) = ∑ _u ∈ S_img, (1 : ℤ) := by simp
        _ ≤ ∑ u ∈ S_img, D u := by
            refine Finset.sum_le_sum fun z hz => ?_
            rcases Finset.mem_image.mp hz with ⟨γ, hγ, rfl⟩
            exact hD_ge_one γ hγ
    have h2 : ∑ u ∈ S_img, D u ≤ ∑ u ∈ hsupp_fin.toFinset, D u := by
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun u _ _ => hD_nonneg u)
      intro z hz
      exact hsupp_fin.mem_toFinset.mpr (hsub hz)
    have h3 : ∑ u ∈ hsupp_fin.toFinset, D u = ∑ᶠ u, D u :=
      (finsum_eq_sum_of_support_subset _ fun u hu => hsupp_fin.mem_toFinset.mpr hu).symm
    omega
  have hcard_le_real : ((criticalLineZerosFinset T (T + 1)).card : ℝ) ≤ ((∑ᶠ u, D u : ℤ) : ℝ) := by
    rw [hcard_eq]
    exact_mod_cast hS_le_finsum
  exact le_trans hcard_le_real (jensen_zeta_unit_strip_zero_count hT hM hbound)

/-- **Riemann–von Mangoldt Global Zero-Count Bound (`N(N) - N(4) ≤ O(N log N)`)**:
    If `‖riemannZeta z‖ ≤ C * k ^ A` on `sphere (2 + I * k) 3` for every integer `4 ≤ k < N`
    (`C ≥ 1, A ≥ 0`), then the number of distinct critical-line zeros of `riemannZeta` in `[4, N]`
    is at most `((N - 4 : ℝ) * (A * Real.log N + Real.log (4 * C))) / Real.log (6 / 5)`. -/
theorem riemann_von_mangoldt_global_card_le {N : ℕ} (hN : 5 ≤ N) {C A : ℝ}
    (hC : 1 ≤ C) (hA : 0 ≤ A)
    (hbound : ∀ k : ℕ, 4 ≤ k → k < N →
      ∀ z ∈ sphere ((2 : ℂ) + Complex.I * (k : ℂ)) 3, ‖riemannZeta z‖ ≤ C * (k : ℝ) ^ A) :
    ((criticalLineZerosFinset 4 N).card : ℝ) ≤
      ((N - 4 : ℕ) : ℝ) * (A * Real.log (N : ℝ) + Real.log (4 * C)) / Real.log (6 / 5) := by
  have hcover : criticalLineZerosFinset 4 N ⊆
      (Finset.Ico 4 N).biUnion (fun k => criticalLineZerosFinset (k : ℝ) ((k : ℝ) + 1)) := by
    intro γ hγ
    simp only [criticalLineZerosFinset, Set.Finite.mem_toFinset, criticalLineZerosIn,
      Set.mem_ofPred_eq] at hγ
    simp only [Finset.mem_biUnion, Finset.mem_Ico, criticalLineZerosFinset,
      Set.Finite.mem_toFinset, criticalLineZerosIn, Set.mem_ofPred_eq]
    by_cases htop : γ = (N : ℝ)
    · refine ⟨N - 1, ⟨by omega, by omega⟩, ?_, ?_, hγ.2.2⟩
      · have : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega)]; norm_num
        linarith
      · have : ((N - 1 : ℕ) : ℝ) + 1 = (N : ℝ) := by
          rw [Nat.cast_sub (by omega)]; norm_num
        linarith
    · have hlt : γ < (N : ℝ) := lt_of_le_of_ne hγ.2.1 htop
      let k : ℕ := Nat.floor γ
      have hk4 : 4 ≤ k := Nat.le_floor (by exact_mod_cast hγ.1)
      have hkN : k < N := (Nat.floor_lt (by linarith)).mpr hlt
      refine ⟨k, ⟨hk4, hkN⟩, Nat.floor_le (by linarith), le_of_lt (Nat.lt_floor_add_one γ), hγ.2.2⟩
  -- Handle N = 4 separately if needed; wait, above used h4N! Let's require 5 ≤ N or check γ = 4 directly.
  have hcard_le : (criticalLineZerosFinset 4 N).card ≤
      ∑ k ∈ Finset.Ico 4 N, (criticalLineZerosFinset (k : ℝ) ((k : ℝ) + 1)).card :=
    le_trans (Finset.card_le_card hcover) Finset.card_biUnion_le
  have hcast : ((criticalLineZerosFinset 4 N).card : ℝ) ≤
      ∑ k ∈ Finset.Ico 4 N, ((criticalLineZerosFinset (k : ℝ) ((k : ℝ) + 1)).card : ℝ) := by
    exact_mod_cast hcard_le
  have hlog65 : 0 < Real.log (6 / 5 : ℝ) := Real.log_pos (by norm_num)
  calc ((criticalLineZerosFinset 4 N).card : ℝ)
      ≤ ∑ k ∈ Finset.Ico 4 N, ((criticalLineZerosFinset (k : ℝ) ((k : ℝ) + 1)).card : ℝ) := hcast
    _ ≤ ∑ _k ∈ Finset.Ico 4 N, (A * Real.log (N : ℝ) + Real.log (4 * C)) / Real.log (6 / 5) := by
        refine Finset.sum_le_sum fun k hk => ?_
        have hk4 : 4 ≤ k := (Finset.mem_Ico.mp hk).1
        have hkN : k < N := (Finset.mem_Ico.mp hk).2
        have hk4_real : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk4
        have hkpos : (0 : ℝ) < (k : ℝ) := by linarith
        have hM : 1 ≤ C * (k : ℝ) ^ A := by
          have : 1 ≤ (k : ℝ) ^ A := Real.one_le_rpow (by linarith) hA
          nlinarith
        have hloc := riemann_von_mangoldt_local_card_le hk4_real hM (hbound k hk4 hkN)
        have hlog_eq : Real.log (4 * (C * (k : ℝ) ^ A)) = A * Real.log (k : ℝ) + Real.log (4 * C) := by
          have hmul : 4 * (C * (k : ℝ) ^ A) = (4 * C) * (k : ℝ) ^ A := by ring
          rw [hmul, Real.log_mul (by linarith) (ne_of_gt (Real.rpow_pos_of_pos hkpos A)),
            Real.log_rpow hkpos]
          ring
        rw [hlog_eq] at hloc
        have hlog_mono : Real.log (k : ℝ) ≤ Real.log (N : ℝ) :=
          Real.log_le_log hkpos (by exact_mod_cast le_of_lt hkN)
        refine le_trans hloc (div_le_div_of_nonneg_right ?_ (le_of_lt hlog65))
        nlinarith
    _ = ((N - 4 : ℕ) : ℝ) * (A * Real.log (N : ℝ) + Real.log (4 * C)) / Real.log (6 / 5) := by
        simp only [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
        ring

/-! ### Part 4: Entire Completed Zeta Function `riemannXi` (Hadamard-Product Foundation) -/

/-- The entire completed zeta function `riemannXi s = s * (s - 1) * Λ₀(s) + 1 = s * (s - 1) * Λ(s)`.
    Note on normalization: this equals `2 * ξ(s)` in Riemann's classical normalization
    `ξ(s) = (1 / 2) * s * (s - 1) * Λ(s)`. -/
noncomputable def riemannXi (s : ℂ) : ℂ :=
  s * (s - 1) * completedRiemannZeta₀ s + 1

/-- `riemannXi` is entire (`Differentiable ℂ riemannXi`). -/
theorem differentiable_riemannXi : Differentiable ℂ riemannXi := by
  unfold riemannXi
  exact ((differentiable_id.mul (differentiable_id.sub (differentiable_const 1))).mul
    differentiable_completedZeta₀).add (differentiable_const 1)

/-- Exact functional equation `riemannXi (1 - s) = riemannXi s`. -/
theorem riemannXi_one_sub (s : ℂ) : riemannXi (1 - s) = riemannXi s := by
  unfold riemannXi
  rw [completedRiemannZeta₀_one_sub]
  ring

/-- For `s ≠ 0, 1`, `riemannXi s = s * (s - 1) * completedRiemannZeta s`. -/
theorem riemannXi_eq_mul_completedRiemannZeta {s : ℂ} (h0 : s ≠ 0) (h1 : s ≠ 1) :
    riemannXi s = s * (s - 1) * completedRiemannZeta s := by
  unfold riemannXi
  rw [completedRiemannZeta_eq]
  have h1s : 1 - s ≠ 0 := sub_ne_zero.mpr h1.symm
  field_simp [h0, h1s]
  ring

/-- Inside the critical strip `0 < Re(s) < 1`, `riemannXi s = 0 ↔ riemannZeta s = 0`. -/
theorem riemannXi_zero_iff_riemannZeta_zero {s : ℂ} (h0 : 0 < s.re) (h1 : s.re < 1) :
    riemannXi s = 0 ↔ riemannZeta s = 0 := by
  have hs0 : s ≠ 0 := by intro h; rw [h, Complex.zero_re] at h0; linarith
  have hs1 : s ≠ 1 := by intro h; rw [h, Complex.one_re] at h1; linarith
  have hsub : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  have hG : Gammaℝ s ≠ 0 := Gammaℝ_ne_zero_of_re_pos h0
  rw [riemannXi_eq_mul_completedRiemannZeta hs0 hs1, riemannZeta_def_of_ne_zero hs0]
  constructor
  · intro h
    have hcomp : completedRiemannZeta s = 0 := by
      have hprod : s * (s - 1) ≠ 0 := mul_ne_zero hs0 hsub
      exact (mul_eq_zero.mp h).resolve_left hprod
    rw [hcomp, zero_div]
  · intro h
    have hcomp : completedRiemannZeta s = 0 := (div_eq_zero_iff.mp h).resolve_right hG
    rw [hcomp, mul_zero]

/-! ### Part 5: Unconditional 1-Step Euler–Maclaurin Formula, Growth Bound on `Re(s) > 0`,
    and Zero-Hypothesis Riemann–von Mangoldt Zero-Density Theorems -/

/-- The 1-step Euler–Maclaurin fractional-part integral
    `I(s) = ∫ x in Ioi 1, {x} * x^{-(s + 1)}`, analytic on `Re(s) > 0`. -/
noncomputable def zetaFractIntegral (s : ℂ) : ℂ :=
  ∫ x in Set.Ioi (1 : ℝ), ((Int.fract x : ℝ) : ℂ) * ((x : ℂ) ^ (-(s + 1)))

private lemma measurable_fract_real : Measurable (fun x : ℝ => Int.fract x) :=
  measurable_id.sub ((measurable_from_top : Measurable (fun z : ℤ => (z : ℝ))).comp
    (Monotone.measurable fun _ _ h => Int.floor_mono h))

private lemma continuousOn_ofReal_cpow_Ioi (c : ℂ) :
    ContinuousOn (fun x : ℝ => (x : ℂ) ^ c) (Set.Ioi (1 : ℝ)) := by
  intro x hx
  have hx0 : 0 < x := lt_trans zero_lt_one hx
  exact (Complex.continuousAt_ofReal_cpow_const x c (Or.inr (ne_of_gt hx0))).continuousWithinAt

private lemma aestronglyMeasurable_zetaFractIntegrand (s : ℂ) :
    MeasureTheory.AEStronglyMeasurable
      (fun x : ℝ => ((Int.fract x : ℝ) : ℂ) * ((x : ℂ) ^ (-(s + 1))))
      (MeasureTheory.volume.restrict (Set.Ioi (1 : ℝ))) :=
  (Complex.continuous_ofReal.measurable.comp measurable_fract_real).aestronglyMeasurable.mul
    ((continuousOn_ofReal_cpow_Ioi (-(s + 1))).aestronglyMeasurable measurableSet_Ioi)

private lemma integrableOn_zetaFractIntegrand {s : ℂ} (hs : 0 < s.re) :
    MeasureTheory.IntegrableOn
      (fun x : ℝ => ((Int.fract x : ℝ) : ℂ) * ((x : ℂ) ^ (-(s + 1))))
      (Set.Ioi (1 : ℝ)) MeasureTheory.volume := by
  have hdom : MeasureTheory.IntegrableOn (fun x : ℝ => x ^ (-(s.re + 1)))
      (Set.Ioi (1 : ℝ)) MeasureTheory.volume :=
    integrableOn_Ioi_rpow_of_lt (by linarith : -(s.re + 1) < -1) (by norm_num : (0 : ℝ) < 1)
  refine hdom.mono' (aestronglyMeasurable_zetaFractIntegrand s) ?_
  filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with x hx
  have hx0 : 0 < x := lt_trans zero_lt_one hx
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Int.fract_nonneg x),
    Complex.norm_cpow_eq_rpow_re_of_pos hx0]
  have hre : (-(s + 1)).re = -(s.re + 1) := by simp
  rw [hre]
  have hle : Int.fract x ≤ 1 := le_of_lt (Int.fract_lt_one x)
  simpa using mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg (le_of_lt hx0) _)

/-- Exact uniform bound `‖zetaFractIntegral s‖ ≤ 1 / s.re` for all `s` with `0 < s.re`. -/
theorem zetaFractIntegral_norm_le {s : ℂ} (hs : 0 < s.re) :
    ‖zetaFractIntegral s‖ ≤ 1 / s.re := by
  unfold zetaFractIntegral
  have hdom : MeasureTheory.IntegrableOn (fun x : ℝ => x ^ (-(s.re + 1)))
      (Set.Ioi (1 : ℝ)) MeasureTheory.volume :=
    integrableOn_Ioi_rpow_of_lt (by linarith : -(s.re + 1) < -1) (by norm_num : (0 : ℝ) < 1)
  have hle : ‖∫ x in Set.Ioi (1 : ℝ), ((Int.fract x : ℝ) : ℂ) * ((x : ℂ) ^ (-(s + 1)))‖ ≤
      ∫ x in Set.Ioi (1 : ℝ), x ^ (-(s.re + 1)) := by
    refine MeasureTheory.norm_integral_le_of_norm_le hdom ?_
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with x hx
    have hx0 : 0 < x := lt_trans zero_lt_one hx
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Int.fract_nonneg x),
      Complex.norm_cpow_eq_rpow_re_of_pos hx0]
    have hre : (-(s + 1)).re = -(s.re + 1) := by simp
    rw [hre]
    simpa using mul_le_mul_of_nonneg_right (le_of_lt (Int.fract_lt_one x))
      (Real.rpow_nonneg (le_of_lt hx0) _)
  have heval : (∫ x in Set.Ioi (1 : ℝ), x ^ (-(s.re + 1))) = 1 / s.re := by
    rw [integral_Ioi_rpow_of_lt (by linarith : -(s.re + 1) < -1) (by norm_num : (0 : ℝ) < 1)]
    have h1 : (1 : ℝ) ^ (-(s.re + 1) + 1) = 1 := Real.one_rpow _
    rw [h1]
    have hs_ne : s.re ≠ 0 := ne_of_gt hs
    field_simp [hs_ne]
    ring
  linarith

/-- `zetaFractIntegral` is holomorphic on the right half-plane `{s : ℂ | 0 < s.re}`. -/
theorem differentiableOn_zetaFractIntegral :
    DifferentiableOn ℂ zetaFractIntegral {s : ℂ | 0 < s.re} := by
  intro s₀ hs₀
  have hs₀_pos : 0 < s₀.re := hs₀
  set δ : ℝ := s₀.re / 2
  have hδ : 0 < δ := by positivity
  let μ : MeasureTheory.Measure ℝ := MeasureTheory.volume.restrict (Set.Ioi (1 : ℝ))
  let F : ℂ → ℝ → ℂ := fun s x => ((Int.fract x : ℝ) : ℂ) * ((x : ℂ) ^ (-(s + 1)))
  let F' : ℂ → ℝ → ℂ := fun s x =>
    ((Int.fract x : ℝ) : ℂ) * (((x : ℂ) ^ (-(s + 1))) * (-Complex.log (x : ℂ)))
  let bound : ℝ → ℝ := fun x => (2 / δ) * x ^ (-(δ / 2 + 1))
  have hF_meas : ∀ᶠ s in 𝓝 s₀, MeasureTheory.AEStronglyMeasurable (F s) μ :=
    Filter.Eventually.of_forall fun s => aestronglyMeasurable_zetaFractIntegrand s
  have hF_int : MeasureTheory.Integrable (F s₀) μ := integrableOn_zetaFractIntegrand hs₀_pos
  have hF'_meas : MeasureTheory.AEStronglyMeasurable (F' s₀) μ :=
    (Complex.continuous_ofReal.measurable.comp measurable_fract_real).aestronglyMeasurable.mul
      (((continuousOn_ofReal_cpow_Ioi (-(s₀ + 1))).aestronglyMeasurable measurableSet_Ioi).mul
        (Complex.measurable_log.comp Complex.continuous_ofReal.measurable).neg.aestronglyMeasurable)
  have hbound_int : MeasureTheory.Integrable bound μ :=
    (integrableOn_Ioi_rpow_of_lt (by linarith : -(δ / 2 + 1) < -1)
      (by norm_num : (0 : ℝ) < 1)).const_mul (2 / δ)
  have h_bound : ∀ᵐ x ∂μ, ∀ s ∈ ball s₀ δ, ‖F' s x‖ ≤ bound x := by
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with x hx s hs
    have hx0 : 0 < x := lt_trans zero_lt_one hx
    have hx1 : 1 ≤ x := le_of_lt hx
    have hs_re_ge : δ ≤ s.re := by
      have hdist : ‖s - s₀‖ < δ := by simpa [Metric.mem_ball, Complex.dist_eq] using hs
      have hre : |s.re - s₀.re| ≤ ‖s - s₀‖ := by
        simpa using Complex.abs_re_le_norm (s - s₀)
      have := (abs_le.mp (le_trans hre (le_of_lt hdist))).1
      have hδ_eq : δ = s₀.re / 2 := rfl
      linarith
    have hlog_eq : Complex.log (x : ℂ) = (Real.log x : ℂ) := (Complex.ofReal_log (le_of_lt hx0)).symm
    have hlog_nonneg : 0 ≤ Real.log x := Real.log_nonneg hx1
    have hlog_le : Real.log x ≤ (2 / δ) * x ^ (δ / 2) := by
      have hu : Real.log (x ^ (δ / 2)) ≤ x ^ (δ / 2) - 1 :=
        Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx0 _)
      rw [Real.log_rpow hx0] at hu
      have h1 : (δ / 2) * Real.log x ≤ x ^ (δ / 2) := by linarith
      have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 / δ)
      have hcancel : (2 / δ) * ((δ / 2) * Real.log x) = Real.log x := by field_simp [ne_of_gt hδ]
      linarith
    have hpow_le : x ^ (-(s.re + 1)) ≤ x ^ (-(δ + 1)) :=
      Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
    calc ‖F' s x‖
        = Int.fract x * (x ^ (-(s.re + 1)) * Real.log x) := by
          simp only [F', norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (Int.fract_nonneg x), hlog_eq, abs_of_nonneg hlog_nonneg,
            Complex.norm_cpow_eq_rpow_re_of_pos hx0]
          have hre : (-(s + 1)).re = -(s.re + 1) := by simp
          rw [hre]
      _ ≤ 1 * (x ^ (-(δ + 1)) * ((2 / δ) * x ^ (δ / 2))) := by
          refine mul_le_mul (le_of_lt (Int.fract_lt_one x)) ?_ (by positivity) zero_le_one
          exact mul_le_mul hpow_le hlog_le hlog_nonneg (Real.rpow_nonneg (le_of_lt hx0) _)
      _ = bound x := by
          simp only [bound, one_mul]
          have hadd : x ^ (-(δ + 1)) * x ^ (δ / 2) = x ^ (-(δ / 2 + 1)) := by
            rw [← Real.rpow_add hx0]
            congr 1; ring
          rw [mul_left_comm, hadd]
  have h_diff : ∀ᵐ x ∂μ, ∀ s ∈ ball s₀ δ, HasDerivAt (F · x) (F' s x) s := by
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with x hx s _
    have hx0 : 0 < x := lt_trans zero_lt_one hx
    have hx_ne : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hx0)
    have hlin : HasDerivAt (fun z : ℂ => -(z + 1)) (-1) s :=
      ((hasDerivAt_id' s).add_const 1).neg
    have hcpow : HasDerivAt (fun z : ℂ => (x : ℂ) ^ (-(z + 1)))
        ((x : ℂ) ^ (-(s + 1)) * Complex.log (x : ℂ) * (-1)) s :=
      hlin.const_cpow (Or.inl hx_ne)
    have hmul := hcpow.const_mul ((Int.fract x : ℝ) : ℂ)
    convert hmul using 1
    simp only [F']
    ring
  have hres := hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds s₀ hδ)
    hF_meas hF_int hF'_meas h_bound hbound_int h_diff
  exact hres.2.differentiableAt.differentiableWithinAt

/-- Unit-interval evaluation of the 1-step Euler–Maclaurin integrand on `[n + 1, n + 2]`. -/
private lemma intervalIntegral_fract_cpow_unit {s : ℂ} (hs0 : s ≠ 0) (hs1 : s ≠ 1) (n : ℕ) :
    (∫ x in ((n + 1 : ℕ) : ℝ)..((n + 2 : ℕ) : ℝ),
      ((Int.fract x : ℝ) : ℂ) * ((x : ℂ) ^ (-(s + 1)))) =
    ((((n + 2 : ℕ) : ℂ) ^ (1 - s) - ((n + 1 : ℕ) : ℂ) ^ (1 - s)) / (1 - s)) +
      ((n + 1 : ℂ) * (((n + 2 : ℕ) : ℂ) ^ (-s) - ((n + 1 : ℕ) : ℂ) ^ (-s))) / s := by
  have ha_le : ((n + 1 : ℕ) : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : n + 1 ≤ n + 2)
  -- On (n+1, n+2), Int.fract x = x - (n + 1)
  have hae : ∀ᵐ x ∂MeasureTheory.volume, x ∈ Set.uIoc ((n + 1 : ℕ) : ℝ) ((n + 2 : ℕ) : ℝ) →
      ((Int.fract x : ℝ) : ℂ) * ((x : ℂ) ^ (-(s + 1))) =
      (((x : ℂ) ^ (-s)) - ((n + 1 : ℕ) : ℂ) * ((x : ℂ) ^ (-(s + 1)))) := by
    have hne_top : ∀ᵐ x ∂MeasureTheory.volume, x ≠ ((n + 2 : ℕ) : ℝ) := by
      simp [MeasureTheory.ae_iff]
    filter_upwards [hne_top] with x hx_ne hx_mem
    rw [Set.uIoc_of_le ha_le] at hx_mem
    have hlt : x < ((n + 2 : ℕ) : ℝ) := lt_of_le_of_ne hx_mem.2 hx_ne
    have hfl : Int.floor x = (n + 1 : ℤ) := by
      rw [Int.floor_eq_iff]
      constructor
      · exact_mod_cast le_of_lt hx_mem.1
      · exact_mod_cast hlt
    have hfr : Int.fract x = x - ((n + 1 : ℕ) : ℝ) := by
      rw [Int.fract, hfl]; push_cast; rfl
    have hx_pos : 0 < x := lt_trans (by positivity) hx_mem.1
    have hx_ne0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hx_pos)
    rw [hfr]
    have hpow : (x : ℂ) * ((x : ℂ) ^ (-(s + 1))) = (x : ℂ) ^ (-s) := by
      have h1 : (x : ℂ) ^ (1 : ℂ) * ((x : ℂ) ^ (-(s + 1))) = (x : ℂ) ^ (-s) := by
        rw [← Complex.cpow_add _ _ hx_ne0]; congr 1; ring
      simpa using h1
    push_cast
    linear_combination hpow
  rw [intervalIntegral.integral_congr_ae hae]
  have hcont1 : ContinuousOn (fun x : ℝ => (x : ℂ) ^ (-s)) (Set.uIcc ((n + 1 : ℕ) : ℝ) ((n + 2 : ℕ) : ℝ)) := by
    intro x hx
    rw [Set.uIcc_of_le ha_le] at hx
    have hx0 : 0 < x := lt_of_lt_of_le (by positivity) hx.1
    exact ((Complex.continuousAt_ofReal_cpow_const x (-s) (Or.inr (ne_of_gt hx0)))).continuousWithinAt
  have hcont2 : ContinuousOn (fun x : ℝ => ((n + 1 : ℕ) : ℂ) * ((x : ℂ) ^ (-(s + 1))))
      (Set.uIcc ((n + 1 : ℕ) : ℝ) ((n + 2 : ℕ) : ℝ)) := by
    intro x hx
    rw [Set.uIcc_of_le ha_le] at hx
    have hx0 : 0 < x := lt_of_lt_of_le (by positivity) hx.1
    exact (continuousAt_const.mul
      (Complex.continuousAt_ofReal_cpow_const x (-(s + 1)) (Or.inr (ne_of_gt hx0)))).continuousWithinAt
  rw [intervalIntegral.integral_sub hcont1.intervalIntegrable hcont2.intervalIntegrable,
    intervalIntegral.integral_const_mul]
  have h1s : (1 : ℂ) - s ≠ 0 := sub_ne_zero.mpr hs1.symm
  have hint1 : (∫ x in ((n + 1 : ℕ) : ℝ)..((n + 2 : ℕ) : ℝ), (x : ℂ) ^ (-s)) =
      (((n + 2 : ℕ) : ℂ) ^ (1 - s) - ((n + 1 : ℕ) : ℂ) ^ (1 - s)) / (1 - s) := by
    have hd : ∀ x ∈ Set.uIcc ((n + 1 : ℕ) : ℝ) ((n + 2 : ℕ) : ℝ),
        HasDerivAt (fun t : ℝ => ((t : ℂ) ^ (1 - s)) / (1 - s)) ((x : ℂ) ^ (-s)) x := by
      intro x hx
      rw [Set.uIcc_of_le ha_le] at hx
      have hx0 : 0 < x := lt_of_lt_of_le (by positivity) hx.1
      have hslit : (x : ℂ) ∈ Complex.slitPlane := Or.inl (by simp [hx0])
      have hcpow : HasDerivAt (fun t : ℝ => (t : ℂ) ^ (1 - s))
          ((1 - s) * (x : ℂ) ^ (1 - s - 1) * 1) x :=
        ((hasDerivAt_id (x : ℂ)).cpow_const (c := 1 - s) hslit).comp_ofReal
      have hdiv := hcpow.div_const (1 - s)
      convert hdiv using 1
      have hexp : (1 : ℂ) - s - 1 = -s := by ring
      rw [hexp]
      field_simp [h1s]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcont1.intervalIntegrable
    rw [hftc]
    push_cast
    ring
  have hint2 : (∫ x in ((n + 1 : ℕ) : ℝ)..((n + 2 : ℕ) : ℝ), (x : ℂ) ^ (-(s + 1))) =
      -((((n + 2 : ℕ) : ℂ) ^ (-s) - ((n + 1 : ℕ) : ℂ) ^ (-s)) / s) := by
    have hd : ∀ x ∈ Set.uIcc ((n + 1 : ℕ) : ℝ) ((n + 2 : ℕ) : ℝ),
        HasDerivAt (fun t : ℝ => -(((t : ℂ) ^ (-s)) / s)) ((x : ℂ) ^ (-(s + 1))) x := by
      intro x hx
      rw [Set.uIcc_of_le ha_le] at hx
      have hx0 : 0 < x := lt_of_lt_of_le (by positivity) hx.1
      have hslit : (x : ℂ) ∈ Complex.slitPlane := Or.inl (by simp [hx0])
      have hcpow : HasDerivAt (fun t : ℝ => (t : ℂ) ^ (-s))
          ((-s) * (x : ℂ) ^ (-s - 1) * 1) x :=
        ((hasDerivAt_id (x : ℂ)).cpow_const (c := -s) hslit).comp_ofReal
      have hdiv := (hcpow.div_const s).neg
      convert hdiv using 1
      have hexp : -s - 1 = -(s + 1) := by ring
      rw [hexp]
      field_simp [hs0]
    have hcont2' : ContinuousOn (fun x : ℝ => (x : ℂ) ^ (-(s + 1)))
        (Set.uIcc ((n + 1 : ℕ) : ℝ) ((n + 2 : ℕ) : ℝ)) := by
      intro x hx
      rw [Set.uIcc_of_le ha_le] at hx
      have hx0 : 0 < x := lt_of_lt_of_le (by positivity) hx.1
      exact (Complex.continuousAt_ofReal_cpow_const x (-(s + 1)) (Or.inr (ne_of_gt hx0))).continuousWithinAt
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcont2'.intervalIntegrable
    rw [hftc]
    push_cast
    ring
  rw [hint1, hint2]
  push_cast
  ring

/-- **1-Step Euler–Maclaurin Identity on `Re(s) > 1`**:
    `riemannZeta s = s / (s - 1) - s * zetaFractIntegral s`. -/
theorem riemannZeta_eq_euler_maclaurin_of_one_lt_re {s : ℂ} (hs : 1 < s.re) :
    riemannZeta s = s / (s - 1) - s * zetaFractIntegral s := by
  have hs0 : s ≠ 0 := by intro h; rw [h, Complex.zero_re] at hs; linarith
  have hs1 : s ≠ 1 := by intro h; rw [h, Complex.one_re] at hs; linarith
  have hs_pos : 0 < s.re := by linarith
  have hint_all := integrableOn_zetaFractIntegrand hs_pos
  -- Finite partial integral ∫_1^{N+1} = ((N+1)^{1-s} - 1)/(1-s) + (N*(N+1)^{-s} - ∑_{n<N} (n+1)^{-s})/s
  have hpart : ∀ N : ℕ,
      (∫ x in (1 : ℝ)..((N + 1 : ℕ) : ℝ),
        ((Int.fract x : ℝ) : ℂ) * ((x : ℂ) ^ (-(s + 1)))) =
      ((((N + 1 : ℕ) : ℂ) ^ (1 - s) - 1) / (1 - s)) +
        (((N : ℂ) * ((N + 1 : ℕ) : ℂ) ^ (-s) -
          ∑ n ∈ Finset.range N, ((n + 1 : ℕ) : ℂ) ^ (-s)) / s) := by
    intro N
    induction N with
    | zero => simp
    | succ m ih =>
      have h1_le : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ m + 1)
      have hm_le : ((m + 1 : ℕ) : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : m + 1 ≤ m + 2)
      have hint1 : IntervalIntegrable
          (fun x : ℝ => ((Int.fract x : ℝ) : ℂ) * ((x : ℂ) ^ (-(s + 1))))
          MeasureTheory.volume 1 ((m + 1 : ℕ) : ℝ) := by
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le h1_le]
        exact hint_all.mono_set Set.Ioc_subset_Ioi_self
      have hint2 : IntervalIntegrable
          (fun x : ℝ => ((Int.fract x : ℝ) : ℂ) * ((x : ℂ) ^ (-(s + 1))))
          MeasureTheory.volume ((m + 1 : ℕ) : ℝ) ((m + 2 : ℕ) : ℝ) := by
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hm_le]
        exact hint_all.mono_set (fun x hx => lt_of_le_of_lt h1_le hx.1)
      rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2, ih,
        intervalIntegral_fract_cpow_unit hs0 hs1 m, Finset.sum_range_succ]
      push_cast
      ring
  -- Limit of LHS as N → ∞ is zetaFractIntegral s
  have hLHS : Tendsto
      (fun N : ℕ => ∫ x in (1 : ℝ)..((N + 1 : ℕ) : ℝ),
        ((Int.fract x : ℝ) : ℂ) * ((x : ℂ) ^ (-(s + 1))))
      atTop (𝓝 (zetaFractIntegral s)) := by
    have hnat : Tendsto (fun N : ℕ => ((N + 1 : ℕ) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
    exact MeasureTheory.intervalIntegral_tendsto_integral_Ioi 1 hint_all hnat
  -- Limit of (N+1)^{1-s} → 0 and N*(N+1)^{-s} → 0
  have hpow_zero : Tendsto (fun N : ℕ => ((N + 1 : ℕ) : ℂ) ^ (1 - s)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hnorm : ∀ N : ℕ, ‖((N + 1 : ℕ) : ℂ) ^ (1 - s)‖ = ((N + 1 : ℕ) : ℝ) ^ (1 - s.re) := by
      intro N
      have hpos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
      rw [show ((N + 1 : ℕ) : ℂ) = (((N + 1 : ℕ) : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_cpow_eq_rpow_re_of_pos hpos]
      simp
    simp_rw [hnorm]
    have hnat : Tendsto (fun N : ℕ => ((N + 1 : ℕ) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
    exact (tendsto_rpow_neg_atTop (by linarith : 0 < s.re - 1)).comp hnat |>.congr fun N => by
      dsimp only [Function.comp_apply]; congr 1; ring
  have hNpow_zero : Tendsto (fun N : ℕ => (N : ℂ) * ((N + 1 : ℕ) : ℂ) ^ (-s)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hbound : Tendsto (fun N : ℕ => ((N + 1 : ℕ) : ℝ) ^ (1 - s.re)) atTop (𝓝 0) := by
      have hnat : Tendsto (fun N : ℕ => ((N + 1 : ℕ) : ℝ)) atTop atTop :=
        tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
      exact (tendsto_rpow_neg_atTop (by linarith : 0 < s.re - 1)).comp hnat |>.congr fun N => by
        dsimp only [Function.comp_apply]; congr 1; ring
    refine squeeze_zero (fun N => norm_nonneg _) (fun N => ?_) hbound
    have hpos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
    rw [norm_mul, Complex.norm_natCast,
      show ((N + 1 : ℕ) : ℂ) = (((N + 1 : ℕ) : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_cpow_eq_rpow_re_of_pos hpos]
    have hre : (-s).re = -s.re := by simp
    rw [hre]
    have hNle : (N : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : N ≤ N + 1)
    calc (N : ℝ) * ((N + 1 : ℕ) : ℝ) ^ (-s.re)
        ≤ ((N + 1 : ℕ) : ℝ) * ((N + 1 : ℕ) : ℝ) ^ (-s.re) :=
          mul_le_mul_of_nonneg_right hNle (Real.rpow_nonneg (le_of_lt hpos) _)
      _ = ((N + 1 : ℕ) : ℝ) ^ (1 - s.re) := by
          have h1 : ((N + 1 : ℕ) : ℝ) ^ (1 : ℝ) * ((N + 1 : ℕ) : ℝ) ^ (-s.re) =
              ((N + 1 : ℕ) : ℝ) ^ (1 - s.re) := by
            rw [← Real.rpow_add hpos, ← sub_eq_add_neg]
          simpa using h1
  -- Limit of ∑_{n<N} (n+1)^{-s} → riemannZeta s
  have hzeta_lim : Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, ((n + 1 : ℕ) : ℂ) ^ (-s))
      atTop (𝓝 (riemannZeta s)) := by
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow hs]
    have hsum_real : Summable (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ (-s.re)) := by
      have h := (Real.summable_nat_rpow_inv.mpr hs).comp_injective (add_left_injective 1)
      refine h.congr fun n => ?_
      dsimp only [Function.comp_apply]; rw [Real.rpow_neg (by positivity : (0 : ℝ) ≤ (n + 1 : ℕ))]
    have hsum : Summable (fun n : ℕ => ((n + 1 : ℕ) : ℂ) ^ (-s)) := by
      refine Summable.of_norm (hsum_real.congr fun n => ?_)
      have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
      rw [show ((n + 1 : ℕ) : ℂ) = (((n + 1 : ℕ) : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_cpow_eq_rpow_re_of_pos hpos]
      simp
    have htsum_eq : (∑' n : ℕ, ((n + 1 : ℕ) : ℂ) ^ (-s)) =
        ∑' n : ℕ, (1 : ℂ) / ((n : ℂ) + 1) ^ s := by
      congr 1; ext n
      rw [Complex.cpow_neg, one_div]; push_cast; rfl
    rw [← htsum_eq]
    exact hsum.hasSum.tendsto_sum_nat
  have hRHS : Tendsto
      (fun N : ℕ =>
        ((((N + 1 : ℕ) : ℂ) ^ (1 - s) - 1) / (1 - s)) +
          (((N : ℂ) * ((N + 1 : ℕ) : ℂ) ^ (-s) -
            ∑ n ∈ Finset.range N, ((n + 1 : ℕ) : ℂ) ^ (-s)) / s))
      atTop (𝓝 ((0 - 1) / (1 - s) + (0 - riemannZeta s) / s)) :=
    ((hpow_zero.sub tendsto_const_nhds).div_const (1 - s)).add
      ((hNpow_zero.sub hzeta_lim).div_const s)
  simp_rw [hpart] at hLHS
  have heq := tendsto_nhds_unique hLHS hRHS
  have h1s : (1 : ℂ) - s ≠ 0 := sub_ne_zero.mpr hs1.symm
  have hs1' : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  have hsolve : riemannZeta s = s / (s - 1) - s * zetaFractIntegral s := by
    rw [heq]
    field_simp [hs0, h1s, hs1']
    ring
  exact hsolve

/-- **Global 1-Step Euler–Maclaurin Analytic Continuation on `Re(s) > 0, s ≠ 1`**:
    By the identity theorem on the connected open set `{s : ℂ | 0 < s.re ∧ s ≠ 1}`,
    `riemannZeta s = s / (s - 1) - s * zetaFractIntegral s` holds for all `s` with `0 < s.re` and `s ≠ 1`. -/
theorem riemannZeta_eq_euler_maclaurin_of_re_pos {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) :
    riemannZeta s = s / (s - 1) - s * zetaFractIntegral s := by
  let U : Set ℂ := {z : ℂ | 0 < z.re ∧ z ≠ 1}
  have hU_open : IsOpen U :=
    (isOpen_lt (continuous_const (y := (0 : ℝ))) Complex.continuous_re).inter
      (isOpen_compl_singleton (x := (1 : ℂ)))
  -- Show U is preconnected by connecting any z ∈ U to 2 via horizontal/vertical segments in U
  have hU_preconn : IsPreconnected U := by
    have h2 : (2 : ℂ) ∈ U := ⟨by norm_num, by norm_num⟩
    have hjoin : ∀ z ∈ U, JoinedIn U z (2 : ℂ) := by
      intro z hz
      have hseg : ∀ a b : ℂ, (∀ t ∈ Set.Icc (0 : ℝ) 1, (1 - t) • a + t • b ∈ U) →
          JoinedIn U a b := by
        intro a b hmem
        exact ⟨{
          toFun := fun t => (1 - (t : ℝ)) • a + (t : ℝ) • b
          continuous_toFun := by fun_prop
          source' := by simp
          target' := by simp
        }, fun t => hmem t t.2⟩
      by_cases him : z.im = 0
      · -- z is real > 0, z ≠ 1: go z → z + I → 2 + I → 2
        have h1 : JoinedIn U z (z + Complex.I) := hseg z (z + Complex.I) fun t ht => by
          have hre : ((1 - t) • z + t • (z + Complex.I)).re = z.re := by
            simp [Complex.real_smul]; ring
          refine ⟨by linarith [hz.1], ?_⟩
          intro heq
          have him' := congrArg Complex.im heq
          simp [Complex.real_smul, him] at him'
          have hre' := congrArg Complex.re heq
          rw [hre, Complex.one_re] at hre'
          exact hz.2 (Complex.ext hre' (by simp [him]))
        have h2' : JoinedIn U (z + Complex.I) ((2 : ℂ) + Complex.I) :=
          hseg (z + Complex.I) ((2 : ℂ) + Complex.I) fun t ht => by
            have hre : ((1 - t) • (z + Complex.I) + t • ((2 : ℂ) + Complex.I)).re =
                (1 - t) * z.re + 2 * t := by simp [Complex.real_smul]; ring
            have him' : ((1 - t) • (z + Complex.I) + t • ((2 : ℂ) + Complex.I)).im = 1 := by
              simp [Complex.real_smul, him]
            have hre_pos : 0 < (1 - t) * z.re + 2 * t := by
              by_cases ht0 : t = 0
              · subst ht0; linarith [hz.1]
              · have : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
                nlinarith [hz.1, ht.2]
            refine ⟨by linarith, ?_⟩
            intro heq
            have h := congrArg Complex.im heq
            rw [him', Complex.one_im] at h; norm_num at h
        have h3 : JoinedIn U ((2 : ℂ) + Complex.I) (2 : ℂ) :=
          hseg ((2 : ℂ) + Complex.I) (2 : ℂ) fun t ht => by
            have hre : ((1 - t) • ((2 : ℂ) + Complex.I) + t • (2 : ℂ)).re = 2 := by
              simp [Complex.real_smul]; ring
            refine ⟨by linarith, ?_⟩
            intro heq
            have h := congrArg Complex.re heq
            rw [hre, Complex.one_re] at h; norm_num at h
        exact (h1.trans h2').trans h3
      · -- z.im ≠ 0: go z → 2 + z.im * I → 2
        let w : ℂ := (2 : ℂ) + (z.im : ℂ) * Complex.I
        have h1 : JoinedIn U z w := hseg z w fun t ht => by
          have hre : ((1 - t) • z + t • w).re = (1 - t) * z.re + 2 * t := by
            simp [w, Complex.real_smul]; ring
          have him' : ((1 - t) • z + t • w).im = z.im := by
            simp [w, Complex.real_smul]; ring
          have hre_pos : 0 < (1 - t) * z.re + 2 * t := by
            by_cases ht0 : t = 0
            · subst ht0; linarith [hz.1]
            · have : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
              nlinarith [hz.1, ht.2]
          refine ⟨by linarith, ?_⟩
          intro heq
          have h := congrArg Complex.im heq
          rw [him', Complex.one_im] at h
          exact him h
        have h2' : JoinedIn U w (2 : ℂ) := hseg w (2 : ℂ) fun t ht => by
          have hre : ((1 - t) • w + t • (2 : ℂ)).re = 2 := by
            simp [w, Complex.real_smul]; ring
          refine ⟨by linarith, ?_⟩
          intro heq
          have h := congrArg Complex.re heq
          rw [hre, Complex.one_re] at h; norm_num at h
        exact h1.trans h2'
    have hpc : IsPathConnected U := ⟨2, h2, fun z hz => (hjoin z hz).symm⟩
    exact hpc.isConnected.isPreconnected
  let g : ℂ → ℂ := fun z => z / (z - 1) - z * zetaFractIntegral z
  have hζ_diff : DifferentiableOn ℂ riemannZeta U :=
    fun w hw => (differentiableAt_riemannZeta hw.2).differentiableWithinAt
  have hζ_an : AnalyticOnNhd ℂ riemannZeta U :=
    fun z hz => hζ_diff.analyticAt (hU_open.mem_nhds hz)
  have hg_diff : DifferentiableOn ℂ g U := by
    intro z hz
    have hinv : DifferentiableAt ℂ (fun w : ℂ => (w - 1)⁻¹) z :=
      (differentiableAt_id.sub (differentiableAt_const (1 : ℂ))).inv (sub_ne_zero.mpr hz.2)
    have h1 : DifferentiableAt ℂ (fun w : ℂ => w / (w - 1)) z := by
      have hm : DifferentiableAt ℂ (fun w : ℂ => w * (w - 1)⁻¹) z := differentiableAt_id.mul hinv
      exact hm.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w => div_eq_mul_inv w (w - 1))
    have h2 : DifferentiableAt ℂ zetaFractIntegral z :=
      (differentiableOn_zetaFractIntegral.analyticAt
        ((isOpen_lt (continuous_const (y := (0 : ℝ))) Complex.continuous_re).mem_nhds hz.1)).differentiableAt
    exact (h1.sub (differentiableAt_id.mul h2)).differentiableWithinAt
  have hg_an : AnalyticOnNhd ℂ g U := fun z hz => hg_diff.analyticAt (hU_open.mem_nhds hz)
  have hev : riemannZeta =ᶠ[𝓝 (2 : ℂ)] g := by
    have hopen1 : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [hopen1.mem_nhds (by norm_num : (1 : ℝ) < (2 : ℂ).re)] with z hz
    exact riemannZeta_eq_euler_maclaurin_of_one_lt_re hz
  exact hζ_an.eqOn_of_preconnected_of_eventuallyEq hg_an hU_preconn ⟨by norm_num, by norm_num⟩ hev ⟨hs, hs1⟩

/-- **Unconditional Polynomial Growth Bound for `riemannZeta` on `Re(s) > 0, s ≠ 1`**:
    `‖riemannZeta s‖ ≤ 1 + 1 / ‖s - 1‖ + ‖s‖ / s.re`. -/
theorem riemannZeta_norm_le_of_re_pos {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) :
    ‖riemannZeta s‖ ≤ 1 + 1 / ‖s - 1‖ + ‖s‖ / s.re := by
  rw [riemannZeta_eq_euler_maclaurin_of_re_pos hs hs1]
  have hfrac : s / (s - 1) = 1 + 1 / (s - 1) := by
    have hne : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
    field_simp [hne]; ring
  have h1 : ‖s / (s - 1)‖ ≤ 1 + 1 / ‖s - 1‖ := by
    rw [hfrac]
    calc ‖(1 : ℂ) + 1 / (s - 1)‖ ≤ ‖(1 : ℂ)‖ + ‖1 / (s - 1)‖ := norm_add_le _ _
      _ = 1 + 1 / ‖s - 1‖ := by simp
  have h2 : ‖s * zetaFractIntegral s‖ ≤ ‖s‖ / s.re := by
    rw [norm_mul, div_eq_mul_inv]
    simpa [one_div] using mul_le_mul_of_nonneg_left (zetaFractIntegral_norm_le hs) (norm_nonneg s)
  calc ‖s / (s - 1) - s * zetaFractIntegral s‖
      ≤ ‖s / (s - 1)‖ + ‖s * zetaFractIntegral s‖ := norm_sub_le _ _
    _ ≤ 1 + 1 / ‖s - 1‖ + ‖s‖ / s.re := by linarith

/-- Explicit linear bound `‖riemannZeta z‖ ≤ 33 * T` on `sphere (2 + I * T) (31 / 16)`
    for every `T ≥ 4`. -/
theorem riemannZeta_norm_le_on_jensen_sphere {T : ℝ} (hT : 4 ≤ T)
    {z : ℂ} (hz : z ∈ sphere ((2 : ℂ) + Complex.I * (T : ℂ)) (31 / 16)) :
    ‖riemannZeta z‖ ≤ 33 * T := by
  rw [Metric.mem_sphere, Complex.dist_eq] at hz
  have hz_re : (1 / 16 : ℝ) ≤ z.re := by
    have hre : |z.re - 2| ≤ ‖z - ((2 : ℂ) + Complex.I * (T : ℂ))‖ := by
      simpa using Complex.abs_re_le_norm (z - ((2 : ℂ) + Complex.I * (T : ℂ)))
    have := (abs_le.mp (le_trans hre (le_of_eq hz))).1
    linarith
  have hz_im : (2 : ℝ) ≤ z.im := by
    have him : |z.im - T| ≤ ‖z - ((2 : ℂ) + Complex.I * (T : ℂ))‖ := by
      simpa using Complex.abs_im_le_norm (z - ((2 : ℂ) + Complex.I * (T : ℂ)))
    have := (abs_le.mp (le_trans him (le_of_eq hz))).1
    linarith
  have hz_re_pos : 0 < z.re := by linarith
  have hz_ne1 : z ≠ 1 := by
    intro h; rw [h, Complex.one_im] at hz_im; linarith
  have hsub1 : (2 : ℝ) ≤ ‖z - 1‖ := by
    have him : |z.im| ≤ ‖z - 1‖ := by simpa using Complex.abs_im_le_norm (z - 1)
    rw [abs_of_nonneg (by linarith)] at him
    exact le_trans hz_im him
  have hz_norm : ‖z‖ ≤ 2 * T := by
    have hc_norm : ‖(2 : ℂ) + Complex.I * (T : ℂ)‖ ≤ 2 + T := by
      calc ‖(2 : ℂ) + Complex.I * (T : ℂ)‖ ≤ ‖(2 : ℂ)‖ + ‖Complex.I * (T : ℂ)‖ := norm_add_le _ _
        _ = 2 + T := by simp [abs_of_nonneg (by linarith : (0 : ℝ) ≤ T)]
    have htri : ‖z‖ ≤ ‖z - ((2 : ℂ) + Complex.I * (T : ℂ))‖ + ‖(2 : ℂ) + Complex.I * (T : ℂ)‖ := by
      simpa using norm_add_le (z - ((2 : ℂ) + Complex.I * (T : ℂ))) ((2 : ℂ) + Complex.I * (T : ℂ))
    linarith
  have hmain := riemannZeta_norm_le_of_re_pos hz_re_pos hz_ne1
  have hinv1 : 1 / ‖z - 1‖ ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hsub1
  have hinv2 : ‖z‖ / z.re ≤ 32 * T := by
    rw [div_le_iff₀ hz_re_pos]
    nlinarith
  linarith

/-- **UNCONDITIONAL Riemann–von Mangoldt Local Zero-Density Theorem (Zero Hypotheses!)**:
    For every `T ≥ 4`, the number of distinct critical-line zeros of `riemannZeta` in `[T, T + 1]`
    satisfies
      `#(criticalLineZerosFinset T (T + 1)) ≤ Real.log (132 * T) / Real.log (31 / 30)`. -/
theorem criticalLineZeros_card_le_log {T : ℝ} (hT : 4 ≤ T) :
    ((criticalLineZerosFinset T (T + 1)).card : ℝ) ≤
      Real.log (132 * T) / Real.log (31 / 30) := by
  let c : ℂ := (2 : ℂ) + Complex.I * (T : ℂ)
  let B : Set ℂ := closedBall c (15 / 8)
  let D : Function.locallyFinsuppWithin B ℤ := MeromorphicOn.divisor riemannZeta B
  let φ : ℝ → ℂ := fun γ => (1 / 2 : ℂ) + Complex.I * (γ : ℂ)
  have hφ_inj : Function.Injective φ := by
    intro γ₁ γ₂ h
    have h1 : Complex.I * (γ₁ : ℂ) = Complex.I * (γ₂ : ℂ) := add_left_cancel h
    exact Complex.ofReal_injective (mul_left_cancel₀ Complex.I_ne_zero h1)
  have han3 : AnalyticOnNhd ℂ riemannZeta (closedBall c 3) :=
    riemannZeta_analyticOnNhd_jensen_ball hT
  have hanR : AnalyticOnNhd ℂ riemannZeta (closedBall c |(31 / 16 : ℝ)|) := by
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 31 / 16)]
    exact han3.mono (closedBall_subset_closedBall (by norm_num))
  have hanB : AnalyticOnNhd ℂ riemannZeta B :=
    han3.mono (closedBall_subset_closedBall (by norm_num))
  have hne : riemannZeta c ≠ 0 := riemannZeta_ne_zero_re_two T
  have hM : (1 : ℝ) ≤ 33 * T := by linarith
  have hjensen := hanR.sum_divisor_le (r := (15 / 8 : ℝ)) (R := (31 / 16 : ℝ)) (M := 33 * T)
    (by norm_num) (by norm_num) hM hne
    (by
      rw [abs_of_pos (by norm_num : (0 : ℝ) < 31 / 16)]
      exact fun z hz => riemannZeta_norm_le_on_jensen_sphere hT hz)
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 15 / 8)] at hjensen
  have hratio : (31 / 16 : ℝ) / (15 / 8 : ℝ) = 31 / 30 := by norm_num
  rw [hratio] at hjensen
  have hge := riemannZeta_norm_ge_quarter_re_two T
  have hnorm_pos : 0 < ‖riemannZeta c‖ := by linarith
  have hdiv_le : (33 * T) / ‖riemannZeta c‖ ≤ 132 * T := by
    rw [div_le_iff₀ hnorm_pos]; nlinarith
  have hlog_le : Real.log ((33 * T) / ‖riemannZeta c‖) ≤ Real.log (132 * T) :=
    Real.log_le_log (div_pos (by linarith) hnorm_pos) hdiv_le
  have hlog31 : 0 < Real.log (31 / 30 : ℝ) := Real.log_pos (by norm_num)
  have hjensen' : ((∑ᶠ u, D u : ℤ) : ℝ) ≤ Real.log (132 * T) / Real.log (31 / 30) :=
    le_trans hjensen (div_le_div_of_nonneg_right hlog_le (le_of_lt hlog31))
  -- Translate divisor sum to cardinality of criticalLineZerosFinset T (T + 1)
  have hD_nonneg : ∀ u : ℂ, 0 ≤ D u := by
    intro u
    by_cases hu : u ∈ B
    · change 0 ≤ (MeromorphicOn.divisor riemannZeta B) u
      rw [MeromorphicOn.AnalyticOnNhd.divisor_apply hanB hu]
      cases analyticOrderAt riemannZeta u <;> simp
    · rw [D.apply_eq_zero_of_notMem hu]
  have hD_ge_one : ∀ γ ∈ criticalLineZerosFinset T (T + 1), (1 : ℤ) ≤ D (φ γ) := by
    intro γ hγ
    have hmem : T ≤ γ ∧ γ ≤ T + 1 ∧ riemannZeta (φ γ) = 0 := by
      simpa [criticalLineZerosFinset, criticalLineZerosIn, φ] using hγ
    have hφB : φ γ ∈ B := by
      rw [Metric.mem_closedBall, Complex.dist_eq]
      have hsq : ‖φ γ - c‖ ^ 2 ≤ (15 / 8 : ℝ) ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        have hre : (φ γ - c).re = -3 / 2 := by simp [φ, c]; norm_num
        have him : (φ γ - c).im = γ - T := by simp [φ, c]
        rw [hre, him]
        nlinarith [hmem.1, hmem.2.1]
      nlinarith [norm_nonneg (φ γ - c)]
    change (1 : ℤ) ≤ (MeromorphicOn.divisor riemannZeta B) (φ γ)
    rw [MeromorphicOn.AnalyticOnNhd.divisor_apply hanB hφB]
    have han_pt : AnalyticAt ℂ riemannZeta (φ γ) := hanB (φ γ) hφB
    have hnot_zero : ¬ riemannZeta =ᶠ[𝓝 (φ γ)] 0 := by
      intro hzero
      have hconn : IsConnected (({1}ᶜ : Set ℂ)) := isConnected_compl_singleton_of_one_lt_rank (by simp) 1
      have hdiff_compl : DifferentiableOn ℂ riemannZeta ({1}ᶜ : Set ℂ) :=
        fun w hw => (differentiableAt_riemannZeta (Set.mem_compl_singleton_iff.mp hw)).differentiableWithinAt
      have han_compl : AnalyticOnNhd ℂ riemannZeta ({1}ᶜ : Set ℂ) :=
        fun w hw => hdiff_compl.analyticAt (isOpen_compl_singleton.mem_nhds hw)
      have hφ_ne1 : φ γ ≠ 1 := by
        intro h1; have hre := congrArg Complex.re h1; simp [φ] at hre
      have heq0 : Set.EqOn riemannZeta 0 ({1}ᶜ : Set ℂ) :=
        han_compl.eqOn_zero_of_preconnected_of_eventuallyEq_zero hconn.isPreconnected hφ_ne1 hzero
      have hc_ne1 : c ∈ ({1}ᶜ : Set ℂ) := by
        intro h1; have hre := congrArg Complex.re h1; simp [c] at hre
      exact hne (heq0 hc_ne1)
    have hord_ne_top : analyticOrderAt riemannZeta (φ γ) ≠ ⊤ :=
      analyticOrderAt_eq_top.not.mpr hnot_zero
    have hord_ne_zero : analyticOrderAt riemannZeta (φ γ) ≠ 0 := by
      intro h0; exact ((han_pt.analyticOrderAt_eq_zero).mp h0) hmem.2.2
    cases h : analyticOrderAt riemannZeta (φ γ) with
    | top => exact absurd h hord_ne_top
    | coe n =>
      simp only [ENat.map_natCast, WithTop.untop₀_coe]
      by_contra hlt
      have hn0 : n = 0 := by omega
      subst hn0
      exact hord_ne_zero h
  have hsupp_fin : (Function.support (D : ℂ → ℤ)).Finite :=
    D.finiteSupport (isCompact_closedBall c (15 / 8))
  let S_img : Finset ℂ := (criticalLineZerosFinset T (T + 1)).image φ
  have hcard_eq : (criticalLineZerosFinset T (T + 1)).card = S_img.card :=
    (Finset.card_image_of_injective _ hφ_inj).symm
  have hS_le_finsum : (S_img.card : ℤ) ≤ ∑ᶠ u, D u := by
    have hsub : (S_img : Set ℂ) ⊆ Function.support (D : ℂ → ℤ) := by
      intro z hz
      rcases Finset.mem_image.mp hz with ⟨γ, hγ, rfl⟩
      exact ne_of_gt (lt_of_lt_of_le zero_lt_one (hD_ge_one γ hγ))
    have h1 : (S_img.card : ℤ) ≤ ∑ u ∈ S_img, D u := by
      calc (S_img.card : ℤ) = ∑ _u ∈ S_img, (1 : ℤ) := by simp
        _ ≤ ∑ u ∈ S_img, D u := Finset.sum_le_sum fun z hz => by
            rcases Finset.mem_image.mp hz with ⟨γ, hγ, rfl⟩
            exact hD_ge_one γ hγ
    have h2 : ∑ u ∈ S_img, D u ≤ ∑ u ∈ hsupp_fin.toFinset, D u :=
      Finset.sum_le_sum_of_subset_of_nonneg (fun z hz => hsupp_fin.mem_toFinset.mpr (hsub hz))
        (fun u _ _ => hD_nonneg u)
    have h3 : ∑ u ∈ hsupp_fin.toFinset, D u = ∑ᶠ u, D u :=
      (finsum_eq_sum_of_support_subset _ fun u hu => hsupp_fin.mem_toFinset.mpr hu).symm
    omega
  have hcard_le_real : ((criticalLineZerosFinset T (T + 1)).card : ℝ) ≤ ((∑ᶠ u, D u : ℤ) : ℝ) := by
    rw [hcard_eq]; exact_mod_cast hS_le_finsum
  exact le_trans hcard_le_real hjensen'

/-- **UNCONDITIONAL Riemann–von Mangoldt Global Zero-Density Theorem (Zero Hypotheses!)**:
    For every integer `N ≥ 5`, the number of distinct critical-line zeros of `riemannZeta`
    in `[4, N]` satisfies
      `#(criticalLineZerosFinset 4 N) ≤ ((N - 4) * Real.log (132 * N)) / Real.log (31 / 30)`. -/
theorem criticalLineZeros_global_card_le {N : ℕ} (hN : 5 ≤ N) :
    ((criticalLineZerosFinset 4 N).card : ℝ) ≤
      ((N - 4 : ℕ) : ℝ) * Real.log (132 * (N : ℝ)) / Real.log (31 / 30) := by
  have hcover : criticalLineZerosFinset 4 N ⊆
      (Finset.Ico 4 N).biUnion (fun k => criticalLineZerosFinset (k : ℝ) ((k : ℝ) + 1)) := by
    intro γ hγ
    simp only [criticalLineZerosFinset, Set.Finite.mem_toFinset, criticalLineZerosIn,
      Set.mem_ofPred_eq] at hγ
    simp only [Finset.mem_biUnion, Finset.mem_Ico, criticalLineZerosFinset,
      Set.Finite.mem_toFinset, criticalLineZerosIn, Set.mem_ofPred_eq]
    by_cases htop : γ = (N : ℝ)
    · refine ⟨N - 1, ⟨by omega, by omega⟩, ?_, ?_, hγ.2.2⟩
      · have : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega)]; norm_num
        linarith
      · have : ((N - 1 : ℕ) : ℝ) + 1 = (N : ℝ) := by
          rw [Nat.cast_sub (by omega)]; norm_num
        linarith
    · have hlt : γ < (N : ℝ) := lt_of_le_of_ne hγ.2.1 htop
      let k : ℕ := Nat.floor γ
      have hk4 : 4 ≤ k := Nat.le_floor (by exact_mod_cast hγ.1)
      have hkN : k < N := (Nat.floor_lt (by linarith)).mpr hlt
      refine ⟨k, ⟨hk4, hkN⟩, Nat.floor_le (by linarith), le_of_lt (Nat.lt_floor_add_one γ), hγ.2.2⟩
  have hcard_le : (criticalLineZerosFinset 4 N).card ≤
      ∑ k ∈ Finset.Ico 4 N, (criticalLineZerosFinset (k : ℝ) ((k : ℝ) + 1)).card :=
    le_trans (Finset.card_le_card hcover) Finset.card_biUnion_le
  have hcast : ((criticalLineZerosFinset 4 N).card : ℝ) ≤
      ∑ k ∈ Finset.Ico 4 N, ((criticalLineZerosFinset (k : ℝ) ((k : ℝ) + 1)).card : ℝ) := by
    exact_mod_cast hcard_le
  have hlog31 : 0 < Real.log (31 / 30 : ℝ) := Real.log_pos (by norm_num)
  calc ((criticalLineZerosFinset 4 N).card : ℝ)
      ≤ ∑ k ∈ Finset.Ico 4 N, ((criticalLineZerosFinset (k : ℝ) ((k : ℝ) + 1)).card : ℝ) := hcast
    _ ≤ ∑ _k ∈ Finset.Ico 4 N, Real.log (132 * (N : ℝ)) / Real.log (31 / 30) := by
        refine Finset.sum_le_sum fun k hk => ?_
        have hk4 : 4 ≤ k := (Finset.mem_Ico.mp hk).1
        have hkN : k < N := (Finset.mem_Ico.mp hk).2
        have hloc := criticalLineZeros_card_le_log (by exact_mod_cast hk4 : (4 : ℝ) ≤ (k : ℝ))
        have hlog_mono : Real.log (132 * (k : ℝ)) ≤ Real.log (132 * (N : ℝ)) :=
          Real.log_le_log (by positivity) (by gcongr)
        exact le_trans hloc (div_le_div_of_nonneg_right hlog_mono (le_of_lt hlog31))
    _ = ((N - 4 : ℕ) : ℝ) * Real.log (132 * (N : ℝ)) / Real.log (31 / 30) := by
        simp only [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
        ring

end ZetaZeroDensityFoundation
