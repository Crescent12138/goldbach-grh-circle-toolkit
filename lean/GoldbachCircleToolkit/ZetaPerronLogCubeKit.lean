/-
Copyright (c) 2026 waw129420-tech. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

GoldbachCircleToolkit.ZetaPerronLogCubeKit: Digamma Weierstrass 级数与水平界、完整 -ζ'/ζ 水平线界、矩形围道留数 2πi、截断 Perron 公式（Chebyshev ψ）、无条件短尺度二进能量界及条件于长尺度输入 hSelberg 的 Languasco–Zaccagnini (2012) 二进 O(N (log N)³) 能量闭包
-/
import GoldbachCircleToolkit.ZetaHorizontalDyadicKit
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
import Mathlib.NumberTheory.Chebyshev

open Complex Metric Finset Filter Topology

namespace ZetaZeroDensityFoundation

/-!
================================================================================
Part 14: Digamma Horizontal Bound, Full `-ζ'/ζ` Horizontal-Line Bound,
         Truncated Perron Formula for Chebyshev's `ψ(x)`, Unconditional Short
         Dyadic Energy (`hShort`), and Languasco–Zaccagnini `O(N (log N)³)` Closure
================================================================================
-/

section Part14

open MeasureTheory Real Polynomial


private lemma one_sub_div_pow_le_exp_neg {n : ℕ} (hn : 0 < n) {x : ℝ} (hxn : x ≤ n) :
    (1 - x / (n : ℝ)) ^ n ≤ Real.exp (-x) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hbase_nn : 0 ≤ 1 - x / (n : ℝ) := sub_nonneg.mpr ((div_le_one hn_pos).mpr hxn)
  have hstep : 1 - x / (n : ℝ) ≤ Real.exp (-(x / (n : ℝ))) := by
    have := Real.add_one_le_exp (-(x / (n : ℝ)))
    linarith
  calc (1 - x / (n : ℝ)) ^ n
      ≤ (Real.exp (-(x / (n : ℝ)))) ^ n := pow_le_pow_left₀ hbase_nn hstep n
    _ = Real.exp ((n : ℝ) * (-(x / (n : ℝ)))) := (Real.exp_nat_mul _ n).symm
    _ = Real.exp (-x) := by congr 1; field_simp [ne_of_gt hn_pos]

private lemma rpow_le_rpow_add_rpow {x a b t : ℝ} (hx : 0 < x) (hat : a ≤ t) (htb : t ≤ b) :
    x ^ t ≤ x ^ a + x ^ b := by
  rcases le_or_gt x 1 with hx1 | hx1
  · have h1 : x ^ t ≤ x ^ a := Real.rpow_le_rpow_of_exponent_ge hx hx1 hat
    linarith [Real.rpow_pos_of_pos hx b]
  · have h1 : x ^ t ≤ x ^ b := Real.rpow_le_rpow_of_exponent_le (le_of_lt hx1) htb
    linarith [Real.rpow_pos_of_pos hx a]

private lemma real_GammaSeq_eq_integral {a : ℝ} (ha : 0 < a) {n : ℕ} (hn : n ≠ 0) :
    Real.GammaSeq a n = ∫ x : ℝ in Set.Ioc (0 : ℝ) (n : ℝ), (1 - x / (n : ℝ)) ^ n * x ^ (a - 1) := by
  have hC := Complex.GammaSeq_eq_approx_Gamma_integral (s := (a : ℂ)) (by simpa using ha) hn
  have hre : (Complex.GammaSeq (a : ℂ) n).re = Real.GammaSeq a n := by
    unfold Complex.GammaSeq Real.GammaSeq
    have h1 : ((n : ℂ) ^ (a : ℂ)) = ((n : ℝ) ^ a : ℝ) := by
      rw [Complex.ofReal_cpow (Nat.cast_nonneg n)]; simp
    have h2 : (∏ j ∈ Finset.range (n + 1), ((a : ℂ) + (j : ℂ))) =
        ((∏ j ∈ Finset.range (n + 1), (a + (j : ℝ)) : ℝ) : ℂ) := by push_cast; rfl
    rw [h1, h2]
    have hcast : (((n : ℝ) ^ a : ℝ) : ℂ) * ((n.factorial : ℝ) : ℂ) /
        ((∏ j ∈ Finset.range (n + 1), (a + (j : ℝ)) : ℝ) : ℂ) =
        ((((n : ℝ) ^ a * (n.factorial : ℝ) / ∏ j ∈ Finset.range (n + 1), (a + (j : ℝ))) : ℝ) : ℂ) := by
      push_cast; rfl
    rw [show (n.factorial : ℂ) = ((n.factorial : ℝ) : ℂ) by push_cast; rfl, hcast, Complex.ofReal_re]
  rw [← hre, hC, intervalIntegral.integral_of_le (Nat.cast_nonneg n)]
  have hcongr : ∀ x ∈ Set.Ioc (0 : ℝ) (n : ℝ),
      (((1 - x / (n : ℝ)) ^ n : ℝ) : ℂ) * (x : ℂ) ^ ((a : ℂ) - 1) =
      ((((1 - x / (n : ℝ)) ^ n * x ^ (a - 1)) : ℝ) : ℂ) := by
    intro x hx
    rw [show ((a : ℂ) - 1) = (((a - 1 : ℝ) : ℂ)) by push_cast; rfl,
      ← Complex.ofReal_cpow (le_of_lt hx.1)]
    push_cast; rfl
  rw [setIntegral_congr_fun measurableSet_Ioc hcongr]
  have hof : (∫ x : ℝ in Set.Ioc (0 : ℝ) (n : ℝ),
      ((((1 - x / (n : ℝ)) ^ n * x ^ (a - 1)) : ℝ) : ℂ)) =
      ((∫ x : ℝ in Set.Ioc (0 : ℝ) (n : ℝ), (1 - x / (n : ℝ)) ^ n * x ^ (a - 1) : ℝ) : ℂ) :=
    integral_ofReal
  rw [hof, Complex.ofReal_re]

private lemma real_Gamma_sub_GammaSeq_eq {a : ℝ} (ha : 0 < a) {n : ℕ} (hn : 0 < n) :
    Real.Gamma a - Real.GammaSeq a n =
      (∫ x in Set.Ioc (0 : ℝ) (n : ℝ), (Real.exp (-x) - (1 - x / (n : ℝ)) ^ n) * x ^ (a - 1)) +
      (∫ x in Set.Ioi (n : ℝ), Real.exp (-x) * x ^ (a - 1)) := by
  have hn_ne : n ≠ 0 := Nat.pos_iff_ne_zero.mp hn
  have hG_int : IntegrableOn (fun x : ℝ => Real.exp (-x) * x ^ (a - 1)) (Set.Ioi 0) :=
    Real.GammaIntegral_convergent ha
  have hG_Ioc : IntegrableOn (fun x : ℝ => Real.exp (-x) * x ^ (a - 1)) (Set.Ioc 0 (n : ℝ)) :=
    hG_int.mono_set Set.Ioc_subset_Ioi_self
  have hG_Ioi : IntegrableOn (fun x : ℝ => Real.exp (-x) * x ^ (a - 1)) (Set.Ioi (n : ℝ)) :=
    hG_int.mono_set (Set.Ioi_subset_Ioi (Nat.cast_nonneg n))
  have hc_pow : Continuous (fun x : ℝ => (1 - x / (n : ℝ)) ^ n) :=
    (continuous_const.sub (continuous_id.div_const (n : ℝ))).pow n
  have hm_rpow : Measurable (fun x : ℝ => x ^ (a - 1)) := measurable_id.pow_const (a - 1)
  have hGn_Ioc : IntegrableOn (fun x : ℝ => (1 - x / (n : ℝ)) ^ n * x ^ (a - 1)) (Set.Ioc 0 (n : ℝ)) := by
    refine hG_Ioc.mono' (hc_pow.aestronglyMeasurable.mul hm_rpow.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    have hnn : 0 ≤ (1 - x / (n : ℝ)) ^ n :=
      pow_nonneg (sub_nonneg.mpr ((div_le_one (Nat.cast_pos.mpr hn)).mpr hx.2)) n
    have hxp : 0 ≤ x ^ (a - 1) := le_of_lt (Real.rpow_pos_of_pos hx.1 _)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hnn hxp)]
    exact mul_le_mul_of_nonneg_right (one_sub_div_pow_le_exp_neg hn hx.2) hxp
  have hsplit : (∫ x in Set.Ioi (0 : ℝ), Real.exp (-x) * x ^ (a - 1)) =
      (∫ x in Set.Ioc (0 : ℝ) (n : ℝ), Real.exp (-x) * x ^ (a - 1)) +
      (∫ x in Set.Ioi (n : ℝ), Real.exp (-x) * x ^ (a - 1)) := by
    rw [← setIntegral_union (Set.Ioc_disjoint_Ioi_same) measurableSet_Ioi hG_Ioc hG_Ioi,
        Set.Ioc_union_Ioi_eq_Ioi (Nat.cast_nonneg n)]
  rw [Real.Gamma_eq_integral ha, real_GammaSeq_eq_integral ha hn_ne, hsplit]
  have hsub : (∫ x in Set.Ioc (0 : ℝ) (n : ℝ), (Real.exp (-x) - (1 - x / (n : ℝ)) ^ n) * x ^ (a - 1)) =
      (∫ x in Set.Ioc (0 : ℝ) (n : ℝ), Real.exp (-x) * x ^ (a - 1)) -
      (∫ x in Set.Ioc (0 : ℝ) (n : ℝ), (1 - x / (n : ℝ)) ^ n * x ^ (a - 1)) := by
    have hfun : (fun x : ℝ => (Real.exp (-x) - (1 - x / (n : ℝ)) ^ n) * x ^ (a - 1)) =
        fun x => Real.exp (-x) * x ^ (a - 1) - (1 - x / (n : ℝ)) ^ n * x ^ (a - 1) := by
      funext x; ring
    rw [hfun, integral_sub hG_Ioc hGn_Ioc]
  linarith

private lemma norm_Gamma_sub_GammaSeq_le {a b : ℝ} (ha : 0 < a) {s : ℂ}
    (hlo : a ≤ s.re) (hhi : s.re ≤ b) {n : ℕ} (hn : 0 < n) :
    ‖Complex.Gamma s - Complex.GammaSeq s n‖ ≤
      (Real.Gamma a - Real.GammaSeq a n) + (Real.Gamma b - Real.GammaSeq b n) := by
  have hs_pos : 0 < s.re := lt_of_lt_of_le ha hlo
  have hb : 0 < b := lt_of_lt_of_le hs_pos hhi
  have hn_ne : n ≠ 0 := Nat.pos_iff_ne_zero.mp hn
  have hG : Complex.Gamma s = ∫ x in Set.Ioi (0 : ℝ), (Real.exp (-x) : ℂ) * (x : ℂ) ^ (s - 1) := by
    rw [Complex.Gamma_eq_integral hs_pos]; rfl
  have hGn : Complex.GammaSeq s n =
      ∫ x in Set.Ioc (0 : ℝ) (n : ℝ), (((1 - x / (n : ℝ)) ^ n : ℝ) : ℂ) * (x : ℂ) ^ (s - 1) := by
    rw [Complex.GammaSeq_eq_approx_Gamma_integral hs_pos hn_ne,
        intervalIntegral.integral_of_le (Nat.cast_nonneg n)]
  have hG_int : IntegrableOn (fun x : ℝ => (Real.exp (-x) : ℂ) * (x : ℂ) ^ (s - 1)) (Set.Ioi 0) :=
    Complex.GammaIntegral_convergent hs_pos
  have hG_Ioc : IntegrableOn (fun x : ℝ => (Real.exp (-x) : ℂ) * (x : ℂ) ^ (s - 1)) (Set.Ioc 0 (n : ℝ)) :=
    hG_int.mono_set Set.Ioc_subset_Ioi_self
  have hG_Ioi : IntegrableOn (fun x : ℝ => (Real.exp (-x) : ℂ) * (x : ℂ) ^ (s - 1)) (Set.Ioi (n : ℝ)) :=
    hG_int.mono_set (Set.Ioi_subset_Ioi (Nat.cast_nonneg n))
  have hc_pow : Continuous (fun x : ℝ => (1 - x / (n : ℝ)) ^ n) :=
    (continuous_const.sub (continuous_id.div_const (n : ℝ))).pow n
  have hc_diff : Continuous (fun x : ℝ => Real.exp (-x) - (1 - x / (n : ℝ)) ^ n) :=
    (Real.continuous_exp.comp continuous_neg).sub hc_pow
  have hGn_Ioc : IntegrableOn
      (fun x : ℝ => (((1 - x / (n : ℝ)) ^ n : ℝ) : ℂ) * (x : ℂ) ^ (s - 1)) (Set.Ioc 0 (n : ℝ)) := by
    refine hG_Ioc.norm.mono' ?_ ?_
    · refine ((Complex.continuous_ofReal.comp hc_pow).aestronglyMeasurable.mul ?_)
      exact (Complex.measurable_ofReal.pow_const (s - 1)).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      have hnn : 0 ≤ (1 - x / (n : ℝ)) ^ n :=
        pow_nonneg (sub_nonneg.mpr ((div_le_one (Nat.cast_pos.mpr hn)).mpr hx.2)) n
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hnn, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul_of_nonneg_right (one_sub_div_pow_le_exp_neg hn hx.2) (norm_nonneg _)
  have hsplit : (∫ x in Set.Ioi (0 : ℝ), (Real.exp (-x) : ℂ) * (x : ℂ) ^ (s - 1)) =
      (∫ x in Set.Ioc (0 : ℝ) (n : ℝ), (Real.exp (-x) : ℂ) * (x : ℂ) ^ (s - 1)) +
      (∫ x in Set.Ioi (n : ℝ), (Real.exp (-x) : ℂ) * (x : ℂ) ^ (s - 1)) := by
    rw [← setIntegral_union (Set.Ioc_disjoint_Ioi_same) measurableSet_Ioi hG_Ioc hG_Ioi,
        Set.Ioc_union_Ioi_eq_Ioi (Nat.cast_nonneg n)]
  have hdiff : Complex.Gamma s - Complex.GammaSeq s n =
      (∫ x in Set.Ioc (0 : ℝ) (n : ℝ),
        (((Real.exp (-x) - (1 - x / (n : ℝ)) ^ n : ℝ) : ℂ)) * (x : ℂ) ^ (s - 1)) +
      (∫ x in Set.Ioi (n : ℝ), (Real.exp (-x) : ℂ) * (x : ℂ) ^ (s - 1)) := by
    rw [hG, hGn, hsplit]
    have hsub : (∫ x in Set.Ioc (0 : ℝ) (n : ℝ),
          (((Real.exp (-x) - (1 - x / (n : ℝ)) ^ n : ℝ) : ℂ)) * (x : ℂ) ^ (s - 1)) =
        (∫ x in Set.Ioc (0 : ℝ) (n : ℝ), (Real.exp (-x) : ℂ) * (x : ℂ) ^ (s - 1)) -
        (∫ x in Set.Ioc (0 : ℝ) (n : ℝ), (((1 - x / (n : ℝ)) ^ n : ℝ) : ℂ) * (x : ℂ) ^ (s - 1)) := by
      have hfun : (fun x : ℝ => (((Real.exp (-x) - (1 - x / (n : ℝ)) ^ n : ℝ) : ℂ)) * (x : ℂ) ^ (s - 1)) =
          fun x => (Real.exp (-x) : ℂ) * (x : ℂ) ^ (s - 1) -
            (((1 - x / (n : ℝ)) ^ n : ℝ) : ℂ) * (x : ℂ) ^ (s - 1) := by
        funext x; push_cast; ring
      rw [hfun, integral_sub hG_Ioc hGn_Ioc]
    rw [hsub]; ring
  have hGa_int := Real.GammaIntegral_convergent ha
  have hGb_int := Real.GammaIntegral_convergent hb
  have hIoc_le : ‖∫ x in Set.Ioc (0 : ℝ) (n : ℝ),
        (((Real.exp (-x) - (1 - x / (n : ℝ)) ^ n : ℝ) : ℂ)) * (x : ℂ) ^ (s - 1)‖ ≤
      (∫ x in Set.Ioc (0 : ℝ) (n : ℝ), (Real.exp (-x) - (1 - x / (n : ℝ)) ^ n) * x ^ (a - 1)) +
      (∫ x in Set.Ioc (0 : ℝ) (n : ℝ), (Real.exp (-x) - (1 - x / (n : ℝ)) ^ n) * x ^ (b - 1)) := by
    have hdom_a : IntegrableOn (fun x : ℝ => (Real.exp (-x) - (1 - x / (n : ℝ)) ^ n) * x ^ (a - 1))
        (Set.Ioc 0 (n : ℝ)) := by
      refine (hGa_int.mono_set Set.Ioc_subset_Ioi_self).mono'
        (hc_diff.aestronglyMeasurable.mul (measurable_id.pow_const (a - 1)).aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      have hnn1 : 0 ≤ Real.exp (-x) - (1 - x / (n : ℝ)) ^ n :=
        sub_nonneg.mpr (one_sub_div_pow_le_exp_neg hn hx.2)
      have hnn2 : 0 ≤ (1 - x / (n : ℝ)) ^ n :=
        pow_nonneg (sub_nonneg.mpr ((div_le_one (Nat.cast_pos.mpr hn)).mpr hx.2)) n
      have hxp : 0 ≤ x ^ (a - 1) := le_of_lt (Real.rpow_pos_of_pos hx.1 _)
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hnn1 hxp)]
      exact mul_le_mul_of_nonneg_right (by linarith) hxp
    have hdom_b : IntegrableOn (fun x : ℝ => (Real.exp (-x) - (1 - x / (n : ℝ)) ^ n) * x ^ (b - 1))
        (Set.Ioc 0 (n : ℝ)) := by
      refine (hGb_int.mono_set Set.Ioc_subset_Ioi_self).mono'
        (hc_diff.aestronglyMeasurable.mul (measurable_id.pow_const (b - 1)).aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      have hnn1 : 0 ≤ Real.exp (-x) - (1 - x / (n : ℝ)) ^ n :=
        sub_nonneg.mpr (one_sub_div_pow_le_exp_neg hn hx.2)
      have hnn2 : 0 ≤ (1 - x / (n : ℝ)) ^ n :=
        pow_nonneg (sub_nonneg.mpr ((div_le_one (Nat.cast_pos.mpr hn)).mpr hx.2)) n
      have hxp : 0 ≤ x ^ (b - 1) := le_of_lt (Real.rpow_pos_of_pos hx.1 _)
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hnn1 hxp)]
      exact mul_le_mul_of_nonneg_right (by linarith) hxp
    rw [← integral_add hdom_a hdom_b]
    refine norm_integral_le_of_norm_le (hdom_a.add hdom_b) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    have hnn1 : 0 ≤ Real.exp (-x) - (1 - x / (n : ℝ)) ^ n :=
      sub_nonneg.mpr (one_sub_div_pow_le_exp_neg hn hx.2)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnn1,
        Complex.norm_cpow_eq_rpow_re_of_pos hx.1, Complex.sub_re, Complex.one_re]
    have hr := rpow_le_rpow_add_rpow hx.1 (by linarith : a - 1 ≤ s.re - 1) (by linarith : s.re - 1 ≤ b - 1)
    nlinarith
  have hIoi_le : ‖∫ x in Set.Ioi (n : ℝ), (Real.exp (-x) : ℂ) * (x : ℂ) ^ (s - 1)‖ ≤
      (∫ x in Set.Ioi (n : ℝ), Real.exp (-x) * x ^ (a - 1)) +
      (∫ x in Set.Ioi (n : ℝ), Real.exp (-x) * x ^ (b - 1)) := by
    have hda := hGa_int.mono_set (Set.Ioi_subset_Ioi (Nat.cast_nonneg n))
    have hdb := hGb_int.mono_set (Set.Ioi_subset_Ioi (Nat.cast_nonneg n))
    rw [← integral_add hda hdb]
    refine norm_integral_le_of_norm_le (hda.add hdb) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx_pos : 0 < x := lt_of_le_of_lt (Nat.cast_nonneg n) hx
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
        Complex.norm_cpow_eq_rpow_re_of_pos hx_pos, Complex.sub_re, Complex.one_re]
    have hr := rpow_le_rpow_add_rpow hx_pos (by linarith : a - 1 ≤ s.re - 1) (by linarith : s.re - 1 ≤ b - 1)
    have hexp := le_of_lt (Real.exp_pos (-x))
    nlinarith
  rw [hdiff, real_Gamma_sub_GammaSeq_eq ha hn, real_Gamma_sub_GammaSeq_eq hb hn]
  have htri := norm_add_le
    (∫ x in Set.Ioc (0 : ℝ) (n : ℝ),
      (((Real.exp (-x) - (1 - x / (n : ℝ)) ^ n : ℝ) : ℂ)) * (x : ℂ) ^ (s - 1))
    (∫ x in Set.Ioi (n : ℝ), (Real.exp (-x) : ℂ) * (x : ℂ) ^ (s - 1))
  linarith

private lemma tendstoLocallyUniformlyOn_GammaSeq :
    TendstoLocallyUniformlyOn (fun n s => Complex.GammaSeq s n) Complex.Gamma
      atTop {s : ℂ | 0 < s.re} := by
  rw [Metric.tendstoLocallyUniformlyOn_iff]
  intro ε hε s₀ hs₀
  have hs₀_pos : 0 < s₀.re := hs₀
  let a : ℝ := s₀.re / 2
  let b : ℝ := 3 * s₀.re / 2
  have ha : 0 < a := by dsimp [a]; linarith
  refine ⟨Metric.ball s₀ a, mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds s₀ ha), ?_⟩
  have hta : Tendsto (fun n => Real.Gamma a - Real.GammaSeq a n) atTop (𝓝 0) := by
    simpa [sub_self] using (tendsto_const_nhds (x := Real.Gamma a)).sub (Real.GammaSeq_tendsto_Gamma a)
  have htb : Tendsto (fun n => Real.Gamma b - Real.GammaSeq b n) atTop (𝓝 0) := by
    simpa [sub_self] using (tendsto_const_nhds (x := Real.Gamma b)).sub (Real.GammaSeq_tendsto_Gamma b)
  have htsum : Tendsto (fun n => (Real.Gamma a - Real.GammaSeq a n) + (Real.Gamma b - Real.GammaSeq b n))
      atTop (𝓝 0) := by simpa using hta.add htb
  filter_upwards [eventually_gt_atTop 0, htsum.eventually (gt_mem_nhds hε)] with n hn hlt
  intro y hy
  have hdist : ‖y - s₀‖ < a := by simpa [dist_eq_norm] using Metric.mem_ball.mp hy
  have hre_diff : |y.re - s₀.re| < a := lt_of_le_of_lt (Complex.abs_re_le_norm (y - s₀)) hdist
  have hlo : a ≤ y.re := by dsimp [a] at hre_diff ⊢; linarith [(abs_lt.mp hre_diff).1]
  have hhi : y.re ≤ b := by dsimp [a, b] at hre_diff ⊢; linarith [(abs_lt.mp hre_diff).2]
  rw [dist_eq_norm]
  exact lt_of_le_of_lt (norm_Gamma_sub_GammaSeq_le ha hlo hhi hn) hlt

private lemma hasDerivAt_prod_add_nat (s : ℂ) (m : ℕ) :
    HasDerivAt (fun w => ∏ j ∈ Finset.range m, (w + (j : ℂ)))
      (∑ j ∈ Finset.range m, ∏ k ∈ (Finset.range m).erase j, (s + (k : ℂ))) s := by
  induction m with
  | zero => simpa using hasDerivAt_const s (1 : ℂ)
  | succ m ih =>
    have hfun : (fun w : ℂ => ∏ j ∈ Finset.range (m + 1), (w + (j : ℂ))) =
        fun w => (∏ j ∈ Finset.range m, (w + (j : ℂ))) * (w + (m : ℂ)) := by
      funext w; exact Finset.prod_range_succ _ m
    rw [hfun]
    have hmul : HasDerivAt (fun w => (∏ j ∈ Finset.range m, (w + (j : ℂ))) * (w + (m : ℂ))) _ s :=
      ih.fun_mul ((hasDerivAt_id s).add_const (m : ℂ))
    convert hmul using 1
    rw [Finset.sum_range_succ, Finset.range_add_one, Finset.erase_insert Finset.notMem_range_self, mul_one, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    have hne : m ≠ j := ne_of_gt (Finset.mem_range.mp hj)
    rw [Finset.erase_insert_of_ne hne,
        Finset.prod_insert (by simp)]
    ring

private lemma hasDerivAt_GammaSeq_logDeriv {s : ℂ} (hs : 0 < s.re) {n : ℕ} (hn : 0 < n) :
    deriv (fun w => Complex.GammaSeq w n) s / Complex.GammaSeq s n =
      Complex.log (n : ℂ) - ∑ j ∈ Finset.range (n + 1), (s + (j : ℂ))⁻¹ := by
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hn)
  have hfac_ne : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hcpow_ne : (n : ℂ) ^ s ≠ 0 := by
    rw [Complex.cpow_def_of_ne_zero hn_ne]; exact Complex.exp_ne_zero _
  have hterm_ne : ∀ j ∈ Finset.range (n + 1), s + (j : ℂ) ≠ 0 := by
    intro j _ h0
    have hre : (s + (j : ℂ)).re = 0 := by rw [h0]; simp
    simp only [Complex.add_re, Complex.natCast_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) j]
  have hprod_ne : (∏ j ∈ Finset.range (n + 1), (s + (j : ℂ))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr hterm_ne
  have hd_num : HasDerivAt (fun w => (n : ℂ) ^ w * (n.factorial : ℂ))
      ((n : ℂ) ^ s * Complex.log (n : ℂ) * (n.factorial : ℂ)) s := by
    simpa [mul_one] using (HasDerivAt.const_cpow (hasDerivAt_id s) (Or.inl hn_ne)).mul_const (n.factorial : ℂ)
  have hd_den := hasDerivAt_prod_add_nat s (n + 1)
  have hd_q : HasDerivAt (fun w => Complex.GammaSeq w n)
      (((n : ℂ) ^ s * Complex.log (n : ℂ) * (n.factorial : ℂ) *
          (∏ j ∈ Finset.range (n + 1), (s + (j : ℂ))) -
        (n : ℂ) ^ s * (n.factorial : ℂ) *
          (∑ j ∈ Finset.range (n + 1), ∏ k ∈ (Finset.range (n + 1)).erase j, (s + (k : ℂ)))) /
        (∏ j ∈ Finset.range (n + 1), (s + (j : ℂ))) ^ 2) s := by
    simpa only [Complex.GammaSeq] using hd_num.fun_div hd_den hprod_ne
  rw [hd_q.deriv]
  have hsum_div : (∑ j ∈ Finset.range (n + 1), ∏ k ∈ (Finset.range (n + 1)).erase j, (s + (k : ℂ))) /
      (∏ j ∈ Finset.range (n + 1), (s + (j : ℂ))) =
      ∑ j ∈ Finset.range (n + 1), (s + (j : ℂ))⁻¹ := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hmul := Finset.mul_prod_erase (Finset.range (n + 1)) (fun k => s + (k : ℂ)) hj
    have hne := hterm_ne j hj
    have herase_ne : (∏ k ∈ (Finset.range (n + 1)).erase j, (s + (k : ℂ))) ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hmul; exact hprod_ne hmul.symm
    rw [← hmul]
    field_simp [hne, herase_ne]
  unfold Complex.GammaSeq
  rw [← hsum_div]
  field_simp [hcpow_ne, hfac_ne, hprod_ne]

theorem digamma_sub_one_eq_tsum_of_re_pos {s : ℂ} (hs : 0 < s.re) :
    Complex.digamma s - Complex.digamma 1 =
      ∑' j : ℕ, (((j : ℂ) + 1)⁻¹ - (s + (j : ℂ))⁻¹) := by
  have hU_open : IsOpen {w : ℂ | 0 < w.re} := isOpen_lt continuous_const Complex.continuous_re
  have hdiff : ∀ᶠ n : ℕ in atTop, DifferentiableOn ℂ (fun w => Complex.GammaSeq w n) {w : ℂ | 0 < w.re} := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    intro w hw
    have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hn)
    have hprod_ne : (∏ j ∈ Finset.range (n + 1), (w + (j : ℂ))) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j _ h0 => by
        have hre : (w + (j : ℂ)).re = 0 := by rw [h0]; simp
        simp only [Complex.add_re, Complex.natCast_re] at hre
        linarith [show (0 : ℝ) < w.re from hw, Nat.cast_nonneg (α := ℝ) j]
    have hd : DifferentiableAt ℂ (fun z => Complex.GammaSeq z n) w := by
      unfold Complex.GammaSeq
      exact (((differentiableAt_id.const_cpow (Or.inl hn_ne)).mul_const _).fun_div
        (hasDerivAt_prod_add_nat w (n + 1)).differentiableAt hprod_ne)
    exact hd.differentiableWithinAt
  have hderiv_unif := tendstoLocallyUniformlyOn_GammaSeq.deriv hdiff hU_open
  have hld_tendsto : ∀ {w : ℂ}, 0 < w.re →
      Tendsto (fun n => deriv (fun z => Complex.GammaSeq z n) w / Complex.GammaSeq w n)
        atTop (𝓝 (Complex.digamma w)) := by
    intro w hw
    have hd_w : Tendsto (fun n => deriv (fun z => Complex.GammaSeq z n) w) atTop
        (𝓝 (deriv Complex.Gamma w)) := hderiv_unif.tendsto_at hw
    have hv_w : Tendsto (fun n => Complex.GammaSeq w n) atTop (𝓝 (Complex.Gamma w)) :=
      Complex.GammaSeq_tendsto_Gamma w
    have hdiv : Tendsto (fun n => deriv (fun z => Complex.GammaSeq z n) w / Complex.GammaSeq w n)
        atTop (𝓝 (deriv Complex.Gamma w / Complex.Gamma w)) :=
      hd_w.div hv_w (Complex.Gamma_ne_zero_of_re_pos hw)
    simpa [Complex.digamma_def, logDeriv_apply] using hdiv
  have hsub_tendsto : Tendsto
      (fun n => ∑ j ∈ Finset.range (n + 1), (((j : ℂ) + 1)⁻¹ - (s + (j : ℂ))⁻¹))
      atTop (𝓝 (Complex.digamma s - Complex.digamma 1)) := by
    have h1 := (hld_tendsto hs).sub (hld_tendsto (by simp : (0 : ℝ) < (1 : ℂ).re))
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [hasDerivAt_GammaSeq_logDeriv hs hn,
        hasDerivAt_GammaSeq_logDeriv (by simp : (0 : ℝ) < (1 : ℂ).re) hn]
    have hre1 : (∑ j ∈ Finset.range (n + 1), ((1 : ℂ) + (j : ℂ))⁻¹) =
        ∑ j ∈ Finset.range (n + 1), ((j : ℂ) + 1)⁻¹ :=
      Finset.sum_congr rfl fun j _ => by ring_nf
    rw [hre1, Finset.sum_sub_distrib]
    ring
  have hsumm : Summable (fun j : ℕ => (((j : ℂ) + 1)⁻¹ - (s + (j : ℂ))⁻¹)) := by
    have h1 : Summable (fun n : ℕ => ((n : ℝ) ^ (2 : ℕ))⁻¹) :=
      Real.summable_nat_pow_inv.mpr (by norm_num)
    have hbase : Summable (fun j : ℕ => (2 * ‖s - 1‖) * (((j + 1 : ℕ) : ℝ) ^ 2)⁻¹) :=
      ((summable_nat_add_iff 1).mpr h1).mul_left (2 * ‖s - 1‖)
    refine Summable.of_norm_bounded_eventually_nat hbase ?_
    filter_upwards [eventually_ge_atTop 1] with j hj
    have hj_pos : (0 : ℝ) < (j : ℝ) + 1 := by positivity
    have h1_ne : (j : ℂ) + 1 ≠ 0 := by exact_mod_cast ne_of_gt hj_pos
    have h2_ne : s + (j : ℂ) ≠ 0 := by
      intro h0
      have hre : (s + (j : ℂ)).re = 0 := by rw [h0]; simp
      simp only [Complex.add_re, Complex.natCast_re] at hre
      linarith [Nat.cast_nonneg (α := ℝ) j]
    have hdiff_eq : ((j : ℂ) + 1)⁻¹ - (s + (j : ℂ))⁻¹ =
        (s - 1) / (((j : ℂ) + 1) * (s + (j : ℂ))) := by
      field_simp [h1_ne, h2_ne]; ring
    rw [hdiff_eq, norm_div, norm_mul]
    have hnorm1 : ‖(j : ℂ) + 1‖ = (j : ℝ) + 1 := by
      rw [show (j : ℂ) + 1 = (((j : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl,
          Complex.norm_real, Real.norm_eq_abs, abs_of_pos hj_pos]
    have hnorm2 : (j : ℝ) ≤ ‖s + (j : ℂ)‖ := by
      calc (j : ℝ) ≤ (s + (j : ℂ)).re := by simp; linarith
        _ ≤ ‖s + (j : ℂ)‖ := Complex.re_le_norm _
    have hj_ge1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
    have hden_pos : 0 < ‖(j : ℂ) + 1‖ * ‖s + (j : ℂ)‖ := by
      rw [hnorm1]; nlinarith
    have hden : ((j : ℝ) + 1) ^ 2 / 2 ≤ ‖(j : ℂ) + 1‖ * ‖s + (j : ℂ)‖ := by
      rw [hnorm1]; nlinarith
    have hcast : ((j + 1 : ℕ) : ℝ) = (j : ℝ) + 1 := by push_cast; rfl
    rw [hcast, div_le_iff₀ hden_pos]
    have hmul : ‖s - 1‖ ≤ (2 * ‖s - 1‖ * (((j : ℝ) + 1) ^ 2)⁻¹) * (((j : ℝ) + 1) ^ 2 / 2) := by
      field_simp [ne_of_gt hj_pos]; linarith
    exact le_trans hmul (mul_le_mul_of_nonneg_left hden (by positivity))
  exact tendsto_nhds_unique hsub_tendsto
    ((hsumm.hasSum.tendsto_sum_nat).comp (tendsto_add_atTop_nat 1))

theorem digamma_diff_horizontal_bound {u v : ℝ} (hu0 : 0 < u) (hu2 : u ≤ 2) (hv : 2 ≤ |v|) :
    ‖Complex.digamma ((u : ℂ) + Complex.I * (v : ℂ)) -
      Complex.digamma ((1 : ℂ) + Complex.I * (v : ℂ))‖ ≤ 2 := by
  let z₁ : ℂ := (u : ℂ) + Complex.I * (v : ℂ)
  let z₂ : ℂ := (1 : ℂ) + Complex.I * (v : ℂ)
  have hz1_re : 0 < z₁.re := by simp [z₁, hu0]
  have hz2_re : 0 < z₂.re := by simp [z₂]
  have h1 := digamma_sub_one_eq_tsum_of_re_pos hz1_re
  have h2 := digamma_sub_one_eq_tsum_of_re_pos hz2_re
  have hs1 : Summable (fun j : ℕ => (((j : ℂ) + 1)⁻¹ - (z₁ + (j : ℂ))⁻¹)) := by
    have hbase : Summable (fun j : ℕ => (2 * ‖z₁ - 1‖) * (((j + 1 : ℕ) : ℝ) ^ 2)⁻¹) :=
      ((summable_nat_add_iff 1).mpr (Real.summable_nat_pow_inv.mpr (by norm_num))).mul_left _
    refine Summable.of_norm_bounded_eventually_nat hbase ?_
    filter_upwards [eventually_ge_atTop 1] with j hj
    have hj_pos : (0 : ℝ) < (j : ℝ) + 1 := by positivity
    have h1_ne : (j : ℂ) + 1 ≠ 0 := by exact_mod_cast ne_of_gt hj_pos
    have h2_ne : z₁ + (j : ℂ) ≠ 0 := by
      intro h0; have hre : (z₁ + (j : ℂ)).re = 0 := by rw [h0]; simp
      simp only [Complex.add_re, Complex.natCast_re] at hre
      linarith [Nat.cast_nonneg (α := ℝ) j]
    rw [show ((j : ℂ) + 1)⁻¹ - (z₁ + (j : ℂ))⁻¹ = (z₁ - 1) / (((j : ℂ) + 1) * (z₁ + (j : ℂ))) by
      field_simp [h1_ne, h2_ne]; ring, norm_div, norm_mul]
    have hnorm1 : ‖(j : ℂ) + 1‖ = (j : ℝ) + 1 := by
      rw [show (j : ℂ) + 1 = (((j : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl,
          Complex.norm_real, Real.norm_eq_abs, abs_of_pos hj_pos]
    have hnorm2 : (j : ℝ) ≤ ‖z₁ + (j : ℂ)‖ :=
      le_trans (by simp; linarith) (Complex.re_le_norm _)
    have hj_ge1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
    have hden_pos : 0 < ‖(j : ℂ) + 1‖ * ‖z₁ + (j : ℂ)‖ := by rw [hnorm1]; nlinarith
    have hden : ((j : ℝ) + 1) ^ 2 / 2 ≤ ‖(j : ℂ) + 1‖ * ‖z₁ + (j : ℂ)‖ := by rw [hnorm1]; nlinarith
    rw [show ((j + 1 : ℕ) : ℝ) = (j : ℝ) + 1 by push_cast; rfl, div_le_iff₀ hden_pos]
    exact le_trans (by field_simp [ne_of_gt hj_pos]; linarith)
      (mul_le_mul_of_nonneg_left hden (by positivity))
  have hs2 : Summable (fun j : ℕ => (((j : ℂ) + 1)⁻¹ - (z₂ + (j : ℂ))⁻¹)) := by
    have hbase : Summable (fun j : ℕ => (2 * ‖z₂ - 1‖) * (((j + 1 : ℕ) : ℝ) ^ 2)⁻¹) :=
      ((summable_nat_add_iff 1).mpr (Real.summable_nat_pow_inv.mpr (by norm_num))).mul_left _
    refine Summable.of_norm_bounded_eventually_nat hbase ?_
    filter_upwards [eventually_ge_atTop 1] with j hj
    have hj_pos : (0 : ℝ) < (j : ℝ) + 1 := by positivity
    have h1_ne : (j : ℂ) + 1 ≠ 0 := by exact_mod_cast ne_of_gt hj_pos
    have h2_ne : z₂ + (j : ℂ) ≠ 0 := by
      intro h0; have hre : (z₂ + (j : ℂ)).re = 0 := by rw [h0]; simp
      simp only [Complex.add_re, Complex.natCast_re] at hre
      linarith [Nat.cast_nonneg (α := ℝ) j]
    rw [show ((j : ℂ) + 1)⁻¹ - (z₂ + (j : ℂ))⁻¹ = (z₂ - 1) / (((j : ℂ) + 1) * (z₂ + (j : ℂ))) by
      field_simp [h1_ne, h2_ne]; ring, norm_div, norm_mul]
    have hnorm1 : ‖(j : ℂ) + 1‖ = (j : ℝ) + 1 := by
      rw [show (j : ℂ) + 1 = (((j : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl,
          Complex.norm_real, Real.norm_eq_abs, abs_of_pos hj_pos]
    have hnorm2 : (j : ℝ) ≤ ‖z₂ + (j : ℂ)‖ :=
      le_trans (by simp; linarith) (Complex.re_le_norm _)
    have hj_ge1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
    have hden_pos : 0 < ‖(j : ℂ) + 1‖ * ‖z₂ + (j : ℂ)‖ := by rw [hnorm1]; nlinarith
    have hden : ((j : ℝ) + 1) ^ 2 / 2 ≤ ‖(j : ℂ) + 1‖ * ‖z₂ + (j : ℂ)‖ := by rw [hnorm1]; nlinarith
    rw [show ((j + 1 : ℕ) : ℝ) = (j : ℝ) + 1 by push_cast; rfl, div_le_iff₀ hden_pos]
    exact le_trans (by field_simp [ne_of_gt hj_pos]; linarith)
      (mul_le_mul_of_nonneg_left hden (by positivity))
  have hdiff_eq : Complex.digamma z₁ - Complex.digamma z₂ =
      ∑' j : ℕ, ((z₂ + (j : ℂ))⁻¹ - (z₁ + (j : ℂ))⁻¹) := by
    have hsub := congrArg₂ (· - ·) h1 h2
    simp only [sub_sub_sub_cancel_right] at hsub
    rw [hsub, ← hs1.tsum_sub hs2]
    congr 1; funext j; ring
  have hterm_le : ∀ j : ℕ, ‖(z₂ + (j : ℂ))⁻¹ - (z₁ + (j : ℂ))⁻¹‖ ≤
      if j = 0 then (1 / 4 : ℝ) else ((j : ℝ) * ((j : ℝ) + 1))⁻¹ := by
    intro j
    have hz1_ne : z₁ + (j : ℂ) ≠ 0 := by
      intro h0; have hre : (z₁ + (j : ℂ)).re = 0 := by rw [h0]; simp
      simp only [Complex.add_re, Complex.natCast_re] at hre
      linarith [Nat.cast_nonneg (α := ℝ) j]
    have hz2_ne : z₂ + (j : ℂ) ≠ 0 := by
      intro h0; have hre : (z₂ + (j : ℂ)).re = 0 := by rw [h0]; simp
      simp only [Complex.add_re, Complex.natCast_re] at hre
      linarith [Nat.cast_nonneg (α := ℝ) j]
    have hnum_eq : (z₂ + (j : ℂ))⁻¹ - (z₁ + (j : ℂ))⁻¹ =
        ((u - 1 : ℝ) : ℂ) / ((z₂ + (j : ℂ)) * (z₁ + (j : ℂ))) := by
      field_simp [hz1_ne, hz2_ne]; dsimp [z₁, z₂]; push_cast; ring
    rw [hnum_eq, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hnum_le : |u - 1| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    split_ifs with hj0
    · subst hj0
      have hi1 : 2 ≤ ‖z₁ + 0‖ := le_trans hv (by simpa [z₁] using Complex.abs_im_le_norm z₁)
      have hi2 : 2 ≤ ‖z₂ + 0‖ := le_trans hv (by simpa [z₂] using Complex.abs_im_le_norm z₂)
      calc |u - 1| / (‖z₂ + 0‖ * ‖z₁ + 0‖)
          ≤ 1 / (2 * 2) := div_le_div₀ (by norm_num) hnum_le (by norm_num) (mul_le_mul hi2 hi1 (by norm_num) (norm_nonneg _))
        _ = 1 / 4 := by norm_num
    · have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hj0)
      have hre1 : (j : ℝ) ≤ ‖z₁ + (j : ℂ)‖ := le_trans (by simp [z₁]; linarith) (Complex.re_le_norm _)
      have hre2 : (j : ℝ) + 1 ≤ ‖z₂ + (j : ℂ)‖ := le_trans (by simp [z₂]; linarith) (Complex.re_le_norm _)
      calc |u - 1| / (‖z₂ + (j : ℂ)‖ * ‖z₁ + (j : ℂ)‖)
          ≤ 1 / (((j : ℝ) + 1) * (j : ℝ)) :=
            div_le_div₀ (by norm_num) hnum_le (by positivity) (mul_le_mul hre2 hre1 (le_of_lt hj_pos) (norm_nonneg _))
        _ = ((j : ℝ) * ((j : ℝ) + 1))⁻¹ := by rw [one_div, mul_comm]
  have htelesc : HasSum (fun j : ℕ => if j = 0 then (1 / 4 : ℝ) else ((j : ℝ) * ((j : ℝ) + 1))⁻¹) (5 / 4) := by
    have h1 : HasSum (fun k : ℕ => (((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) + 1))⁻¹) 1 := by
      have hpart : ∀ n : ℕ, (∑ k ∈ Finset.range n, (((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) + 1))⁻¹) =
          1 - ((n : ℝ) + 1)⁻¹ := by
        intro n
        induction n with
        | zero => simp
        | succ n ih =>
          rw [Finset.sum_range_succ, ih]
          have h1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
          have h2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
          push_cast
          field_simp [ne_of_gt h1, ne_of_gt h2]; ring
      rw [hasSum_iff_tendsto_nat_of_nonneg (fun _ => by positivity)]
      simp_rw [hpart]
      have hinv : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hinv
    have hfin : (∑ i ∈ Finset.range 1, if i = 0 then (1 / 4 : ℝ) else ((i : ℝ) * ((i : ℝ) + 1))⁻¹) = 1 / 4 := by simp
    have hfun : (fun k : ℕ => if k + 1 = 0 then (1 / 4 : ℝ) else (((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) + 1))⁻¹) =
        fun k : ℕ => (((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) + 1))⁻¹ := by
      funext k; simp
    have h2 : HasSum (fun j : ℕ => if j = 0 then (1 / 4 : ℝ) else ((j : ℝ) * ((j : ℝ) + 1))⁻¹) (1 + 1 / 4) := by
      rw [← hasSum_nat_add_iff' 1, hfin, hfun]; simpa using h1
    convert h2 using 1; norm_num
  have hnorm_sum : Summable (fun j : ℕ => ‖(z₂ + (j : ℂ))⁻¹ - (z₁ + (j : ℂ))⁻¹‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_le htelesc.summable
  rw [hdiff_eq]
  calc ‖∑' j : ℕ, ((z₂ + (j : ℂ))⁻¹ - (z₁ + (j : ℂ))⁻¹)‖
      ≤ ∑' j : ℕ, ‖(z₂ + (j : ℂ))⁻¹ - (z₁ + (j : ℂ))⁻¹‖ := norm_tsum_le_tsum_norm hnorm_sum
    _ ≤ ∑' j : ℕ, (if j = 0 then (1 / 4 : ℝ) else ((j : ℝ) * ((j : ℝ) + 1))⁻¹) :=
        Summable.tsum_le_tsum hterm_le hnorm_sum htelesc.summable
    _ = 5 / 4 := htelesc.tsum_eq
    _ ≤ 2 := by norm_num

theorem neg_riemannZeta_logDeriv_re_two_le :
    ∃ C₂ : ℝ, 0 < C₂ ∧ ∀ t : ℝ,
      ‖-deriv riemannZeta ((2 : ℂ) + Complex.I * (t : ℂ)) /
        riemannZeta ((2 : ℂ) + Complex.I * (t : ℂ))‖ ≤ C₂ := by
  have hsum2 : LSeriesSummable (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) (2 : ℂ) :=
    ArithmeticFunction.LSeriesSummable_vonMangoldt (by norm_num)
  let f : ℕ → ℂ := fun n => (ArithmeticFunction.vonMangoldt n : ℂ)
  let C₂ : ℝ := ∑' n : ℕ, ‖LSeries.term f (2 : ℂ) n‖
  refine ⟨C₂ + 1, by
    have hnn : 0 ≤ C₂ := tsum_nonneg fun _ => norm_nonneg _
    linarith, fun t => ?_⟩
  have hL := ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div
    (s := (2 : ℂ) + Complex.I * (t : ℂ)) (by simp)
  have hLeq : -deriv riemannZeta ((2 : ℂ) + Complex.I * (t : ℂ)) /
      riemannZeta ((2 : ℂ) + Complex.I * (t : ℂ)) = LSeries f ((2 : ℂ) + Complex.I * (t : ℂ)) := hL.symm
  rw [hLeq]
  have hterm_eq : ∀ n : ℕ, ‖LSeries.term f ((2 : ℂ) + Complex.I * (t : ℂ)) n‖ = ‖LSeries.term f (2 : ℂ) n‖ := by
    intro n
    by_cases hn : n = 0
    · simp [LSeries.term, hn]
    · simp only [LSeries.term, hn, ↓reduceIte, norm_div]
      have hpow : ‖(n : ℂ) ^ ((2 : ℂ) + Complex.I * (t : ℂ))‖ = ‖(n : ℂ) ^ (2 : ℂ)‖ := by
        rw [Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn), Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn)]
        simp
      rw [hpow]
  have hnorm_sum : Summable (fun n : ℕ => ‖LSeries.term f ((2 : ℂ) + Complex.I * (t : ℂ)) n‖) := by
    simpa only [hterm_eq] using hsum2.norm
  calc ‖LSeries f ((2 : ℂ) + Complex.I * (t : ℂ))‖
      ≤ ∑' n : ℕ, ‖LSeries.term f ((2 : ℂ) + Complex.I * (t : ℂ)) n‖ :=
        norm_tsum_le_tsum_norm hnorm_sum
    _ = C₂ := by simp only [C₂, hterm_eq]
    _ ≤ C₂ + 1 := by linarith


/-- **HORIZONTAL-LINE BOUND FOR `-ζ'(s)/ζ(s)`**:
    Combining the unconditional Hadamard partial-fraction formula
    (`neg_riemannZeta_logDeriv_hadamard_unconditional`), the pigeonhole horizontal-line bound
    for `hadamardPartialFractionMult` (`hadamardPartialFractionMult_horizontal_line_bound`),
    the digamma horizontal difference bound (`digamma_diff_horizontal_bound`), and the
    uniform `Re(s) = 2` Dirichlet series bound (`neg_riemannZeta_logDeriv_re_two_le`),
    for every `T ≥ 4` there exists a height `T' ∈ [T, T + 1]` such that on the entire
    horizontal segment `0 < σ ≤ 2` (away from zeros of `ζ`),
      `‖-ζ'(σ + iT') / ζ(σ + iT')‖ ≤ C * (log (132 * (T + 1)))²`. -/
theorem neg_riemannZeta_logDeriv_horizontal_line_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ {T : ℝ}, 4 ≤ T →
      ∃ T' : ℝ, T ≤ T' ∧ T' ≤ T + 1 ∧ ∀ {σ : ℝ}, 0 < σ → σ ≤ 2 →
        riemannZeta ((σ : ℂ) + Complex.I * (T' : ℂ)) ≠ 0 →
        ‖-deriv riemannZeta ((σ : ℂ) + Complex.I * (T' : ℂ)) /
          riemannZeta ((σ : ℂ) + Complex.I * (T' : ℂ))‖ ≤
          C * (Real.log (132 * (T + 1))) ^ 2 := by
  rcases neg_riemannZeta_logDeriv_hadamard_unconditional with ⟨B, hhad⟩
  rcases hadamardPartialFractionMult_horizontal_line_bound with ⟨C_h, hC_h, hhoriz⟩
  rcases neg_riemannZeta_logDeriv_re_two_le with ⟨C₂, hC₂, hre2⟩
  refine ⟨C_h + C₂ + 2, by positivity, fun {T} hT => ?_⟩
  rcases hhoriz hT with ⟨T', hTlo, hThi, hH_bound⟩
  refine ⟨T', hTlo, hThi, fun {σ} hσ0 hσ2 hζ_ne => ?_⟩
  let s : ℂ := (σ : ℂ) + Complex.I * (T' : ℂ)
  let s₂ : ℂ := (2 : ℂ) + Complex.I * (T' : ℂ)
  have hs_re : 0 < s.re := by simp [s, hσ0]
  have hs2_re : 0 < s₂.re := by simp [s₂]
  have hs_ne1 : s ≠ 1 := by
    intro h0; have him := congrArg Complex.im h0; simp [s] at him; linarith
  have hs2_ne1 : s₂ ≠ 1 := by
    intro h0; have him := congrArg Complex.im h0; simp [s₂] at him; linarith
  have hζ2_ne : riemannZeta s₂ ≠ 0 := riemannZeta_ne_zero_of_one_le_re (by simp [s₂])
  have h1 := hhad s hs_re hs_ne1 hζ_ne
  have h2 := hhad s₂ hs2_re hs2_ne1 hζ2_ne
  have hsub : (-deriv riemannZeta s / riemannZeta s) - (-deriv riemannZeta s₂ / riemannZeta s₂) =
      (1 / (s - 1) - 1 / (s₂ - 1)) + (1 / s - 1 / s₂) +
      (1 / 2 : ℂ) * (Complex.digamma (s / 2) - Complex.digamma (s₂ / 2)) -
      (hadamardPartialFractionMult s - hadamardPartialFractionMult s₂) := by
    rw [h1, h2]
    simp only [Complex.digamma_def, logDeriv_apply]
    ring
  have hinv_le : ∀ w : ℂ, 4 ≤ w.im → ‖(1 : ℂ) / w‖ ≤ 1 / 4 := by
    intro w hw
    rw [norm_div, norm_one]
    have hw_norm : 4 ≤ ‖w‖ := le_trans hw (le_trans (le_abs_self w.im) (Complex.abs_im_le_norm w))
    exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) hw_norm
  have hb1 : ‖1 / (s - 1)‖ ≤ 1 / 4 := hinv_le (s - 1) (by simp [s]; linarith)
  have hb2 : ‖1 / (s₂ - 1)‖ ≤ 1 / 4 := hinv_le (s₂ - 1) (by simp [s₂]; linarith)
  have hb3 : ‖1 / s‖ ≤ 1 / 4 := hinv_le s (by simp [s]; linarith)
  have hb4 : ‖1 / s₂‖ ≤ 1 / 4 := hinv_le s₂ (by simp [s₂]; linarith)
  have hs_half : s / 2 = ((σ / 2 : ℝ) : ℂ) + Complex.I * ((T' / 2 : ℝ) : ℂ) := by
    dsimp [s]; push_cast; ring
  have hs2_half : s₂ / 2 = (1 : ℂ) + Complex.I * ((T' / 2 : ℝ) : ℂ) := by
    dsimp [s₂]; push_cast; ring
  have hdig : ‖Complex.digamma (s / 2) - Complex.digamma (s₂ / 2)‖ ≤ 2 := by
    rw [hs_half, hs2_half]
    exact digamma_diff_horizontal_bound (by linarith) (by linarith)
      (by rw [abs_of_pos (by linarith)]; linarith)
  have hH_le : ‖hadamardPartialFractionMult s - hadamardPartialFractionMult s₂‖ ≤
      C_h * (Real.log (132 * (T + 1))) ^ 2 :=
    hH_bound (by linarith) hσ2
  have hre2_le : ‖-deriv riemannZeta s₂ / riemannZeta s₂‖ ≤ C₂ := hre2 T'
  have hlog_ge1 : 1 ≤ Real.log (132 * (T + 1)) := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    linarith [Real.exp_one_lt_d9]
  have hlog_sq_ge1 : 1 ≤ (Real.log (132 * (T + 1))) ^ 2 := by nlinarith
  have hnorm_half : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by
    rw [show (1 / 2 : ℂ) = (((1 / 2 : ℝ) : ℂ)) by push_cast; rfl,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by norm_num)]
  have hdiff_le : ‖(-deriv riemannZeta s / riemannZeta s) - (-deriv riemannZeta s₂ / riemannZeta s₂)‖ ≤
      2 + C_h * (Real.log (132 * (T + 1))) ^ 2 := by
    rw [hsub]
    have t1 := norm_sub_le ((1 / (s - 1) - 1 / (s₂ - 1)) + (1 / s - 1 / s₂) +
      (1 / 2 : ℂ) * (Complex.digamma (s / 2) - Complex.digamma (s₂ / 2)))
      (hadamardPartialFractionMult s - hadamardPartialFractionMult s₂)
    have t2 := norm_add_le ((1 / (s - 1) - 1 / (s₂ - 1)) + (1 / s - 1 / s₂))
      ((1 / 2 : ℂ) * (Complex.digamma (s / 2) - Complex.digamma (s₂ / 2)))
    have t3 := norm_add_le (1 / (s - 1) - 1 / (s₂ - 1)) (1 / s - 1 / s₂)
    have t4 := norm_sub_le (1 / (s - 1)) (1 / (s₂ - 1))
    have t5 := norm_sub_le (1 / s) (1 / s₂)
    have t6 : ‖(1 / 2 : ℂ) * (Complex.digamma (s / 2) - Complex.digamma (s₂ / 2))‖ ≤ 1 := by
      rw [norm_mul, hnorm_half]; linarith
    linarith
  have htri : ‖-deriv riemannZeta s / riemannZeta s‖ ≤
      ‖(-deriv riemannZeta s / riemannZeta s) - (-deriv riemannZeta s₂ / riemannZeta s₂)‖ +
      ‖-deriv riemannZeta s₂ / riemannZeta s₂‖ := by
    have heq : -deriv riemannZeta s / riemannZeta s =
        ((-deriv riemannZeta s / riemannZeta s) - (-deriv riemannZeta s₂ / riemannZeta s₂)) +
        (-deriv riemannZeta s₂ / riemannZeta s₂) := by ring
    conv_lhs => rw [heq]
    exact norm_add_le _ _
  nlinarith


/-- Elementary exact evaluation of the boundary integral of `(s - a)⁻¹` around any axis-aligned
    rectangle `[x₀, x₁] × [y₀, y₁]` containing `a` strictly in its interior:
      `∮_{∂([x₀, x₁] × [y₀, y₁])} (s - a)⁻¹ ds = 2πi`. -/
theorem integral_boundary_rect_inv_sub_eq_two_pi_I {x₀ x₁ y₀ y₁ : ℝ} {a : ℂ}
    (hx₀ : x₀ < a.re) (hx₁ : a.re < x₁) (hy₀ : y₀ < a.im) (hy₁ : a.im < y₁) :
    (((∫ x : ℝ in x₀..x₁, ((x : ℂ) + (y₀ : ℂ) * Complex.I - a)⁻¹) -
      (∫ x : ℝ in x₀..x₁, ((x : ℂ) + (y₁ : ℂ) * Complex.I - a)⁻¹)) +
      Complex.I • (∫ y : ℝ in y₀..y₁, ((x₁ : ℂ) + (y : ℂ) * Complex.I - a)⁻¹)) -
      Complex.I • (∫ y : ℝ in y₀..y₁, ((x₀ : ℂ) + (y : ℂ) * Complex.I - a)⁻¹) =
      2 * Real.pi * Complex.I := by
  have hint_horiz : ∀ {d u v : ℝ}, d ≠ 0 →
      (∫ t : ℝ in u..v, ((t : ℂ) + (d : ℂ) * Complex.I)⁻¹) =
        (((Real.log (v ^ 2 + d ^ 2) - Real.log (u ^ 2 + d ^ 2)) / 2 : ℝ) : ℂ) -
        Complex.I * ((Real.arctan (v / d) - Real.arctan (u / d) : ℝ) : ℂ) := by
    intro d u v hd
    let F : ℝ → ℂ := fun t =>
      (((Real.log (t ^ 2 + d ^ 2) / 2 : ℝ) : ℂ)) - Complex.I * ((Real.arctan (t / d) : ℝ) : ℂ)
    have hderiv : ∀ t ∈ Set.uIcc u v, HasDerivAt F (((t : ℂ) + (d : ℂ) * Complex.I)⁻¹) t := by
      intro t _
      have hpos : 0 < t ^ 2 + d ^ 2 := by positivity
      have h1 : HasDerivAt (fun x : ℝ => Real.log (x ^ 2 + d ^ 2) / 2) (t / (t ^ 2 + d ^ 2)) t := by
        have hsq : HasDerivAt (fun x : ℝ => x ^ 2 + d ^ 2) (2 * t) t := by
          simpa using ((hasDerivAt_pow 2 t).add_const (d ^ 2))
        have hlog := hsq.log (ne_of_gt hpos)
        convert hlog.div_const 2 using 1
        field_simp [ne_of_gt hpos]
      have h2 : HasDerivAt (fun x : ℝ => Real.arctan (x / d)) (d / (t ^ 2 + d ^ 2)) t := by
        have hdiv : HasDerivAt (fun x : ℝ => x / d) (1 / d) t := by
          simpa using (hasDerivAt_id t).div_const d
        have harc := hdiv.arctan
        convert harc using 1
        field_simp [hd, ne_of_gt hpos]; ring
      have hF : HasDerivAt F
          (((t / (t ^ 2 + d ^ 2) : ℝ) : ℂ) - Complex.I * ((d / (t ^ 2 + d ^ 2) : ℝ) : ℂ)) t :=
        (h1.ofReal_comp).sub ((h2.ofReal_comp).const_mul Complex.I)
      convert hF using 1
      have hne : (t : ℂ) + (d : ℂ) * Complex.I ≠ 0 := by
        intro h0; have him := congrArg Complex.im h0; simp at him; exact hd him
      have hden_ne : ((t : ℂ) ^ 2 + (d : ℂ) ^ 2) ≠ 0 := by
        have h : ((t ^ 2 + d ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hpos
        simpa [Complex.ofReal_add, Complex.ofReal_pow] using h
      push_cast
      field_simp [hne, hden_ne]
      ring_nf; rw [Complex.I_sq]; ring
    have hcont : ContinuousOn (fun t : ℝ => ((t : ℂ) + (d : ℂ) * Complex.I)⁻¹) (Set.uIcc u v) := by
      refine ContinuousOn.inv₀ (by fun_prop) fun t _ h0 => ?_
      have him := congrArg Complex.im h0; simp at him; exact hd him
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
    dsimp [F]; push_cast; ring
  have hint_vert : ∀ {c u v : ℝ}, c ≠ 0 →
      Complex.I • (∫ y : ℝ in u..v, ((c : ℂ) + (y : ℂ) * Complex.I)⁻¹) =
        (((Real.log (v ^ 2 + c ^ 2) - Real.log (u ^ 2 + c ^ 2)) / 2 : ℝ) : ℂ) +
        Complex.I * ((Real.arctan (v / c) - Real.arctan (u / c) : ℝ) : ℂ) := by
    intro c u v hc
    rw [smul_eq_mul, ← intervalIntegral.integral_const_mul]
    have hfun : (fun y : ℝ => Complex.I * ((c : ℂ) + (y : ℂ) * Complex.I)⁻¹) =
        fun y : ℝ => ((y : ℂ) + ((-c : ℝ) : ℂ) * Complex.I)⁻¹ := by
      funext y
      have hmul : (c : ℂ) + (y : ℂ) * Complex.I =
          Complex.I * ((y : ℂ) + ((-c : ℝ) : ℂ) * Complex.I) := by
        push_cast; ring_nf; rw [Complex.I_sq]; ring
      rw [hmul, mul_inv]
      have hne : Complex.I ≠ 0 := Complex.I_ne_zero
      field_simp [hne]
    rw [hfun, hint_horiz (neg_ne_zero.mpr hc)]
    simp only [neg_sq, div_neg, Real.arctan_neg]
    push_cast; ring
  let u₀ := x₀ - a.re; let u₁ := x₁ - a.re
  let v₀ := y₀ - a.im; let v₁ := y₁ - a.im
  have hu₀ : u₀ < 0 := sub_neg.mpr hx₀
  have hu₁ : 0 < u₁ := sub_pos.mpr hx₁
  have hv₀ : v₀ < 0 := sub_neg.mpr hy₀
  have hv₁ : 0 < v₁ := sub_pos.mpr hy₁
  have hshift_x : ∀ (y : ℝ),
      (∫ x : ℝ in x₀..x₁, ((x : ℂ) + (y : ℂ) * Complex.I - a)⁻¹) =
      ∫ t : ℝ in u₀..u₁, ((t : ℂ) + ((y - a.im : ℝ) : ℂ) * Complex.I)⁻¹ := by
    intro y
    have h1 := intervalIntegral.integral_comp_sub_right
      (f := fun t : ℝ => ((t : ℂ) + ((y - a.im : ℝ) : ℂ) * Complex.I)⁻¹) (a := x₀) (b := x₁) a.re
    rw [← h1]
    refine intervalIntegral.integral_congr fun x _ => ?_
    congr 1; apply Complex.ext <;> simp
  have hshift_y : ∀ (x : ℝ),
      (∫ y : ℝ in y₀..y₁, ((x : ℂ) + (y : ℂ) * Complex.I - a)⁻¹) =
      ∫ t : ℝ in v₀..v₁, (((x - a.re : ℝ) : ℂ) + (t : ℂ) * Complex.I)⁻¹ := by
    intro x
    have h1 := intervalIntegral.integral_comp_sub_right
      (f := fun t : ℝ => (((x - a.re : ℝ) : ℂ) + (t : ℂ) * Complex.I)⁻¹) (a := y₀) (b := y₁) a.im
    rw [← h1]
    refine intervalIntegral.integral_congr fun y _ => ?_
    congr 1; apply Complex.ext <;> simp
  rw [hshift_x y₀, hshift_x y₁, hshift_y x₁, hshift_y x₀]
  rw [hint_horiz (ne_of_lt hv₀), hint_horiz (ne_of_gt hv₁),
      hint_vert (ne_of_gt hu₁), hint_vert (ne_of_lt hu₀)]
  have harc_sum : ∀ {p : ℝ}, 0 < p → Real.arctan p + Real.arctan p⁻¹ = Real.pi / 2 := by
    intro p hp; linarith [Real.arctan_inv_of_pos hp]
  have h1 := harc_sum (div_pos hu₁ hv₁)
  have h2 := harc_sum (div_pos (neg_pos.mpr hu₀) hv₁)
  have h3 := harc_sum (div_pos hu₁ (neg_pos.mpr hv₀))
  have h4 := harc_sum (div_pos (neg_pos.mpr hu₀) (neg_pos.mpr hv₀))
  simp only [inv_div] at h1 h2 h3 h4
  have hneg1 : Real.arctan (u₀ / v₁) = -Real.arctan (-u₀ / v₁) := by rw [← Real.arctan_neg]; congr 1; ring
  have hneg2 : Real.arctan (v₁ / u₀) = -Real.arctan (v₁ / -u₀) := by rw [← Real.arctan_neg]; congr 1; ring
  have hneg3 : Real.arctan (u₁ / v₀) = -Real.arctan (u₁ / -v₀) := by rw [← Real.arctan_neg]; congr 1; ring
  have hneg4 : Real.arctan (v₀ / u₁) = -Real.arctan (-v₀ / u₁) := by rw [← Real.arctan_neg]; congr 1; ring
  have hneg5 : Real.arctan (u₀ / v₀) = Real.arctan (-u₀ / -v₀) := by congr 1; ring
  have hneg6 : Real.arctan (v₀ / u₀) = Real.arctan (-v₀ / -u₀) := by congr 1; ring
  have hlog_eq : ∀ p q : ℝ, Real.log (p ^ 2 + q ^ 2) = Real.log (q ^ 2 + p ^ 2) :=
    fun p q => by rw [add_comm]
  rw [hneg1, hneg2, hneg3, hneg4, hneg5, hneg6,
      hlog_eq v₁ u₁, hlog_eq v₀ u₁, hlog_eq v₁ u₀, hlog_eq v₀ u₀]
  rw [show (2 * Real.pi * Complex.I : ℂ) = ((2 * Real.pi : ℝ) : ℂ) * Complex.I by push_cast; rfl]
  apply Complex.ext
  · simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_mul, sub_zero, add_zero]
    ring
  · simp only [Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, mul_one, one_mul, add_zero, zero_add]
    linarith [h1, h2, h3, h4]

/-- **TRUNCATED PERRON KERNEL LEMMA (`0 < y < 1`)**:
    For `0 < y < 1`, `c > 0`, `T > 0`:
      `‖(1 / (2π)) * ∫ t in -T..T, (y : ℂ) ^ (c + t * I) / (c + t * I)‖ ≤ y ^ c / (π * T * |log y|)`. -/
theorem perron_vertical_integral_lt_one {y c T : ℝ} (hy0 : 0 < y) (hy1 : y < 1)
    (hc : 0 < c) (hT : 0 < T) :
    ‖(1 / (2 * Real.pi : ℂ)) * ∫ t : ℝ in (-T)..T,
        (y : ℂ) ^ ((c : ℂ) + (t : ℂ) * Complex.I) / ((c : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      y ^ c / (Real.pi * T * |Real.log y|) := by
  have hlog_neg : Real.log y < 0 := Real.log_neg hy0 hy1
  have habs_log : |Real.log y| = -Real.log y := abs_of_neg hlog_neg
  have hlog_pos : 0 < -Real.log y := neg_pos.mpr hlog_neg
  have hy_ne : (y : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hy0
  have hR_bound : ∀ R : ℝ, c < R →
      ‖∫ t : ℝ in (-T)..T, (y : ℂ) ^ ((c : ℂ) + (t : ℂ) * Complex.I) / ((c : ℂ) + (t : ℂ) * Complex.I)‖ ≤
        2 * y ^ c / (T * (-Real.log y)) + 2 * T * (y ^ R / R) := by
    intro R hR
    let z : ℂ := (c : ℂ) + ((-T : ℝ) : ℂ) * Complex.I
    let w : ℂ := (R : ℂ) + (T : ℂ) * Complex.I
    have hz_re : z.re = c := by simp [z]
    have hz_im : z.im = -T := by simp [z]
    have hw_re : w.re = R := by simp [w]
    have hw_im : w.im = T := by simp [w]
    have hdiff : DifferentiableOn ℂ (fun s : ℂ => (y : ℂ) ^ s / s)
        (Set.uIcc z.re w.re ×ℂ Set.uIcc z.im w.im) := by
      intro s hs
      have hs_re : 0 < s.re := by
        rw [hz_re, hw_re, Set.uIcc_of_le (le_of_lt hR)] at hs
        linarith [hs.1.1]
      have hs_ne : s ≠ 0 := by intro h0; rw [h0] at hs_re; simp at hs_re
      exact ((differentiableAt_id.const_cpow (Or.inl hy_ne)).fun_div differentiableAt_id hs_ne).differentiableWithinAt
    have hcauchy := Complex.integral_boundary_rect_eq_zero_of_differentiableOn
      (fun s : ℂ => (y : ℂ) ^ s / s) z w hdiff
    rw [hz_re, hw_re, hz_im, hw_im] at hcauchy
    let I_bot := ∫ σ : ℝ in c..R, (y : ℂ) ^ ((σ : ℂ) + ((-T : ℝ) : ℂ) * Complex.I) / ((σ : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)
    let I_top := ∫ σ : ℝ in c..R, (y : ℂ) ^ ((σ : ℂ) + (T : ℂ) * Complex.I) / ((σ : ℂ) + (T : ℂ) * Complex.I)
    let I_R := ∫ t : ℝ in (-T)..T, (y : ℂ) ^ ((R : ℂ) + (t : ℂ) * Complex.I) / ((R : ℂ) + (t : ℂ) * Complex.I)
    let I_c := ∫ t : ℝ in (-T)..T, (y : ℂ) ^ ((c : ℂ) + (t : ℂ) * Complex.I) / ((c : ℂ) + (t : ℂ) * Complex.I)
    have hrearr : Complex.I • I_c = (I_bot - I_top) + Complex.I • I_R :=
      (sub_eq_zero.mp hcauchy).symm
    have hhoriz : ∀ (v : ℝ), |v| = T →
        ‖∫ σ : ℝ in c..R, (y : ℂ) ^ ((σ : ℂ) + (v : ℂ) * Complex.I) / ((σ : ℂ) + (v : ℂ) * Complex.I)‖ ≤
          y ^ c / (T * (-Real.log y)) := by
      intro v hv
      have hbound_int : ‖∫ σ : ℝ in c..R,
            (y : ℂ) ^ ((σ : ℂ) + (v : ℂ) * Complex.I) / ((σ : ℂ) + (v : ℂ) * Complex.I)‖ ≤
          ∫ σ : ℝ in c..R, y ^ σ / T := by
        refine intervalIntegral.norm_integral_le_of_norm_le (le_of_lt hR) ?_ ?_
        · filter_upwards with σ _
          rw [norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hy0]
          have hre : ((σ : ℂ) + (v : ℂ) * Complex.I).re = σ := by simp
          have him : T ≤ ‖(σ : ℂ) + (v : ℂ) * Complex.I‖ := by
            rw [← hv]; simpa using Complex.abs_im_le_norm ((σ : ℂ) + (v : ℂ) * Complex.I)
          rw [hre]
          exact div_le_div_of_nonneg_left (le_of_lt (Real.rpow_pos_of_pos hy0 σ)) hT him
        · exact ((continuous_const.rpow continuous_id (fun _ => Or.inl (ne_of_gt hy0))).div_const T).intervalIntegrable c R
      have heval : (∫ σ : ℝ in c..R, y ^ σ / T) = (y ^ c - y ^ R) / (T * (-Real.log y)) := by
        let F : ℝ → ℝ := fun σ => y ^ σ / (T * Real.log y)
        have hderiv : ∀ σ ∈ Set.uIcc c R, HasDerivAt F (y ^ σ / T) σ := by
          intro σ _
          have h1 : HasDerivAt (fun x : ℝ => y ^ x) (Real.log y * y ^ σ) σ := by
            simpa using (hasDerivAt_id σ).const_rpow hy0
          convert h1.div_const (T * Real.log y) using 1
          field_simp [ne_of_gt hT, ne_of_lt hlog_neg]
        have hcont : ContinuousOn (fun σ : ℝ => y ^ σ / T) (Set.uIcc c R) :=
          ((continuous_const.rpow continuous_id (fun _ => Or.inl (ne_of_gt hy0))).div_const T).continuousOn
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
        dsimp [F]
        field_simp [ne_of_gt hT, ne_of_lt hlog_neg]; ring
      have hdrop : (y ^ c - y ^ R) / (T * (-Real.log y)) ≤ y ^ c / (T * (-Real.log y)) :=
        div_le_div_of_nonneg_right (by linarith [Real.rpow_pos_of_pos hy0 R]) (by positivity)
      exact le_trans hbound_int (by rw [heval]; exact hdrop)
    have hvert_R : ‖I_R‖ ≤ 2 * T * (y ^ R / R) := by
      have hR_pos : 0 < R := lt_trans hc hR
      have hle := intervalIntegral.norm_integral_le_of_norm_le_const (C := y ^ R / R)
        (f := fun t : ℝ => (y : ℂ) ^ ((R : ℂ) + (t : ℂ) * Complex.I) / ((R : ℂ) + (t : ℂ) * Complex.I))
        (a := -T) (b := T) fun t _ => by
          rw [norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hy0]
          have hre : ((R : ℂ) + (t : ℂ) * Complex.I).re = R := by simp
          have hre_le : R ≤ ‖(R : ℂ) + (t : ℂ) * Complex.I‖ := by
            simpa [hre] using Complex.re_le_norm ((R : ℂ) + (t : ℂ) * Complex.I)
          rw [hre]
          exact div_le_div_of_nonneg_left (le_of_lt (Real.rpow_pos_of_pos hy0 R)) hR_pos hre_le
      calc ‖I_R‖ ≤ y ^ R / R * |T - (-T)| := hle
        _ = 2 * T * (y ^ R / R) := by rw [sub_neg_eq_add, abs_of_pos (by linarith)]; ring
    have h1 : ‖I_bot‖ ≤ y ^ c / (T * (-Real.log y)) := hhoriz (-T) (by rw [abs_neg, abs_of_pos hT])
    have h2 : ‖I_top‖ ≤ y ^ c / (T * (-Real.log y)) := hhoriz T (abs_of_pos hT)
    have hnorm_lhs : ‖I_c‖ = ‖Complex.I • I_c‖ := by
      rw [smul_eq_mul, norm_mul, Complex.norm_I, one_mul]
    calc ‖I_c‖ = ‖(I_bot - I_top) + Complex.I • I_R‖ := by rw [hnorm_lhs, hrearr]
      _ ≤ ‖I_bot - I_top‖ + ‖Complex.I • I_R‖ := norm_add_le _ _
      _ ≤ (‖I_bot‖ + ‖I_top‖) + ‖I_R‖ := by
          rw [smul_eq_mul, norm_mul, Complex.norm_I, one_mul]
          linarith [norm_sub_le I_bot I_top]
      _ ≤ 2 * y ^ c / (T * (-Real.log y)) + 2 * T * (y ^ R / R) := by
          have h2eq : y ^ c / (T * (-Real.log y)) + y ^ c / (T * (-Real.log y)) = 2 * y ^ c / (T * (-Real.log y)) := by ring
          linarith [h1, h2, hvert_R, h2eq]
  have htend : Tendsto (fun R : ℝ => 2 * y ^ c / (T * (-Real.log y)) + 2 * T * (y ^ R / R))
      atTop (𝓝 (2 * y ^ c / (T * (-Real.log y)))) := by
    have hyR : Tendsto (fun R : ℝ => y ^ R) atTop (𝓝 0) := by
      have hfun : (fun R : ℝ => y ^ R) = fun R => Real.exp (R * Real.log y) := by
        funext R; rw [Real.rpow_def_of_pos hy0, mul_comm]
      rw [hfun]
      exact Real.tendsto_exp_atBot.comp (Tendsto.atTop_mul_const_of_neg hlog_neg tendsto_id)
    have hinv : Tendsto (fun R : ℝ => R⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
    have hdiv : Tendsto (fun R : ℝ => y ^ R / R) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using hyR.mul hinv
    simpa using tendsto_const_nhds.add (hdiv.const_mul (2 * T))
  have hmain : ‖∫ t : ℝ in (-T)..T,
        (y : ℂ) ^ ((c : ℂ) + (t : ℂ) * Complex.I) / ((c : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      2 * y ^ c / (T * (-Real.log y)) :=
    ge_of_tendsto htend (by filter_upwards [eventually_gt_atTop c] with R hR; exact hR_bound R hR)
  rw [norm_mul, norm_div, norm_one, show (2 * Real.pi : ℂ) = (((2 * Real.pi : ℝ) : ℂ)) by push_cast; rfl,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi), habs_log]
  calc 1 / (2 * Real.pi) * ‖∫ t : ℝ in (-T)..T,
        (y : ℂ) ^ ((c : ℂ) + (t : ℂ) * Complex.I) / ((c : ℂ) + (t : ℂ) * Complex.I)‖
      ≤ 1 / (2 * Real.pi) * (2 * y ^ c / (T * (-Real.log y))) :=
        mul_le_mul_of_nonneg_left hmain (by positivity)
    _ = y ^ c / (Real.pi * T * (-Real.log y)) := by field_simp [ne_of_gt Real.pi_pos, ne_of_gt hT, ne_of_gt hlog_pos]

/-- **TRUNCATED PERRON KERNEL LEMMA (`1 < y`)**:
    For `1 < y`, `c > 0`, `T > 0`:
      `‖(1 / (2π)) * ∫ t in -T..T, (y : ℂ) ^ (c + t * I) / (c + t * I) - 1‖ ≤ y ^ c / (π * T * log y)`. -/
theorem perron_vertical_integral_gt_one {y c T : ℝ} (hy1 : 1 < y)
    (hc : 0 < c) (hT : 0 < T) :
    ‖(1 / (2 * Real.pi : ℂ)) * (∫ t : ℝ in (-T)..T,
        (y : ℂ) ^ ((c : ℂ) + (t : ℂ) * Complex.I) / ((c : ℂ) + (t : ℂ) * Complex.I)) - 1‖ ≤
      y ^ c / (Real.pi * T * Real.log y) := by
  have hy0 : 0 < y := lt_trans zero_lt_one hy1
  have hlog_pos : 0 < Real.log y := Real.log_pos hy1
  have hy_ne : (y : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hy0
  -- Entire function g = dslope (fun s => y^s) 0
  let g : ℂ → ℂ := dslope (fun s : ℂ => (y : ℂ) ^ s) 0
  have hg_diff : Differentiable ℂ g := by
    have hpow_diff : Differentiable ℂ (fun s : ℂ => (y : ℂ) ^ s) :=
      fun s => differentiableAt_id.const_cpow (Or.inl hy_ne)
    rw [← differentiableOn_univ]
    exact (Complex.differentiableOn_dslope (s := Set.univ) Filter.univ_mem).mpr hpow_diff.differentiableOn
  have hg_add : ∀ s : ℂ, s ≠ 0 → g s + s⁻¹ = (y : ℂ) ^ s / s := by
    intro s hs
    have hds : g s = ((y : ℂ) ^ s - 1) / s := by
      simp [g, dslope_of_ne _ hs, slope_def_field]
    rw [hds]; field_simp [hs]; ring
  have hR_bound : ∀ R : ℝ, 0 < R →
      ‖(∫ t : ℝ in (-T)..T, (y : ℂ) ^ ((c : ℂ) + (t : ℂ) * Complex.I) / ((c : ℂ) + (t : ℂ) * Complex.I)) -
          2 * Real.pi‖ ≤
        2 * y ^ c / (T * Real.log y) + 2 * T * (y ^ (-R) / R) := by
    intro R hR
    let z : ℂ := ((-R : ℝ) : ℂ) + ((-T : ℝ) : ℂ) * Complex.I
    let w : ℂ := (c : ℂ) + (T : ℂ) * Complex.I
    have hz_re : z.re = -R := by simp [z]
    have hz_im : z.im = -T := by simp [z]
    have hw_re : w.re = c := by simp [w]
    have hw_im : w.im = T := by simp [w]
    have hcauchy_g := Complex.integral_boundary_rect_eq_zero_of_differentiableOn g z w hg_diff.differentiableOn
    rw [hz_re, hw_re, hz_im, hw_im] at hcauchy_g
    have hres := integral_boundary_rect_inv_sub_eq_two_pi_I (x₀ := -R) (x₁ := c) (y₀ := -T) (y₁ := T)
      (a := (0 : ℂ)) (by simp; linarith) (by simp; linarith) (by simp; linarith) (by simp; linarith)
    simp only [sub_zero] at hres
    have hedge_x : ∀ (v : ℝ), v ≠ 0 →
        (∫ σ : ℝ in (-R)..c, g ((σ : ℂ) + (v : ℂ) * Complex.I)) +
        (∫ σ : ℝ in (-R)..c, ((σ : ℂ) + (v : ℂ) * Complex.I)⁻¹) =
        ∫ σ : ℝ in (-R)..c, (y : ℂ) ^ ((σ : ℂ) + (v : ℂ) * Complex.I) / ((σ : ℂ) + (v : ℂ) * Complex.I) := by
      intro v hv
      have hne : ∀ σ : ℝ, (σ : ℂ) + (v : ℂ) * Complex.I ≠ 0 := fun σ h0 => by
        have him := congrArg Complex.im h0; simp at him; exact hv him
      have hi1 : IntervalIntegrable (fun σ : ℝ => g ((σ : ℂ) + (v : ℂ) * Complex.I)) volume (-R) c :=
        (hg_diff.continuous.comp (by fun_prop)).intervalIntegrable _ _
      have hi2 : IntervalIntegrable (fun σ : ℝ => ((σ : ℂ) + (v : ℂ) * Complex.I)⁻¹) volume (-R) c :=
        (Continuous.inv₀ (by fun_prop) hne).intervalIntegrable _ _
      rw [← intervalIntegral.integral_add hi1 hi2]
      exact intervalIntegral.integral_congr fun σ _ => hg_add _ (hne σ)
    have hedge_y : ∀ (u : ℝ), u ≠ 0 →
        (∫ t : ℝ in (-T)..T, g ((u : ℂ) + (t : ℂ) * Complex.I)) +
        (∫ t : ℝ in (-T)..T, ((u : ℂ) + (t : ℂ) * Complex.I)⁻¹) =
        ∫ t : ℝ in (-T)..T, (y : ℂ) ^ ((u : ℂ) + (t : ℂ) * Complex.I) / ((u : ℂ) + (t : ℂ) * Complex.I) := by
      intro u hu
      have hne : ∀ t : ℝ, (u : ℂ) + (t : ℂ) * Complex.I ≠ 0 := fun t h0 => by
        have hre := congrArg Complex.re h0; simp at hre; exact hu hre
      have hi1 : IntervalIntegrable (fun t : ℝ => g ((u : ℂ) + (t : ℂ) * Complex.I)) volume (-T) T :=
        (hg_diff.continuous.comp (by fun_prop)).intervalIntegrable _ _
      have hi2 : IntervalIntegrable (fun t : ℝ => ((u : ℂ) + (t : ℂ) * Complex.I)⁻¹) volume (-T) T :=
        (Continuous.inv₀ (by fun_prop) hne).intervalIntegrable _ _
      rw [← intervalIntegral.integral_add hi1 hi2]
      exact intervalIntegral.integral_congr fun t _ => hg_add _ (hne t)
    let I_bot := ∫ σ : ℝ in (-R)..c, (y : ℂ) ^ ((σ : ℂ) + ((-T : ℝ) : ℂ) * Complex.I) / ((σ : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)
    let I_top := ∫ σ : ℝ in (-R)..c, (y : ℂ) ^ ((σ : ℂ) + (T : ℂ) * Complex.I) / ((σ : ℂ) + (T : ℂ) * Complex.I)
    let I_c := ∫ t : ℝ in (-T)..T, (y : ℂ) ^ ((c : ℂ) + (t : ℂ) * Complex.I) / ((c : ℂ) + (t : ℂ) * Complex.I)
    let I_R := ∫ t : ℝ in (-T)..T, (y : ℂ) ^ (((-R : ℝ) : ℂ) + (t : ℂ) * Complex.I) / (((-R : ℝ) : ℂ) + (t : ℂ) * Complex.I)
    have hrect : ((I_bot - I_top) + Complex.I • I_c) - Complex.I • I_R = 2 * Real.pi * Complex.I := by
      dsimp only [I_bot, I_top, I_c, I_R]
      rw [← hedge_x (-T) (neg_ne_zero.mpr (ne_of_gt hT)), ← hedge_x T (ne_of_gt hT),
          ← hedge_y c (ne_of_gt hc), ← hedge_y (-R) (neg_ne_zero.mpr (ne_of_gt hR))]
      simp only [smul_add]
      have hsum := congrArg₂ (· + ·) hcauchy_g hres
      rw [zero_add] at hsum
      rw [← hsum]; ring
    have hrearr : Complex.I * (I_c - 2 * Real.pi) = Complex.I • I_R + I_top - I_bot := by
      simp only [smul_eq_mul] at hrect ⊢
      linear_combination hrect
    have hhoriz : ∀ (v : ℝ), |v| = T →
        ‖∫ σ : ℝ in (-R)..c, (y : ℂ) ^ ((σ : ℂ) + (v : ℂ) * Complex.I) / ((σ : ℂ) + (v : ℂ) * Complex.I)‖ ≤
          y ^ c / (T * Real.log y) := by
      intro v hv
      have hbound_int : ‖∫ σ : ℝ in (-R)..c,
            (y : ℂ) ^ ((σ : ℂ) + (v : ℂ) * Complex.I) / ((σ : ℂ) + (v : ℂ) * Complex.I)‖ ≤
          ∫ σ : ℝ in (-R)..c, y ^ σ / T := by
        refine intervalIntegral.norm_integral_le_of_norm_le (by linarith) ?_ ?_
        · filter_upwards with σ _
          rw [norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hy0]
          have hre : ((σ : ℂ) + (v : ℂ) * Complex.I).re = σ := by simp
          have him : T ≤ ‖(σ : ℂ) + (v : ℂ) * Complex.I‖ := by
            rw [← hv]; simpa using Complex.abs_im_le_norm ((σ : ℂ) + (v : ℂ) * Complex.I)
          rw [hre]
          exact div_le_div_of_nonneg_left (le_of_lt (Real.rpow_pos_of_pos hy0 σ)) hT him
        · exact ((continuous_const.rpow continuous_id (fun _ => Or.inl (ne_of_gt hy0))).div_const T).intervalIntegrable (-R) c
      have heval : (∫ σ : ℝ in (-R)..c, y ^ σ / T) = (y ^ c - y ^ (-R)) / (T * Real.log y) := by
        let F : ℝ → ℝ := fun σ => y ^ σ / (T * Real.log y)
        have hderiv : ∀ σ ∈ Set.uIcc (-R) c, HasDerivAt F (y ^ σ / T) σ := by
          intro σ _
          have h1 : HasDerivAt (fun x : ℝ => y ^ x) (Real.log y * y ^ σ) σ := by
            simpa using (hasDerivAt_id σ).const_rpow hy0
          convert h1.div_const (T * Real.log y) using 1
          field_simp [ne_of_gt hT, ne_of_gt hlog_pos]
        have hcont : ContinuousOn (fun σ : ℝ => y ^ σ / T) (Set.uIcc (-R) c) :=
          ((continuous_const.rpow continuous_id (fun _ => Or.inl (ne_of_gt hy0))).div_const T).continuousOn
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
        dsimp [F]; ring
      have hdrop : (y ^ c - y ^ (-R)) / (T * Real.log y) ≤ y ^ c / (T * Real.log y) :=
        div_le_div_of_nonneg_right (by linarith [Real.rpow_pos_of_pos hy0 (-R)]) (by positivity)
      exact le_trans hbound_int (by rw [heval]; exact hdrop)
    have hvert_R : ‖I_R‖ ≤ 2 * T * (y ^ (-R) / R) := by
      have hle := intervalIntegral.norm_integral_le_of_norm_le_const (C := y ^ (-R) / R)
        (f := fun t : ℝ => (y : ℂ) ^ (((-R : ℝ) : ℂ) + (t : ℂ) * Complex.I) / (((-R : ℝ) : ℂ) + (t : ℂ) * Complex.I))
        (a := -T) (b := T) fun t _ => by
          rw [norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hy0]
          have hre : (((-R : ℝ) : ℂ) + (t : ℂ) * Complex.I).re = -R := by simp
          have hre_le : R ≤ ‖((-R : ℝ) : ℂ) + (t : ℂ) * Complex.I‖ := by
            have := Complex.abs_re_le_norm (((-R : ℝ) : ℂ) + (t : ℂ) * Complex.I)
            rw [hre, abs_neg, abs_of_pos hR] at this; exact this
          rw [hre]
          exact div_le_div_of_nonneg_left (le_of_lt (Real.rpow_pos_of_pos hy0 (-R))) hR hre_le
      calc ‖I_R‖ ≤ y ^ (-R) / R * |T - (-T)| := hle
        _ = 2 * T * (y ^ (-R) / R) := by rw [sub_neg_eq_add, abs_of_pos (by linarith)]; ring
    have h1 : ‖I_bot‖ ≤ y ^ c / (T * Real.log y) := hhoriz (-T) (by rw [abs_neg, abs_of_pos hT])
    have h2 : ‖I_top‖ ≤ y ^ c / (T * Real.log y) := hhoriz T (abs_of_pos hT)
    have hnorm_lhs : ‖I_c - 2 * Real.pi‖ = ‖Complex.I * (I_c - 2 * Real.pi)‖ := by
      rw [norm_mul, Complex.norm_I, one_mul]
    calc ‖I_c - 2 * Real.pi‖ = ‖Complex.I • I_R + I_top - I_bot‖ := by rw [hnorm_lhs, hrearr]
      _ ≤ ‖Complex.I • I_R + I_top‖ + ‖I_bot‖ := norm_sub_le _ _
      _ ≤ (‖Complex.I • I_R‖ + ‖I_top‖) + ‖I_bot‖ := by linarith [norm_add_le (Complex.I • I_R) I_top]
      _ ≤ 2 * y ^ c / (T * Real.log y) + 2 * T * (y ^ (-R) / R) := by
          rw [smul_eq_mul, norm_mul, Complex.norm_I, one_mul]
          have h2eq : y ^ c / (T * Real.log y) + y ^ c / (T * Real.log y) = 2 * y ^ c / (T * Real.log y) := by ring
          linarith [h1, h2, hvert_R, h2eq]
  have htend : Tendsto (fun R : ℝ => 2 * y ^ c / (T * Real.log y) + 2 * T * (y ^ (-R) / R))
      atTop (𝓝 (2 * y ^ c / (T * Real.log y))) := by
    have hyR : Tendsto (fun R : ℝ => y ^ (-R)) atTop (𝓝 0) := by
      have hfun : (fun R : ℝ => y ^ (-R)) = fun R => Real.exp (R * (-Real.log y)) := by
        funext R; rw [Real.rpow_def_of_pos hy0]; congr 1; ring
      rw [hfun]
      exact Real.tendsto_exp_atBot.comp (Tendsto.atTop_mul_const_of_neg (neg_lt_zero.mpr hlog_pos) tendsto_id)
    have hinv : Tendsto (fun R : ℝ => R⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
    have hdiv : Tendsto (fun R : ℝ => y ^ (-R) / R) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using hyR.mul hinv
    simpa using tendsto_const_nhds.add (hdiv.const_mul (2 * T))
  have hmain : ‖(∫ t : ℝ in (-T)..T,
        (y : ℂ) ^ ((c : ℂ) + (t : ℂ) * Complex.I) / ((c : ℂ) + (t : ℂ) * Complex.I)) - 2 * Real.pi‖ ≤
      2 * y ^ c / (T * Real.log y) :=
    ge_of_tendsto htend (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR; exact hR_bound R hR)
  have hpi_ne : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt (by positivity : (0 : ℝ) < 2 * Real.pi)
  have hrew : (1 / (2 * Real.pi : ℂ)) * (∫ t : ℝ in (-T)..T,
        (y : ℂ) ^ ((c : ℂ) + (t : ℂ) * Complex.I) / ((c : ℂ) + (t : ℂ) * Complex.I)) - 1 =
      (1 / (2 * Real.pi : ℂ)) * ((∫ t : ℝ in (-T)..T,
        (y : ℂ) ^ ((c : ℂ) + (t : ℂ) * Complex.I) / ((c : ℂ) + (t : ℂ) * Complex.I)) - 2 * Real.pi) := by
    rw [mul_sub, one_div, inv_mul_cancel₀ hpi_ne]
  rw [hrew, norm_mul, norm_div, norm_one, show (2 * Real.pi : ℂ) = (((2 * Real.pi : ℝ) : ℂ)) by push_cast; rfl,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
  push_cast
  calc 1 / (2 * Real.pi) * ‖(∫ t : ℝ in (-T)..T,
        (y : ℂ) ^ ((c : ℂ) + (t : ℂ) * Complex.I) / ((c : ℂ) + (t : ℂ) * Complex.I)) - 2 * Real.pi‖
      ≤ 1 / (2 * Real.pi) * (2 * y ^ c / (T * Real.log y)) :=
        mul_le_mul_of_nonneg_left hmain (by positivity)
    _ = y ^ c / (Real.pi * T * Real.log y) := by field_simp [ne_of_gt Real.pi_pos, ne_of_gt hT, ne_of_gt hlog_pos]

private lemma ofReal_div_cpow {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (s : ℂ) :
    ((x / y : ℝ) : ℂ) ^ s = (x : ℂ) ^ s / (y : ℂ) ^ s := by
  have hx_ne : (x : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hx
  have hy_ne : (y : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hy
  have hxy_pos : 0 < x / y := div_pos hx hy
  have hxy_ne : ((x / y : ℝ) : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hxy_pos
  rw [Complex.cpow_def_of_ne_zero hxy_ne, Complex.cpow_def_of_ne_zero hx_ne,
      Complex.cpow_def_of_ne_zero hy_ne, ← Complex.exp_sub]
  congr 1
  rw [← Complex.ofReal_log (le_of_lt hxy_pos), ← Complex.ofReal_log (le_of_lt hx),
      ← Complex.ofReal_log (le_of_lt hy), Real.log_div (ne_of_gt hx) (ne_of_gt hy)]
  push_cast; ring

/-- **TRUNCATED PERRON FORMULA FOR CHEBYSHEV'S `ψ(x)`**:
    For any `M ≥ 1`, `x = M + 1/2`, `c > 1`, and `T > 0`, the truncated vertical Mellin integral
    `(1 / (2π)) * ∫ t in -T..T, (-ζ'(c + it) / ζ(c + it)) * x^(c + it) / (c + it) dt`
    approximates `ψ(M) = ∑_{n=1}^M Λ(n)` with explicit Perron error bound
    `≤ ∑' n : ℕ, if n = 0 then 0 else Λ(n) * (x / n)^c / (π * T * |log (x / n)|)`. -/
theorem perron_chebyshevPsi_truncation_bound {M : ℕ} (hM : 1 ≤ M) {c T : ℝ}
    (hc : 1 < c) (hT : 0 < T) :
    let x : ℝ := (M : ℝ) + 1 / 2
    ‖(1 / (2 * Real.pi : ℂ)) * (∫ t : ℝ in (-T)..T,
        (-deriv riemannZeta ((c : ℂ) + (t : ℂ) * Complex.I) /
          riemannZeta ((c : ℂ) + (t : ℂ) * Complex.I)) *
          (x : ℂ) ^ ((c : ℂ) + (t : ℂ) * Complex.I) / ((c : ℂ) + (t : ℂ) * Complex.I)) -
      ((∑ n ∈ Finset.Icc 1 M, ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)‖ ≤
      ∑' n : ℕ, if n = 0 then (0 : ℝ) else
        ArithmeticFunction.vonMangoldt n * (x / (n : ℝ)) ^ c /
          (Real.pi * T * |Real.log (x / (n : ℝ))|) := by
  intro x
  have hc0 : 0 < c := lt_trans zero_lt_one hc
  have hx_pos : 0 < x := by dsimp [x]; positivity
  have hsum_L : LSeriesSummable (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) (c : ℂ) :=
    ArithmeticFunction.LSeriesSummable_vonMangoldt (by simpa using hc)
  have hsum_real : Summable (fun n : ℕ => if n = 0 then (0 : ℝ) else
      ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ c) := by
    have hnorm := hsum_L.norm
    refine hnorm.congr fun n => ?_
    by_cases hn : n = 0
    · simp [LSeries.term, hn]
    · simp only [LSeries.term, hn, ↓reduceIte, norm_div, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
        Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn), Complex.ofReal_re]
  -- Define termwise integrand g n t
  let g : ℕ → ℝ → ℂ := fun n t =>
    if n = 0 then 0
    else ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
      ((x / (n : ℝ) : ℝ) : ℂ) ^ ((c : ℂ) + (t : ℂ) * Complex.I) /
      ((c : ℂ) + (t : ℂ) * Complex.I)
  have hs_ne : ∀ t : ℝ, (c : ℂ) + (t : ℂ) * Complex.I ≠ 0 := by
    intro t h0; have hre := congrArg Complex.re h0; simp at hre; linarith
  have hpoint_eq : ∀ t : ℝ,
      (-deriv riemannZeta ((c : ℂ) + (t : ℂ) * Complex.I) /
        riemannZeta ((c : ℂ) + (t : ℂ) * Complex.I)) *
        (x : ℂ) ^ ((c : ℂ) + (t : ℂ) * Complex.I) / ((c : ℂ) + (t : ℂ) * Complex.I) =
      ∑' n : ℕ, g n t := by
    intro t
    let s : ℂ := (c : ℂ) + (t : ℂ) * Complex.I
    have hL := ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div (s := s) (by simp [s, hc])
    have hLeq : -deriv riemannZeta s / riemannZeta s =
        ∑' n : ℕ, LSeries.term (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) s n := hL.symm
    change (-deriv riemannZeta s / riemannZeta s) * (x : ℂ) ^ s / s = ∑' n : ℕ, g n t
    rw [hLeq, mul_div_assoc, ← tsum_mul_right]
    congr 1; funext n
    by_cases hn : n = 0
    · simp [g, LSeries.term, hn]
    · simp only [g, LSeries.term, hn, ↓reduceIte]
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      rw [ofReal_div_cpow hx_pos hn_pos s]
      have hpow_ne : (n : ℂ) ^ s ≠ 0 := by
        rw [Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr hn)]
        exact Complex.exp_ne_zero _
      have hs_ne' : s ≠ 0 := hs_ne t
      have hn_cast : (((n : ℝ) : ℂ)) = (n : ℂ) := by push_cast; rfl
      rw [hn_cast]
      change ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) / (n : ℂ) ^ s * ((x : ℂ) ^ s / s) =
        ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * ((x : ℂ) ^ s / (n : ℂ) ^ s) / s
      field_simp [hpow_ne, hs_ne']
  -- Term-by-term integration on Set.Ioc (-T) T
  have hg_meas : ∀ n : ℕ, AEStronglyMeasurable (g n) (volume.restrict (Set.Ioc (-T) T)) := by
    intro n
    by_cases hn : n = 0
    · simp only [g, hn, ↓reduceIte]; exact aestronglyMeasurable_const
    · simp only [g, hn, ↓reduceIte]
      have hxy_ne : ((x / (n : ℝ) : ℝ) : ℂ) ≠ 0 := by
        have : 0 < x / (n : ℝ) := div_pos hx_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))
        exact_mod_cast ne_of_gt this
      have hc1 : Continuous (fun t : ℝ => ((x / (n : ℝ) : ℝ) : ℂ) ^ ((c : ℂ) + (t : ℂ) * Complex.I)) := by
        have hfun : (fun t : ℝ => ((x / (n : ℝ) : ℝ) : ℂ) ^ ((c : ℂ) + (t : ℂ) * Complex.I)) =
            fun t : ℝ => Complex.exp (Complex.log ((x / (n : ℝ) : ℝ) : ℂ) * ((c : ℂ) + (t : ℂ) * Complex.I)) := by
          funext t; exact Complex.cpow_def_of_ne_zero hxy_ne _
        rw [hfun]; fun_prop
      have hc2 : Continuous (fun t : ℝ => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
          ((x / (n : ℝ) : ℝ) : ℂ) ^ ((c : ℂ) + (t : ℂ) * Complex.I) / ((c : ℂ) + (t : ℂ) * Complex.I)) :=
        (continuous_const.mul hc1).div (by fun_prop) hs_ne
      exact hc2.aestronglyMeasurable
  have hg_norm_le : ∀ (n : ℕ) (t : ℝ), ‖g n t‖ ≤
      (x ^ c / c) * (if n = 0 then (0 : ℝ) else ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ c) := by
    intro n t
    by_cases hn : n = 0
    · simp [g, hn]
    · simp only [g, hn, ↓reduceIte, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      have hxy_pos : 0 < x / (n : ℝ) := div_pos hx_pos hn_pos
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hxy_pos]
      have hre : ((c : ℂ) + (t : ℂ) * Complex.I).re = c := by simp
      have hc_le : c ≤ ‖(c : ℂ) + (t : ℂ) * Complex.I‖ := by
        simpa [hre] using Complex.re_le_norm ((c : ℂ) + (t : ℂ) * Complex.I)
      rw [hre, Real.div_rpow (le_of_lt hx_pos) (le_of_lt hn_pos)]
      calc ArithmeticFunction.vonMangoldt n * (x ^ c / (n : ℝ) ^ c) / ‖(c : ℂ) + (t : ℂ) * Complex.I‖
          ≤ ArithmeticFunction.vonMangoldt n * (x ^ c / (n : ℝ) ^ c) / c :=
            div_le_div_of_nonneg_left (by positivity) hc0 hc_le
        _ = x ^ c / c * (ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ c) := by ring
  have hlintegral_ne_top : (∑' n : ℕ, ∫⁻ t : ℝ in Set.Ioc (-T) T, ‖g n t‖ₑ) ≠ ⊤ := by
    let C₀ : ℝ := 2 * T * (x ^ c / c)
    have hC₀_nn : 0 ≤ C₀ := by positivity
    have hvol : volume (Set.Ioc (-T) T) = ENNReal.ofReal (2 * T) := by
      rw [Real.volume_Ioc]; congr 1; ring
    have hstep : ∀ n : ℕ, (∫⁻ t : ℝ in Set.Ioc (-T) T, ‖g n t‖ₑ) ≤
        ENNReal.ofReal (C₀ * (if n = 0 then (0 : ℝ) else ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ c)) := by
      intro n
      have hterm_nn : 0 ≤ (x ^ c / c) * (if n = 0 then (0 : ℝ) else ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ c) := by
        split_ifs <;> positivity
      calc ∫⁻ t : ℝ in Set.Ioc (-T) T, ‖g n t‖ₑ
          ≤ ∫⁻ _t : ℝ in Set.Ioc (-T) T,
              ENNReal.ofReal ((x ^ c / c) * (if n = 0 then (0 : ℝ) else ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ c)) := by
            refine lintegral_mono fun t => ?_
            rw [← ofReal_norm]
            exact ENNReal.ofReal_le_ofReal (hg_norm_le n t)
        _ = ENNReal.ofReal ((x ^ c / c) * (if n = 0 then (0 : ℝ) else ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ c)) *
              volume (Set.Ioc (-T) T) := by
            rw [setLIntegral_const]
        _ = ENNReal.ofReal (C₀ * (if n = 0 then (0 : ℝ) else ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ c)) := by
            rw [hvol, ← ENNReal.ofReal_mul hterm_nn]
            congr 1; dsimp [C₀]; ring
    have hsum_bound : Summable (fun n : ℕ =>
        C₀ * (if n = 0 then (0 : ℝ) else ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ c)) :=
      hsum_real.mul_left C₀
    have hle : (∑' n : ℕ, ∫⁻ t : ℝ in Set.Ioc (-T) T, ‖g n t‖ₑ) ≤
        ENNReal.ofReal (∑' n : ℕ, C₀ * (if n = 0 then (0 : ℝ) else ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ c)) := by
      calc ∑' n : ℕ, ∫⁻ t : ℝ in Set.Ioc (-T) T, ‖g n t‖ₑ
          ≤ ∑' n : ℕ, ENNReal.ofReal (C₀ * (if n = 0 then (0 : ℝ) else ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ c)) :=
            Summable.tsum_le_tsum hstep CompleteLattice.summable CompleteLattice.summable
        _ = ENNReal.ofReal (∑' n : ℕ, C₀ * (if n = 0 then (0 : ℝ) else ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ c)) :=
            (ENNReal.ofReal_tsum_of_nonneg (fun n => by split_ifs <;> positivity) hsum_bound).symm
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle
  have hint_tsum : (∫ t : ℝ in (-T)..T,
        (-deriv riemannZeta ((c : ℂ) + (t : ℂ) * Complex.I) /
          riemannZeta ((c : ℂ) + (t : ℂ) * Complex.I)) *
          (x : ℂ) ^ ((c : ℂ) + (t : ℂ) * Complex.I) / ((c : ℂ) + (t : ℂ) * Complex.I)) =
      ∑' n : ℕ, ∫ t : ℝ in (-T)..T, g n t := by
    simp_rw [intervalIntegral.integral_of_le (by linarith : -T ≤ T)]
    have hcongr : (∫ t : ℝ in Set.Ioc (-T) T,
          (-deriv riemannZeta ((c : ℂ) + (t : ℂ) * Complex.I) /
            riemannZeta ((c : ℂ) + (t : ℂ) * Complex.I)) *
            (x : ℂ) ^ ((c : ℂ) + (t : ℂ) * Complex.I) / ((c : ℂ) + (t : ℂ) * Complex.I)) =
        ∫ t : ℝ in Set.Ioc (-T) T, ∑' n : ℕ, g n t :=
      setIntegral_congr_fun measurableSet_Ioc fun t _ => hpoint_eq t
    rw [hcongr]
    exact MeasureTheory.integral_tsum hg_meas hlintegral_ne_top
  -- Now compare each term with the Perron error bound
  let B : ℕ → ℝ := fun n =>
    if n = 0 then (0 : ℝ)
    else ArithmeticFunction.vonMangoldt n * (x / (n : ℝ)) ^ c /
      (Real.pi * T * |Real.log (x / (n : ℝ))|)
  have hB_summable : Summable B := by
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    let K : ℝ := x ^ c / (Real.pi * T * Real.log 2)
    have hbase : Summable (fun n : ℕ => K * (if n = 0 then (0 : ℝ) else ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ c)) :=
      hsum_real.mul_left K
    refine Summable.of_norm_bounded_eventually_nat hbase ?_
    filter_upwards [eventually_ge_atTop (2 * (M + 1))] with n hn
    have hn_ne : n ≠ 0 := by omega
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hxy_pos : 0 < x / (n : ℝ) := div_pos hx_pos hn_pos
    have hxy_le_half : x / (n : ℝ) ≤ 1 / 2 := by
      rw [div_le_iff₀ hn_pos]
      have hn_ge : (2 * (M + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      push_cast at hn_ge
      dsimp [x]; linarith
    have hlog_le : Real.log (x / (n : ℝ)) ≤ -Real.log 2 := by
      calc Real.log (x / (n : ℝ)) ≤ Real.log (1 / 2 : ℝ) := Real.log_le_log hxy_pos hxy_le_half
        _ = -Real.log 2 := by rw [one_div, Real.log_inv]
    have habs_ge : Real.log 2 ≤ |Real.log (x / (n : ℝ))| := by
      rw [abs_of_neg (by linarith)]; linarith
    simp only [B, hn_ne, ↓reduceIte, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤
        ArithmeticFunction.vonMangoldt n * (x / (n : ℝ)) ^ c / (Real.pi * T * |Real.log (x / (n : ℝ))|))]
    rw [Real.div_rpow (le_of_lt hx_pos) (le_of_lt hn_pos)]
    calc ArithmeticFunction.vonMangoldt n * (x ^ c / (n : ℝ) ^ c) / (Real.pi * T * |Real.log (x / (n : ℝ))|)
        ≤ ArithmeticFunction.vonMangoldt n * (x ^ c / (n : ℝ) ^ c) / (Real.pi * T * Real.log 2) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity)
            (mul_le_mul_of_nonneg_left habs_ge (by positivity))
      _ = K * (ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ c) := by dsimp [K]; ring
  let E : ℕ → ℂ := fun n =>
    (1 / (2 * Real.pi : ℂ)) * (∫ t : ℝ in (-T)..T, g n t) -
      if n ∈ Finset.Icc 1 M then ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) else 0
  have hE_bound : ∀ n : ℕ, ‖E n‖ ≤ B n := by
    intro n
    by_cases hn0 : n = 0
    · simp [E, B, g, hn0]
    · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
      have hxy_pos : 0 < x / (n : ℝ) := div_pos hx_pos hn_pos
      have hint_pull : (∫ t : ℝ in (-T)..T, g n t) =
          ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
            (∫ t : ℝ in (-T)..T,
              ((x / (n : ℝ) : ℝ) : ℂ) ^ ((c : ℂ) + (t : ℂ) * Complex.I) /
                ((c : ℂ) + (t : ℂ) * Complex.I)) := by
        simp only [g, hn0, ↓reduceIte]
        have hfun : (fun t : ℝ => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
              ((x / (n : ℝ) : ℝ) : ℂ) ^ ((c : ℂ) + (t : ℂ) * Complex.I) / ((c : ℂ) + (t : ℂ) * Complex.I)) =
            fun t : ℝ => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
              (((x / (n : ℝ) : ℝ) : ℂ) ^ ((c : ℂ) + (t : ℂ) * Complex.I) / ((c : ℂ) + (t : ℂ) * Complex.I)) := by
          funext t; ring
        rw [hfun, intervalIntegral.integral_const_mul]
      by_cases hmem : n ∈ Finset.Icc 1 M
      · have hn_le : n ≤ M := (Finset.mem_Icc.mp hmem).2
        have hgt1 : 1 < x / (n : ℝ) := by
          rw [one_lt_div hn_pos]
          have : (n : ℝ) ≤ (M : ℝ) := by exact_mod_cast hn_le
          dsimp [x]; linarith
        have hperron := perron_vertical_integral_gt_one hgt1 hc0 hT
        have hE_eq : E n = ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
            ((1 / (2 * Real.pi : ℂ)) * (∫ t : ℝ in (-T)..T,
              ((x / (n : ℝ) : ℝ) : ℂ) ^ ((c : ℂ) + (t : ℂ) * Complex.I) /
                ((c : ℂ) + (t : ℂ) * Complex.I)) - 1) := by
          dsimp only [E]
          rw [ite_eq_left_iff.mpr (fun h => absurd hmem h), hint_pull]; ring
        rw [hE_eq, norm_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
        simp only [B, hn0, ↓reduceIte, abs_of_pos (Real.log_pos hgt1)]
        calc ArithmeticFunction.vonMangoldt n *
              ‖(1 / (2 * Real.pi : ℂ)) * (∫ t : ℝ in (-T)..T,
                ((x / (n : ℝ) : ℝ) : ℂ) ^ ((c : ℂ) + (t : ℂ) * Complex.I) /
                  ((c : ℂ) + (t : ℂ) * Complex.I)) - 1‖
            ≤ ArithmeticFunction.vonMangoldt n *
                ((x / (n : ℝ)) ^ c / (Real.pi * T * Real.log (x / (n : ℝ)))) :=
              mul_le_mul_of_nonneg_left hperron ArithmeticFunction.vonMangoldt_nonneg
          _ = ArithmeticFunction.vonMangoldt n * (x / (n : ℝ)) ^ c /
                (Real.pi * T * Real.log (x / (n : ℝ))) := by ring
      · have hn_gt : M < n := by
          rw [Finset.mem_Icc] at hmem; omega
        have hlt1 : x / (n : ℝ) < 1 := by
          rw [div_lt_one hn_pos]
          have : ((M + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_gt
          push_cast at this
          dsimp [x]; linarith
        have hperron := perron_vertical_integral_lt_one hxy_pos hlt1 hc0 hT
        have hE_eq : E n = ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
            ((1 / (2 * Real.pi : ℂ)) * (∫ t : ℝ in (-T)..T,
              ((x / (n : ℝ) : ℝ) : ℂ) ^ ((c : ℂ) + (t : ℂ) * Complex.I) /
                ((c : ℂ) + (t : ℂ) * Complex.I))) := by
          dsimp only [E]
          rw [ite_eq_right_iff.mpr (fun h => absurd h hmem), sub_zero, hint_pull]; ring
        rw [hE_eq, norm_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
        simp only [B, hn0, ↓reduceIte]
        calc ArithmeticFunction.vonMangoldt n *
              ‖(1 / (2 * Real.pi : ℂ)) * (∫ t : ℝ in (-T)..T,
                ((x / (n : ℝ) : ℝ) : ℂ) ^ ((c : ℂ) + (t : ℂ) * Complex.I) /
                  ((c : ℂ) + (t : ℂ) * Complex.I))‖
            ≤ ArithmeticFunction.vonMangoldt n *
                ((x / (n : ℝ)) ^ c / (Real.pi * T * |Real.log (x / (n : ℝ))|)) :=
              mul_le_mul_of_nonneg_left hperron ArithmeticFunction.vonMangoldt_nonneg
          _ = ArithmeticFunction.vonMangoldt n * (x / (n : ℝ)) ^ c /
                (Real.pi * T * |Real.log (x / (n : ℝ))|) := by ring
  have hE_norm_summ : Summable (fun n : ℕ => ‖E n‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hE_bound hB_summable
  have hpsi_summ : Summable (fun n : ℕ =>
      if n ∈ Finset.Icc 1 M then ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) else 0) :=
    summable_of_ne_finset_zero (s := Finset.Icc 1 M) fun n hn => by simp [hn]
  have hpsi_tsum : ∑' n : ℕ, (if n ∈ Finset.Icc 1 M then ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) else 0) =
      ((∑ n ∈ Finset.Icc 1 M, ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) := by
    rw [tsum_eq_sum (s := Finset.Icc 1 M) fun n hn => by simp [hn]]
    push_cast
    refine Finset.sum_congr rfl fun n hn => by simp [hn]
  have hint_summ : Summable (fun n : ℕ => (1 / (2 * Real.pi : ℂ)) * (∫ t : ℝ in (-T)..T, g n t)) := by
    have h := hE_norm_summ.of_norm.add hpsi_summ
    refine h.congr fun n => ?_
    dsimp only [E]; ring
  have hdiff_eq : (1 / (2 * Real.pi : ℂ)) * (∫ t : ℝ in (-T)..T,
        (-deriv riemannZeta ((c : ℂ) + (t : ℂ) * Complex.I) /
          riemannZeta ((c : ℂ) + (t : ℂ) * Complex.I)) *
          (x : ℂ) ^ ((c : ℂ) + (t : ℂ) * Complex.I) / ((c : ℂ) + (t : ℂ) * Complex.I)) -
      ((∑ n ∈ Finset.Icc 1 M, ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) =
      ∑' n : ℕ, E n := by
    rw [hint_tsum, ← tsum_mul_left, ← hpsi_tsum, ← hint_summ.tsum_sub hpsi_summ]
  rw [hdiff_eq]
  calc ‖∑' n : ℕ, E n‖ ≤ ∑' n : ℕ, ‖E n‖ := norm_tsum_le_tsum_norm hE_norm_summ
    _ ≤ ∑' n : ℕ, B n := Summable.tsum_le_tsum hE_bound hE_norm_summ hB_summable

/-- Helper: `1 / 2 < Real.log 2`. -/
private lemma half_lt_log_two : (1 / 2 : ℝ) < Real.log 2 := by
  rw [lt_log_iff_exp_lt (by norm_num)]
  have h1 : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hsq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by
    rw [sq, ← Real.exp_add]; norm_num
  nlinarith [Real.exp_pos (1 / 2 : ℝ)]

/-- Helper: Cauchy–Schwarz on polynomial multiplication by a geometric window `W_L(X) = ∑_{b=0}^{L-1} X^b`:
    `∑_{k ∈ (P * W_L).support} ‖(P * W_L).coeff k‖² ≤ L² * ∑_{a ∈ P.support} ‖P.coeff a‖²`. -/
private lemma poly_mul_geom_window_l2_le (P : Polynomial ℂ) (L : ℕ) :
    (∑ k ∈ (P * ∑ b ∈ Finset.range L, (Polynomial.X : Polynomial ℂ) ^ b).support,
      ‖(P * ∑ b ∈ Finset.range L, (Polynomial.X : Polynomial ℂ) ^ b).coeff k‖ ^ 2) ≤
      ((L : ℝ) ^ 2) * (∑ a ∈ P.support, ‖P.coeff a‖ ^ 2) := by
  let W : Polynomial ℂ := ∑ b ∈ Finset.range L, Polynomial.X ^ b
  let Q := P * W
  change (∑ k ∈ Q.support, ‖Q.coeff k‖ ^ 2) ≤ _
  have hQ_coeff : ∀ k : ℕ, Q.coeff k =
      ∑ b ∈ Finset.range L, if b ≤ k then P.coeff (k - b) else 0 := by
    intro k
    dsimp only [Q, W]
    rw [Finset.mul_sum]
    have hsum : (∑ b ∈ Finset.range L, P * Polynomial.X ^ b).coeff k =
        ∑ b ∈ Finset.range L, (P * Polynomial.X ^ b).coeff k := by simp
    rw [hsum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Polynomial.coeff_mul_X_pow']
  have hpoint : ∀ k : ℕ, ‖Q.coeff k‖ ^ 2 ≤
      (L : ℝ) * ∑ b ∈ Finset.range L, if b ≤ k then ‖P.coeff (k - b)‖ ^ 2 else 0 := by
    intro k
    rw [hQ_coeff k]
    have h1 : ‖∑ b ∈ Finset.range L, (if b ≤ k then P.coeff (k - b) else 0)‖ ≤
        ∑ b ∈ Finset.range L, ‖if b ≤ k then P.coeff (k - b) else 0‖ := norm_sum_le _ _
    have hsq : ‖∑ b ∈ Finset.range L, (if b ≤ k then P.coeff (k - b) else 0)‖ ^ 2 ≤
        (∑ b ∈ Finset.range L, ‖if b ≤ k then P.coeff (k - b) else 0‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h1 2
    have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.range L)
      (f := fun b => ‖if b ≤ k then P.coeff (k - b) else 0‖)
    simp only [Finset.card_range] at hcs
    have hite : ∀ b ∈ Finset.range L, ‖if b ≤ k then P.coeff (k - b) else 0‖ ^ 2 =
        if b ≤ k then ‖P.coeff (k - b)‖ ^ 2 else 0 := by
      intro b _; split_ifs <;> simp
    rw [Finset.sum_congr rfl hite] at hcs
    exact le_trans hsq hcs
  calc ∑ k ∈ Q.support, ‖Q.coeff k‖ ^ 2
      ≤ ∑ k ∈ Q.support, ((L : ℝ) * ∑ b ∈ Finset.range L, if b ≤ k then ‖P.coeff (k - b)‖ ^ 2 else 0) :=
        Finset.sum_le_sum fun k _ => hpoint k
    _ = (L : ℝ) * ∑ k ∈ Q.support, ∑ b ∈ Finset.range L, if b ≤ k then ‖P.coeff (k - b)‖ ^ 2 else 0 := by
        rw [Finset.mul_sum]
    _ = (L : ℝ) * ∑ b ∈ Finset.range L, ∑ k ∈ Q.support, if b ≤ k then ‖P.coeff (k - b)‖ ^ 2 else 0 := by
        rw [Finset.sum_comm]
    _ ≤ (L : ℝ) * ∑ b ∈ Finset.range L, ∑ a ∈ P.support, ‖P.coeff a‖ ^ 2 := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun b _ => ?_) (Nat.cast_nonneg L)
        rw [← Finset.sum_filter]
        have hinj : Set.InjOn (fun k : ℕ => k - b) (Q.support.filter (fun k => b ≤ k) : Set ℕ) := by
          intro k₁ hk₁ k₂ hk₂ heq
          simp only [Finset.mem_coe, Finset.mem_filter] at hk₁ hk₂
          dsimp only at heq
          omega
        rw [← Finset.sum_image (f := fun a => ‖P.coeff a‖ ^ 2) hinj]
        let A := (Q.support.filter (fun k => b ≤ k)).image (fun k => k - b)
        calc ∑ a ∈ A, ‖P.coeff a‖ ^ 2
            ≤ ∑ a ∈ A ∪ P.support, ‖P.coeff a‖ ^ 2 :=
              Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left fun _ _ _ => sq_nonneg _
          _ = ∑ a ∈ P.support, ‖P.coeff a‖ ^ 2 :=
              (Finset.sum_subset Finset.subset_union_right fun a _ ha => by
                rw [Polynomial.mem_support_iff, not_not] at ha; simp [ha]).symm
    _ = ((L : ℝ) ^ 2) * ∑ a ∈ P.support, ‖P.coeff a‖ ^ 2 := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring

/-- Abstract short-window dyadic sum bound for any `g : ℕ → ℝ` satisfying `g j ≤ 2^j * B`. -/
private lemma short_dyadic_sum_le_of_pointwise (g : ℕ → ℝ) (B : ℝ) (hB : 0 ≤ B)
    (N : ℕ) (hN : 2 ≤ N)
    (hpt : ∀ j ∈ (Finset.range (Nat.log 2 N + 1)).filter
        (fun j => (((2 : ℕ) ^ j : ℕ) : ℝ) ≤ Real.log (N : ℝ)),
      g j ≤ (((2 : ℕ) ^ j : ℕ) : ℝ) * B) :
    (∑ j ∈ (Finset.range (Nat.log 2 N + 1)).filter
        (fun j => (((2 : ℕ) ^ j : ℕ) : ℝ) ≤ Real.log (N : ℝ)), g j) ≤
      (2 * Real.log (N : ℝ)) * B := by
  have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  set S_short := (Finset.range (Nat.log 2 N + 1)).filter
    (fun j => (((2 : ℕ) ^ j : ℕ) : ℝ) ≤ Real.log (N : ℝ))
  have hgeom : ∑ j ∈ S_short, (((2 : ℕ) ^ j : ℕ) : ℝ) ≤ 2 * Real.log (N : ℝ) := by
    by_cases hne : S_short.Nonempty
    · let J := S_short.max' hne
      have hJ_mem : J ∈ S_short := Finset.max'_mem S_short hne
      have hJ_le : (((2 : ℕ) ^ J : ℕ) : ℝ) ≤ Real.log (N : ℝ) := (Finset.mem_filter.mp hJ_mem).2
      have hsub : S_short ⊆ Finset.range (J + 1) := by
        intro j hj
        rw [Finset.mem_range]
        exact Nat.lt_succ_of_le (Finset.le_max' S_short j hj)
      have hsum_range : ∑ j ∈ Finset.range (J + 1), ((2 : ℝ) ^ j) = (2 : ℝ) ^ (J + 1) - 1 := by
        have h := geom_sum_eq (by norm_num : (2 : ℝ) ≠ 1) (J + 1)
        norm_num at h
        exact h
      calc ∑ j ∈ S_short, (((2 : ℕ) ^ j : ℕ) : ℝ)
          ≤ ∑ j ∈ Finset.range (J + 1), (((2 : ℕ) ^ j : ℕ) : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Nat.cast_nonneg _
        _ = ∑ j ∈ Finset.range (J + 1), (2 : ℝ) ^ j := by
            refine Finset.sum_congr rfl fun j _ => by push_cast; rfl
        _ = (2 : ℝ) ^ (J + 1) - 1 := hsum_range
        _ ≤ 2 * (((2 : ℕ) ^ J : ℕ) : ℝ) := by
            rw [pow_succ]; push_cast; linarith
        _ ≤ 2 * Real.log (N : ℝ) := by linarith
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
      linarith
  calc ∑ j ∈ S_short, g j
      ≤ ∑ j ∈ S_short, (((2 : ℕ) ^ j : ℕ) : ℝ) * B := Finset.sum_le_sum hpt
    _ = (∑ j ∈ S_short, (((2 : ℕ) ^ j : ℕ) : ℝ)) * B := by rw [← Finset.sum_mul]
    _ ≤ (2 * Real.log (N : ℝ)) * B := mul_le_mul_of_nonneg_right hgeom hB

private lemma short_dyadic_energy_bound_of_poly (P : Polynomial ℂ) (N : ℕ) (hN : 2 ≤ N) :
    (∑ j ∈ (Finset.range (Nat.log 2 N + 1)).filter
        (fun j => (((2 : ℕ) ^ j : ℕ) : ℝ) ≤ Real.log (N : ℝ)),
      (∑ k ∈ (P * ∑ b ∈ Finset.range ((2 : ℕ) ^ j), Polynomial.X ^ b).support,
        ‖(P * ∑ b ∈ Finset.range ((2 : ℕ) ^ j), Polynomial.X ^ b).coeff k‖ ^ 2) /
      (((2 : ℕ) ^ j : ℕ) : ℝ)) ≤
      (2 * Real.log (N : ℝ)) * (∑ a ∈ P.support, ‖P.coeff a‖ ^ 2) := by
  refine short_dyadic_sum_le_of_pointwise _ _ (Finset.sum_nonneg fun _ _ => sq_nonneg _) N hN fun j _ => ?_
  have hpos : (0 : ℝ) < (((2 : ℕ) ^ j : ℕ) : ℝ) := by positivity
  rw [div_le_iff₀ hpos]
  have hrew : (((2 : ℕ) ^ j : ℕ) : ℝ) * (∑ a ∈ P.support, ‖P.coeff a‖ ^ 2) * (((2 : ℕ) ^ j : ℕ) : ℝ) =
      (((2 : ℕ) ^ j : ℕ) : ℝ) ^ 2 * ∑ a ∈ P.support, ‖P.coeff a‖ ^ 2 := by ring
  rw [hrew]
  exact poly_mul_geom_window_l2_le P ((2 : ℕ) ^ j)

private lemma poly_l2_le_seq (f : ℕ → ℝ) (N : ℕ) :
    let P : Polynomial ℂ := ∑ a ∈ Finset.Icc 1 N, Polynomial.monomial a ((f a : ℝ) : ℂ)
    ∑ a ∈ P.support, ‖P.coeff a‖ ^ 2 ≤ ∑ a ∈ Finset.Icc 1 N, (f a) ^ 2 := by
  intro P
  have hP_coeff : ∀ a : ℕ, P.coeff a = if a ∈ Finset.Icc 1 N then ((f a : ℝ) : ℂ) else 0 := by
    intro a
    dsimp only [P]
    have hsum : (∑ x ∈ Finset.Icc 1 N, Polynomial.monomial x ((f x : ℝ) : ℂ)).coeff a =
        ∑ x ∈ Finset.Icc 1 N, (Polynomial.monomial x ((f x : ℝ) : ℂ)).coeff a := by simp
    rw [hsum]
    simp only [Polynomial.coeff_monomial, Finsupp.single_apply, Finset.sum_ite_eq']
  have hP_supp : P.support ⊆ Finset.Icc 1 N := by
    intro a ha
    rw [Polynomial.mem_support_iff, hP_coeff] at ha
    by_contra hnot
    simp [hnot] at ha
  calc ∑ a ∈ P.support, ‖P.coeff a‖ ^ 2
      ≤ ∑ a ∈ Finset.Icc 1 N, ‖P.coeff a‖ ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hP_supp fun _ _ _ => sq_nonneg _
    _ = ∑ a ∈ Finset.Icc 1 N, (f a) ^ 2 := by
        refine Finset.sum_congr rfl fun a ha => ?_
        rw [hP_coeff a, ite_eq_left_iff.mpr (fun h => absurd ha h), Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- **UNCONDITIONAL SHORT-WINDOW DYADIC ENERGY BOUND (short-scale `2^j ≤ log N`)**:
    For every `N ≥ 2`, letting `P(X) = ∑_{a=1}^N (Λ(a) - 1) X^a` and `W_j(X) = ∑_{b=0}^{2^j - 1} X^b`,
    the sum of normalized window energies `‖P * W_j‖₂² / 2^j` over all dyadic scales `2^j ≤ log N`
    is unconditionally `≤ C * N * (Real.log N) ^ 2`. -/
theorem unconditional_short_dyadic_window_energy_bound :
    let E : ℕ → ℕ → ℝ := fun N j =>
      let P : Polynomial ℂ :=
        ∑ a ∈ Finset.Icc 1 N, Polynomial.monomial a
          (((ArithmeticFunction.vonMangoldt a - (1 : ℝ)) : ℝ) : ℂ)
      let W : Polynomial ℂ := ∑ b ∈ Finset.range ((2 : ℕ) ^ j), Polynomial.X ^ b
      let Q := P * W
      (∑ k ∈ Q.support, ‖Q.coeff k‖ ^ 2) / (((2 : ℕ) ^ j : ℕ) : ℝ)
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 2 ≤ N →
      (∑ j ∈ (Finset.range (Nat.log 2 N + 1)).filter
        (fun j => (((2 : ℕ) ^ j : ℕ) : ℝ) ≤ Real.log (N : ℝ)), E N j) ≤
        C * (N : ℝ) * (Real.log (N : ℝ)) ^ 2 := by
  classical
  dsimp only
  refine ⟨8 * (Real.log 4 + 4) + 8, by positivity, fun N hN => ?_⟩
  have hlog2_half : (1 / 2 : ℝ) < Real.log 2 := half_lt_log_two
  have hlogN_ge : Real.log 2 ≤ Real.log (N : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hN)
  have hlogN_pos : 0 < Real.log (N : ℝ) := lt_of_lt_of_le (by linarith) hlogN_ge
  have hl2 : ∑ a ∈ Finset.Icc 1 N, (ArithmeticFunction.vonMangoldt a - 1) ^ 2 ≤
      (4 * (Real.log 4 + 4) + 4) * (N : ℝ) * Real.log (N : ℝ) := by
    have h2 : ∑ a ∈ Finset.Icc 1 N, (ArithmeticFunction.vonMangoldt a - 1) ^ 2 ≤
        2 * (∑ a ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt a ^ 2) + 2 * (N : ℝ) := by
      have hpt : ∀ a ∈ Finset.Icc 1 N,
          (ArithmeticFunction.vonMangoldt a - 1) ^ 2 ≤ 2 * ArithmeticFunction.vonMangoldt a ^ 2 + 2 := by
        intro a _; nlinarith [sq_nonneg (ArithmeticFunction.vonMangoldt a + 1)]
      calc ∑ a ∈ Finset.Icc 1 N, (ArithmeticFunction.vonMangoldt a - 1) ^ 2
          ≤ ∑ a ∈ Finset.Icc 1 N, (2 * ArithmeticFunction.vonMangoldt a ^ 2 + 2) := Finset.sum_le_sum hpt
        _ = 2 * (∑ a ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt a ^ 2) +
            ∑ _a ∈ Finset.Icc 1 N, (2 : ℝ) := by rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        _ = 2 * (∑ a ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt a ^ 2) + 2 * (N : ℝ) := by
            rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]; ring
    have h3 : ∑ a ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt a ^ 2 ≤
        Real.log (N : ℝ) * ∑ a ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt a := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun a ha => ?_
      have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
      have haN : a ≤ N := (Finset.mem_Icc.mp ha).2
      have hΛ_nn : 0 ≤ ArithmeticFunction.vonMangoldt a := ArithmeticFunction.vonMangoldt_nonneg
      have hΛ_le : ArithmeticFunction.vonMangoldt a ≤ Real.log (N : ℝ) :=
        le_trans ArithmeticFunction.vonMangoldt_le_log
          (Real.log_le_log (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast haN))
      rw [sq]
      exact mul_le_mul_of_nonneg_right hΛ_le hΛ_nn
    have h4 : ∑ a ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt a ≤ (Real.log 4 + 4) * (2 * (N : ℝ)) := by
      have hsub : Finset.Icc 1 N ⊆ Finset.range (N + 1) := by
        intro a ha; rw [Finset.mem_Icc] at ha; rw [Finset.mem_range]; omega
      have hcheb := le_trans
        (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
        (Chebyshev.sum_range_vonMangoldt_le (N + 1))
      refine le_trans hcheb (mul_le_mul_of_nonneg_left ?_ (by positivity))
      push_cast
      have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      linarith
    have h34 : ∑ a ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt a ^ 2 ≤
        2 * (Real.log 4 + 4) * (N : ℝ) * Real.log (N : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_left h4 (le_of_lt hlogN_pos)
      linarith
    have h2N_le : 2 * (N : ℝ) ≤ 4 * (N : ℝ) * Real.log (N : ℝ) := by
      nlinarith [show (0 : ℝ) ≤ (N : ℝ) from Nat.cast_nonneg N]
    linarith
  let P : Polynomial ℂ :=
    ∑ a ∈ Finset.Icc 1 N, Polynomial.monomial a
      (((ArithmeticFunction.vonMangoldt a - (1 : ℝ)) : ℝ) : ℂ)
  have hbase := short_dyadic_energy_bound_of_poly P N hN
  have hpl2 := poly_l2_le_seq (fun a => ArithmeticFunction.vonMangoldt a - 1) N
  dsimp only at hpl2
  calc _ ≤ (2 * Real.log (N : ℝ)) * (∑ a ∈ P.support, ‖P.coeff a‖ ^ 2) := hbase
    _ ≤ (2 * Real.log (N : ℝ)) * (∑ a ∈ Finset.Icc 1 N, (ArithmeticFunction.vonMangoldt a - 1) ^ 2) :=
        mul_le_mul_of_nonneg_left hpl2 (by positivity)
    _ ≤ (2 * Real.log (N : ℝ)) * ((4 * (Real.log 4 + 4) + 4) * (N : ℝ) * Real.log (N : ℝ)) :=
        mul_le_mul_of_nonneg_left hl2 (by positivity)
    _ = (8 * (Real.log 4 + 4) + 8) * (N : ℝ) * (Real.log (N : ℝ)) ^ 2 := by ring

/-- **LANGUASCO–ZACCAGNINI (2012) DYADIC LOG-CUBE CLOSURE**:
    Given the Selberg / Saffari–Vaughan per-window RH bound
    `E(N, j) ≤ C_s * N * (log (2N / 2^j))²` for every long dyadic scale `log N < 2^j ≤ N`,
    summing over all long scales yields `≤ 16 * C_s * N * (log N)³`, and combining with
    `unconditional_short_dyadic_window_energy_bound` yields the full dyadic window energy
    bound `∑_{j=0}^{⌊log₂ N⌋} E(N, j) ≤ C * N * (log N)³`. -/
theorem languasco_zaccagnini_dyadic_log_cube_bound
    (C_s : ℝ) (hC_s : 0 < C_s)
    (hSelberg :
      let E : ℕ → ℕ → ℝ := fun N j =>
        let P : Polynomial ℂ :=
          ∑ a ∈ Finset.Icc 1 N, Polynomial.monomial a
            (((ArithmeticFunction.vonMangoldt a - (1 : ℝ)) : ℝ) : ℂ)
        let W : Polynomial ℂ := ∑ b ∈ Finset.range ((2 : ℕ) ^ j), Polynomial.X ^ b
        let Q := P * W
        (∑ k ∈ Q.support, ‖Q.coeff k‖ ^ 2) / (((2 : ℕ) ^ j : ℕ) : ℝ)
      ∀ N : ℕ, 2 ≤ N →
        ∀ j ∈ (Finset.range (Nat.log 2 N + 1)).filter
          (fun j => Real.log (N : ℝ) < (((2 : ℕ) ^ j : ℕ) : ℝ)),
          E N j ≤ C_s * (N : ℝ) * (Real.log (2 * (N : ℝ) / (((2 : ℕ) ^ j : ℕ) : ℝ))) ^ 2) :
    let E : ℕ → ℕ → ℝ := fun N j =>
      let P : Polynomial ℂ :=
        ∑ a ∈ Finset.Icc 1 N, Polynomial.monomial a
          (((ArithmeticFunction.vonMangoldt a - (1 : ℝ)) : ℝ) : ℂ)
      let W : Polynomial ℂ := ∑ b ∈ Finset.range ((2 : ℕ) ^ j), Polynomial.X ^ b
      let Q := P * W
      (∑ k ∈ Q.support, ‖Q.coeff k‖ ^ 2) / (((2 : ℕ) ^ j : ℕ) : ℝ)
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 2 ≤ N →
      (∑ j ∈ Finset.range (Nat.log 2 N + 1), E N j) ≤
        C * (N : ℝ) * (Real.log (N : ℝ)) ^ 3 := by
  classical
  dsimp only at hSelberg ⊢
  rcases unconditional_short_dyadic_window_energy_bound with ⟨C_short, hC_short, hShort⟩
  refine ⟨16 * C_s + 2 * C_short, by positivity, fun N hN => ?_⟩
  let E : ℕ → ℕ → ℝ := fun N j =>
    let P : Polynomial ℂ :=
      ∑ a ∈ Finset.Icc 1 N, Polynomial.monomial a
        (((ArithmeticFunction.vonMangoldt a - (1 : ℝ)) : ℝ) : ℂ)
    let W : Polynomial ℂ := ∑ b ∈ Finset.range ((2 : ℕ) ^ j), Polynomial.X ^ b
    let Q := P * W
    (∑ k ∈ Q.support, ‖Q.coeff k‖ ^ 2) / (((2 : ℕ) ^ j : ℕ) : ℝ)
  let T := Finset.range (Nat.log 2 N + 1)
  have hlog2_half : (1 / 2 : ℝ) < Real.log 2 := half_lt_log_two
  have hlogN_ge : Real.log 2 ≤ Real.log (N : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hN)
  have hlogN_pos : 0 < Real.log (N : ℝ) := lt_of_lt_of_le (by linarith) hlogN_ge
  have hsplit : ∑ j ∈ T, E N j =
      (∑ j ∈ T.filter (fun j => (((2 : ℕ) ^ j : ℕ) : ℝ) ≤ Real.log (N : ℝ)), E N j) +
      (∑ j ∈ T.filter (fun j => Real.log (N : ℝ) < (((2 : ℕ) ^ j : ℕ) : ℝ)), E N j) := by
    have hnot : (fun j : ℕ => ¬(((2 : ℕ) ^ j : ℕ) : ℝ) ≤ Real.log (N : ℝ)) =
        fun j : ℕ => Real.log (N : ℝ) < (((2 : ℕ) ^ j : ℕ) : ℝ) := by
      funext j; exact propext not_le
    simpa only [hnot] using (Finset.sum_filter_add_sum_filter_not T
      (fun j => (((2 : ℕ) ^ j : ℕ) : ℝ) ≤ Real.log (N : ℝ)) (f := E N)).symm
  have hShort_cube : (∑ j ∈ T.filter (fun j => (((2 : ℕ) ^ j : ℕ) : ℝ) ≤ Real.log (N : ℝ)), E N j) ≤
      2 * C_short * (N : ℝ) * (Real.log (N : ℝ)) ^ 3 := by
    have h1 := hShort N hN
    have h2 : (1 : ℝ) ≤ 2 * Real.log (N : ℝ) := by linarith
    calc _ ≤ C_short * (N : ℝ) * (Real.log (N : ℝ)) ^ 2 := h1
      _ = C_short * (N : ℝ) * (Real.log (N : ℝ)) ^ 2 * 1 := by ring
      _ ≤ C_short * (N : ℝ) * (Real.log (N : ℝ)) ^ 2 * (2 * Real.log (N : ℝ)) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = 2 * C_short * (N : ℝ) * (Real.log (N : ℝ)) ^ 3 := by ring
  have hLong_cube : (∑ j ∈ T.filter (fun j => Real.log (N : ℝ) < (((2 : ℕ) ^ j : ℕ) : ℝ)), E N j) ≤
      16 * C_s * (N : ℝ) * (Real.log (N : ℝ)) ^ 3 := by
    let S_long := T.filter (fun j => Real.log (N : ℝ) < (((2 : ℕ) ^ j : ℕ) : ℝ))
    have hterm : ∀ j ∈ S_long, E N j ≤ 4 * C_s * (N : ℝ) * (Real.log (N : ℝ)) ^ 2 := by
      intro j hj
      have hj_T : j ∈ T := (Finset.mem_filter.mp hj).1
      have hj_le : j ≤ Nat.log 2 N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj_T)
      have hpow_le : (2 : ℕ) ^ j ≤ N :=
        le_trans (Nat.pow_le_pow_right (by norm_num) hj_le) (Nat.pow_log_le_self 2 (by omega))
      have hpow_pos : (0 : ℝ) < (((2 : ℕ) ^ j : ℕ) : ℝ) := by positivity
      have hpow_ge1 : (1 : ℝ) ≤ (((2 : ℕ) ^ j : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_pow j 2 (by norm_num)
      have hratio_ge2 : (2 : ℝ) ≤ 2 * (N : ℝ) / (((2 : ℕ) ^ j : ℕ) : ℝ) := by
        rw [le_div_iff₀ hpow_pos]
        have : (((2 : ℕ) ^ j : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hpow_le
        linarith
      have hratio_le : 2 * (N : ℝ) / (((2 : ℕ) ^ j : ℕ) : ℝ) ≤ 2 * (N : ℝ) :=
        div_le_self (by positivity) hpow_ge1
      have hlog_nn : 0 ≤ Real.log (2 * (N : ℝ) / (((2 : ℕ) ^ j : ℕ) : ℝ)) :=
        Real.log_nonneg (by linarith)
      have hlog_le : Real.log (2 * (N : ℝ) / (((2 : ℕ) ^ j : ℕ) : ℝ)) ≤ 2 * Real.log (N : ℝ) := by
        calc Real.log (2 * (N : ℝ) / (((2 : ℕ) ^ j : ℕ) : ℝ))
            ≤ Real.log (2 * (N : ℝ)) := Real.log_le_log (by linarith) hratio_le
          _ = Real.log 2 + Real.log (N : ℝ) := Real.log_mul (by norm_num) (by positivity)
          _ ≤ 2 * Real.log (N : ℝ) := by linarith
      have hsq : (Real.log (2 * (N : ℝ) / (((2 : ℕ) ^ j : ℕ) : ℝ))) ^ 2 ≤ (2 * Real.log (N : ℝ)) ^ 2 :=
        sq_le_sq' (by linarith) hlog_le
      calc E N j ≤ C_s * (N : ℝ) * (Real.log (2 * (N : ℝ) / (((2 : ℕ) ^ j : ℕ) : ℝ))) ^ 2 :=
            hSelberg N hN j hj
        _ ≤ C_s * (N : ℝ) * (2 * Real.log (N : ℝ)) ^ 2 :=
            mul_le_mul_of_nonneg_left hsq (by positivity)
        _ = 4 * C_s * (N : ℝ) * (Real.log (N : ℝ)) ^ 2 := by ring
    have hcard : (S_long.card : ℝ) ≤ 4 * Real.log (N : ℝ) := by
      have hc1 : S_long.card ≤ Nat.log 2 N + 1 := by
        calc S_long.card ≤ T.card := Finset.card_filter_le _ _
          _ = Nat.log 2 N + 1 := Finset.card_range _
      have hpow_N : ((2 : ℝ) ^ (Nat.log 2 N)) ≤ (N : ℝ) := by
        exact_mod_cast Nat.pow_log_le_self 2 (by omega)
      have hlog_nat : (Nat.log 2 N : ℝ) * Real.log 2 ≤ Real.log (N : ℝ) := by
        have h := Real.log_le_log (by positivity) hpow_N
        rwa [Real.log_pow] at h
      have hnat_le : (Nat.log 2 N : ℝ) ≤ 2 * Real.log (N : ℝ) := by nlinarith
      calc (S_long.card : ℝ) ≤ ((Nat.log 2 N + 1 : ℕ) : ℝ) := by exact_mod_cast hc1
        _ = (Nat.log 2 N : ℝ) + 1 := by push_cast; rfl
        _ ≤ 4 * Real.log (N : ℝ) := by linarith
    calc ∑ j ∈ S_long, E N j
        ≤ ∑ _j ∈ S_long, (4 * C_s * (N : ℝ) * (Real.log (N : ℝ)) ^ 2) := Finset.sum_le_sum hterm
      _ = (S_long.card : ℝ) * (4 * C_s * (N : ℝ) * (Real.log (N : ℝ)) ^ 2) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (4 * Real.log (N : ℝ)) * (4 * C_s * (N : ℝ) * (Real.log (N : ℝ)) ^ 2) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = 16 * C_s * (N : ℝ) * (Real.log (N : ℝ)) ^ 3 := by ring
  rw [hsplit]
  linarith

end Part14

end ZetaZeroDensityFoundation
