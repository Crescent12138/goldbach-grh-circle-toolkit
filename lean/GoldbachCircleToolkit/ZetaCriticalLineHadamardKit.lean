/-
Copyright (c) 2026 waw129420-tech. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

GoldbachCircleToolkit.ZetaCriticalLineHadamardKit: 临界线零点平方倒数级数收敛性、Weierstrass 亏格 1 因子 E₁(z) 及其临界线正则乘积与对数导数部分分式全纯性
-/
import GoldbachCircleToolkit.ZetaZeroDensityKit

open Complex Metric Finset Filter Topology

namespace ZetaZeroDensityFoundation

/-! ### Part 6: Unconditional Convergence of `∑ ‖ρ‖⁻²`, Weierstrass Genus-1 Factor `E₁(z)`,
    and Absolute Convergence of the Hadamard Partial-Fraction Series -/

/-- The subtype of critical-line zero ordinates `γ ≥ 4` of `riemannZeta`. -/
abbrev CriticalLineZeroAboveFour : Type :=
  {γ : ℝ // 4 ≤ γ ∧ riemannZeta ((1 / 2 : ℂ) + Complex.I * (γ : ℂ)) = 0}

/-- Elementary upper bound `Real.log (132 * k) / k^2 ≤ 2 * √132 * k ^ (-3 / 2)` for `k ≥ 1`. -/
private lemma log_132_div_sq_le {k : ℕ} (hk : 1 ≤ k) :
    Real.log (132 * (k : ℝ)) / (k : ℝ) ^ 2 ≤
      2 * Real.sqrt 132 * ((k : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have h132k : 0 < 132 * (k : ℝ) := by positivity
  have hlog_sq : Real.log (132 * (k : ℝ)) ≤ 2 * Real.sqrt (132 * (k : ℝ)) := by
    have h1 : Real.log (Real.sqrt (132 * (k : ℝ))) ≤ Real.sqrt (132 * (k : ℝ)) - 1 :=
      Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr h132k)
    rw [Real.log_sqrt (le_of_lt h132k)] at h1
    linarith
  have hsq_mul : Real.sqrt (132 * (k : ℝ)) = Real.sqrt 132 * Real.sqrt (k : ℝ) :=
    Real.sqrt_mul (by norm_num) (k : ℝ)
  rw [hsq_mul] at hlog_sq
  have hpow : (k : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt (k : ℝ) = (k : ℝ) ^ 2 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hk_pos]
    have hexp : (3 / 2 : ℝ) + 1 / 2 = (2 : ℝ) := by norm_num
    rw [hexp, Real.rpow_two]
  have hk2_pos : 0 < (k : ℝ) ^ 2 := sq_pos_of_pos hk_pos
  have hk32_pos : 0 < (k : ℝ) ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hk_pos _
  calc Real.log (132 * (k : ℝ)) / (k : ℝ) ^ 2
      ≤ (2 * (Real.sqrt 132 * Real.sqrt (k : ℝ))) / (k : ℝ) ^ 2 :=
        div_le_div_of_nonneg_right hlog_sq (le_of_lt hk2_pos)
    _ = 2 * Real.sqrt 132 * ((k : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by
        rw [← hpow]
        have hsq_ne : Real.sqrt (k : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hk_pos)
        field_simp [ne_of_gt hk32_pos, hsq_ne]

/-- Summability of `k ↦ Real.log (132 * (k + 4)) / ((k + 4)^2 * Real.log (31 / 30))`. -/
lemma summable_rvM_inv_sq_majorant :
    Summable (fun k : ℕ =>
      Real.log (132 * ((k + 4 : ℕ) : ℝ)) / (((k + 4 : ℕ) : ℝ) ^ 2 * Real.log (31 / 30))) := by
  have hbase : Summable (fun n : ℕ => ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹) :=
    Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 3 / 2)
  have hshift : Summable (fun k : ℕ => (((k + 4 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹) :=
    hbase.comp_injective (add_left_injective 4)
  have hconst : Summable (fun k : ℕ =>
      (2 * Real.sqrt 132 / Real.log (31 / 30)) * (((k + 4 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹) :=
    hshift.mul_left _
  have hlog31 : 0 < Real.log (31 / 30 : ℝ) := Real.log_pos (by norm_num)
  refine Summable.of_nonneg_of_le (fun k => ?_) (fun k => ?_) hconst
  · apply div_nonneg
    · exact Real.log_nonneg (by have h4 : (4 : ℝ) ≤ ((k + 4 : ℕ) : ℝ) := by exact_mod_cast (by omega : 4 ≤ k + 4)
                                linarith)
    · positivity
  · have hle := log_132_div_sq_le (k := k + 4) (by omega)
    rw [div_mul_eq_div_div]
    have hdiv := div_le_div_of_nonneg_right hle (le_of_lt hlog31)
    linarith [show (2 * Real.sqrt 132 * (((k + 4 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹) / Real.log (31 / 30) =
      (2 * Real.sqrt 132 / Real.log (31 / 30)) * (((k + 4 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹ by ring]

/-- **Unconditional Convergence of `∑ ‖1/2 + i γ‖⁻²` over ALL Critical-Line Zeros `γ ≥ 4`**:
    Direct consequence of our zero-hypothesis `riemann_von_mangoldt_local_unconditional`. -/
theorem summable_criticalLineZeros_inv_norm_sq :
    Summable (fun ρ : CriticalLineZeroAboveFour =>
      (‖(1 / 2 : ℂ) + Complex.I * (ρ.1 : ℂ)‖ ^ 2)⁻¹) := by
  let B : ℝ := ∑' k : ℕ,
    Real.log (132 * ((k + 4 : ℕ) : ℝ)) / (((k + 4 : ℕ) : ℝ) ^ 2 * Real.log (31 / 30))
  have hlog31 : 0 < Real.log (31 / 30 : ℝ) := Real.log_pos (by norm_num)
  refine summable_of_sum_le (c := B) (fun ρ => inv_nonneg.mpr (sq_nonneg _)) fun s => ?_
  -- Find an integer N ≥ 5 strictly above every ρ ∈ s
  let M : ℝ := s.sum (fun ρ => ρ.1)
  have hM_ge : ∀ ρ ∈ s, ρ.1 ≤ M := fun ρ hρ =>
    Finset.single_le_sum (fun a _ => by linarith [a.2.1]) hρ
  let N : ℕ := max 5 (Nat.ceil M + 1)
  have hN5 : 5 ≤ N := le_max_left 5 _
  have hρ_lt_N : ∀ ρ ∈ s, ρ.1 < (N : ℝ) := by
    intro ρ hρ
    have h1 : ρ.1 ≤ M := hM_ge ρ hρ
    have h2 : M ≤ (Nat.ceil M : ℝ) := Nat.le_ceil M
    have h3 : ((Nat.ceil M + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast le_max_right 5 (Nat.ceil M + 1)
    push_cast at h3
    linarith
  -- Map s injectively into criticalLineZerosFinset 4 N
  let S_real : Finset ℝ := s.image Subtype.val
  have hsum_img :
      (∑ ρ ∈ s, (‖(1 / 2 : ℂ) + Complex.I * (ρ.1 : ℂ)‖ ^ 2)⁻¹) ≤
      ∑ γ ∈ S_real, (γ ^ 2)⁻¹ := by
    rw [Finset.sum_image (fun a _ b _ h => Subtype.ext h)]
    refine Finset.sum_le_sum fun ρ _ => ?_
    have hγ_pos : 0 < ρ.1 ^ 2 := sq_pos_of_pos (by linarith [ρ.2.1])
    have hge : ρ.1 ^ 2 ≤ ‖(1 / 2 : ℂ) + Complex.I * (ρ.1 : ℂ)‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [Complex.add_re, Complex.div_ofNat_re, Complex.one_re, Complex.mul_re,
        Complex.I_re, Complex.ofReal_re, Complex.I_im, Complex.ofReal_im, Complex.add_im,
        Complex.div_ofNat_im, Complex.one_im, Complex.mul_im]
      nlinarith
    exact inv_anti₀ hγ_pos hge
  -- Cover S_real by unit intervals [k, k + 1] for k ∈ Ico 4 N
  have hsub_union : S_real ⊆
      (Finset.Ico 4 N).biUnion (fun k => criticalLineZerosFinset (k : ℝ) ((k : ℝ) + 1)) := by
    intro γ hγ
    rcases Finset.mem_image.mp hγ with ⟨ρ, hρ, rfl⟩
    simp only [Finset.mem_biUnion, Finset.mem_Ico, criticalLineZerosFinset,
      Set.Finite.mem_toFinset, criticalLineZerosIn, Set.mem_ofPred_eq]
    let k : ℕ := Nat.floor ρ.1
    have hk4 : 4 ≤ k := Nat.le_floor (by exact_mod_cast ρ.2.1)
    have hkN : k < N := (Nat.floor_lt (by linarith [ρ.2.1])).mpr (hρ_lt_N ρ hρ)
    exact ⟨k, ⟨hk4, hkN⟩, Nat.floor_le (by linarith [ρ.2.1]), le_of_lt (Nat.lt_floor_add_one ρ.1), ρ.2.2⟩
  have hle_union :
      (∑ γ ∈ S_real, (γ ^ 2)⁻¹) ≤
      ∑ k ∈ Finset.Ico 4 N, ∑ γ ∈ criticalLineZerosFinset (k : ℝ) ((k : ℝ) + 1), (γ ^ 2)⁻¹ := by
    calc (∑ γ ∈ S_real, (γ ^ 2)⁻¹)
        ≤ ∑ γ ∈ (Finset.Ico 4 N).biUnion (fun k => criticalLineZerosFinset (k : ℝ) ((k : ℝ) + 1)),
            (γ ^ 2)⁻¹ :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub_union (fun _ _ _ => inv_nonneg.mpr (sq_nonneg _))
      _ ≤ ∑ k ∈ Finset.Ico 4 N, ∑ γ ∈ criticalLineZerosFinset (k : ℝ) ((k : ℝ) + 1), (γ ^ 2)⁻¹ := by
          classical
          have hbi : ∀ (t : Finset ℕ),
              (∑ γ ∈ t.biUnion (fun k => criticalLineZerosFinset (k : ℝ) ((k : ℝ) + 1)), (γ ^ 2)⁻¹) ≤
              ∑ k ∈ t, ∑ γ ∈ criticalLineZerosFinset (k : ℝ) ((k : ℝ) + 1), (γ ^ 2)⁻¹ := by
            intro t
            refine Finset.induction_on t (by simp) ?_
            intro a s ha ih
            rw [Finset.biUnion_insert, Finset.sum_insert ha]
            have hunion := Finset.sum_union_inter
              (s₁ := criticalLineZerosFinset (a : ℝ) ((a : ℝ) + 1))
              (s₂ := s.biUnion (fun k => criticalLineZerosFinset (k : ℝ) ((k : ℝ) + 1)))
              (f := fun γ : ℝ => (γ ^ 2)⁻¹)
            have hinter_nonneg : 0 ≤ ∑ γ ∈
                criticalLineZerosFinset (a : ℝ) ((a : ℝ) + 1) ∩
                s.biUnion (fun k => criticalLineZerosFinset (k : ℝ) ((k : ℝ) + 1)), (γ ^ 2)⁻¹ :=
              Finset.sum_nonneg (fun _ _ => inv_nonneg.mpr (sq_nonneg _))
            linarith
          exact hbi (Finset.Ico 4 N)
  -- Bound each unit interval using riemann_von_mangoldt_local_unconditional
  have hle_units :
      (∑ k ∈ Finset.Ico 4 N, ∑ γ ∈ criticalLineZerosFinset (k : ℝ) ((k : ℝ) + 1), (γ ^ 2)⁻¹) ≤
      ∑ k ∈ Finset.Ico 4 N, Real.log (132 * (k : ℝ)) / ((k : ℝ) ^ 2 * Real.log (31 / 30)) := by
    refine Finset.sum_le_sum fun k hk => ?_
    have hk4 : 4 ≤ k := (Finset.mem_Ico.mp hk).1
    have hk4_r : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk4
    have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
    have hk2_pos : 0 < (k : ℝ) ^ 2 := sq_pos_of_pos hk_pos
    calc (∑ γ ∈ criticalLineZerosFinset (k : ℝ) ((k : ℝ) + 1), (γ ^ 2)⁻¹)
        ≤ ∑ _γ ∈ criticalLineZerosFinset (k : ℝ) ((k : ℝ) + 1), ((k : ℝ) ^ 2)⁻¹ := by
          refine Finset.sum_le_sum fun γ hγ => ?_
          have hmem : (k : ℝ) ≤ γ := by
            simp only [criticalLineZerosFinset, Set.Finite.mem_toFinset, criticalLineZerosIn,
              Set.mem_ofPred_eq] at hγ
            exact hγ.1
          exact inv_anti₀ hk2_pos (by nlinarith)
      _ = ((criticalLineZerosFinset (k : ℝ) ((k : ℝ) + 1)).card : ℝ) * ((k : ℝ) ^ 2)⁻¹ := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (Real.log (132 * (k : ℝ)) / Real.log (31 / 30)) * ((k : ℝ) ^ 2)⁻¹ :=
          mul_le_mul_of_nonneg_right (riemann_von_mangoldt_local_unconditional hk4_r)
            (inv_nonneg.mpr (le_of_lt hk2_pos))
      _ = Real.log (132 * (k : ℝ)) / ((k : ℝ) ^ 2 * Real.log (31 / 30)) := by ring
  -- Bound finite sum over Ico 4 N by the infinite series B
  have hshift_eq :
      (∑ k ∈ Finset.Ico 4 N, Real.log (132 * (k : ℝ)) / ((k : ℝ) ^ 2 * Real.log (31 / 30))) =
      ∑ j ∈ Finset.range (N - 4),
        Real.log (132 * ((j + 4 : ℕ) : ℝ)) / (((j + 4 : ℕ) : ℝ) ^ 2 * Real.log (31 / 30)) := by
    refine Finset.sum_bij (fun k _ => k - 4) ?_ ?_ ?_ ?_
    · intro k hk; simp only [Finset.mem_Ico] at hk; simp only [Finset.mem_range]; omega
    · intro k₁ hk₁ k₂ hk₂ h; simp only [Finset.mem_Ico] at hk₁ hk₂; omega
    · intro j hj; simp only [Finset.mem_range] at hj
      exact ⟨j + 4, by simp only [Finset.mem_Ico]; omega, by omega⟩
    · intro k hk; simp only [Finset.mem_Ico] at hk
      have : k - 4 + 4 = k := by omega
      rw [this]
  have hle_B :
      (∑ j ∈ Finset.range (N - 4),
        Real.log (132 * ((j + 4 : ℕ) : ℝ)) / (((j + 4 : ℕ) : ℝ) ^ 2 * Real.log (31 / 30))) ≤ B :=
    summable_rvM_inv_sq_majorant.sum_le_tsum (Finset.range (N - 4)) (fun j _ => by
      apply div_nonneg
      · exact Real.log_nonneg (by have h4 : (4 : ℝ) ≤ ((j + 4 : ℕ) : ℝ) := by exact_mod_cast (by omega : 4 ≤ j + 4)
                                  linarith)
      · positivity)
  linarith

/-- Weierstrass genus-1 elementary canonical factor `E₁(z) = (1 - z) * exp z`. -/
noncomputable def weierstrassE1 (z : ℂ) : ℂ :=
  (1 - z) * Complex.exp z

/-- **Sharp Weierstrass Genus-1 Estimate**:
    For ALL `z : ℂ`, `‖weierstrassE1 z - 1‖ ≤ (1 / 2) * ‖z‖^2 * Real.exp ‖z‖`. -/
theorem weierstrassE1_norm_sub_one_le (z : ℂ) :
    ‖weierstrassE1 z - 1‖ ≤ (1 / 2 : ℝ) * ‖z‖ ^ 2 * Real.exp ‖z‖ := by
  let h : ℝ → ℂ := fun t => (1 - (t : ℂ) * z) * Complex.exp ((t : ℂ) * z)
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt h (-((t : ℂ) * z ^ 2 * Complex.exp ((t : ℂ) * z))) t := by
    intro t _
    have htz : HasDerivAt (fun u : ℝ => (u : ℂ) * z) z t := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const z
    have h1 : HasDerivAt (fun u : ℝ => (1 : ℂ) - (u : ℂ) * z) (-z) t := htz.const_sub 1
    have h2 : HasDerivAt (fun u : ℝ => Complex.exp ((u : ℂ) * z))
        (Complex.exp ((t : ℂ) * z) * z) t := htz.cexp
    convert h1.mul h2 using 1
    ring
  have hcont : Continuous (fun t : ℝ => -((t : ℂ) * z ^ 2 * Complex.exp ((t : ℂ) * z))) :=
    ((Complex.continuous_ofReal.mul continuous_const).mul
      (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const))).neg
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _)
  have hdiff : h 1 - h 0 = weierstrassE1 z - 1 := by simp [h, weierstrassE1]
  rw [hdiff] at hftc
  rw [← hftc]
  have hdom : IntervalIntegrable (fun t : ℝ => t * ‖z‖ ^ 2 * Real.exp ‖z‖) MeasureTheory.volume 0 1 :=
    ((continuous_id.mul continuous_const).mul continuous_const).intervalIntegrable _ _
  have hnorm_le :
      ‖∫ t in (0 : ℝ)..(1 : ℝ), -((t : ℂ) * z ^ 2 * Complex.exp ((t : ℂ) * z))‖ ≤
      ∫ t in (0 : ℝ)..(1 : ℝ), t * ‖z‖ ^ 2 * Real.exp ‖z‖ := by
    refine intervalIntegral.norm_integral_le_of_norm_le (by norm_num) ?_ hdom
    filter_upwards with t ht
    rw [norm_neg, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (le_of_lt ht.1), norm_pow, Complex.norm_exp]
    have hre_le : ((t : ℂ) * z).re ≤ ‖z‖ := by
      calc ((t : ℂ) * z).re ≤ ‖(t : ℂ) * z‖ := Complex.re_le_norm _
        _ = t * ‖z‖ := by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (le_of_lt ht.1)]
        _ ≤ 1 * ‖z‖ := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg z)
        _ = ‖z‖ := one_mul _
    have hexp_le : Real.exp ((t : ℂ) * z).re ≤ Real.exp ‖z‖ := Real.exp_le_exp.mpr hre_le
    exact mul_le_mul_of_nonneg_left hexp_le (mul_nonneg (le_of_lt ht.1) (sq_nonneg ‖z‖))
  have hint_eval : (∫ t in (0 : ℝ)..(1 : ℝ), t * ‖z‖ ^ 2 * Real.exp ‖z‖) =
      (1 / 2 : ℝ) * ‖z‖ ^ 2 * Real.exp ‖z‖ := by
    have hpull : (fun t : ℝ => t * ‖z‖ ^ 2 * Real.exp ‖z‖) =
        fun t : ℝ => t * (‖z‖ ^ 2 * Real.exp ‖z‖) := by ext t; ring
    rw [hpull, intervalIntegral.integral_mul_const]
    have ht_int : (∫ t in (0 : ℝ)..(1 : ℝ), t) = 1 / 2 := by
      have hd : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun u : ℝ => u ^ 2 / 2) t t := by
        intro t _
        convert (hasDerivAt_pow 2 t).div_const 2 using 1; ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (continuous_id.intervalIntegrable _ _)]
      norm_num
    rw [ht_int]; ring
  linarith

/-- Exact logarithmic derivative of `s ↦ weierstrassE1 (s / ρ)`:
    `deriv (fun w => weierstrassE1 (w / ρ)) s / weierstrassE1 (s / ρ) = 1 / (s - ρ) + 1 / ρ`
    for all `ρ ≠ 0` and `s ≠ ρ`. -/
theorem weierstrassE1_logDeriv {s ρ : ℂ} (hρ : ρ ≠ 0) (hsρ : s ≠ ρ) :
    deriv (fun w : ℂ => weierstrassE1 (w / ρ)) s / weierstrassE1 (s / ρ) =
      1 / (s - ρ) + 1 / ρ := by
  have hdiv : HasDerivAt (fun w : ℂ => w / ρ) (1 / ρ) s := by
    simpa using (hasDerivAt_id' s).div_const ρ
  have h1 : HasDerivAt (fun w : ℂ => (1 : ℂ) - w / ρ) (-(1 / ρ)) s := hdiv.const_sub 1
  have h2 : HasDerivAt (fun w : ℂ => Complex.exp (w / ρ)) (Complex.exp (s / ρ) * (1 / ρ)) s :=
    hdiv.cexp
  have hprod : HasDerivAt (fun w : ℂ => weierstrassE1 (w / ρ))
      (-(1 / ρ) * Complex.exp (s / ρ) + (1 - s / ρ) * (Complex.exp (s / ρ) * (1 / ρ))) s :=
    h1.mul h2
  rw [hprod.deriv]
  unfold weierstrassE1
  have hexp : Complex.exp (s / ρ) ≠ 0 := Complex.exp_ne_zero _
  have hsub : s - ρ ≠ 0 := sub_ne_zero.mpr hsρ
  have h1sr : (1 : ℂ) - s / ρ ≠ 0 := by
    intro h0
    have : s / ρ = 1 := sub_eq_zero.mp h0 |>.symm
    exact hsρ (by rw [← div_mul_cancel₀ s hρ, this, one_mul])
  field_simp [hρ, hexp, hsub, h1sr]
  ring

/-- **UNCONDITIONAL Absolute Convergence of the Hadamard Partial-Fraction Series**:
    For EVERY `s : ℂ`, the Hadamard partial-fraction series
      `∑' ρ : CriticalLineZeroAboveFour, (1 / (s - (1/2 + I * ρ)) + 1 / (1/2 + I * ρ))`
    converges absolutely (`Summable` in norm), with zero hypotheses! -/
theorem summable_hadamard_partial_fraction_criticalLine (s : ℂ) :
    Summable (fun ρ : CriticalLineZeroAboveFour =>
      ‖(1 : ℂ) / (s - ((1 / 2 : ℂ) + Complex.I * (ρ.1 : ℂ))) +
        1 / ((1 / 2 : ℂ) + Complex.I * (ρ.1 : ℂ))‖) := by
  let z : CriticalLineZeroAboveFour → ℂ := fun ρ => (1 / 2 : ℂ) + Complex.I * (ρ.1 : ℂ)
  have hbase : Summable (fun ρ : CriticalLineZeroAboveFour => (2 * ‖s‖) * (‖z ρ‖ ^ 2)⁻¹) :=
    summable_criticalLineZeros_inv_norm_sq.mul_left (2 * ‖s‖)
  -- The set of zeros with ‖z ρ‖ < 2 * ‖s‖ is finite (since ρ.1 ≤ ‖z ρ‖ < 2 * ‖s‖)
  let bad : Set CriticalLineZeroAboveFour := {ρ | ‖z ρ‖ < 2 * ‖s‖}
  have hbad_fin : bad.Finite := by
    have hsub : Subtype.val '' bad ⊆ criticalLineZerosIn 4 (2 * ‖s‖) := by
      rintro γ ⟨ρ, hρ, rfl⟩
      refine ⟨ρ.2.1, ?_, ρ.2.2⟩
      have him : ρ.1 ≤ ‖z ρ‖ := by
        have h1 : |(z ρ).im| ≤ ‖z ρ‖ := Complex.abs_im_le_norm _
        have h2 : (z ρ).im = ρ.1 := by simp [z]
        rw [h2, abs_of_nonneg (by linarith [ρ.2.1])] at h1
        exact h1
      exact le_of_lt (lt_of_le_of_lt him hρ)
    exact Set.Finite.of_finite_image ((criticalLineZerosIn_finite 4 (2 * ‖s‖)).subset hsub)
      Subtype.val_injective.injOn
  -- Compare outside the finite set `bad`
  have hle_cofinite : ∀ᶠ ρ in Filter.cofinite,
      ‖(1 : ℂ) / (s - z ρ) + 1 / z ρ‖ ≤ (2 * ‖s‖) * (‖z ρ‖ ^ 2)⁻¹ := by
    have hmem_cof : badᶜ ∈ Filter.cofinite := by rw [Filter.mem_cofinite, compl_compl]; exact hbad_fin
    filter_upwards [hmem_cof] with ρ hρ_not_bad
    have hge : 2 * ‖s‖ ≤ ‖z ρ‖ := not_lt.mp hρ_not_bad
    have hz_pos : 0 < ‖z ρ‖ := by
      have h1 : |(z ρ).im| ≤ ‖z ρ‖ := Complex.abs_im_le_norm _
      have h2 : (z ρ).im = ρ.1 := by simp [z]
      rw [h2, abs_of_nonneg (by linarith [ρ.2.1])] at h1
      linarith [ρ.2.1]
    have hz_ne : z ρ ≠ 0 := norm_ne_zero_iff.mp (ne_of_gt hz_pos)
    have hsub_ge : ‖z ρ‖ / 2 ≤ ‖s - z ρ‖ := by
      have htri : ‖z ρ‖ - ‖s‖ ≤ ‖z ρ - s‖ := norm_sub_norm_le (z ρ) s
      rw [norm_sub_rev] at htri
      linarith
    have hsub_pos : 0 < ‖s - z ρ‖ := by linarith
    have hsub_ne : s - z ρ ≠ 0 := norm_ne_zero_iff.mp (ne_of_gt hsub_pos)
    have halg : (1 : ℂ) / (s - z ρ) + 1 / z ρ = s / ((s - z ρ) * z ρ) := by
      field_simp [hsub_ne, hz_ne]
      ring
    rw [halg, norm_div, norm_mul]
    have hden_ge : ‖z ρ‖ ^ 2 / 2 ≤ ‖s - z ρ‖ * ‖z ρ‖ := by nlinarith
    have hden_pos : 0 < ‖z ρ‖ ^ 2 / 2 := by positivity
    calc ‖s‖ / (‖s - z ρ‖ * ‖z ρ‖)
        ≤ ‖s‖ / (‖z ρ‖ ^ 2 / 2) :=
          div_le_div_of_nonneg_left (norm_nonneg s) hden_pos hden_ge
      _ = (2 * ‖s‖) * (‖z ρ‖ ^ 2)⁻¹ := by field_simp [ne_of_gt hz_pos]
  exact Summable.of_norm_bounded_eventually (g := fun ρ => (2 * ‖s‖) * (‖z ρ‖ ^ 2)⁻¹) hbase
    (by filter_upwards [hle_cofinite] with ρ hρ; simpa only [Real.norm_eq_abs, abs_norm] using hρ)


/-!
## Part 7: Hadamard Canonical Product & Partial-Fraction Holomorphicity (Unconditional)

Using the unconditional zero-density convergence from Part 6 (`summable_criticalLineZeros_inv_norm_sq`
and `weierstrassE1_norm_sub_one_le`), we construct the Weierstrass/Hadamard genus-1 canonical product
over all critical-line zeros `γ ≥ 4`:
  `P(s) = ∏' ρ : CriticalLineZeroAboveFour, weierstrassE1 (s / (1/2 + I * ρ))`
and prove unconditionally (zero hypotheses, zero `sorry`):
1. `multipliable_hadamardProduct_criticalLine`: absolute convergence (`Multipliable`) for all `s : ℂ`;
2. `differentiable_hadamardProduct_criticalLine`: `P` is an **entire** function (`Differentiable ℂ`);
3. `hadamardProduct_criticalLine_eq_zero_iff`: `P(s) = 0 ↔ ∃ ρ, s = 1/2 + I * ρ`;
4. `hadamardProduct_criticalLine_logDeriv`: `P'(s) / P(s) = ∑' ρ, (1 / (s - ρ) + 1 / ρ)` away from zeros;
5. `hasDerivAt_hadamardPartialFractionSum` & `differentiableOn_hadamardPartialFractionSum`:
   term-by-term differentiation and holomorphicity of the Hadamard partial-fraction series on
   the complement of the critical-line zeros `γ ≥ 4`.
-/

/-- The complex zero `1/2 + i γ` associated to `ρ : CriticalLineZeroAboveFour`. -/
noncomputable abbrev criticalLinePoint (ρ : CriticalLineZeroAboveFour) : ℂ :=
  (1 / 2 : ℂ) + Complex.I * (ρ.1 : ℂ)

/-- The Hadamard partial-fraction sum over all critical-line zeros `γ ≥ 4`. -/
noncomputable def hadamardPartialFractionSum (s : ℂ) : ℂ :=
  ∑' ρ : CriticalLineZeroAboveFour,
    ((1 : ℂ) / (s - criticalLinePoint ρ) + 1 / criticalLinePoint ρ)

/-- The Weierstrass/Hadamard genus-1 canonical product over all critical-line zeros `γ ≥ 4`. -/
noncomputable def hadamardProductCriticalLine (s : ℂ) : ℂ :=
  ∏' ρ : CriticalLineZeroAboveFour, weierstrassE1 (s / criticalLinePoint ρ)

private lemma criticalLinePoint_norm_ge (ρ : CriticalLineZeroAboveFour) :
    ρ.1 ≤ ‖criticalLinePoint ρ‖ := by
  have h1 : |(criticalLinePoint ρ).im| ≤ ‖criticalLinePoint ρ‖ := Complex.abs_im_le_norm _
  have h2 : (criticalLinePoint ρ).im = ρ.1 := by simp [criticalLinePoint]
  rw [h2, abs_of_nonneg (by linarith [ρ.2.1])] at h1
  exact h1

private lemma criticalLinePoint_norm_ge_four (ρ : CriticalLineZeroAboveFour) :
    (4 : ℝ) ≤ ‖criticalLinePoint ρ‖ :=
  le_trans ρ.2.1 (criticalLinePoint_norm_ge ρ)

private lemma criticalLinePoint_ne_zero (ρ : CriticalLineZeroAboveFour) :
    criticalLinePoint ρ ≠ 0 :=
  norm_ne_zero_iff.mp (by linarith [criticalLinePoint_norm_ge_four ρ])

private lemma finite_criticalLineZeros_norm_le (B : ℝ) :
    {ρ : CriticalLineZeroAboveFour | ‖criticalLinePoint ρ‖ ≤ B}.Finite := by
  have hsub : Subtype.val '' {ρ : CriticalLineZeroAboveFour | ‖criticalLinePoint ρ‖ ≤ B} ⊆
      criticalLineZerosIn 4 B := by
    rintro γ ⟨ρ, hρ, rfl⟩
    exact ⟨ρ.2.1, le_trans (criticalLinePoint_norm_ge ρ) hρ, ρ.2.2⟩
  exact Set.Finite.of_finite_image ((criticalLineZerosIn_finite 4 B).subset hsub)
    Subtype.val_injective.injOn

lemma weierstrassE1_eq_zero_iff (z : ℂ) :
    weierstrassE1 z = 0 ↔ z = 1 := by
  unfold weierstrassE1
  simp only [mul_eq_zero, Complex.exp_ne_zero, or_false, sub_eq_zero]
  exact eq_comm

lemma differentiableAt_finset_prod {α : Type*} (F : Finset α)
    (f : α → ℂ → ℂ) (s : ℂ) (hf : ∀ i ∈ F, DifferentiableAt ℂ (f i) s) :
    DifferentiableAt ℂ (fun w => ∏ i ∈ F, f i w) s := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    simp
  | @insert a t ha ih =>
    have hfun : (fun w => ∏ i ∈ insert a t, f i w) = fun w => f a w * ∏ i ∈ t, f i w := by
      ext w; exact Finset.prod_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a t)).mul
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

lemma hasDerivAt_finset_prod_logDeriv {α : Type*} (F : Finset α)
    (f : α → ℂ → ℂ) (f' : α → ℂ) (s : ℂ)
    (hd : ∀ i ∈ F, HasDerivAt (f i) (f' i) s)
    (hne : ∀ i ∈ F, f i s ≠ 0) :
    HasDerivAt (fun w => ∏ i ∈ F, f i w)
      ((∏ i ∈ F, f i s) * ∑ i ∈ F, f' i / f i s) s := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    simpa using hasDerivAt_const s (1 : ℂ)
  | @insert a t ha ih =>
    have hfun : (fun w => ∏ i ∈ insert a t, f i w) = fun w => f a w * ∏ i ∈ t, f i w := by
      ext w; exact Finset.prod_insert ha
    rw [hfun, Finset.prod_insert ha, Finset.sum_insert ha]
    have hda := hd a (Finset.mem_insert_self a t)
    have hnea := hne a (Finset.mem_insert_self a t)
    have hdt := ih (fun i hi => hd i (Finset.mem_insert_of_mem hi))
      (fun i hi => hne i (Finset.mem_insert_of_mem hi))
    convert hda.mul hdt using 1
    field_simp [hnea]

lemma hasDerivAt_log_weierstrassE1 {w z : ℂ} (hz : z ≠ 0) (hwz : w ≠ z)
    (hslit : weierstrassE1 (w / z) ∈ Complex.slitPlane) :
    HasDerivAt (fun u : ℂ => Complex.log (weierstrassE1 (u / z)))
      ((1 : ℂ) / (w - z) + 1 / z) w := by
  have hdiv : HasDerivAt (fun u : ℂ => u / z) (1 / z) w := by
    simpa using (hasDerivAt_id' w).div_const z
  have hE1 : HasDerivAt (fun u : ℂ => weierstrassE1 (u / z))
      (-(1 / z) * Complex.exp (w / z) + (1 - w / z) * (Complex.exp (w / z) * (1 / z))) w :=
    (hdiv.const_sub 1).mul hdiv.cexp
  have hcomp : HasDerivAt (fun u : ℂ => Complex.log (weierstrassE1 (u / z)))
      ((weierstrassE1 (w / z))⁻¹ *
        (-(1 / z) * Complex.exp (w / z) + (1 - w / z) * (Complex.exp (w / z) * (1 / z)))) w :=
    HasDerivAt.comp w (Complex.hasDerivAt_log hslit) hE1
  have hval : (weierstrassE1 (w / z))⁻¹ *
      (-(1 / z) * Complex.exp (w / z) + (1 - w / z) * (Complex.exp (w / z) * (1 / z))) =
      (1 : ℂ) / (w - z) + 1 / z := by
    rw [← div_eq_inv_mul, ← hE1.deriv]
    exact weierstrassE1_logDeriv hz hwz
  rwa [hval] at hcomp

/-- Local factorization of `hadamardProductCriticalLine` on `Metric.ball s₀ 1` into a finite
    Weierstrass product times the exponential of a holomorphic log-series over the tail,
    simultaneously establishing `HasProd` (hence `Multipliable`) for every `s ∈ Metric.ball s₀ 1`. -/
private lemma hadamardProduct_local_decomp (s₀ : ℂ) :
    ∃ (F : Finset CriticalLineZeroAboveFour),
      (∀ ρ : CriticalLineZeroAboveFour, ‖criticalLinePoint ρ‖ ≤ 4 * (‖s₀‖ + 1) → ρ ∈ F) ∧
      (∀ s ∈ Metric.ball s₀ 1,
        HasProd
          (fun ρ : CriticalLineZeroAboveFour => weierstrassE1 (s / criticalLinePoint ρ))
          ((∏ ρ ∈ F, weierstrassE1 (s / criticalLinePoint ρ)) *
            Complex.exp (∑' ρ : {ρ : CriticalLineZeroAboveFour // ρ ∉ F},
              Complex.log (weierstrassE1 (s / criticalLinePoint ρ.1))))) ∧
      (∀ s ∈ Metric.ball s₀ 1,
        HasDerivAt
          (fun w => ∑' ρ : {ρ : CriticalLineZeroAboveFour // ρ ∉ F},
            Complex.log (weierstrassE1 (w / criticalLinePoint ρ.1)))
          (∑' ρ : {ρ : CriticalLineZeroAboveFour // ρ ∉ F},
            ((1 : ℂ) / (s - criticalLinePoint ρ.1) + 1 / criticalLinePoint ρ.1)) s) := by
  classical
  let R : ℝ := ‖s₀‖ + 1
  have hR_pos : 0 < R := by positivity
  let S : Set CriticalLineZeroAboveFour := {ρ | ‖criticalLinePoint ρ‖ ≤ 4 * R}
  have hS_fin : S.Finite := finite_criticalLineZeros_norm_le (4 * R)
  let F : Finset CriticalLineZeroAboveFour := hS_fin.toFinset
  have hmemF : ∀ ρ : CriticalLineZeroAboveFour, ρ ∈ F ↔ ‖criticalLinePoint ρ‖ ≤ 4 * R := by
    intro ρ; simp [F, S]
  -- Common estimates for any s ∈ ball s₀ 1 and ρ ∉ F
  have htail_est : ∀ s ∈ Metric.ball s₀ 1, ∀ ρ : {ρ : CriticalLineZeroAboveFour // ρ ∉ F},
      ‖s‖ < R ∧
      4 * R < ‖criticalLinePoint ρ.1‖ ∧
      ‖weierstrassE1 (s / criticalLinePoint ρ.1) - 1‖ ≤
        (R ^ 2 * Real.exp 1 / 2) * (‖criticalLinePoint ρ.1‖ ^ 2)⁻¹ ∧
      ‖weierstrassE1 (s / criticalLinePoint ρ.1) - 1‖ ≤ 1 / 2 ∧
      weierstrassE1 (s / criticalLinePoint ρ.1) ∈ Complex.slitPlane ∧
      weierstrassE1 (s / criticalLinePoint ρ.1) ≠ 0 ∧
      ‖Complex.log (weierstrassE1 (s / criticalLinePoint ρ.1))‖ ≤
        (R ^ 2 * Real.exp 1) * (‖criticalLinePoint ρ.1‖ ^ 2)⁻¹ ∧
      s ≠ criticalLinePoint ρ.1 ∧
      ‖(1 : ℂ) / (s - criticalLinePoint ρ.1) + 1 / criticalLinePoint ρ.1‖ ≤
        (2 * R) * (‖criticalLinePoint ρ.1‖ ^ 2)⁻¹ := by
    intro s hs ρ
    have hs_norm : ‖s‖ < R := by
      have hdist : ‖s - s₀‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hs
      have htri : ‖s‖ ≤ ‖s₀‖ + ‖s - s₀‖ := norm_le_insert' s s₀
      linarith
    have hρ_gt : 4 * R < ‖criticalLinePoint ρ.1‖ := not_le.mp ((hmemF ρ.1).not.mp ρ.2)
    have hρ_pos : 0 < ‖criticalLinePoint ρ.1‖ := by linarith
    have hratio : ‖s / criticalLinePoint ρ.1‖ < 1 / 4 := by
      rw [norm_div, div_lt_iff₀ hρ_pos]
      linarith
    have hE1_le : ‖weierstrassE1 (s / criticalLinePoint ρ.1) - 1‖ ≤
        (R ^ 2 * Real.exp 1 / 2) * (‖criticalLinePoint ρ.1‖ ^ 2)⁻¹ := by
      calc ‖weierstrassE1 (s / criticalLinePoint ρ.1) - 1‖
          ≤ (1 / 2 : ℝ) * ‖s / criticalLinePoint ρ.1‖ ^ 2 *
              Real.exp ‖s / criticalLinePoint ρ.1‖ := weierstrassE1_norm_sub_one_le _
        _ ≤ (1 / 2 : ℝ) * (R / ‖criticalLinePoint ρ.1‖) ^ 2 * Real.exp 1 := by
            have hsq : ‖s / criticalLinePoint ρ.1‖ ^ 2 ≤ (R / ‖criticalLinePoint ρ.1‖) ^ 2 := by
              rw [norm_div]
              exact pow_le_pow_left₀ (div_nonneg (norm_nonneg s) (le_of_lt hρ_pos))
                (div_le_div_of_nonneg_right (le_of_lt hs_norm) (le_of_lt hρ_pos)) 2
            have hexp : Real.exp ‖s / criticalLinePoint ρ.1‖ ≤ Real.exp 1 :=
              Real.exp_le_exp.mpr (by linarith)
            have hmul1 : (1 / 2 : ℝ) * ‖s / criticalLinePoint ρ.1‖ ^ 2 ≤
                (1 / 2 : ℝ) * (R / ‖criticalLinePoint ρ.1‖) ^ 2 := by linarith
            exact mul_le_mul hmul1 hexp (le_of_lt (Real.exp_pos _)) (by positivity)
        _ = (R ^ 2 * Real.exp 1 / 2) * (‖criticalLinePoint ρ.1‖ ^ 2)⁻¹ := by
            rw [div_pow]; ring
    have hexp1_le : Real.exp (1 : ℝ) ≤ 3 := by
      have := Real.exp_one_lt_d9
      linarith
    have hE1_half : ‖weierstrassE1 (s / criticalLinePoint ρ.1) - 1‖ ≤ 1 / 2 := by
      have hsq_ge : 16 * R ^ 2 ≤ ‖criticalLinePoint ρ.1‖ ^ 2 := by nlinarith
      have hinv_le : (‖criticalLinePoint ρ.1‖ ^ 2)⁻¹ ≤ (16 * R ^ 2)⁻¹ :=
        inv_anti₀ (by positivity) hsq_ge
      calc ‖weierstrassE1 (s / criticalLinePoint ρ.1) - 1‖
          ≤ (R ^ 2 * Real.exp 1 / 2) * (‖criticalLinePoint ρ.1‖ ^ 2)⁻¹ := hE1_le
        _ ≤ (R ^ 2 * Real.exp 1 / 2) * (16 * R ^ 2)⁻¹ :=
            mul_le_mul_of_nonneg_left hinv_le (by positivity)
        _ = Real.exp 1 / 32 := by field_simp [ne_of_gt hR_pos]; ring
        _ ≤ 1 / 2 := by linarith
    have hslit : weierstrassE1 (s / criticalLinePoint ρ.1) ∈ Complex.slitPlane := by
      rw [Complex.mem_slitPlane_iff]
      left
      have hre : |(weierstrassE1 (s / criticalLinePoint ρ.1) - 1).re| ≤
          ‖weierstrassE1 (s / criticalLinePoint ρ.1) - 1‖ := Complex.abs_re_le_norm _
      have hsub_re : (weierstrassE1 (s / criticalLinePoint ρ.1) - 1).re =
          (weierstrassE1 (s / criticalLinePoint ρ.1)).re - 1 := by simp
      rw [hsub_re] at hre
      linarith [neg_abs_le ((weierstrassE1 (s / criticalLinePoint ρ.1)).re - 1)]
    have hne0 : weierstrassE1 (s / criticalLinePoint ρ.1) ≠ 0 :=
      Complex.slitPlane_ne_zero hslit
    have hlog_le : ‖Complex.log (weierstrassE1 (s / criticalLinePoint ρ.1))‖ ≤
        (R ^ 2 * Real.exp 1) * (‖criticalLinePoint ρ.1‖ ^ 2)⁻¹ := by
      set u : ℂ := weierstrassE1 (s / criticalLinePoint ρ.1) - 1
      have h1u : weierstrassE1 (s / criticalLinePoint ρ.1) = 1 + u := by simp [u]
      rw [h1u]
      have hu_lt : ‖u‖ < 1 := by linarith
      have hlog1 := Complex.norm_log_one_add_le hu_lt
      have h1mu : (1 - ‖u‖)⁻¹ ≤ 2 := by
        rw [inv_le_comm₀ (by linarith) (by norm_num)]
        linarith
      have hu_sq : ‖u‖ ^ 2 * (1 - ‖u‖)⁻¹ / 2 ≤ ‖u‖ := by
        have h1 : ‖u‖ ^ 2 * (1 - ‖u‖)⁻¹ ≤ ‖u‖ ^ 2 * 2 :=
          mul_le_mul_of_nonneg_left h1mu (sq_nonneg ‖u‖)
        nlinarith [norm_nonneg u]
      linarith
    have hsne : s ≠ criticalLinePoint ρ.1 := by
      intro heq; rw [heq] at hs_norm; linarith
    have hpf_le : ‖(1 : ℂ) / (s - criticalLinePoint ρ.1) + 1 / criticalLinePoint ρ.1‖ ≤
        (2 * R) * (‖criticalLinePoint ρ.1‖ ^ 2)⁻¹ := by
      have hz_ne : criticalLinePoint ρ.1 ≠ 0 := criticalLinePoint_ne_zero ρ.1
      have hsub_ne : s - criticalLinePoint ρ.1 ≠ 0 := sub_ne_zero.mpr hsne
      have hsub_ge : ‖criticalLinePoint ρ.1‖ / 2 ≤ ‖s - criticalLinePoint ρ.1‖ := by
        have htri : ‖criticalLinePoint ρ.1‖ - ‖s‖ ≤ ‖criticalLinePoint ρ.1 - s‖ :=
          norm_sub_norm_le _ _
        rw [norm_sub_rev] at htri
        linarith
      have halg : (1 : ℂ) / (s - criticalLinePoint ρ.1) + 1 / criticalLinePoint ρ.1 =
          s / ((s - criticalLinePoint ρ.1) * criticalLinePoint ρ.1) := by
        rw [div_add_div _ _ hsub_ne hz_ne]; ring
      rw [halg, norm_div, norm_mul]
      have hden_ge : ‖criticalLinePoint ρ.1‖ ^ 2 / 2 ≤
          ‖s - criticalLinePoint ρ.1‖ * ‖criticalLinePoint ρ.1‖ := by nlinarith
      have hden_pos : 0 < ‖criticalLinePoint ρ.1‖ ^ 2 / 2 := by positivity
      calc ‖s‖ / (‖s - criticalLinePoint ρ.1‖ * ‖criticalLinePoint ρ.1‖)
          ≤ R / (‖criticalLinePoint ρ.1‖ ^ 2 / 2) :=
            div_le_div₀ (le_of_lt hR_pos) (le_of_lt hs_norm) hden_pos hden_ge
        _ = (2 * R) * (‖criticalLinePoint ρ.1‖ ^ 2)⁻¹ := by
            field_simp [ne_of_gt hρ_pos]
    exact ⟨hs_norm, hρ_gt, hE1_le, hE1_half, hslit, hne0, hlog_le, hsne, hpf_le⟩
  -- Summability of the tail log-series for any s ∈ ball s₀ 1
  have hlog_summable : ∀ s ∈ Metric.ball s₀ 1,
      Summable (fun ρ : {ρ : CriticalLineZeroAboveFour // ρ ∉ F} =>
        Complex.log (weierstrassE1 (s / criticalLinePoint ρ.1))) := by
    intro s hs
    have hbase : Summable (fun ρ : {ρ : CriticalLineZeroAboveFour // ρ ∉ F} =>
        (R ^ 2 * Real.exp 1) * (‖criticalLinePoint ρ.1‖ ^ 2)⁻¹) :=
      (summable_criticalLineZeros_inv_norm_sq.comp_injective Subtype.val_injective).mul_left _
    exact Summable.of_norm_bounded hbase (fun ρ => (htail_est s hs ρ).2.2.2.2.2.2.1)
  refine ⟨F, fun ρ hρ => (hmemF ρ).mpr hρ, ?_, ?_⟩
  -- Part A: Exact HasProd factorization on Metric.ball s₀ 1
  · intro s hs
    have htail_hasSum := (hlog_summable s hs).hasSum
    have htail_exp : HasProd
        (fun ρ : {ρ : CriticalLineZeroAboveFour // ρ ∉ F} =>
          weierstrassE1 (s / criticalLinePoint ρ.1))
        (Complex.exp (∑' ρ : {ρ : CriticalLineZeroAboveFour // ρ ∉ F},
          Complex.log (weierstrassE1 (s / criticalLinePoint ρ.1)))) := by
      have hcexp := htail_hasSum.cexp
      refine hcexp.congr_fun fun ρ => ?_
      exact (Complex.exp_log (htail_est s hs ρ).2.2.2.2.2.1).symm
    have hfin_hasProd : HasProd
        (fun ρ : {ρ : CriticalLineZeroAboveFour // ρ ∈ (F : Set CriticalLineZeroAboveFour)} =>
          weierstrassE1 (s / criticalLinePoint ρ.1))
        (∏ ρ ∈ F, weierstrassE1 (s / criticalLinePoint ρ)) := by
      have hft := hasProd_fintype
        (fun ρ : {ρ : CriticalLineZeroAboveFour // ρ ∈ F} =>
          weierstrassE1 (s / criticalLinePoint ρ.1))
      have hprod_eq : (∏ ρ : {ρ : CriticalLineZeroAboveFour // ρ ∈ F},
          weierstrassE1 (s / criticalLinePoint ρ.1)) =
          ∏ ρ ∈ F, weierstrassE1 (s / criticalLinePoint ρ) :=
        Finset.prod_coe_sort F (fun ρ => weierstrassE1 (s / criticalLinePoint ρ))
      rw [hprod_eq] at hft
      exact hft
    exact HasProd.mul_compl (s := (F : Set CriticalLineZeroAboveFour)) hfin_hasProd htail_exp
  -- Part B: Term-by-term derivative of the tail log-series on Metric.ball s₀ 1
  · intro s hs
    have hu : Summable (fun ρ : {ρ : CriticalLineZeroAboveFour // ρ ∉ F} =>
        (2 * R) * (‖criticalLinePoint ρ.1‖ ^ 2)⁻¹) :=
      (summable_criticalLineZeros_inv_norm_sq.comp_injective Subtype.val_injective).mul_left _
    refine hasDerivAt_tsum_of_isPreconnected
      (g := fun (ρ : {ρ : CriticalLineZeroAboveFour // ρ ∉ F}) (w : ℂ) =>
        Complex.log (weierstrassE1 (w / criticalLinePoint ρ.1)))
      (g' := fun (ρ : {ρ : CriticalLineZeroAboveFour // ρ ∉ F}) (w : ℂ) =>
        (1 : ℂ) / (w - criticalLinePoint ρ.1) + 1 / criticalLinePoint ρ.1)
      hu Metric.isOpen_ball (convex_ball s₀ 1).isPreconnected ?_ ?_
      (Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1))
      (hlog_summable s₀ (Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1))) hs
    · intro ρ w hw
      have hest := htail_est w hw ρ
      exact hasDerivAt_log_weierstrassE1 (criticalLinePoint_ne_zero ρ.1)
        hest.2.2.2.2.2.2.2.1 hest.2.2.2.2.1
    · intro ρ w hw
      exact (htail_est w hw ρ).2.2.2.2.2.2.2.2

/-- **UNCONDITIONAL Convergence of the Hadamard Canonical Product**:
    For every `s : ℂ`, `∏' ρ : CriticalLineZeroAboveFour, weierstrassE1 (s / (1/2 + I * ρ))`
    is `Multipliable`, with zero hypotheses. -/
theorem multipliable_hadamardProduct_criticalLine (s : ℂ) :
    Multipliable (fun ρ : CriticalLineZeroAboveFour => weierstrassE1 (s / criticalLinePoint ρ)) := by
  rcases hadamardProduct_local_decomp s with ⟨F, _, hprod, _⟩
  exact ⟨_, hprod s (Metric.mem_ball_self (by norm_num))⟩

/-- **ENTIRETY OF THE HADAMARD CANONICAL PRODUCT (UNCONDITIONAL)**:
    `hadamardProductCriticalLine` is differentiable everywhere on `ℂ`. -/
theorem differentiable_hadamardProduct_criticalLine :
    Differentiable ℂ hadamardProductCriticalLine := by
  intro s₀
  rcases hadamardProduct_local_decomp s₀ with ⟨F, _, hfact, hderiv⟩
  have hmem : s₀ ∈ Metric.ball s₀ 1 := Metric.mem_ball_self (by norm_num)
  have hfin_diff : DifferentiableAt ℂ
      (fun w => ∏ ρ ∈ F, weierstrassE1 (w / criticalLinePoint ρ)) s₀ := by
    refine differentiableAt_finset_prod F _ s₀ fun ρ _ => ?_
    have hdiv : DifferentiableAt ℂ (fun z => z / criticalLinePoint ρ) s₀ :=
      differentiableAt_id.div_const _
    exact ((differentiableAt_const 1).sub hdiv).mul (Complex.differentiableAt_exp.comp s₀ hdiv)
  have hexp_diff : DifferentiableAt ℂ
      (fun w => Complex.exp (∑' ρ : {ρ : CriticalLineZeroAboveFour // ρ ∉ F},
        Complex.log (weierstrassE1 (w / criticalLinePoint ρ.1)))) s₀ :=
    (hderiv s₀ hmem).cexp.differentiableAt
  have hev : hadamardProductCriticalLine =ᶠ[nhds s₀]
      (fun w => (∏ ρ ∈ F, weierstrassE1 (w / criticalLinePoint ρ)) *
        Complex.exp (∑' ρ : {ρ : CriticalLineZeroAboveFour // ρ ∉ F},
          Complex.log (weierstrassE1 (w / criticalLinePoint ρ.1)))) :=
    Filter.eventuallyEq_of_mem (Metric.ball_mem_nhds s₀ (by norm_num)) (fun s hs => (hfact s hs).tprod_eq)
  exact (hfin_diff.mul hexp_diff).congr_of_eventuallyEq hev

/-- **EXACT ZERO LOCUS OF THE HADAMARD CANONICAL PRODUCT (UNCONDITIONAL)**:
    `hadamardProductCriticalLine s = 0` if and only if `s = 1/2 + I * γ` for some
    critical-line zero `γ ≥ 4` of `riemannZeta`. -/
theorem hadamardProduct_criticalLine_eq_zero_iff (s : ℂ) :
    hadamardProductCriticalLine s = 0 ↔
      ∃ ρ : CriticalLineZeroAboveFour, s = criticalLinePoint ρ := by
  rcases hadamardProduct_local_decomp s with ⟨F, hF_cover, hfact, _⟩
  rw [hadamardProductCriticalLine, (hfact s (Metric.mem_ball_self (by norm_num))).tprod_eq]
  rw [mul_eq_zero, or_iff_left (Complex.exp_ne_zero _), Finset.prod_eq_zero_iff]
  constructor
  · rintro ⟨ρ, _, h0⟩
    rw [weierstrassE1_eq_zero_iff] at h0
    have hne := criticalLinePoint_ne_zero ρ
    exact ⟨ρ, by rw [← div_mul_cancel₀ s hne, h0, one_mul]⟩
  · rintro ⟨ρ, rfl⟩
    have hmem : ρ ∈ F := hF_cover ρ (by linarith [norm_nonneg (criticalLinePoint ρ)])
    refine ⟨ρ, hmem, ?_⟩
    rw [weierstrassE1_eq_zero_iff, div_self (criticalLinePoint_ne_zero ρ)]

/-- **EXACT HADAMARD LOGARITHMIC DERIVATIVE IDENTITY (UNCONDITIONAL)**:
    For every `s : ℂ` not in the critical-line zero set `{1/2 + I * γ : γ ≥ 4, ζ(1/2 + I * γ) = 0}`,
      `deriv hadamardProductCriticalLine s / hadamardProductCriticalLine s = hadamardPartialFractionSum s`. -/
theorem hadamardProduct_criticalLine_logDeriv {s : ℂ}
    (hs : ∀ ρ : CriticalLineZeroAboveFour, s ≠ criticalLinePoint ρ) :
    deriv hadamardProductCriticalLine s / hadamardProductCriticalLine s =
      hadamardPartialFractionSum s := by
  rcases hadamardProduct_local_decomp s with ⟨F, _, hfact, hderiv⟩
  have hmem : s ∈ Metric.ball s 1 := Metric.mem_ball_self (by norm_num)
  -- Derivative of the finite product
  have hfin_ne : ∀ ρ ∈ F, weierstrassE1 (s / criticalLinePoint ρ) ≠ 0 := by
    intro ρ _ h0
    rw [weierstrassE1_eq_zero_iff] at h0
    exact hs ρ (by rw [← div_mul_cancel₀ s (criticalLinePoint_ne_zero ρ), h0, one_mul])
  have hfin_hd : HasDerivAt
      (fun w => ∏ ρ ∈ F, weierstrassE1 (w / criticalLinePoint ρ))
      ((∏ ρ ∈ F, weierstrassE1 (s / criticalLinePoint ρ)) *
        ∑ ρ ∈ F, ((1 : ℂ) / (s - criticalLinePoint ρ) + 1 / criticalLinePoint ρ)) s := by
    have hraw := hasDerivAt_finset_prod_logDeriv F
      (fun ρ w => weierstrassE1 (w / criticalLinePoint ρ))
      (fun ρ => deriv (fun w => weierstrassE1 (w / criticalLinePoint ρ)) s)
      s
      (fun ρ _ => by
        have hdiv : DifferentiableAt ℂ (fun z => z / criticalLinePoint ρ) s :=
          differentiableAt_id.div_const _
        exact (((differentiableAt_const 1).sub hdiv).mul
          (Complex.differentiableAt_exp.comp s hdiv)).hasDerivAt)
      hfin_ne
    convert hraw using 2
    refine Finset.sum_congr rfl fun ρ _ => ?_
    exact (weierstrassE1_logDeriv (criticalLinePoint_ne_zero ρ) (hs ρ)).symm
  -- Derivative of the exponential tail
  have hexp_hd := (hderiv s hmem).cexp
  -- Combine via product rule and local equality
  have hprod_hd := hfin_hd.mul hexp_hd
  have hev : hadamardProductCriticalLine =ᶠ[nhds s]
      (fun w => (∏ ρ ∈ F, weierstrassE1 (w / criticalLinePoint ρ)) *
        Complex.exp (∑' ρ : {ρ : CriticalLineZeroAboveFour // ρ ∉ F},
          Complex.log (weierstrassE1 (w / criticalLinePoint ρ.1)))) :=
    Filter.eventuallyEq_of_mem (Metric.ball_mem_nhds s (by norm_num)) (fun w hw => (hfact w hw).tprod_eq)
  have hP_hd := hprod_hd.congr_of_eventuallyEq hev
  rw [hP_hd.deriv, hadamardProductCriticalLine, (hfact s hmem).tprod_eq]
  have hPfin_ne : (∏ ρ ∈ F, weierstrassE1 (s / criticalLinePoint ρ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr hfin_ne
  have hPexp_ne : Complex.exp (∑' ρ : {ρ : CriticalLineZeroAboveFour // ρ ∉ F},
      Complex.log (weierstrassE1 (s / criticalLinePoint ρ.1))) ≠ 0 :=
    Complex.exp_ne_zero _
  -- Reassemble finite sum + tail tsum into hadamardPartialFractionSum s
  have hsum_full : Summable (fun ρ : CriticalLineZeroAboveFour =>
      ((1 : ℂ) / (s - criticalLinePoint ρ) + 1 / criticalLinePoint ρ)) :=
    (summable_hadamard_partial_fraction_criticalLine s).of_norm
  have hsum_tail : HasSum
      (fun ρ : {ρ : CriticalLineZeroAboveFour // ρ ∉ F} =>
        ((1 : ℂ) / (s - criticalLinePoint ρ.1) + 1 / criticalLinePoint ρ.1))
      (∑' ρ : {ρ : CriticalLineZeroAboveFour // ρ ∉ F},
        ((1 : ℂ) / (s - criticalLinePoint ρ.1) + 1 / criticalLinePoint ρ.1)) :=
    (hsum_full.comp_injective Subtype.val_injective).hasSum
  have hsum_fin : HasSum
      (fun ρ : {ρ : CriticalLineZeroAboveFour // ρ ∈ (F : Set CriticalLineZeroAboveFour)} =>
        ((1 : ℂ) / (s - criticalLinePoint ρ.1) + 1 / criticalLinePoint ρ.1))
      (∑ ρ ∈ F, ((1 : ℂ) / (s - criticalLinePoint ρ) + 1 / criticalLinePoint ρ)) := by
    have hft := hasSum_fintype
      (fun ρ : {ρ : CriticalLineZeroAboveFour // ρ ∈ F} =>
        ((1 : ℂ) / (s - criticalLinePoint ρ.1) + 1 / criticalLinePoint ρ.1))
    have hsum_eq : (∑ ρ : {ρ : CriticalLineZeroAboveFour // ρ ∈ F},
        ((1 : ℂ) / (s - criticalLinePoint ρ.1) + 1 / criticalLinePoint ρ.1)) =
        ∑ ρ ∈ F, ((1 : ℂ) / (s - criticalLinePoint ρ) + 1 / criticalLinePoint ρ) :=
      Finset.sum_coe_sort F (fun ρ => ((1 : ℂ) / (s - criticalLinePoint ρ) + 1 / criticalLinePoint ρ))
    rw [hsum_eq] at hft
    exact hft
  have hsum_split :
      (∑ ρ ∈ F, ((1 : ℂ) / (s - criticalLinePoint ρ) + 1 / criticalLinePoint ρ)) +
      (∑' ρ : {ρ : CriticalLineZeroAboveFour // ρ ∉ F},
        ((1 : ℂ) / (s - criticalLinePoint ρ.1) + 1 / criticalLinePoint ρ.1)) =
      hadamardPartialFractionSum s :=
    (HasSum.add_compl (s := (F : Set CriticalLineZeroAboveFour)) hsum_fin hsum_tail).tsum_eq.symm
  rw [← hsum_split]
  set A : ℂ := ∏ ρ ∈ F, weierstrassE1 (s / criticalLinePoint ρ)
  set B : ℂ := Complex.exp (∑' ρ : {ρ : CriticalLineZeroAboveFour // ρ ∉ F},
    Complex.log (weierstrassE1 (s / criticalLinePoint ρ.1)))
  set S1 : ℂ := ∑ ρ ∈ F, ((1 : ℂ) / (s - criticalLinePoint ρ) + 1 / criticalLinePoint ρ)
  set S2 : ℂ := ∑' ρ : {ρ : CriticalLineZeroAboveFour // ρ ∉ F},
    ((1 : ℂ) / (s - criticalLinePoint ρ.1) + 1 / criticalLinePoint ρ.1)
  have hAB : A * B ≠ 0 := mul_ne_zero hPfin_ne hPexp_ne
  rw [div_eq_iff hAB]
  ring

/-- **TERM-BY-TERM DIFFERENTIABILITY OF THE HADAMARD PARTIAL-FRACTION SERIES (UNCONDITIONAL)**:
    For every `s : ℂ` avoiding `{1/2 + I * γ : γ ≥ 4, ζ(1/2 + I * γ) = 0}`,
    `hadamardPartialFractionSum` has derivative `∑' ρ, -(1 / (s - ρ)^2)`. -/
theorem hasDerivAt_hadamardPartialFractionSum {s : ℂ}
    (hs : ∀ ρ : CriticalLineZeroAboveFour, s ≠ criticalLinePoint ρ) :
    HasDerivAt hadamardPartialFractionSum
      (∑' ρ : CriticalLineZeroAboveFour, -((1 : ℂ) / (s - criticalLinePoint ρ) ^ 2)) s := by
  classical
  let R : ℝ := ‖s‖ + 1
  have hR_pos : 0 < R := by positivity
  let S : Set CriticalLineZeroAboveFour := {ρ | ‖criticalLinePoint ρ‖ ≤ 4 * R}
  have hS_fin : S.Finite := finite_criticalLineZeros_norm_le (4 * R)
  let F : Finset CriticalLineZeroAboveFour := hS_fin.toFinset
  have hmemF : ∀ ρ : CriticalLineZeroAboveFour, ρ ∈ F ↔ ‖criticalLinePoint ρ‖ ≤ 4 * R := by
    intro ρ; simp [F, S]
  -- Pick r ∈ (0, 1] strictly smaller than half the distance from s to every ρ ∈ F
  have hr_ex : ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ ∀ ρ ∈ F, 2 * r ≤ ‖s - criticalLinePoint ρ‖ := by
    by_cases hFne : F.Nonempty
    · let d : ℝ := F.inf' hFne (fun ρ => ‖s - criticalLinePoint ρ‖)
      have hd_pos : 0 < d := by
        rw [Finset.lt_inf'_iff]
        intro ρ _
        exact norm_pos_iff.mpr (sub_ne_zero.mpr (hs ρ))
      refine ⟨min 1 (d / 2), lt_min (by norm_num) (by linarith), min_le_left _ _, fun ρ hρ => ?_⟩
      have hle : d ≤ ‖s - criticalLinePoint ρ‖ := Finset.inf'_le _ hρ
      have hmin : min 1 (d / 2) ≤ d / 2 := min_le_right _ _
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty] at hFne
      exact ⟨1, by norm_num, le_rfl, fun ρ hρ => by simp [hFne] at hρ⟩
  rcases hr_ex with ⟨r, hr_pos, hr_le1, hr_dist⟩
  -- Construct a summable majorant u on Metric.ball s r
  let u : CriticalLineZeroAboveFour → ℝ :=
    fun ρ => if ρ ∈ F then (r ^ 2)⁻¹ else 4 * (‖criticalLinePoint ρ‖ ^ 2)⁻¹
  have hu_summable : Summable u := by
    have hbase : Summable (fun ρ : CriticalLineZeroAboveFour =>
        4 * (‖criticalLinePoint ρ‖ ^ 2)⁻¹) :=
      summable_criticalLineZeros_inv_norm_sq.mul_left 4
    have hfin_diff : ({ρ : CriticalLineZeroAboveFour | u ρ ≠ 4 * (‖criticalLinePoint ρ‖ ^ 2)⁻¹}).Finite := by
      refine (F.finite_toSet).subset fun ρ hρ => ?_
      by_contra hnot
      have hnot' : ρ ∉ F := Finset.mem_coe.not.mp hnot
      exact hρ (by simp [u, hnot'])
    exact (summable_congr_cofinite (Filter.mem_cofinite.mpr hfin_diff)).mpr hbase
  have hsum_s : Summable (fun ρ : CriticalLineZeroAboveFour =>
      ((1 : ℂ) / (s - criticalLinePoint ρ) + 1 / criticalLinePoint ρ)) :=
    (summable_hadamard_partial_fraction_criticalLine s).of_norm
  refine hasDerivAt_tsum_of_isPreconnected
    (g := fun (ρ : CriticalLineZeroAboveFour) (w : ℂ) =>
      (1 : ℂ) / (w - criticalLinePoint ρ) + 1 / criticalLinePoint ρ)
    (g' := fun (ρ : CriticalLineZeroAboveFour) (w : ℂ) =>
      -((1 : ℂ) / (w - criticalLinePoint ρ) ^ 2))
    hu_summable Metric.isOpen_ball (convex_ball s r).isPreconnected ?_ ?_
    (Metric.mem_ball_self hr_pos) hsum_s (Metric.mem_ball_self hr_pos)
  · intro ρ w hw
    have hw_dist : ‖w - s‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hw
    have hw_ne : w - criticalLinePoint ρ ≠ 0 := by
      by_cases hρF : ρ ∈ F
      · have h1 := hr_dist ρ hρF
        have htri : ‖s - criticalLinePoint ρ‖ - ‖s - w‖ ≤ ‖(s - criticalLinePoint ρ) - (s - w)‖ :=
          norm_sub_norm_le _ _
        have heq : (s - criticalLinePoint ρ) - (s - w) = w - criticalLinePoint ρ := by ring
        rw [heq, norm_sub_rev s w] at htri
        exact norm_ne_zero_iff.mp (by linarith)
      · have hρ_gt : 4 * R < ‖criticalLinePoint ρ‖ := not_le.mp ((hmemF ρ).not.mp hρF)
        have hw_norm : ‖w‖ < R := by
          have htri : ‖w‖ ≤ ‖s‖ + ‖w - s‖ := norm_le_insert' w s
          linarith
        have htri : ‖criticalLinePoint ρ‖ - ‖w‖ ≤ ‖criticalLinePoint ρ - w‖ :=
          norm_sub_norm_le _ _
        rw [norm_sub_rev] at htri
        exact norm_ne_zero_iff.mp (by linarith)
    have hsub : HasDerivAt (fun z : ℂ => z - criticalLinePoint ρ) 1 w :=
      (hasDerivAt_id' w).sub_const _
    have hinv : HasDerivAt (fun z : ℂ => (z - criticalLinePoint ρ)⁻¹)
        (-(1 / (w - criticalLinePoint ρ) ^ 2)) w := by
      convert hsub.inv hw_ne using 1
      ring
    simpa [one_div] using hinv.add_const (1 / criticalLinePoint ρ)
  · intro ρ w hw
    have hw_dist : ‖w - s‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hw
    rw [norm_neg, norm_div, norm_one, norm_pow]
    by_cases hρF : ρ ∈ F
    · simp only [u, hρF, ↓reduceIte]
      have h1 := hr_dist ρ hρF
      have htri : ‖s - criticalLinePoint ρ‖ - ‖s - w‖ ≤ ‖(s - criticalLinePoint ρ) - (s - w)‖ :=
        norm_sub_norm_le _ _
      have heq : (s - criticalLinePoint ρ) - (s - w) = w - criticalLinePoint ρ := by ring
      rw [heq, norm_sub_rev s w] at htri
      have hge_r : r ≤ ‖w - criticalLinePoint ρ‖ := by linarith
      rw [one_div]
      exact inv_anti₀ (sq_pos_of_pos hr_pos) (by nlinarith)
    · simp only [u, hρF, ↓reduceIte]
      have hρ_gt : 4 * R < ‖criticalLinePoint ρ‖ := not_le.mp ((hmemF ρ).not.mp hρF)
      have hw_norm : ‖w‖ < R := by
        have htri : ‖w‖ ≤ ‖s‖ + ‖w - s‖ := norm_le_insert' w s
        linarith
      have htri : ‖criticalLinePoint ρ‖ - ‖w‖ ≤ ‖criticalLinePoint ρ - w‖ :=
        norm_sub_norm_le _ _
      rw [norm_sub_rev] at htri
      have hge_half : ‖criticalLinePoint ρ‖ / 2 ≤ ‖w - criticalLinePoint ρ‖ := by linarith
      have hρ_pos : 0 < ‖criticalLinePoint ρ‖ := by linarith
      have hsq_ge : ‖criticalLinePoint ρ‖ ^ 2 / 4 ≤ ‖w - criticalLinePoint ρ‖ ^ 2 := by nlinarith
      calc (1 : ℝ) / ‖w - criticalLinePoint ρ‖ ^ 2
          ≤ 1 / (‖criticalLinePoint ρ‖ ^ 2 / 4) :=
            div_le_div_of_nonneg_left (by norm_num) (by positivity) hsq_ge
        _ = 4 * (‖criticalLinePoint ρ‖ ^ 2)⁻¹ := by
            field_simp [ne_of_gt hρ_pos]

/-- **HOLOMORPHICITY OF THE HADAMARD PARTIAL-FRACTION SERIES (UNCONDITIONAL)**:
    `hadamardPartialFractionSum` is holomorphic on the complement of
    `{1/2 + I * γ : γ ≥ 4, ζ(1/2 + I * γ) = 0}`. -/
theorem differentiableOn_hadamardPartialFractionSum :
    DifferentiableOn ℂ hadamardPartialFractionSum
      {s : ℂ | ∀ ρ : CriticalLineZeroAboveFour, s ≠ criticalLinePoint ρ} :=
  fun _ hs => (hasDerivAt_hadamardPartialFractionSum hs).differentiableAt.differentiableWithinAt

end ZetaZeroDensityFoundation
