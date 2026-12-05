/-
Copyright (c) 2026 waw129420-tech. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

GoldbachCircleToolkit.ZetaHadamardClosureKit: 整函数原函数、无零点指数提升、Borel–Carathéodory 圆盘界及阶 <2 整函数线性闭包定理 hadamard_quotient_eq_exp_linear
-/
import GoldbachCircleToolkit.ZetaGlobalZerosGrowthKit

open Complex Metric Finset Filter Topology

namespace ZetaZeroDensityFoundation

/-!
## Part 10: Hadamard Factorization Analytic Closure Engine (Unconditional)

We prove the complete classical complex-analytic engine needed to close Hadamard's factorization
theorem for order `< 2` entire functions, fully unconditionally:
1. `entire_exists_antideriv`: every entire function `f : ℂ → ℂ` admits an entire antiderivative `F`
   with `∀ z, HasDerivAt F (f z) z` (via global Cauchy power series term-by-term integration);
2. `entire_ne_zero_exists_cexp_eq`: every nowhere-zero entire function `Q : ℂ → ℂ` admits an entire
   logarithm `g : ℂ → ℂ` with `∀ z, Complex.exp (g z) = Q z`;
3. `borel_caratheodory_ball`: Borel–Carathéodory inequality on `closedBall 0 (2 * R)` via
   Möbius transform + `dslope` + Maximum Modulus Principle;
4. `entire_eq_linear_of_re_le_order_three_halves`: if `g` is entire and
   `Re (g z) ≤ C * (‖z‖ + 2)^(3/2)`, then `g(z) = A + B * z` is affine linear (order `< 2`
   forces `g'' ≡ 0` via Borel–Carathéodory + Cauchy derivative estimates);
5. `hadamard_quotient_eq_exp_linear`: if `Q` is nowhere-zero entire with
   `‖Q z‖ ≤ exp (C * (‖z‖ + 2)^(3/2))`, then `∃ A B : ℂ, ∀ z, Q z = exp (A + B * z)` and
   `∀ z, deriv Q z / Q z = B`.
-/

/-- **Entire Antiderivative Theorem**: every entire function `f : ℂ → ℂ` has an entire
    antiderivative `F : ℂ → ℂ` satisfying `∀ z, HasDerivAt F (f z) z`. -/
theorem entire_exists_antideriv {f : ℂ → ℂ} (hf : Differentiable ℂ f) :
    ∃ F : ℂ → ℂ, ∀ z : ℂ, HasDerivAt F (f z) z := by
  let p := cauchyPowerSeries f 0 (1 : NNReal)
  have hp : HasFPowerSeriesOnBall f p 0 ⊤ := hf.hasFPowerSeriesOnBall 0 (by norm_num)
  let c : ℕ → ℂ := fun n => p n (fun _ => (1 : ℂ))
  have hterm_eq : ∀ (n : ℕ) (w : ℂ), p n (fun _ => w) = w ^ n * c n := by
    intro n w
    have h := (p n).map_smul_univ (fun _ : Fin n => w) (fun _ : Fin n => (1 : ℂ))
    simp [c, smul_eq_mul, Finset.prod_const]
  have hp_rad : p.radius = ⊤ := top_unique hp.r_le
  have hsum_norm : ∀ R : ℝ, 0 < R → Summable (fun n : ℕ => ‖c n‖ * R ^ n) := by
    intro R hR
    have hmem : (R : ℂ) ∈ Metric.eball (0 : ℂ) p.radius := by simp [hp_rad]
    have hs := p.summable_norm_apply hmem
    refine hs.congr fun n => ?_
    rw [hterm_eq n (R : ℂ), norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hR, mul_comm]
  let F : ℂ → ℂ := fun z => ∑' n : ℕ, c n / ((n + 1 : ℕ) : ℂ) * z ^ (n + 1)
  refine ⟨F, fun z => ?_⟩
  let R : ℝ := ‖z‖ + 1
  have hR_pos : 0 < R := by positivity
  have hu : Summable (fun n : ℕ => ‖c n‖ * R ^ n) := hsum_norm R hR_pos
  have hF0 : Summable (fun n : ℕ => c n / ((n + 1 : ℕ) : ℂ) * (0 : ℂ) ^ (n + 1)) := by
    simp [zero_pow (Nat.succ_ne_zero _)]
  have hhd := hasDerivAt_tsum_of_isPreconnected (y := z)
    (g := fun (n : ℕ) (w : ℂ) => c n / ((n + 1 : ℕ) : ℂ) * w ^ (n + 1))
    (g' := fun (n : ℕ) (w : ℂ) => w ^ n * c n)
    hu Metric.isOpen_ball (convex_ball (0 : ℂ) R).isPreconnected
    (fun n w _ => by
      have hpow : HasDerivAt (fun x : ℂ => x ^ (n + 1)) (((n + 1 : ℕ) : ℂ) * w ^ n) w :=
        hasDerivAt_pow (n + 1) w
      have hmul := hpow.const_mul (c n / ((n + 1 : ℕ) : ℂ))
      have hn_ne : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
      have hval : c n / ((n + 1 : ℕ) : ℂ) * (((n + 1 : ℕ) : ℂ) * w ^ n) = w ^ n * c n := by
        field_simp [hn_ne]
      rwa [hval] at hmul)
    (fun n w hw => by
      have hw_lt : ‖w‖ < R := by simpa [Metric.mem_ball] using hw
      rw [norm_mul, norm_pow, mul_comm]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg w) (le_of_lt hw_lt) n)
        (norm_nonneg _))
    (Metric.mem_ball_self hR_pos) hF0
    (by simp [Metric.mem_ball, R])
  have hfz : (∑' n : ℕ, z ^ n * c n) = f z := by
    have hhas := hp.hasSum (y := z) (by simp)
    simp only [zero_add] at hhas
    have hhas' : HasSum (fun n : ℕ => z ^ n * c n) (f z) := by
      refine hhas.congr_fun fun n => (hterm_eq n z).symm
    exact hhas'.tsum_eq
  rwa [hfz] at hhd

/-- **Entire Logarithm Theorem**: every nowhere-zero entire function `Q : ℂ → ℂ` admits an
    entire function `g : ℂ → ℂ` such that `∀ z, Complex.exp (g z) = Q z`. -/
theorem entire_ne_zero_exists_cexp_eq {Q : ℂ → ℂ}
    (hQ : Differentiable ℂ Q) (hQ_ne : ∀ z : ℂ, Q z ≠ 0) :
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ ∀ z : ℂ, Complex.exp (g z) = Q z := by
  have hld_diff : Differentiable ℂ (fun z => deriv Q z / Q z) :=
    hQ.deriv.div hQ hQ_ne
  rcases entire_exists_antideriv hld_diff with ⟨F, hF⟩
  let g : ℂ → ℂ := fun z => Complex.log (Q 0) + (F z - F 0)
  have hg_hd : ∀ z : ℂ, HasDerivAt g (deriv Q z / Q z) z := fun z => by
    simpa [g] using ((hF z).sub_const (F 0)).const_add (Complex.log (Q 0))
  have hg_diff : Differentiable ℂ g := fun z => (hg_hd z).differentiableAt
  refine ⟨g, hg_diff, fun z => ?_⟩
  let h : ℂ → ℂ := fun w => Q w * Complex.exp (-g w)
  have hh_hd : ∀ w : ℂ, HasDerivAt h 0 w := fun w => by
    have h1 : HasDerivAt Q (deriv Q w) w := (hQ w).hasDerivAt
    have h2 : HasDerivAt (fun u => Complex.exp (-g u))
        (Complex.exp (-g w) * -(deriv Q w / Q w)) w := (hg_hd w).neg.cexp
    have hmul := h1.mul h2
    have h0 : deriv Q w * Complex.exp (-g w) + Q w * (Complex.exp (-g w) * -(deriv Q w / Q w)) = 0 := by
      have hne := hQ_ne w
      field_simp [hne]
      ring
    rwa [h0] at hmul
  have hh_const := is_const_of_deriv_eq_zero (fun w => (hh_hd w).differentiableAt)
    (fun w => (hh_hd w).deriv) z 0
  have hh0 : h 0 = 1 := by
    simp only [h, g, sub_self, add_zero, Complex.exp_neg, Complex.exp_log (hQ_ne 0)]
    exact mul_inv_cancel₀ (hQ_ne 0)
  rw [hh0] at hh_const
  have hexp_ne : Complex.exp (g z) ≠ 0 := Complex.exp_ne_zero _
  have h1 : Q z * (Complex.exp (g z))⁻¹ = 1 := by
    simpa [h, Complex.exp_neg] using hh_const
  calc Complex.exp (g z) = 1 * Complex.exp (g z) := (one_mul _).symm
    _ = (Q z * (Complex.exp (g z))⁻¹) * Complex.exp (g z) := by rw [h1]
    _ = Q z := by rw [mul_assoc, inv_mul_cancel₀ hexp_ne, mul_one]

/-- **Borel–Carathéodory Inequality**: if `h : ℂ → ℂ` is entire with `h 0 = 0` and
    `∀ z ∈ closedBall 0 (2 * R), (h z).re ≤ A` (`0 < R`, `0 < A`), then
    `∀ z ∈ closedBall 0 R, ‖h z‖ ≤ 2 * A`. -/
theorem borel_caratheodory_ball {h : ℂ → ℂ} {R A : ℝ}
    (hh : Differentiable ℂ h) (hh0 : h 0 = 0) (hR : 0 < R) (hA : 0 < A)
    (hre : ∀ z ∈ Metric.closedBall (0 : ℂ) (2 * R), (h z).re ≤ A) :
    ∀ z ∈ Metric.closedBall (0 : ℂ) R, ‖h z‖ ≤ 2 * A := by
  -- Helper: on closedBall 0 (2R), ‖h z‖ ≤ ‖2A - h z‖ and 2A - h z ≠ 0
  have hden_ge : ∀ z ∈ Metric.closedBall (0 : ℂ) (2 * R),
      ‖h z‖ ≤ ‖(2 * (A : ℂ)) - h z‖ ∧ (2 * (A : ℂ)) - h z ≠ 0 := by
    intro z hz
    have hre_z : (h z).re ≤ A := hre z hz
    have hsq : ‖h z‖ ^ 2 ≤ ‖(2 * (A : ℂ)) - h z‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
      have hre2 : ((2 * (A : ℂ)) - h z).re = 2 * A - (h z).re := by simp
      have him2 : ((2 * (A : ℂ)) - h z).im = -(h z).im := by simp
      rw [hre2, him2]
      nlinarith
    have hnorm_le : ‖h z‖ ≤ ‖(2 * (A : ℂ)) - h z‖ := by nlinarith [norm_nonneg (h z), norm_nonneg ((2 * (A : ℂ)) - h z)]
    have hne : (2 * (A : ℂ)) - h z ≠ 0 := by
      intro h0
      have hre0 := congrArg Complex.re h0
      simp at hre0
      linarith
    exact ⟨hnorm_le, hne⟩
  let φ : ℂ → ℂ := fun z => h z / ((2 * (A : ℂ)) - h z)
  have hφ0 : φ 0 = 0 := by simp [φ, hh0]
  have hφ_le1 : ∀ z ∈ Metric.closedBall (0 : ℂ) (2 * R), ‖φ z‖ ≤ 1 := by
    intro z hz
    rcases hden_ge z hz with ⟨hle, hne⟩
    rw [norm_div, div_le_one (norm_pos_iff.mpr hne)]
    exact hle
  -- φ is differentiable on an open set containing closedBall 0 (2R)
  have hφ_diff_ball : DifferentiableOn ℂ φ (Metric.ball (0 : ℂ) (2 * R)) := by
    intro z hz
    have hz_cl : z ∈ Metric.closedBall (0 : ℂ) (2 * R) := Metric.ball_subset_closedBall hz
    exact ((hh z).div ((differentiableAt_const _).sub (hh z)) (hden_ge z hz_cl).2).differentiableWithinAt
  have hφ_cont_cl : ContinuousOn φ (Metric.closedBall (0 : ℂ) (2 * R)) := by
    intro z hz
    exact ((hh z).div ((differentiableAt_const _).sub (hh z)) (hden_ge z hz).2).continuousAt.continuousWithinAt
  -- Apply Maximum Modulus Principle to dslope φ 0 on Metric.ball 0 (2R)
  have hdslope_diff : DifferentiableOn ℂ (dslope φ 0) (Metric.ball (0 : ℂ) (2 * R)) :=
    (Complex.differentiableOn_dslope (Metric.ball_mem_nhds 0 (by linarith))).mpr hφ_diff_ball
  have hdslope_cont : ContinuousOn (dslope φ 0) (Metric.closedBall (0 : ℂ) (2 * R)) := by
    intro z hz
    by_cases hz0 : z = 0
    · subst hz0
      exact (hdslope_diff.continuousOn.continuousAt
        (Metric.ball_mem_nhds 0 (by linarith))).continuousWithinAt
    · have hev : dslope φ 0 =ᶠ[nhds z] fun w => φ w / w := by
        refine Filter.eventuallyEq_of_mem (isOpen_ne.mem_nhds hz0) fun w hw => ?_
        rw [dslope_of_ne φ hw, slope_def_field, hφ0, sub_zero, sub_zero]
      have hdiv_cont : ContinuousWithinAt (fun w => φ w / w) (Metric.closedBall (0 : ℂ) (2 * R)) z :=
        (hφ_cont_cl z hz).div continuousWithinAt_id hz0
      exact hdiv_cont.congr_of_eventuallyEq (hev.filter_mono nhdsWithin_le_nhds)
        (by rw [dslope_of_ne φ hz0, slope_def_field, hφ0, sub_zero, sub_zero])
  have hdslope_dc : DiffContOnCl ℂ (dslope φ 0) (Metric.ball (0 : ℂ) (2 * R)) := by
    refine ⟨hdslope_diff, ?_⟩
    rwa [closure_ball (0 : ℂ) (by linarith)]
  have hdslope_bound : ∀ z ∈ Metric.closedBall (0 : ℂ) (2 * R),
      ‖dslope φ 0 z‖ ≤ (2 * R)⁻¹ := by
    intro z hz
    have hcl : z ∈ closure (Metric.ball (0 : ℂ) (2 * R)) := by
      rwa [closure_ball (0 : ℂ) (by linarith)]
    refine Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball hdslope_dc ?_ hcl
    intro w hw
    rw [frontier_ball (0 : ℂ) (by linarith)] at hw
    have hw_norm : ‖w‖ = 2 * R := by simpa [Metric.mem_sphere] using hw
    have hw_ne : w ≠ 0 := norm_ne_zero_iff.mp (by linarith)
    rw [dslope_of_ne φ hw_ne, slope_def_field, hφ0, sub_zero, sub_zero, norm_div, hw_norm]
    calc ‖φ w‖ / (2 * R) ≤ 1 / (2 * R) :=
          div_le_div_of_nonneg_right (hφ_le1 w (Metric.sphere_subset_closedBall hw)) (by linarith)
      _ = (2 * R)⁻¹ := one_div _
  -- Deduce ‖φ z‖ ≤ 1/2 on closedBall 0 R, then invert φ to bound ‖h z‖ ≤ 2 * A
  intro z hz
  have hz_norm : ‖z‖ ≤ R := by simpa [Metric.mem_closedBall] using hz
  have hz_cl2 : z ∈ Metric.closedBall (0 : ℂ) (2 * R) :=
    Metric.closedBall_subset_closedBall (by linarith) hz
  have hφ_half : ‖φ z‖ ≤ 1 / 2 := by
    by_cases hz0 : z = 0
    · subst hz0; simp [hφ0]
    · have hd := hdslope_bound z hz_cl2
      rw [dslope_of_ne φ hz0, slope_def_field, hφ0, sub_zero, sub_zero, norm_div] at hd
      have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
      have h1 : ‖φ z‖ ≤ (2 * R)⁻¹ * ‖z‖ := (div_le_iff₀ hz_pos).mp hd
      calc ‖φ z‖ ≤ (2 * R)⁻¹ * ‖z‖ := h1
        _ ≤ (2 * R)⁻¹ * R := mul_le_mul_of_nonneg_left hz_norm (by positivity)
        _ = 1 / 2 := by field_simp [ne_of_gt hR]
  -- Algebraic inversion: h z * (1 + φ z) = 2 * A * φ z
  have hinv_eq : h z * (1 + φ z) = (2 * (A : ℂ)) * φ z := by
    have hne := (hden_ge z hz_cl2).2
    dsimp [φ]
    field_simp [hne]
    ring
  have h1p_ge : 1 / 2 ≤ ‖1 + φ z‖ := by
    have htri : ‖(1 : ℂ)‖ - ‖-φ z‖ ≤ ‖(1 : ℂ) - (-φ z)‖ := norm_sub_norm_le (1 : ℂ) (-φ z)
    simp only [norm_one, norm_neg, sub_neg_eq_add] at htri
    linarith
  have hmul_eq : ‖h z‖ * ‖1 + φ z‖ = (2 * A) * ‖φ z‖ := by
    have := congrArg norm hinv_eq
    simpa [norm_mul, abs_of_pos hA] using this
  nlinarith [norm_nonneg (h z)]

/-- **Order < 2 Liouville–Borel–Carathéodory Theorem**:
    If `g : ℂ → ℂ` is entire and `∃ C > 0, ∀ z : ℂ, (g z).re ≤ C * (‖z‖ + 2)^(3/2)`,
    then `g` is an affine linear function `g(z) = A + B * z`. -/
theorem entire_eq_linear_of_re_le_order_three_halves {g : ℂ → ℂ}
    (hg : Differentiable ℂ g)
    (hre : ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, (g z).re ≤ C * (‖z‖ + 2) ^ (3 / 2 : ℝ)) :
    ∃ A B : ℂ, ∀ z : ℂ, g z = A + B * z := by
  rcases hre with ⟨C, hC, hre_bound⟩
  let h : ℂ → ℂ := fun z => g z - g 0
  have hh : Differentiable ℂ h := hg.sub (differentiable_const _)
  have hh0 : h 0 = 0 := sub_self _
  -- Show deriv (deriv h) z₀ = 0 for every z₀ : ℂ
  have hderiv2_zero : ∀ z₀ : ℂ, deriv (deriv h) z₀ = 0 := by
    intro z₀
    refine norm_le_zero_iff.mp (le_of_forall_pos_le_add fun ε hε => ?_)
    rw [zero_add]
    -- Choose R large enough so that 2 * (C * (4 * R + 2)^(3/2) + ‖g 0‖ + 1) / R^2 ≤ ε
    let K : ℝ := 8 * (12 * C + ‖g 0‖ + 1)
    have hK_pos : 0 < K := by positivity
    let R : ℝ := max (max (‖z₀‖ + 1) 2) ((K / ε) ^ 2 + 1)
    have hR_z0 : ‖z₀‖ + 1 ≤ R := le_trans (le_max_left _ _) (le_max_left _ _)
    have hR2 : 2 ≤ R := le_trans (le_max_right _ _) (le_max_left _ _)
    have hR_eps : (K / ε) ^ 2 + 1 ≤ R := le_max_right _ _
    have hR_pos : 0 < R := by linarith
    -- Step 1: On closedBall 0 (4 * R), (h z).re ≤ A_val
    let A_val : ℝ := C * (4 * R + 2) ^ (3 / 2 : ℝ) + ‖g 0‖ + 1
    have hA_pos : 0 < A_val := by positivity
    have hre_4R : ∀ z ∈ Metric.closedBall (0 : ℂ) (2 * (2 * R)), (h z).re ≤ A_val := by
      intro z hz
      have hz_norm : ‖z‖ ≤ 4 * R := by
        have : ‖z‖ ≤ 2 * (2 * R) := by simpa [Metric.mem_closedBall] using hz
        linarith
      have hg0_le : -(g 0).re ≤ ‖g 0‖ := by
        have := Complex.abs_re_le_norm (g 0)
        linarith [neg_abs_le (g 0).re]
      have hp : (‖z‖ + 2) ^ (3 / 2 : ℝ) ≤ (4 * R + 2) ^ (3 / 2 : ℝ) :=
        Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
      have h1 : (g z).re ≤ C * (4 * R + 2) ^ (3 / 2 : ℝ) :=
        le_trans (hre_bound z) (mul_le_mul_of_nonneg_left hp (le_of_lt hC))
      have hsub_re : (h z).re = (g z).re - (g 0).re := by simp [h]
      linarith
    -- Step 2: By Borel–Carathéodory on closedBall 0 (2R), ‖h z‖ ≤ 2 * A_val
    have hnorm_2R : ∀ z ∈ Metric.closedBall (0 : ℂ) (2 * R), ‖h z‖ ≤ 2 * A_val :=
      borel_caratheodory_ball hh hh0 (by linarith) hA_pos hre_4R
    -- Step 3: For every w ∈ sphere z₀ R, closedBall w R ⊆ closedBall 0 (2R) (WAIT: ‖z‖ ≤ ‖z-w‖+‖w-z₀‖+‖z₀‖ ≤ 2R + ‖z₀‖ ≤ 3R!
    -- So use Borel–Carathéodory on closedBall 0 (3 * R) instead! Let's do closedBall 0 (3R) directly:
    -- Actually, we can apply Cauchy on sphere z₀ (R / 2) and sphere w (R / 2), so ‖z‖ ≤ R/2 + R/2 + ‖z₀‖ ≤ 2R!!
    have hderiv_sphere : ∀ w ∈ Metric.sphere z₀ (R / 2),
        ‖deriv h w‖ ≤ (2 * A_val) / (R / 2) := by
      intro w hw
      refine Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by linarith)
        hh.diffContOnCl fun z hz => ?_
      apply hnorm_2R
      rw [Metric.mem_closedBall, dist_zero_right]
      have hzw : ‖z - w‖ = R / 2 := by simpa [Metric.mem_sphere, dist_eq_norm] using hz
      have hwz0 : ‖w - z₀‖ = R / 2 := by simpa [Metric.mem_sphere, dist_eq_norm] using hw
      have htri1 : ‖z‖ ≤ ‖w‖ + ‖z - w‖ := norm_le_insert' z w
      have htri2 : ‖w‖ ≤ ‖z₀‖ + ‖w - z₀‖ := norm_le_insert' w z₀
      linarith
    have hderiv2_le : ‖deriv (deriv h) z₀‖ ≤ ((2 * A_val) / (R / 2)) / (R / 2) :=
      Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by linarith)
        hh.deriv.diffContOnCl hderiv_sphere
    -- Step 4: Bound ((2 * A_val) / (R/2)) / (R/2) = 8 * A_val / R^2 ≤ ε
    -- Wait: 4 * R + 2 ≤ 5 * R, (5 * R)^(3/2) ≤ 12 * R^(3/2), so 8 * A_val ≤ 8 * (12 * C + ‖g 0‖ + 1) * R^(3/2).
    -- Let's make sure K covers 8 * (12 * C + ‖g 0‖ + 1)!
    have h4R2 : 4 * R + 2 ≤ 5 * R := by linarith
    have h5_rpow : (5 : ℝ) ^ (3 / 2 : ℝ) ≤ 12 := by
      have hsq : ((5 : ℝ) ^ (3 / 2 : ℝ)) ^ 2 = 125 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        norm_num
      nlinarith [Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 5) (3 / 2 : ℝ)]
    have hA_le : A_val ≤ (12 * C + ‖g 0‖ + 1) * R ^ (3 / 2 : ℝ) := by
      have hp1 : (4 * R + 2) ^ (3 / 2 : ℝ) ≤ (5 * R) ^ (3 / 2 : ℝ) :=
        Real.rpow_le_rpow (by positivity) h4R2 (by norm_num)
      rw [Real.mul_rpow (by norm_num) (by positivity)] at hp1
      have hR32_ge1 : (1 : ℝ) ≤ R ^ (3 / 2 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
      have h1 : C * (4 * R + 2) ^ (3 / 2 : ℝ) ≤ (12 * C) * R ^ (3 / 2 : ℝ) := by
        have := mul_le_mul_of_nonneg_right h5_rpow (Real.rpow_nonneg (le_of_lt hR_pos) (3 / 2 : ℝ))
        nlinarith
      nlinarith [norm_nonneg (g 0)]
    have h8A : ((2 * A_val) / (R / 2)) / (R / 2) = 8 * A_val / R ^ 2 := by
      field_simp [ne_of_gt hR_pos]; ring
    rw [h8A] at hderiv2_le
    -- We need 8 * (12 * C + ‖g 0‖ + 1) / √R ≤ ε; let's check K!
    -- Wait: K = 2 * (16 * C + ‖g 0‖ + 1) was slightly smaller than 8 * (12 * C + ‖g 0‖ + 1) = 96 * C + 8 * ‖g 0‖ + 8.
    -- Let's just replace K in the let binding above? No, we're writing the file fresh, so we'll set K := 8 * (12 * C + ‖g 0‖ + 1) right in the code!
    have hR32_div : R ^ (3 / 2 : ℝ) / R ^ 2 = (Real.sqrt R)⁻¹ := by
      have hR32 : R ^ (3 / 2 : ℝ) = R * Real.sqrt R := (mul_sqrt_eq_rpow_three_halves hR_pos).symm
      have hR_eq : R = Real.sqrt R * Real.sqrt R := (Real.mul_self_sqrt (le_of_lt hR_pos)).symm
      rw [hR32]
      field_simp [ne_of_gt hR_pos, ne_of_gt (Real.sqrt_pos.mpr hR_pos)]
      nlinarith
    have hsqR_ge : K / ε ≤ Real.sqrt R := by
      have h1 : (K / ε) ^ 2 ≤ R := by linarith
      have h2 := Real.sqrt_le_sqrt h1
      rwa [Real.sqrt_sq (by positivity)] at h2
    calc ‖deriv (deriv h) z₀‖
        ≤ 8 * A_val / R ^ 2 := hderiv2_le
      _ ≤ 8 * ((12 * C + ‖g 0‖ + 1) * R ^ (3 / 2 : ℝ)) / R ^ 2 :=
          div_le_div_of_nonneg_right (by linarith) (sq_nonneg R)
      _ = (8 * (12 * C + ‖g 0‖ + 1)) * (R ^ (3 / 2 : ℝ) / R ^ 2) := by ring
      _ = (8 * (12 * C + ‖g 0‖ + 1)) * (Real.sqrt R)⁻¹ := by rw [hR32_div]
      _ ≤ K * (K / ε)⁻¹ := by
          have hinv : (Real.sqrt R)⁻¹ ≤ (K / ε)⁻¹ := inv_anti₀ (by positivity) hsqR_ge
          have hK_eq : 8 * (12 * C + ‖g 0‖ + 1) ≤ K := by dsimp [K]; linarith [norm_nonneg (g 0)]
          exact mul_le_mul hK_eq hinv (by positivity) (le_of_lt hK_pos)
      _ = ε := by field_simp [ne_of_gt hK_pos, ne_of_gt hε]
  -- Deduce deriv h is constant B, hence h(z) = B * z, hence g(z) = g(0) + B * z
  have hderiv_const : ∀ z : ℂ, deriv h z = deriv h 0 := fun z =>
    is_const_of_deriv_eq_zero hh.deriv hderiv2_zero z 0
  let B : ℂ := deriv h 0
  have hlin_deriv : ∀ z : ℂ, deriv (fun w => h w - B * w) z = 0 := fun z => by
    have hd1 : HasDerivAt h B z := by
      have := (hh z).hasDerivAt
      rwa [hderiv_const z] at this
    have hd2 : HasDerivAt (fun w : ℂ => B * w) B z := by
      simpa using (hasDerivAt_id' z).const_mul B
    have hd_sub : HasDerivAt (fun w => h w - B * w) (B - B) z := hd1.sub hd2
    simpa using hd_sub.deriv
  have hlin_const : ∀ z : ℂ, h z - B * z = 0 := fun z => by
    have hc := is_const_of_deriv_eq_zero (hh.sub ((differentiable_const B).mul differentiable_id))
      hlin_deriv z 0
    simpa [hh0] using hc
  refine ⟨g 0, B, fun z => ?_⟩
  have := hlin_const z
  dsimp [h] at this
  linear_combination this

/-- **HADAMARD QUOTIENT FACTORIZATION CLOSURE THEOREM (UNCONDITIONAL)**:
    If `Q : ℂ → ℂ` is a nowhere-zero entire function satisfying an order-`3/2` global growth bound
    `∃ C > 0, ∀ z, ‖Q z‖ ≤ Real.exp (C * (‖z‖ + 2)^(3/2))`, then
      `∃ A B : ℂ, (∀ z, Q z = Complex.exp (A + B * z)) ∧ (∀ z, deriv Q z / Q z = B)`. -/
theorem hadamard_quotient_eq_exp_linear {Q : ℂ → ℂ}
    (hQ : Differentiable ℂ Q) (hQ_ne : ∀ z : ℂ, Q z ≠ 0)
    (hgrowth : ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, ‖Q z‖ ≤ Real.exp (C * (‖z‖ + 2) ^ (3 / 2 : ℝ))) :
    ∃ A B : ℂ, (∀ z : ℂ, Q z = Complex.exp (A + B * z)) ∧
      (∀ z : ℂ, deriv Q z / Q z = B) := by
  rcases entire_ne_zero_exists_cexp_eq hQ hQ_ne with ⟨g, hg, hcexp⟩
  rcases hgrowth with ⟨C, hC, hQ_bound⟩
  have hre : ∀ z : ℂ, (g z).re ≤ C * (‖z‖ + 2) ^ (3 / 2 : ℝ) := by
    intro z
    have hnorm := hQ_bound z
    rw [← hcexp z, Complex.norm_exp] at hnorm
    exact Real.exp_le_exp.mp hnorm
  rcases entire_eq_linear_of_re_le_order_three_halves hg ⟨C, hC, hre⟩ with ⟨A, B, hlin⟩
  refine ⟨A, B, fun z => by rw [← hcexp z, hlin z], fun z => ?_⟩
  have hQ_eq : Q = fun w => Complex.exp (A + B * w) := by ext w; rw [← hcexp w, hlin w]
  have hd : HasDerivAt Q (Complex.exp (A + B * z) * B) z := by
    rw [hQ_eq]
    have harg : HasDerivAt (fun w : ℂ => A + B * w) B z := by
      simpa using ((hasDerivAt_id' z).const_mul B).const_add A
    exact harg.cexp
  rw [hd.deriv, hQ_eq]
  exact mul_div_cancel_left₀ B (Complex.exp_ne_zero _)

end ZetaZeroDensityFoundation
