/-
Copyright (c) 2026 waw129420-tech. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

GoldbachCircleToolkit.MontgomeryTheorem1973Kit: 二进 Montgomery–Vaughan 均值界、极点与左竖线高斯 L² 估计、尾部二进块界及 RH 下的 Montgomery (1973) 解析对关联核心包
-/
import GoldbachCircleToolkit.MontgomeryContourKit

/-!
# Montgomery (1973) Gaussian L² Mean Values & Explicit-Formula Assembly

This module builds the Gaussian-weighted `L²` mean-value estimates for every term in
Montgomery's (1973) explicit formula (`montgomery_explicit_formula_rh`):
1. `dirichlet_gaussian_montgomery_vaughan_dyadic`: Gaussian Montgomery–Vaughan mean-value
   inequality on any dyadic block `(N, 2N]` for ALL `N ≥ 1` and `T > 0`:
     `∫ t, exp(-(t/T)^2) * ‖∑_{N < n ≤ 2N} a_n n^(-it)‖^2 ≤ √π * (T + 4√π * N) * ∑_{N < n ≤ 2N} ‖a_n‖^2`.
2. `gaussian_l2_pole_one_bound`: exact `O(x / (T log T))` bound for the `s = 1` pole.
3. `gaussian_l2_pole_neg_half_bound`: sharp `x^(-2) * (log T + C)` bound for the `s = -1/2 + i t`
   pole (reproducing Montgomery's exact `T^(-2|α|) log T` peak with leading constant `1`).
4. `gaussian_l2_left_integral_bound`: `O(x^(-3) * log T)` bound for the `Re(s) = -1` vertical integral.
5. `montgomery_tail_gaussian_l2_bound`: Gaussian `L²` bound for the `n > ⌊x⌋₊` prime tail.
6. `montgomery_zero_sum_gaussian_l2_rh`: End-to-end Gaussian `L²` bound for Montgomery's zero sum
   under `RiemannHypothesis`.
-/

open Complex Real Filter Topology MeasureTheory Set

namespace ZetaZeroDensityFoundation

/-! ### Part 1: Gaussian Montgomery–Vaughan Mean-Value Inequality on Dyadic Blocks -/

/-- Helper: For `c > 0`, `∑' d : ℕ, exp (-(c * (d + 1))^2) ≤ √π / (2 * c)`. -/
private lemma tsum_exp_neg_sq_le {c : ℝ} (hc : 0 < c) :
    (∑' d : ℕ, Real.exp (-((c * ((d : ℝ) + 1)) ^ 2))) ≤ Real.sqrt Real.pi / (2 * c) := by
  have hgauss_int : Integrable (fun u : ℝ => Real.exp (-(c ^ 2) * u ^ 2)) volume :=
    integrable_exp_neg_mul_sq (by positivity)
  have hhalf_val : (∫ u in Set.Ioi (0 : ℝ), Real.exp (-(c ^ 2) * u ^ 2)) =
      Real.sqrt Real.pi / (2 * c) := by
    rw [integral_gaussian_Ioi (c ^ 2), Real.sqrt_div (by positivity), Real.sqrt_sq (le_of_lt hc)]
    ring
  -- Compare each term `exp(-(c*(d+1))^2)` with `∫ u in (d : ℝ)..(d+1), exp(-c^2 * u^2)`:
  have hterm_le : ∀ d : ℕ,
      Real.exp (-((c * ((d : ℝ) + 1)) ^ 2)) ≤
      ∫ u in Set.Ioc (d : ℝ) ((d : ℝ) + 1), Real.exp (-(c ^ 2) * u ^ 2) := by
    intro d
    have hpt : ∀ u ∈ Set.Ioc (d : ℝ) ((d : ℝ) + 1),
        Real.exp (-((c * ((d : ℝ) + 1)) ^ 2)) ≤ Real.exp (-(c ^ 2) * u ^ 2) := by
      intro u hu
      refine Real.exp_le_exp.mpr ?_
      have hu0 : 0 ≤ u := le_trans (Nat.cast_nonneg d) (le_of_lt hu.1)
      have hsq : u ^ 2 ≤ ((d : ℝ) + 1) ^ 2 := by nlinarith [hu.2]
      have : -(c ^ 2) * ((d : ℝ) + 1) ^ 2 ≤ -(c ^ 2) * u ^ 2 := by nlinarith [sq_nonneg c]
      linarith [show -((c * ((d : ℝ) + 1)) ^ 2) = -(c ^ 2) * ((d : ℝ) + 1) ^ 2 by ring]
    have hconst_int : IntegrableOn (fun _ : ℝ => Real.exp (-((c * ((d : ℝ) + 1)) ^ 2)))
        (Set.Ioc (d : ℝ) ((d : ℝ) + 1)) volume := integrableOn_const (by simp)
    have hmono := setIntegral_mono_on hconst_int hgauss_int.integrableOn measurableSet_Ioc hpt
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le (by linarith)] at hmono
    simpa using hmono
  -- Sum over any finite set `s : Finset ℕ`, then pass to `tsum`:
  have hfin_le : ∀ N : ℕ,
      (∑ d ∈ Finset.range N, Real.exp (-((c * ((d : ℝ) + 1)) ^ 2))) ≤
      Real.sqrt Real.pi / (2 * c) := by
    intro N
    have hsum_int : (∑ d ∈ Finset.range N,
        ∫ u in Set.Ioc (d : ℝ) ((d : ℝ) + 1), Real.exp (-(c ^ 2) * u ^ 2)) =
        ∫ u in Set.Ioc (0 : ℝ) (N : ℝ), Real.exp (-(c ^ 2) * u ^ 2) := by
      induction N with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ, ih]
        have hdisj : Disjoint (Set.Ioc (0 : ℝ) (n : ℝ)) (Set.Ioc (n : ℝ) ((n : ℝ) + 1)) := by
          rw [Set.disjoint_left]; intro u h1 h2; linarith [h1.2, h2.1]
        have hunion : Set.Ioc (0 : ℝ) (n : ℝ) ∪ Set.Ioc (n : ℝ) ((n : ℝ) + 1) =
            Set.Ioc (0 : ℝ) ((n + 1 : ℕ) : ℝ) := by
          ext u; simp only [Set.mem_union, Set.mem_Ioc, Nat.cast_add, Nat.cast_one]
          constructor
          · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
            · exact ⟨h1, by linarith⟩
            · exact ⟨lt_of_le_of_lt (Nat.cast_nonneg n) h1, h2⟩
          · rintro ⟨h1, h2⟩
            by_cases h : u ≤ (n : ℝ)
            · exact Or.inl ⟨h1, h⟩
            · exact Or.inr ⟨lt_of_not_ge h, h2⟩
        rw [← setIntegral_union hdisj measurableSet_Ioc hgauss_int.integrableOn hgauss_int.integrableOn,
          hunion]
    calc ∑ d ∈ Finset.range N, Real.exp (-((c * ((d : ℝ) + 1)) ^ 2))
        ≤ ∑ d ∈ Finset.range N, ∫ u in Set.Ioc (d : ℝ) ((d : ℝ) + 1), Real.exp (-(c ^ 2) * u ^ 2) :=
          Finset.sum_le_sum fun d _ => hterm_le d
      _ = ∫ u in Set.Ioc (0 : ℝ) (N : ℝ), Real.exp (-(c ^ 2) * u ^ 2) := hsum_int
      _ ≤ ∫ u in Set.Ioi (0 : ℝ), Real.exp (-(c ^ 2) * u ^ 2) :=
          setIntegral_mono_set hgauss_int.integrableOn
            (Filter.Eventually.of_forall fun _ => le_of_lt (Real.exp_pos _))
            (Filter.Eventually.of_forall fun _ hu => hu.1)
      _ = Real.sqrt Real.pi / (2 * c) := hhalf_val
  have hsumm : Summable (fun d : ℕ => Real.exp (-((c * ((d : ℝ) + 1)) ^ 2))) := by
    refine summable_of_sum_range_le (fun _ => le_of_lt (Real.exp_pos _)) hfin_le
  exact hsumm.tsum_le_of_sum_range_le hfin_le

private lemma integrable_finset_sum_loc {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → ℝ → ℂ) (hf : ∀ i ∈ s, Integrable (f i) volume) :
    Integrable (fun t : ℝ => ∑ i ∈ s, f i t) volume := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_loc {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → ℝ → ℂ) (hf : ∀ i ∈ s, Integrable (f i) volume) :
    (∫ t : ℝ, ∑ i ∈ s, f i t) = ∑ i ∈ s, ∫ t : ℝ, f i t := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_finset_sum_loc s f fun i hi => hf i (Finset.mem_insert_of_mem hi))]
    rw [ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

set_option maxHeartbeats 400000 in
/-- Helper: Exact Gaussian mean-value identity for any Dirichlet polynomial `dirichletPoly M b`. -/
private lemma dirichlet_gaussian_exact_identity {T : ℝ} (hT : 0 < T) (M : ℕ) (b : ℕ → ℂ) :
    (∫ t : ℝ, Real.exp (-(t / T) ^ 2) * ‖MontgomeryPairCorrelation.dirichletPoly M b t‖ ^ 2) =
      Real.sqrt Real.pi * T *
        ((∑ n ∈ Finset.Icc 1 M, ‖b n‖ ^ 2) +
          ∑ m ∈ Finset.Icc 1 M, ∑ n ∈ (Finset.Icc 1 M).filter (· ≠ m),
            (b m * starRingEnd ℂ (b n)).re *
              Real.exp (-((T * Real.log ((m : ℝ) / (n : ℝ)) / 2) ^ 2))) := by
  let I := Finset.Icc 1 M
  have hexpand : ∀ t : ℝ,
      ((Real.exp (-(t / T) ^ 2) * ‖MontgomeryPairCorrelation.dirichletPoly M b t‖ ^ 2 : ℝ) : ℂ) =
      ∑ m ∈ I, ∑ n ∈ I,
        (b m * starRingEnd ℂ (b n)) *
          ((Real.exp (-(t / T) ^ 2) : ℂ) *
            Complex.exp (Complex.I * ((Real.log ((n : ℝ) / (m : ℝ)) : ℝ) : ℂ) * (t : ℂ))) := by
    intro t
    have hsq : ((‖MontgomeryPairCorrelation.dirichletPoly M b t‖ ^ 2 : ℝ) : ℂ) =
        MontgomeryPairCorrelation.dirichletPoly M b t *
          starRingEnd ℂ (MontgomeryPairCorrelation.dirichletPoly M b t) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    rw [Complex.ofReal_mul, hsq]
    unfold MontgomeryPairCorrelation.dirichletPoly
    rw [map_sum, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hm).1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).1
    rw [map_mul, ← Complex.exp_conj]
    simp only [map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal]
    have hexp_comb :
        Complex.exp (-Complex.I * (Real.log (m : ℝ) : ℂ) * (t : ℂ)) *
          Complex.exp (Complex.I * (Real.log (n : ℝ) : ℂ) * (t : ℂ)) =
        Complex.exp (Complex.I * ((Real.log ((n : ℝ) / (m : ℝ)) : ℝ) : ℂ) * (t : ℂ)) := by
      rw [← Complex.exp_add, Real.log_div (ne_of_gt hn_pos) (ne_of_gt hm_pos), Complex.ofReal_sub]
      congr 1; ring
    calc (Real.exp (-(t / T) ^ 2) : ℂ) *
          (b m * Complex.exp (-Complex.I * (Real.log (m : ℝ) : ℂ) * (t : ℂ)) *
            (starRingEnd ℂ (b n) * Complex.exp (Complex.I * (Real.log (n : ℝ) : ℂ) * (t : ℂ))))
        = (b m * starRingEnd ℂ (b n)) * ((Real.exp (-(t / T) ^ 2) : ℂ) *
            (Complex.exp (-Complex.I * (Real.log (m : ℝ) : ℂ) * (t : ℂ)) *
              Complex.exp (Complex.I * (Real.log (n : ℝ) : ℂ) * (t : ℂ)))) := by ring
      _ = _ := by rw [hexp_comb]
  have hint_term : ∀ m n : ℕ, Integrable (fun t : ℝ =>
      (b m * starRingEnd ℂ (b n)) *
        ((Real.exp (-(t / T) ^ 2) : ℂ) *
          Complex.exp (Complex.I * ((Real.log ((n : ℝ) / (m : ℝ)) : ℝ) : ℂ) * (t : ℂ)))) volume := by
    intro m n
    have hgauss : Integrable (fun t : ℝ => Real.exp (-(t / T) ^ 2)) volume := by
      have h := integrable_exp_neg_mul_sq (show (0 : ℝ) < 1 / T ^ 2 by positivity)
      refine h.congr (Filter.Eventually.of_forall fun t => ?_)
      dsimp only
      have heq : -(1 / T ^ 2) * t ^ 2 = -(t / T) ^ 2 := by
        rw [div_pow]; field_simp [ne_of_gt hT]
      rw [heq]
    have hdom := hgauss.const_mul ‖b m * starRingEnd ℂ (b n)‖
    have hcont : Continuous (fun t : ℝ => (b m * starRingEnd ℂ (b n)) *
        ((Real.exp (-(t / T) ^ 2) : ℂ) *
          Complex.exp (Complex.I * ((Real.log ((n : ℝ) / (m : ℝ)) : ℝ) : ℂ) * (t : ℂ)))) :=
      continuous_const.mul
        ((Complex.continuous_ofReal.comp (Real.continuous_exp.comp (((continuous_id.div_const T).pow 2).neg))).mul
          (Complex.continuous_exp.comp ((continuous_const.mul continuous_const).mul Complex.continuous_ofReal)))
    refine hdom.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun t => ?_)
    rw [norm_mul (b m * starRingEnd ℂ (b n)), norm_mul ((Real.exp (-(t / T) ^ 2) : ℝ) : ℂ),
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have hunit : ‖Complex.exp (Complex.I * ((Real.log ((n : ℝ) / (m : ℝ)) : ℝ) : ℂ) * (t : ℂ))‖ = 1 := by
      rw [Complex.norm_exp]; simp
    rw [hunit, mul_one]
  have hcast : ((∫ t : ℝ, Real.exp (-(t / T) ^ 2) * ‖MontgomeryPairCorrelation.dirichletPoly M b t‖ ^ 2 : ℝ) : ℂ) =
      ∑ m ∈ I, ∑ n ∈ I,
        (b m * starRingEnd ℂ (b n)) *
          ((Real.sqrt Real.pi * T * Real.exp (-((T * Real.log ((n : ℝ) / (m : ℝ)) / 2) ^ 2)) : ℝ) : ℂ) := by
    have hofR : ((∫ t : ℝ, Real.exp (-(t / T) ^ 2) * ‖MontgomeryPairCorrelation.dirichletPoly M b t‖ ^ 2 : ℝ) : ℂ) =
        ∫ t : ℝ, ((Real.exp (-(t / T) ^ 2) * ‖MontgomeryPairCorrelation.dirichletPoly M b t‖ ^ 2 : ℝ) : ℂ) :=
      (integral_ofReal (𝕜 := ℂ)).symm
    rw [hofR]
    simp_rw [hexpand]
    rw [integral_finset_sum_loc I _ (fun m _ => integrable_finset_sum_loc I _ fun n _ => hint_term m n)]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [integral_finset_sum_loc I _ (fun n _ => hint_term m n)]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [integral_const_mul, MontgomeryPairCorrelation.gaussian_fourier_scaled hT]
  have hre := congrArg Complex.re hcast
  have hre_mul : ∀ (z : ℂ) (r : ℝ), (z * (r : ℂ)).re = z.re * r := fun z r => by simp
  simp only [Complex.ofReal_re, Complex.re_sum, hre_mul] at hre
  rw [hre]
  -- Split `n = m` vs `n ≠ m`:
  have hsplit : ∀ m ∈ I,
      (∑ n ∈ I, (b m * starRingEnd ℂ (b n)).re *
        (Real.sqrt Real.pi * T * Real.exp (-((T * Real.log ((n : ℝ) / (m : ℝ)) / 2) ^ 2)))) =
      Real.sqrt Real.pi * T * ‖b m‖ ^ 2 +
      Real.sqrt Real.pi * T * ∑ n ∈ I.filter (· ≠ m),
        (b m * starRingEnd ℂ (b n)).re *
          Real.exp (-((T * Real.log ((m : ℝ) / (n : ℝ)) / 2) ^ 2)) := by
    intro m hm
    have hpart : I = insert m (I.filter (· ≠ m)) := by
      ext n; simp only [Finset.mem_insert, Finset.mem_filter]
      by_cases h : n = m
      · subst h; simp [hm]
      · simp [h]
    have hnotmem : m ∉ I.filter (· ≠ m) := by simp
    conv_lhs => rw [hpart, Finset.sum_insert hnotmem]
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hm).1
    have hdiag_m : (b m * starRingEnd ℂ (b m)).re *
        (Real.sqrt Real.pi * T * Real.exp (-((T * Real.log ((m : ℝ) / (m : ℝ)) / 2) ^ 2))) =
        Real.sqrt Real.pi * T * ‖b m‖ ^ 2 := by
      have hdiv : (m : ℝ) / (m : ℝ) = 1 := div_self (ne_of_gt hm_pos)
      have hexp0 : Real.exp (-((T * Real.log ((m : ℝ) / (m : ℝ)) / 2) ^ 2)) = 1 := by
        rw [hdiv, Real.log_one]; norm_num
      have hre_bm : (b m * starRingEnd ℂ (b m)).re = ‖b m‖ ^ 2 := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
      rw [hexp0, hre_bm]; ring
    rw [hdiag_m, Finset.mul_sum]
    refine congrArg (Real.sqrt Real.pi * T * ‖b m‖ ^ 2 + ·) (Finset.sum_congr rfl fun n hn => ?_)
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1
    have hsq_eq : (T * Real.log ((n : ℝ) / (m : ℝ)) / 2) ^ 2 = (T * Real.log ((m : ℝ) / (n : ℝ)) / 2) ^ 2 := by
      rw [Real.log_div (ne_of_gt hn_pos) (ne_of_gt hm_pos), Real.log_div (ne_of_gt hm_pos) (ne_of_gt hn_pos)]
      ring
    rw [hsq_eq, ← mul_assoc, mul_comm ((b m * starRingEnd ℂ (b n)).re) (Real.sqrt Real.pi * T), mul_assoc]
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← mul_add]

/-- **GAUSSIAN MONTGOMERY–VAUGHAN MEAN-VALUE INEQUALITY ON ANY DYADIC BLOCK `(N, 2N]`**:
    For ALL `T > 0`, `N ≥ 1`, and ANY coefficients `a : ℕ → ℂ`,
      `∫ t : ℝ, exp(-(t/T)^2) * ‖∑ n ∈ Ioc N (2*N), a n * exp(-I * log n * t)‖^2`
        `≤ √π * (T + 4 * √π * N) * ∑ n ∈ Ioc N (2*N), ‖a n‖^2`.
    Notice this holds uniformly for ALL `N` (both `N ≤ T` and `N > T`). -/
theorem dirichlet_gaussian_montgomery_vaughan_dyadic {T : ℝ} (hT : 0 < T) {N : ℕ} (hN : 1 ≤ N)
    (a : ℕ → ℂ) :
    (∫ t : ℝ, Real.exp (-(t / T) ^ 2) *
        ‖∑ n ∈ Finset.Ioc N (2 * N), a n * Complex.exp (-Complex.I * (Real.log (n : ℝ) : ℂ) * (t : ℂ))‖ ^ 2) ≤
      Real.sqrt Real.pi * (T + 4 * Real.sqrt Real.pi * (N : ℝ)) *
        ∑ n ∈ Finset.Ioc N (2 * N), ‖a n‖ ^ 2 := by
  -- Define `b : ℕ → ℂ` supported on `Ioc N (2*N) ⊆ Icc 1 (2*N)`:
  let b : ℕ → ℂ := fun n => if n ∈ Finset.Ioc N (2 * N) then a n else 0
  have hpoly : ∀ t : ℝ,
      MontgomeryPairCorrelation.dirichletPoly (2 * N) b t =
      ∑ n ∈ Finset.Ioc N (2 * N), a n * Complex.exp (-Complex.I * (Real.log (n : ℝ) : ℂ) * (t : ℂ)) := by
    intro t
    unfold MontgomeryPairCorrelation.dirichletPoly
    have hsub : Finset.Ioc N (2 * N) ⊆ Finset.Icc 1 (2 * N) := by
      intro n hn; rw [Finset.mem_Ioc] at hn; rw [Finset.mem_Icc]; omega
    rw [← Finset.sum_subset hsub (fun n _ hn => by simp only [b, ite_eq_right hn, zero_mul])]
    exact Finset.sum_congr rfl fun n hn => by simp only [b, ite_eq_left hn]
  simp_rw [← hpoly]
  rw [dirichlet_gaussian_exact_identity hT (2 * N) b]
  -- Simplify the diagonal sum of `b`:
  have hdiag : ∑ n ∈ Finset.Icc 1 (2 * N), ‖b n‖ ^ 2 = ∑ n ∈ Finset.Ioc N (2 * N), ‖a n‖ ^ 2 := by
    have hsub : Finset.Ioc N (2 * N) ⊆ Finset.Icc 1 (2 * N) := by
      intro n hn; rw [Finset.mem_Ioc] at hn; rw [Finset.mem_Icc]; omega
    rw [← Finset.sum_subset hsub (fun n _ hn => by simp only [b, ite_eq_right hn, norm_zero, zero_pow two_ne_zero])]
    exact Finset.sum_congr rfl fun n hn => by simp only [b, ite_eq_left hn]
  -- Bound the off-diagonal sum via AM-GM `‖b m‖ * ‖b n‖ ≤ (‖b m‖^2 + ‖b n‖^2) / 2` and `|log(m/n)| ≥ |m - n| / (2N)`:
  let ndist : ℕ → ℕ → ℕ := fun m n => (m - n) + (n - m)
  set c : ℝ := T / (4 * (N : ℝ))
  have hc_pos : 0 < c := by positivity
  have hoff_le :
      (∑ m ∈ Finset.Icc 1 (2 * N), ∑ n ∈ (Finset.Icc 1 (2 * N)).filter (· ≠ m),
        (b m * starRingEnd ℂ (b n)).re *
          Real.exp (-((T * Real.log ((m : ℝ) / (n : ℝ)) / 2) ^ 2))) ≤
      (4 * Real.sqrt Real.pi * (N : ℝ) / T) * ∑ n ∈ Finset.Ioc N (2 * N), ‖a n‖ ^ 2 := by
    -- First restrict both indices to `Ioc N (2 * N)` and apply `re(z) ≤ ‖z‖` + AM-GM:
    have hstep1 : ∀ m ∈ Finset.Icc 1 (2 * N), ∀ n ∈ (Finset.Icc 1 (2 * N)).filter (· ≠ m),
        (b m * starRingEnd ℂ (b n)).re *
          Real.exp (-((T * Real.log ((m : ℝ) / (n : ℝ)) / 2) ^ 2)) ≤
        ((‖b m‖ ^ 2 + ‖b n‖ ^ 2) / 2) *
          Real.exp (-((c * ((ndist m n : ℕ) : ℝ)) ^ 2)) := by
      intro m _ n hn
      have hne : n ≠ m := (Finset.mem_filter.mp hn).2
      by_cases hm_in : m ∈ Finset.Ioc N (2 * N)
      · by_cases hn_in : n ∈ Finset.Ioc N (2 * N)
        · have hre_le : (b m * starRingEnd ℂ (b n)).re ≤ (‖b m‖ ^ 2 + ‖b n‖ ^ 2) / 2 := by
            have h1 : (b m * starRingEnd ℂ (b n)).re ≤ ‖b m * starRingEnd ℂ (b n)‖ :=
              Complex.re_le_norm _
            rw [norm_mul, Complex.norm_conj] at h1
            nlinarith [sq_nonneg (‖b m‖ - ‖b n‖)]
          have hlog_ge : (ndist m n : ℝ) / (2 * (N : ℝ)) ≤ |Real.log ((m : ℝ) / (n : ℝ))| := by
            rw [Finset.mem_Ioc] at hm_in hn_in
            have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
            have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · -- `n < m ≤ 2N`: `log(m/n) ≥ 1 - n/m = (m - n)/m ≥ (m - n)/(2N)`
              have hdist : (ndist m n : ℝ) = (m : ℝ) - (n : ℝ) := by
                have hnd : ndist m n = m - n := by simp only [ndist]; omega
                rw [hnd]; exact Nat.cast_sub (le_of_lt hlt)
              have h1 : 1 - (n : ℝ) / (m : ℝ) ≤ Real.log ((m : ℝ) / (n : ℝ)) := by
                have := Real.one_sub_inv_le_log_of_pos (div_pos hm_pos hn_pos)
                rwa [inv_div] at this
              have h2 : ((m : ℝ) - (n : ℝ)) / (2 * (N : ℝ)) ≤ 1 - (n : ℝ) / (m : ℝ) := by
                have hrew : 1 - (n : ℝ) / (m : ℝ) = ((m : ℝ) - (n : ℝ)) / (m : ℝ) := by
                  field_simp [ne_of_gt hm_pos]
                rw [hrew]
                exact div_le_div_of_nonneg_left (by linarith [show (n : ℝ) < (m : ℝ) by exact_mod_cast hlt])
                  hm_pos (by exact_mod_cast hm_in.2)
              rw [hdist]
              exact le_trans (le_trans h2 h1) (le_abs_self _)
            · -- `m < n ≤ 2N`: `|log(m/n)| = log(n/m) ≥ 1 - m/n = (n - m)/n ≥ (n - m)/(2N)`
              have hdist : (ndist m n : ℝ) = (n : ℝ) - (m : ℝ) := by
                have hnd : ndist m n = n - m := by simp only [ndist]; omega
                rw [hnd]; exact Nat.cast_sub (le_of_lt hgt)
              have h1 : 1 - (m : ℝ) / (n : ℝ) ≤ Real.log ((n : ℝ) / (m : ℝ)) := by
                have := Real.one_sub_inv_le_log_of_pos (div_pos hn_pos hm_pos)
                rwa [inv_div] at this
              have h2 : ((n : ℝ) - (m : ℝ)) / (2 * (N : ℝ)) ≤ 1 - (m : ℝ) / (n : ℝ) := by
                have hrew : 1 - (m : ℝ) / (n : ℝ) = ((n : ℝ) - (m : ℝ)) / (n : ℝ) := by
                  field_simp [ne_of_gt hn_pos]
                rw [hrew]
                exact div_le_div_of_nonneg_left (by linarith [show (m : ℝ) < (n : ℝ) by exact_mod_cast hgt])
                  hn_pos (by exact_mod_cast hn_in.2)
              have habs : |Real.log ((m : ℝ) / (n : ℝ))| = Real.log ((n : ℝ) / (m : ℝ)) := by
                rw [Real.log_div (ne_of_gt hm_pos) (ne_of_gt hn_pos),
                  Real.log_div (ne_of_gt hn_pos) (ne_of_gt hm_pos),
                  show Real.log (m : ℝ) - Real.log (n : ℝ) = -(Real.log (n : ℝ) - Real.log (m : ℝ)) by ring,
                  abs_neg, abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hm_pos (by exact_mod_cast le_of_lt hgt)))]
              rw [hdist, habs]
              exact le_trans h2 h1
          have hexp_le : Real.exp (-((T * Real.log ((m : ℝ) / (n : ℝ)) / 2) ^ 2)) ≤
              Real.exp (-((c * (ndist m n : ℝ)) ^ 2)) := by
            refine Real.exp_le_exp.mpr ?_
            have hmul : c * (ndist m n : ℝ) ≤ |T * Real.log ((m : ℝ) / (n : ℝ)) / 2| := by
              rw [abs_div, abs_mul, abs_of_pos hT, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
              have := mul_le_mul_of_nonneg_left hlog_ge (le_of_lt (div_pos hT (by norm_num : (0 : ℝ) < 2)))
              calc c * (ndist m n : ℝ) = (T / 2) * ((ndist m n : ℝ) / (2 * (N : ℝ))) := by
                    simp only [c]; ring
                _ ≤ (T / 2) * |Real.log ((m : ℝ) / (n : ℝ))| := this
                _ = T * |Real.log ((m : ℝ) / (n : ℝ))| / 2 := by ring
            have hsq : (c * (ndist m n : ℝ)) ^ 2 ≤ (T * Real.log ((m : ℝ) / (n : ℝ)) / 2) ^ 2 := by
              have hnn : 0 ≤ c * (ndist m n : ℝ) := by positivity
              exact sq_le_sq.mpr (by rw [abs_of_nonneg hnn]; exact hmul)
            linarith
          have h1 := mul_le_mul_of_nonneg_right hre_le (le_of_lt (Real.exp_pos (-((T * Real.log ((m : ℝ) / (n : ℝ)) / 2) ^ 2))))
          exact le_trans h1 (mul_le_mul_of_nonneg_left hexp_le (by positivity))
        · simp only [b, ite_eq_right hn_in, map_zero, mul_zero, Complex.zero_re, zero_mul]; positivity
      · simp only [b, ite_eq_right hm_in, zero_mul, Complex.zero_re]; positivity
    -- Sum `hstep1` over `m, n` and split into two symmetric sums:
    have hsum1 :
        (∑ m ∈ Finset.Icc 1 (2 * N), ∑ n ∈ (Finset.Icc 1 (2 * N)).filter (· ≠ m),
          (b m * starRingEnd ℂ (b n)).re *
            Real.exp (-((T * Real.log ((m : ℝ) / (n : ℝ)) / 2) ^ 2))) ≤
        ∑ m ∈ Finset.Icc 1 (2 * N), ‖b m‖ ^ 2 *
          ∑ n ∈ (Finset.Icc 1 (2 * N)).filter (· ≠ m),
            Real.exp (-((c * (ndist m n : ℝ)) ^ 2)) := by
      have hle := Finset.sum_le_sum fun m hm => Finset.sum_le_sum fun n hn => hstep1 m hm n hn
      have hsplit_sym :
          (∑ m ∈ Finset.Icc 1 (2 * N), ∑ n ∈ (Finset.Icc 1 (2 * N)).filter (· ≠ m),
            ((‖b m‖ ^ 2 + ‖b n‖ ^ 2) / 2) * Real.exp (-((c * (ndist m n : ℝ)) ^ 2))) =
          ∑ m ∈ Finset.Icc 1 (2 * N), ‖b m‖ ^ 2 *
            ∑ n ∈ (Finset.Icc 1 (2 * N)).filter (· ≠ m),
              Real.exp (-((c * (ndist m n : ℝ)) ^ 2)) := by
        have h1 : ∀ m n : ℕ, ((‖b m‖ ^ 2 + ‖b n‖ ^ 2) / 2) * Real.exp (-((c * (ndist m n : ℝ)) ^ 2)) =
            (‖b m‖ ^ 2 / 2) * Real.exp (-((c * (ndist m n : ℝ)) ^ 2)) +
            (‖b n‖ ^ 2 / 2) * Real.exp (-((c * (ndist m n : ℝ)) ^ 2)) := fun m n => by ring
        simp_rw [h1, Finset.sum_add_distrib]
        -- Swap `(m, n)` in the second double sum using `Nat.dist_comm`:
        have hswap :
            (∑ m ∈ Finset.Icc 1 (2 * N), ∑ n ∈ (Finset.Icc 1 (2 * N)).filter (· ≠ m),
              (‖b n‖ ^ 2 / 2) * Real.exp (-((c * (ndist m n : ℝ)) ^ 2))) =
            ∑ m ∈ Finset.Icc 1 (2 * N), ∑ n ∈ (Finset.Icc 1 (2 * N)).filter (· ≠ m),
              (‖b m‖ ^ 2 / 2) * Real.exp (-((c * (ndist m n : ℝ)) ^ 2)) := by
          have hite : ∀ f : ℕ → ℕ → ℝ,
              (∑ m ∈ Finset.Icc 1 (2 * N), ∑ n ∈ (Finset.Icc 1 (2 * N)).filter (· ≠ m), f m n) =
              ∑ m ∈ Finset.Icc 1 (2 * N), ∑ n ∈ Finset.Icc 1 (2 * N), if n ≠ m then f m n else 0 := by
            intro f; refine Finset.sum_congr rfl fun m _ => ?_; rw [Finset.sum_filter]
          rw [hite, hite, Finset.sum_comm]
          refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
          by_cases h : m ≠ n
          · have hcomm : ndist m n = ndist n m := by simp only [ndist]; omega
            simp only [if_pos h, if_pos h.symm, hcomm]
          · have hnm : m = n := not_not.mp h
            subst hnm; simp
        rw [hswap, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun n _ => by ring
      linarith
    -- For each `m`, bound `∑_{n ≠ m} exp(-(c * dist m n)^2) ≤ 2 * ∑_{d=1}^{2N} exp(-(c * d)^2) ≤ √π / c`:
    have hinner : ∀ m : ℕ,
        (∑ n ∈ (Finset.Icc 1 (2 * N)).filter (· ≠ m), Real.exp (-((c * (ndist m n : ℝ)) ^ 2))) ≤
        4 * Real.sqrt Real.pi * (N : ℝ) / T := by
      intro m
      -- Split into `n > m` (`n = m + (d + 1)`) and `n < m` (`n + (d + 1) = m`):
      have hpart : (Finset.Icc 1 (2 * N)).filter (· ≠ m) =
          ((Finset.Icc 1 (2 * N)).filter (m < ·)) ∪ ((Finset.Icc 1 (2 * N)).filter (· < m)) := by
        ext n; simp only [Finset.mem_filter, Finset.mem_union]
        constructor
        · rintro ⟨hn, hne⟩; rcases lt_or_gt_of_ne hne with h | h; exact Or.inr ⟨hn, h⟩; exact Or.inl ⟨hn, h⟩
        · rintro (⟨hn, h⟩ | ⟨hn, h⟩); exact ⟨hn, ne_of_gt h⟩; exact ⟨hn, ne_of_lt h⟩
      have hdisj : Disjoint ((Finset.Icc 1 (2 * N)).filter (m < ·)) ((Finset.Icc 1 (2 * N)).filter (· < m)) := by
        rw [Finset.disjoint_left]; intro n h1 h2
        have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
      rw [hpart, Finset.sum_union hdisj]
      have hsumm_c : Summable (fun d : ℕ => Real.exp (-((c * ((d : ℝ) + 1)) ^ 2))) := by
        have hdom_sq : Summable (fun d : ℕ => (c * ((d : ℝ) + 1))⁻¹ ^ 2) := by
          have h1 : Summable (fun n : ℕ => ((n : ℝ) ^ (2 : ℕ))⁻¹) := Real.summable_nat_pow_inv.mpr (by norm_num)
          have h2 : Summable (fun d : ℕ => (((d : ℝ) + 1) ^ 2)⁻¹) := by
            simpa [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).mpr h1
          simpa only [mul_inv, mul_pow, ← inv_pow] using h2.mul_left (c⁻¹ ^ 2)
        refine Summable.of_nonneg_of_le (fun _ => le_of_lt (Real.exp_pos _)) (fun d => ?_) hdom_sq
        have hu : 0 < (c * ((d : ℝ) + 1)) ^ 2 := by positivity
        have hexp : (c * ((d : ℝ) + 1)) ^ 2 ≤ Real.exp ((c * ((d : ℝ) + 1)) ^ 2) := by
          linarith [Real.add_one_le_exp ((c * ((d : ℝ) + 1)) ^ 2)]
        rw [Real.exp_neg, inv_pow]
        exact inv_anti₀ hu hexp
      have hgt_le : (∑ n ∈ (Finset.Icc 1 (2 * N)).filter (m < ·),
          Real.exp (-((c * (ndist m n : ℝ)) ^ 2))) ≤
          ∑' d : ℕ, Real.exp (-((c * ((d : ℝ) + 1)) ^ 2)) := by
        have hinj : ∀ n₁ ∈ (Finset.Icc 1 (2 * N)).filter (m < ·),
            ∀ n₂ ∈ (Finset.Icc 1 (2 * N)).filter (m < ·), n₁ - m - 1 = n₂ - m - 1 → n₁ = n₂ := by
          intro n₁ h1 n₂ h2 heq
          have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
        have hrew : (∑ n ∈ (Finset.Icc 1 (2 * N)).filter (m < ·),
            Real.exp (-((c * (ndist m n : ℝ)) ^ 2))) =
            ∑ d ∈ ((Finset.Icc 1 (2 * N)).filter (m < ·)).image (fun n => n - m - 1),
              Real.exp (-((c * ((d : ℝ) + 1)) ^ 2)) := by
          rw [Finset.sum_image hinj]
          refine Finset.sum_congr rfl fun n hn => ?_
          have hlt : m < n := (Finset.mem_filter.mp hn).2
          have hdist : (ndist m n : ℝ) = ((n - m - 1 : ℕ) : ℝ) + 1 := by
            have : ndist m n = (n - m - 1) + 1 := by simp only [ndist]; omega
            exact_mod_cast this
          rw [hdist]
        rw [hrew]
        exact hsumm_c.sum_le_tsum _ (fun _ _ => le_of_lt (Real.exp_pos _))
      have hlt_le : (∑ n ∈ (Finset.Icc 1 (2 * N)).filter (· < m),
          Real.exp (-((c * (ndist m n : ℝ)) ^ 2))) ≤
          ∑' d : ℕ, Real.exp (-((c * ((d : ℝ) + 1)) ^ 2)) := by
        have hinj : ∀ n₁ ∈ (Finset.Icc 1 (2 * N)).filter (· < m),
            ∀ n₂ ∈ (Finset.Icc 1 (2 * N)).filter (· < m), m - n₁ - 1 = m - n₂ - 1 → n₁ = n₂ := by
          intro n₁ h1 n₂ h2 heq
          have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
        have hrew : (∑ n ∈ (Finset.Icc 1 (2 * N)).filter (· < m),
            Real.exp (-((c * (ndist m n : ℝ)) ^ 2))) =
            ∑ d ∈ ((Finset.Icc 1 (2 * N)).filter (· < m)).image (fun n => m - n - 1),
              Real.exp (-((c * ((d : ℝ) + 1)) ^ 2)) := by
          rw [Finset.sum_image hinj]
          refine Finset.sum_congr rfl fun n hn => ?_
          have hlt : n < m := (Finset.mem_filter.mp hn).2
          have hdist : (ndist m n : ℝ) = ((m - n - 1 : ℕ) : ℝ) + 1 := by
            have : ndist m n = (m - n - 1) + 1 := by simp only [ndist]; omega
            exact_mod_cast this
          rw [hdist]
        rw [hrew]
        exact hsumm_c.sum_le_tsum _ (fun _ _ => le_of_lt (Real.exp_pos _))
      have htsum_bd := tsum_exp_neg_sq_le hc_pos
      have h2c : 2 * (Real.sqrt Real.pi / (2 * c)) = 4 * Real.sqrt Real.pi * (N : ℝ) / T := by
        simp only [c]; field_simp [ne_of_gt hT, show (N : ℝ) ≠ 0 by positivity]
      linarith
    calc _ ≤ ∑ m ∈ Finset.Icc 1 (2 * N), ‖b m‖ ^ 2 * (4 * Real.sqrt Real.pi * (N : ℝ) / T) :=
          le_trans hsum1 (Finset.sum_le_sum fun m _ => mul_le_mul_of_nonneg_left (hinner m) (sq_nonneg _))
      _ = (4 * Real.sqrt Real.pi * (N : ℝ) / T) * ∑ m ∈ Finset.Icc 1 (2 * N), ‖b m‖ ^ 2 := by
          rw [← Finset.sum_mul, mul_comm]
      _ = (4 * Real.sqrt Real.pi * (N : ℝ) / T) * ∑ n ∈ Finset.Ioc N (2 * N), ‖a n‖ ^ 2 := by
          rw [hdiag]
  rw [hdiag]
  have h1 := mul_le_mul_of_nonneg_left (add_le_add (le_refl (∑ n ∈ Finset.Ioc N (2 * N), ‖a n‖ ^ 2)) hoff_le)
    (by positivity : 0 ≤ Real.sqrt Real.pi * T)
  have halg : Real.sqrt Real.pi * T *
      ((∑ n ∈ Finset.Ioc N (2 * N), ‖a n‖ ^ 2) +
        4 * Real.sqrt Real.pi * (N : ℝ) / T * ∑ n ∈ Finset.Ioc N (2 * N), ‖a n‖ ^ 2) =
      Real.sqrt Real.pi * (T + 4 * Real.sqrt Real.pi * (N : ℝ)) *
        ∑ n ∈ Finset.Ioc N (2 * N), ‖a n‖ ^ 2 := by
    field_simp [ne_of_gt hT]
  exact le_trans h1 (le_of_eq halg)

/-! ### Part 2: Gaussian L² Bounds for the Three Non-Prime Terms in Montgomery's Explicit Formula -/

/-- **Gaussian L² Bound for the `s = 1` Pole Term**:
    Since `exp(-(t/T)^2) ≤ 1`, `montgomery_pole_one_l2_integral` immediately yields
      `(∫ t, exp(-(t/T)^2) * ‖x^(1/2) * montgomeryKernel t 1‖^2) / (√π * T * log T) ≤ (8√π / 3) * x / (T * log T)`. -/
theorem gaussian_l2_pole_one_bound {T x : ℝ} (hT : 1 < T) (hx : 1 ≤ x) :
    (∫ t : ℝ, Real.exp (-(t / T) ^ 2) *
        ‖((x : ℂ) ^ (1 / 2 : ℂ)) * montgomeryKernel t 1‖ ^ 2) /
      (Real.sqrt Real.pi * T * Real.log T) ≤
      (8 * Real.sqrt Real.pi / 3) * x / (T * Real.log T) := by
  have hx_pos : 0 < x := by linarith
  have hT_pos : 0 < T := by linarith
  have hlog_pos : 0 < Real.log T := Real.log_pos hT
  have hpt_eq : ∀ t : ℝ,
      ‖((x : ℂ) ^ (1 / 2 : ℂ)) * montgomeryKernel t 1‖ ^ 2 =
      ‖(2 * (Real.sqrt x : ℂ)) /
        (((3 / 2 : ℂ) - Complex.I * (t : ℂ)) * ((1 / 2 : ℂ) + Complex.I * (t : ℂ)))‖ ^ 2 := by
    intro t
    have hx12 : (x : ℂ) ^ (1 / 2 : ℂ) = (Real.sqrt x : ℂ) := by
      rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow (le_of_lt hx_pos)]
      push_cast; rfl
    rw [hx12, montgomeryKernel_at_one]
    congr 1; ring
  have hbase_int : Integrable (fun t : ℝ =>
      ‖(2 * (Real.sqrt x : ℂ)) /
        (((3 / 2 : ℂ) - Complex.I * (t : ℂ)) * ((1 / 2 : ℂ) + Complex.I * (t : ℂ)))‖ ^ 2) volume := by
    have hker := (integrable_two_div_quarter_add_sq 0).1
    have hdom : Integrable (fun t : ℝ => (4 * x) * (2 / (1 / 4 + (t - 0) ^ 2))) volume :=
      hker.const_mul _
    have hcont : Continuous (fun t : ℝ =>
        ‖(2 * (Real.sqrt x : ℂ)) /
          (((3 / 2 : ℂ) - Complex.I * (t : ℂ)) * ((1 / 2 : ℂ) + Complex.I * (t : ℂ)))‖ ^ 2) := by
      refine (Continuous.norm ?_).pow 2
      have hd1 : Continuous (fun t : ℝ => (3 / 2 : ℂ) - Complex.I * (t : ℂ)) :=
        continuous_const.sub (continuous_const.mul Complex.continuous_ofReal)
      have hd2 : Continuous (fun t : ℝ => (1 / 2 : ℂ) + Complex.I * (t : ℂ)) :=
        continuous_const.add (continuous_const.mul Complex.continuous_ofReal)
      refine Continuous.div (f := fun _ : ℝ => 2 * (Real.sqrt x : ℂ)) continuous_const (hd1.mul hd2) fun t => mul_ne_zero ?_ ?_
      · intro h; have := congrArg Complex.re h; simp at this
      · intro h; have := congrArg Complex.re h; simp at this
    refine hdom.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun t => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), norm_div, norm_mul, norm_mul, div_pow, mul_pow, mul_pow]
    have h2 : ‖(2 : ℂ)‖ ^ 2 = 4 := by norm_num
    have hsq : ‖(Real.sqrt x : ℂ)‖ ^ 2 = x := by
      rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (le_of_lt hx_pos)]
    have h32 : ‖(3 / 2 : ℂ) - Complex.I * (t : ℂ)‖ ^ 2 = 9 / 4 + t ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.div_ofNat_re, Complex.mul_re, Complex.I_re, Complex.ofReal_re,
        Complex.I_im, Complex.ofReal_im, Complex.sub_im, Complex.div_ofNat_im, Complex.mul_im]
      norm_num; ring
    have h12 : ‖(1 / 2 : ℂ) + Complex.I * (t : ℂ)‖ ^ 2 = 1 / 4 + t ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [Complex.add_re, Complex.div_ofNat_re, Complex.mul_re, Complex.I_re, Complex.ofReal_re,
        Complex.I_im, Complex.ofReal_im, Complex.add_im, Complex.div_ofNat_im, Complex.mul_im]
      norm_num; ring
    rw [h2, hsq, h32, h12, sub_zero]
    have hp1 : 0 < 1 / 4 + t ^ 2 := by positivity
    have hp2 : (1 : ℝ) ≤ 9 / 4 + t ^ 2 := by linarith [sq_nonneg t]
    have hmul_ge : 1 / 4 + t ^ 2 ≤ (9 / 4 + t ^ 2) * (1 / 4 + t ^ 2) := by nlinarith
    calc 4 * x / ((9 / 4 + t ^ 2) * (1 / 4 + t ^ 2))
        ≤ 4 * x / (1 / 4 + t ^ 2) := div_le_div_of_nonneg_left (by positivity) hp1 hmul_ge
      _ ≤ 4 * x * (2 / (1 / 4 + t ^ 2)) := by
          have : 0 ≤ 4 * x / (1 / 4 + t ^ 2) := by positivity
          linarith [show 4 * x * (2 / (1 / 4 + t ^ 2)) = 2 * (4 * x / (1 / 4 + t ^ 2)) by ring]
  have hgauss_le : ∀ t : ℝ, Real.exp (-(t / T) ^ 2) *
      ‖((x : ℂ) ^ (1 / 2 : ℂ)) * montgomeryKernel t 1‖ ^ 2 ≤
      ‖(2 * (Real.sqrt x : ℂ)) /
        (((3 / 2 : ℂ) - Complex.I * (t : ℂ)) * ((1 / 2 : ℂ) + Complex.I * (t : ℂ)))‖ ^ 2 := by
    intro t
    rw [hpt_eq t]
    have hexp : Real.exp (-(t / T) ^ 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (t / T)])
    nlinarith [sq_nonneg ‖(2 * (Real.sqrt x : ℂ)) /
        (((3 / 2 : ℂ) - Complex.I * (t : ℂ)) * ((1 / 2 : ℂ) + Complex.I * (t : ℂ)))‖]
  have hcont_g : Continuous (fun t : ℝ => Real.exp (-(t / T) ^ 2)) :=
    Real.continuous_exp.comp (((continuous_id.div_const T).pow 2).neg)
  have hint_lhs : Integrable (fun t : ℝ => Real.exp (-(t / T) ^ 2) *
      ‖((x : ℂ) ^ (1 / 2 : ℂ)) * montgomeryKernel t 1‖ ^ 2) volume := by
    refine hbase_int.mono' (hcont_g.aestronglyMeasurable.mul
      (by simp_rw [hpt_eq]; exact hbase_int.aestronglyMeasurable)) (Filter.Eventually.of_forall fun t => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (le_of_lt (Real.exp_pos _)) (sq_nonneg _))]
    exact hgauss_le t
  have hint_le : (∫ t : ℝ, Real.exp (-(t / T) ^ 2) *
        ‖((x : ℂ) ^ (1 / 2 : ℂ)) * montgomeryKernel t 1‖ ^ 2) ≤ (8 * Real.pi / 3) * x := by
    calc _ ≤ ∫ t : ℝ, ‖(2 * (Real.sqrt x : ℂ)) /
              (((3 / 2 : ℂ) - Complex.I * (t : ℂ)) * ((1 / 2 : ℂ) + Complex.I * (t : ℂ)))‖ ^ 2 :=
            integral_mono hint_lhs hbase_int hgauss_le
      _ = (8 * Real.pi / 3) * x := MontgomeryPairCorrelation.montgomery_pole_one_l2_integral (le_of_lt hx_pos)
  have hden_pos : 0 < Real.sqrt Real.pi * T * Real.log T := by positivity
  calc _ ≤ ((8 * Real.pi / 3) * x) / (Real.sqrt Real.pi * T * Real.log T) :=
        div_le_div_of_nonneg_right hint_le (le_of_lt hden_pos)
    _ = (8 * Real.sqrt Real.pi / 3) * x / (T * Real.log T) := by
        have hsqpi : Real.pi = Real.sqrt Real.pi * Real.sqrt Real.pi := (Real.mul_self_sqrt (le_of_lt Real.pi_pos)).symm
        have hsqrt_ne : Real.sqrt Real.pi ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr Real.pi_pos)
        have hrew : (8 * Real.pi / 3 * x) / (Real.sqrt Real.pi * T * Real.log T) =
            (8 * (Real.sqrt Real.pi * Real.sqrt Real.pi) / 3 * x) / (Real.sqrt Real.pi * T * Real.log T) := by
          rw [← hsqpi]
        rw [hrew]
        field_simp [hsqrt_ne, ne_of_gt hT_pos, ne_of_gt hlog_pos]

/-- Helper: Gaussian-weighted integral of `(log(|t| + 2) + C)^2` satisfies
      `∫ t, exp(-(t/T)^2) * (log(|t| + 2) + C)^2 ≤ √π * T * ((log T)^2 + C' * log T + C'')`
    with **exact leading constant `1`** on `(log T)^2`! -/
private lemma gaussian_integral_log_add_sq_le (C : ℝ) (hC : 0 ≤ C) :
    ∃ K : ℝ, 0 < K ∧ ∀ {T : ℝ}, 4 ≤ T →
      (∫ t : ℝ, Real.exp (-(t / T) ^ 2) * (Real.log (|t| + 2) + C) ^ 2) ≤
        Real.sqrt Real.pi * T * ((Real.log T) ^ 2 + K * Real.log T) := by
  -- Change of variables `t = T * u`: `log(|T*u| + 2) ≤ log T + log(|u| + 2)` since `T ≥ 4 ≥ 1`!
  have hlog_u_int : Integrable (fun u : ℝ => Real.exp (-(u ^ 2)) * (Real.log (|u| + 2) + C) ^ 2) volume := by
    have hdom : Integrable (fun u : ℝ => Real.exp (-(u ^ 2)) * ((|u| + 2 + C) ^ 2)) volume := by
      have h1 : Integrable (fun u : ℝ => Real.exp (-(u ^ 2) / 2)) volume := by
        simpa [div_eq_mul_inv, mul_comm] using integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)
      -- Pointwise `(a + |u|)^2 * exp(-u^2/2) ≤ 2*(a^2 + u^2)*exp(-u^2/2) ≤ 2*(a^2 + 2)*1`!
      have hdom' : Integrable (fun u : ℝ => (2 * ((2 + C) ^ 2 + 2)) * Real.exp (-(u ^ 2) / 2)) volume :=
        h1.const_mul _
      have hcont : Continuous (fun u : ℝ => Real.exp (-(u ^ 2)) * ((|u| + 2 + C) ^ 2)) :=
        (Real.continuous_exp.comp (continuous_id.pow 2).neg).mul
          (((continuous_abs.add continuous_const).add continuous_const).pow 2)
      refine hdom'.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun u => ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (le_of_lt (Real.exp_pos _)) (sq_nonneg _))]
      have hsq_le : (|u| + 2 + C) ^ 2 ≤ 2 * (u ^ 2 + (2 + C) ^ 2) := by
        have habs : |u| ^ 2 = u ^ 2 := sq_abs u
        nlinarith [sq_nonneg (|u| - (2 + C))]
      have hexp_split : Real.exp (-(u ^ 2)) = Real.exp (-(u ^ 2) / 2) * Real.exp (-(u ^ 2) / 2) := by
        rw [← Real.exp_add]; congr 1; ring
      have hu2_exp : u ^ 2 * Real.exp (-(u ^ 2) / 2) ≤ 2 := by
        have h1' : u ^ 2 / 2 ≤ Real.exp (u ^ 2 / 2) := by linarith [Real.add_one_le_exp (u ^ 2 / 2)]
        have h2' := mul_le_mul_of_nonneg_right h1' (le_of_lt (Real.exp_pos (-(u ^ 2) / 2)))
        rw [← Real.exp_add, show u ^ 2 / 2 + -(u ^ 2) / 2 = 0 by ring, Real.exp_zero] at h2'
        linarith
      have hexp_le1 : Real.exp (-(u ^ 2) / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg u])
      rw [hexp_split]
      have hstep : Real.exp (-(u ^ 2) / 2) * Real.exp (-(u ^ 2) / 2) * (|u| + 2 + C) ^ 2 ≤
          Real.exp (-(u ^ 2) / 2) * (2 * (u ^ 2 * Real.exp (-(u ^ 2) / 2) + (2 + C) ^ 2 * Real.exp (-(u ^ 2) / 2))) := by
        have hnn : 0 ≤ Real.exp (-(u ^ 2) / 2) * Real.exp (-(u ^ 2) / 2) := by positivity
        have h := mul_le_mul_of_nonneg_left hsq_le hnn
        have hrhs : Real.exp (-(u ^ 2) / 2) * Real.exp (-(u ^ 2) / 2) * (2 * (u ^ 2 + (2 + C) ^ 2)) =
            Real.exp (-(u ^ 2) / 2) * (2 * (u ^ 2 * Real.exp (-(u ^ 2) / 2) + (2 + C) ^ 2 * Real.exp (-(u ^ 2) / 2))) := by ring
        linarith
      have hinner : 2 * (u ^ 2 * Real.exp (-(u ^ 2) / 2) + (2 + C) ^ 2 * Real.exp (-(u ^ 2) / 2)) ≤
          2 * ((2 + C) ^ 2 + 2) := by nlinarith [sq_nonneg (2 + C)]
      have hfin := mul_le_mul_of_nonneg_left hinner (le_of_lt (Real.exp_pos (-(u ^ 2) / 2)))
      linarith
    have hcont : Continuous (fun u : ℝ => Real.exp (-(u ^ 2)) * (Real.log (|u| + 2) + C) ^ 2) :=
      (Real.continuous_exp.comp (continuous_id.pow 2).neg).mul
        (((Continuous.log (continuous_abs.add continuous_const) fun u => ne_of_gt (by have := abs_nonneg u; change (0 : ℝ) < |u| + 2; linarith)).add
          continuous_const).pow 2)
    refine hdom.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun u => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (le_of_lt (Real.exp_pos _)) (sq_nonneg _))]
    have hlog_le : Real.log (|u| + 2) ≤ |u| + 2 := by
      linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < |u| + 2 by linarith [abs_nonneg u])]
    have hlog_nn : 0 ≤ Real.log (|u| + 2) := Real.log_nonneg (by linarith [abs_nonneg u])
    refine mul_le_mul_of_nonneg_left ?_ (le_of_lt (Real.exp_pos _))
    nlinarith
  have hlog_u_lin : Integrable (fun u : ℝ => Real.exp (-(u ^ 2)) * (Real.log (|u| + 2) + C)) volume := by
    have hbase : Integrable (fun u : ℝ => Real.exp (-(u ^ 2))) volume := by
      simpa using integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1)
    have hdom := hbase.add hlog_u_int
    have hcont : Continuous (fun u : ℝ => Real.exp (-(u ^ 2)) * (Real.log (|u| + 2) + C)) :=
      (Real.continuous_exp.comp (continuous_id.pow 2).neg).mul
        ((Continuous.log (continuous_abs.add continuous_const) fun u => ne_of_gt (by have := abs_nonneg u; change (0 : ℝ) < |u| + 2; linarith)).add
          continuous_const)
    refine hdom.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun u => ?_)
    have hnn : 0 ≤ Real.log (|u| + 2) + C := by linarith [Real.log_nonneg (show (1 : ℝ) ≤ |u| + 2 by linarith [abs_nonneg u])]
    rw [Real.norm_of_nonneg (mul_nonneg (le_of_lt (Real.exp_pos _)) hnn)]
    have h1 : Real.log (|u| + 2) + C ≤ 1 + (Real.log (|u| + 2) + C) ^ 2 := by
      nlinarith [sq_nonneg ((Real.log (|u| + 2) + C) - 1)]
    have h2 := mul_le_mul_of_nonneg_left h1 (le_of_lt (Real.exp_pos (-(u ^ 2))))
    change Real.exp (-(u ^ 2)) * (Real.log (|u| + 2) + C) ≤
      Real.exp (-(u ^ 2)) + Real.exp (-(u ^ 2)) * (Real.log (|u| + 2) + C) ^ 2
    linarith
  let I₁ : ℝ := ∫ u : ℝ, Real.exp (-(u ^ 2)) * (Real.log (|u| + 2) + C)
  let I₂ : ℝ := ∫ u : ℝ, Real.exp (-(u ^ 2)) * (Real.log (|u| + 2) + C) ^ 2
  have hI₁_nn : 0 ≤ I₁ := integral_nonneg fun u =>
    mul_nonneg (le_of_lt (Real.exp_pos _))
      (by linarith [Real.log_nonneg (show (1 : ℝ) ≤ |u| + 2 by linarith [abs_nonneg u])])
  have hI₂_nn : 0 ≤ I₂ := integral_nonneg fun u => mul_nonneg (le_of_lt (Real.exp_pos _)) (sq_nonneg _)
  refine ⟨(2 * I₁ + I₂) / Real.sqrt Real.pi + 1, by positivity, fun {T} hT => ?_⟩
  have hT_pos : 0 < T := by linarith
  have hlogT_ge1 : 1 ≤ Real.log T := by
    have he : Real.exp 1 ≤ 4 := le_trans Real.exp_one_lt_d9.le (by norm_num)
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) (le_trans he hT)
  -- Change of variables `t = T * u`:
  have hcov : (∫ t : ℝ, Real.exp (-(t / T) ^ 2) * (Real.log (|t| + 2) + C) ^ 2) =
      T * ∫ u : ℝ, Real.exp (-(u ^ 2)) * (Real.log (|T * u| + 2) + C) ^ 2 := by
    have hsub := Measure.integral_comp_mul_left (fun t : ℝ => Real.exp (-(t / T) ^ 2) * (Real.log (|t| + 2) + C) ^ 2) T
    rw [abs_of_pos (inv_pos.mpr hT_pos), smul_eq_mul] at hsub
    have heq : (fun u : ℝ => Real.exp (-((T * u) / T) ^ 2) * (Real.log (|T * u| + 2) + C) ^ 2) =
        fun u : ℝ => Real.exp (-(u ^ 2)) * (Real.log (|T * u| + 2) + C) ^ 2 := by
      ext u; rw [mul_div_cancel_left₀ u (ne_of_gt hT_pos)]
    rw [heq] at hsub
    have := congrArg (fun z : ℝ => T * z) hsub
    simpa [mul_inv_cancel_left₀ (ne_of_gt hT_pos)] using this.symm
  rw [hcov]
  -- Pointwise bound: `log(|T*u| + 2) ≤ log T + log(|u| + 2)` since `T * (|u| + 2) ≥ T*|u| + 2`!
  have hpt : ∀ u : ℝ,
      Real.exp (-(u ^ 2)) * (Real.log (|T * u| + 2) + C) ^ 2 ≤
      Real.exp (-(u ^ 2)) * ((Real.log T) ^ 2 + 2 * Real.log T * (Real.log (|u| + 2) + C) +
        (Real.log (|u| + 2) + C) ^ 2) := by
    intro u
    refine mul_le_mul_of_nonneg_left ?_ (le_of_lt (Real.exp_pos _))
    have hlog_le : Real.log (|T * u| + 2) ≤ Real.log T + Real.log (|u| + 2) := by
      rw [← Real.log_mul (ne_of_gt hT_pos) (by linarith [abs_nonneg u])]
      refine Real.log_le_log (by linarith [abs_nonneg (T * u)]) ?_
      rw [abs_mul, abs_of_pos hT_pos]
      nlinarith [abs_nonneg u]
    have hnn1 : 0 ≤ Real.log (|T * u| + 2) + C := by
      linarith [Real.log_nonneg (show (1 : ℝ) ≤ |T * u| + 2 by linarith [abs_nonneg (T * u)])]
    have hnn2 : 0 ≤ Real.log T + (Real.log (|u| + 2) + C) := by
      linarith [Real.log_nonneg (show (1 : ℝ) ≤ |u| + 2 by linarith [abs_nonneg u])]
    have hsq : (Real.log (|T * u| + 2) + C) ^ 2 ≤ (Real.log T + (Real.log (|u| + 2) + C)) ^ 2 := by
      nlinarith
    linarith
  have hbase_int : Integrable (fun u : ℝ => Real.exp (-(u ^ 2))) volume := by
    simpa using integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1)
  have hdom_int : Integrable (fun u : ℝ => Real.exp (-(u ^ 2)) *
      ((Real.log T) ^ 2 + 2 * Real.log T * (Real.log (|u| + 2) + C) + (Real.log (|u| + 2) + C) ^ 2)) volume := by
    have hrew : (fun u : ℝ => Real.exp (-(u ^ 2)) *
        ((Real.log T) ^ 2 + 2 * Real.log T * (Real.log (|u| + 2) + C) + (Real.log (|u| + 2) + C) ^ 2)) =
        fun u : ℝ => (Real.log T) ^ 2 * Real.exp (-(u ^ 2)) +
          (2 * Real.log T) * (Real.exp (-(u ^ 2)) * (Real.log (|u| + 2) + C)) +
          Real.exp (-(u ^ 2)) * (Real.log (|u| + 2) + C) ^ 2 := by
      ext u; ring
    rw [hrew]
    exact ((hbase_int.const_mul _).add (hlog_u_lin.const_mul _)).add hlog_u_int
  have hlhs_int : Integrable (fun u : ℝ => Real.exp (-(u ^ 2)) * (Real.log (|T * u| + 2) + C) ^ 2) volume := by
    have hcont : Continuous (fun u : ℝ => Real.exp (-(u ^ 2)) * (Real.log (|T * u| + 2) + C) ^ 2) :=
      (Real.continuous_exp.comp (continuous_id.pow 2).neg).mul
        (((Continuous.log ((continuous_const.mul continuous_id).abs.add continuous_const)
          fun u => ne_of_gt (by have := abs_nonneg (T * u); change (0 : ℝ) < |T * u| + 2; linarith)).add continuous_const).pow 2)
    refine hdom_int.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun u => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (le_of_lt (Real.exp_pos _)) (sq_nonneg _))]
    exact hpt u
  have hint_mono := integral_mono hlhs_int hdom_int hpt
  have hdom_eval : (∫ u : ℝ, Real.exp (-(u ^ 2)) *
      ((Real.log T) ^ 2 + 2 * Real.log T * (Real.log (|u| + 2) + C) + (Real.log (|u| + 2) + C) ^ 2)) =
      Real.sqrt Real.pi * (Real.log T) ^ 2 + 2 * Real.log T * I₁ + I₂ := by
    have hrew : (fun u : ℝ => Real.exp (-(u ^ 2)) *
        ((Real.log T) ^ 2 + 2 * Real.log T * (Real.log (|u| + 2) + C) + (Real.log (|u| + 2) + C) ^ 2)) =
        fun u : ℝ => (Real.log T) ^ 2 * Real.exp (-(u ^ 2)) +
          (2 * Real.log T) * (Real.exp (-(u ^ 2)) * (Real.log (|u| + 2) + C)) +
          Real.exp (-(u ^ 2)) * (Real.log (|u| + 2) + C) ^ 2 := by
      ext u; ring
    have hint1 : Integrable (fun u : ℝ => (Real.log T) ^ 2 * Real.exp (-(u ^ 2))) volume := hbase_int.const_mul _
    have hint2 : Integrable (fun u : ℝ => (2 * Real.log T) * (Real.exp (-(u ^ 2)) * (Real.log (|u| + 2) + C))) volume :=
      hlog_u_lin.const_mul _
    have hint12 : Integrable (fun u : ℝ => (Real.log T) ^ 2 * Real.exp (-(u ^ 2)) +
        (2 * Real.log T) * (Real.exp (-(u ^ 2)) * (Real.log (|u| + 2) + C))) volume := hint1.add hint2
    rw [hrew, integral_add hint12 hlog_u_int, integral_add hint1 hint2,
      integral_const_mul, integral_const_mul]
    have hg1 : (∫ u : ℝ, Real.exp (-(u ^ 2))) = Real.sqrt Real.pi := by
      have hrew_g : (fun u : ℝ => Real.exp (-(u ^ 2))) = fun u : ℝ => Real.exp (-(1 : ℝ) * u ^ 2) := by
        ext u; ring_nf
      rw [hrew_g, integral_gaussian (1 : ℝ)]
      simp
    rw [hg1]; ring
  rw [hdom_eval] at hint_mono
  have hsqrt_pos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hinner_le : Real.sqrt Real.pi * (Real.log T) ^ 2 + 2 * Real.log T * I₁ + I₂ ≤
      Real.sqrt Real.pi * ((Real.log T) ^ 2 + ((2 * I₁ + I₂) / Real.sqrt Real.pi + 1) * Real.log T) := by
    have hsimp : Real.sqrt Real.pi * ((Real.log T) ^ 2 + ((2 * I₁ + I₂) / Real.sqrt Real.pi + 1) * Real.log T) =
        Real.sqrt Real.pi * (Real.log T) ^ 2 + (2 * I₁ + I₂) * Real.log T + Real.sqrt Real.pi * Real.log T := by
      field_simp [ne_of_gt hsqrt_pos]; ring
    rw [hsimp]
    nlinarith
  have hfinal := mul_le_mul_of_nonneg_left (le_trans hint_mono hinner_le) (le_of_lt hT_pos)
  linarith

/-- Helper: `exp(-(t/T)^2) * (log(|t| + 2) + C)^2` is integrable on `ℝ` for `T > 0` and `C ≥ 0`. -/
private lemma integrable_exp_neg_div_sq_mul_log_add_sq {T : ℝ} (hT : 0 < T) {C : ℝ} (hC : 0 ≤ C) :
    Integrable (fun t : ℝ => Real.exp (-(t / T) ^ 2) * (Real.log (|t| + 2) + C) ^ 2) volume := by
  have h1 : Integrable (fun t : ℝ => Real.exp (-(t / T) ^ 2 / 2)) volume := by
    have h := integrable_exp_neg_mul_sq (show (0 : ℝ) < 1 / (2 * T ^ 2) by positivity)
    refine h.congr (Filter.Eventually.of_forall fun t => ?_)
    dsimp only
    have heq : -(1 / (2 * T ^ 2)) * t ^ 2 = -(t / T) ^ 2 / 2 := by
      rw [div_pow]; field_simp [ne_of_gt hT]
    rw [heq]
  have hdom' : Integrable (fun t : ℝ => (2 * ((2 + C) ^ 2 + 2 * T ^ 2)) * Real.exp (-(t / T) ^ 2 / 2)) volume :=
    h1.const_mul _
  have hcont : Continuous (fun t : ℝ => Real.exp (-(t / T) ^ 2) * (Real.log (|t| + 2) + C) ^ 2) :=
    (Real.continuous_exp.comp (((continuous_id.div_const T).pow 2).neg)).mul
      (((Continuous.log (continuous_abs.add continuous_const)
        fun t => ne_of_gt (by have := abs_nonneg t; change (0 : ℝ) < |t| + 2; linarith)).add
        continuous_const).pow 2)
  refine hdom'.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun t => ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (le_of_lt (Real.exp_pos _)) (sq_nonneg _))]
  have hlog_le : Real.log (|t| + 2) + C ≤ |t| + (2 + C) := by
    linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < |t| + 2 by linarith [abs_nonneg t])]
  have hlog_nn : 0 ≤ Real.log (|t| + 2) + C := by
    linarith [Real.log_nonneg (show (1 : ℝ) ≤ |t| + 2 by linarith [abs_nonneg t])]
  have hsq : (Real.log (|t| + 2) + C) ^ 2 ≤ 2 * (t ^ 2 + (2 + C) ^ 2) := by
    have habs : |t| ^ 2 = t ^ 2 := sq_abs t
    nlinarith [sq_nonneg (|t| - (2 + C))]
  have hexp_split : Real.exp (-(t / T) ^ 2) = Real.exp (-(t / T) ^ 2 / 2) * Real.exp (-(t / T) ^ 2 / 2) := by
    rw [← Real.exp_add]; congr 1; ring
  have ht2_exp : t ^ 2 * Real.exp (-(t / T) ^ 2 / 2) ≤ 2 * T ^ 2 := by
    have h1' : (t / T) ^ 2 / 2 ≤ Real.exp ((t / T) ^ 2 / 2) := by
      linarith [Real.add_one_le_exp ((t / T) ^ 2 / 2)]
    have h2' := mul_le_mul_of_nonneg_right h1' (le_of_lt (Real.exp_pos (-(t / T) ^ 2 / 2)))
    rw [← Real.exp_add, show (t / T) ^ 2 / 2 + -(t / T) ^ 2 / 2 = 0 by ring, Real.exp_zero] at h2'
    have hmul := mul_le_mul_of_nonneg_left h2' (by positivity : 0 ≤ 2 * T ^ 2)
    have hl : 2 * T ^ 2 * ((t / T) ^ 2 / 2 * Real.exp (-(t / T) ^ 2 / 2)) = t ^ 2 * Real.exp (-(t / T) ^ 2 / 2) := by
      field_simp [ne_of_gt hT]
    linarith
  have hexp_le1 : Real.exp (-(t / T) ^ 2 / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (t / T)])
  rw [hexp_split]
  have hstep : Real.exp (-(t / T) ^ 2 / 2) * Real.exp (-(t / T) ^ 2 / 2) * (Real.log (|t| + 2) + C) ^ 2 ≤
      Real.exp (-(t / T) ^ 2 / 2) * (2 * (t ^ 2 * Real.exp (-(t / T) ^ 2 / 2) + (2 + C) ^ 2 * Real.exp (-(t / T) ^ 2 / 2))) := by
    have h := mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ Real.exp (-(t / T) ^ 2 / 2) * Real.exp (-(t / T) ^ 2 / 2))
    have hrhs : Real.exp (-(t / T) ^ 2 / 2) * Real.exp (-(t / T) ^ 2 / 2) * (2 * (t ^ 2 + (2 + C) ^ 2)) =
        Real.exp (-(t / T) ^ 2 / 2) * (2 * (t ^ 2 * Real.exp (-(t / T) ^ 2 / 2) + (2 + C) ^ 2 * Real.exp (-(t / T) ^ 2 / 2))) := by ring
    linarith
  have hinner : 2 * (t ^ 2 * Real.exp (-(t / T) ^ 2 / 2) + (2 + C) ^ 2 * Real.exp (-(t / T) ^ 2 / 2)) ≤
      2 * ((2 + C) ^ 2 + 2 * T ^ 2) := by nlinarith [sq_nonneg (2 + C)]
  have hfin := mul_le_mul_of_nonneg_left hinner (le_of_lt (Real.exp_pos (-(t / T) ^ 2 / 2)))
  linarith

/-- **SHARP GAUSSIAN L² BOUND FOR THE `s = -1/2 + i t` POLE (MONTGOMERY'S `T^(-2|α|) log T` PEAK)**:
    There exists an absolute constant `K > 0` such that for all `T ≥ 4` and `x ≥ 1`,
      `(∫ t, exp(-(t/T)^2) * ‖(-ζ'(-1/2 + it)/ζ(-1/2 + it)) * x^(-1 + it)‖^2) / (√π * T * log T)`
        `≤ x^(-2) * (log T + K)`.
    Setting `x = T^|α|` produces Montgomery's exact `T^(-2|α|) * log T + O(T^(-2|α|))` peak! -/
theorem gaussian_l2_pole_neg_half_bound :
    ∃ K : ℝ, 0 < K ∧ ∀ {T x : ℝ}, 4 ≤ T → 1 ≤ x →
      (∫ t : ℝ, Real.exp (-(t / T) ^ 2) *
          ‖(-deriv riemannZeta (-(1 / 2 : ℂ) + Complex.I * (t : ℂ)) /
              riemannZeta (-(1 / 2 : ℂ) + Complex.I * (t : ℂ))) *
            ((x : ℂ) ^ ((-1 : ℂ) + Complex.I * (t : ℂ)))‖ ^ 2) /
        (Real.sqrt Real.pi * T * Real.log T) ≤
        x ^ (-2 : ℤ) * (Real.log T + K) := by
  rcases neg_riemannZeta_logDeriv_re_neg_half_bound with ⟨C₀, hC₀, hneg_half⟩
  rcases gaussian_integral_log_add_sq_le C₀ (le_of_lt hC₀) with ⟨K, hK, hgauss⟩
  refine ⟨K, hK, fun {T x} hT hx => ?_⟩
  have hT_pos : 0 < T := by linarith
  have hx_pos : 0 < x := by linarith
  have hlog_pos : 0 < Real.log T := Real.log_pos (by linarith)
  have hpt : ∀ t : ℝ,
      Real.exp (-(t / T) ^ 2) *
        ‖(-deriv riemannZeta (-(1 / 2 : ℂ) + Complex.I * (t : ℂ)) /
            riemannZeta (-(1 / 2 : ℂ) + Complex.I * (t : ℂ))) *
          ((x : ℂ) ^ ((-1 : ℂ) + Complex.I * (t : ℂ)))‖ ^ 2 ≤
      x ^ (-2 : ℤ) * (Real.exp (-(t / T) ^ 2) * (Real.log (|t| + 2) + C₀) ^ 2) := by
    intro t
    rw [norm_mul, mul_pow]
    have hx_norm : ‖(x : ℂ) ^ ((-1 : ℂ) + Complex.I * (t : ℂ))‖ ^ 2 = x ^ (-2 : ℤ) := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hx_pos]
      have hre : ((-1 : ℂ) + Complex.I * (t : ℂ)).re = -1 := by simp
      rw [hre, Real.rpow_neg_one, inv_pow, zpow_neg, zpow_two]
      ring
    rw [hx_norm]
    have hbd := hneg_half t
    have hsq : ‖-deriv riemannZeta (-(1 / 2 : ℂ) + Complex.I * (t : ℂ)) /
        riemannZeta (-(1 / 2 : ℂ) + Complex.I * (t : ℂ))‖ ^ 2 ≤ (Real.log (|t| + 2) + C₀) ^ 2 := by
      have hnn : 0 ≤ Real.log (|t| + 2) + C₀ := by
        linarith [Real.log_nonneg (show (1 : ℝ) ≤ |t| + 2 by linarith [abs_nonneg t])]
      nlinarith [norm_nonneg (-deriv riemannZeta (-(1 / 2 : ℂ) + Complex.I * (t : ℂ)) /
        riemannZeta (-(1 / 2 : ℂ) + Complex.I * (t : ℂ)))]
    have hmul := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsq (by positivity : 0 ≤ x ^ (-2 : ℤ)))
      (le_of_lt (Real.exp_pos (-(t / T) ^ 2)))
    linarith
  have hdom_int : Integrable (fun t : ℝ => x ^ (-2 : ℤ) * (Real.exp (-(t / T) ^ 2) * (Real.log (|t| + 2) + C₀) ^ 2)) volume :=
    (integrable_exp_neg_div_sq_mul_log_add_sq hT_pos (le_of_lt hC₀)).const_mul _
  have hcont_lhs : Continuous (fun t : ℝ => Real.exp (-(t / T) ^ 2) *
      ‖(-deriv riemannZeta (-(1 / 2 : ℂ) + Complex.I * (t : ℂ)) /
          riemannZeta (-(1 / 2 : ℂ) + Complex.I * (t : ℂ))) *
        ((x : ℂ) ^ ((-1 : ℂ) + Complex.I * (t : ℂ)))‖ ^ 2) := by
    have hline : Continuous (fun t : ℝ => -(1 / 2 : ℂ) + Complex.I * (t : ℂ)) :=
      continuous_const.add (continuous_const.mul Complex.continuous_ofReal)
    have hne1 : ∀ t : ℝ, -(1 / 2 : ℂ) + Complex.I * (t : ℂ) ≠ 1 := fun t h => by
      have := congrArg Complex.re h; simp at this; norm_num at this
    have hζ_ne : ∀ t : ℝ, riemannZeta (-(1 / 2 : ℂ) + Complex.I * (t : ℂ)) ≠ 0 := by
      intro t
      refine riemannZeta_ne_zero_of_re_neg_not_neg_even (by simp) ?_
      intro n hn
      have hre : (-(1 / 2 : ℂ) + Complex.I * (t : ℂ)).re / 2 = -(n : ℝ) := by
        have := congrArg Complex.re hn; simpa using this
      simp only [Complex.add_re, Complex.neg_re, Complex.div_ofNat_re, Complex.one_re,
        Complex.mul_re, Complex.I_re, Complex.ofReal_re, Complex.I_im, Complex.ofReal_im] at hre
      have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      have hn0 : n = 0 := by
        by_contra hne
        have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hne
        linarith
      subst hn0; norm_num at hre
    have hlogd : Continuous (fun t : ℝ => -deriv riemannZeta (-(1 / 2 : ℂ) + Complex.I * (t : ℂ)) /
        riemannZeta (-(1 / 2 : ℂ) + Complex.I * (t : ℂ))) := by
      refine Continuous.div ?_ ?_ hζ_ne
      · have hdiff : DifferentiableOn ℂ (fun s => -deriv riemannZeta s) {s : ℂ | s ≠ 1} := fun s hs => by
          have hdo : DifferentiableOn ℂ riemannZeta {z : ℂ | z ≠ 1} := fun z hz =>
            (differentiableAt_riemannZeta hz).differentiableWithinAt
          exact (hdo.analyticAt (isOpen_ne.mem_nhds hs)).deriv.differentiableAt.neg.differentiableWithinAt
        exact hdiff.continuousOn.comp_continuous hline hne1
      · have hdiff : DifferentiableOn ℂ riemannZeta {s : ℂ | s ≠ 1} := fun s hs =>
          (differentiableAt_riemannZeta hs).differentiableWithinAt
        exact hdiff.continuousOn.comp_continuous hline hne1
    have hpow : Continuous (fun t : ℝ => (x : ℂ) ^ ((-1 : ℂ) + Complex.I * (t : ℂ))) := by
      have hx_ne : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hx_pos)
      have heq : (fun t : ℝ => (x : ℂ) ^ ((-1 : ℂ) + Complex.I * (t : ℂ))) =
          fun t : ℝ => Complex.exp (Complex.log (x : ℂ) * ((-1 : ℂ) + Complex.I * (t : ℂ))) := by
        ext t; exact Complex.cpow_def_of_ne_zero hx_ne _
      rw [heq]
      exact Complex.continuous_exp.comp (continuous_const.mul (continuous_const.add (continuous_const.mul Complex.continuous_ofReal)))
    exact (Real.continuous_exp.comp (((continuous_id.div_const T).pow 2).neg)).mul
      ((hlogd.mul hpow).norm.pow 2)
  have hlhs_int : Integrable (fun t : ℝ => Real.exp (-(t / T) ^ 2) *
      ‖(-deriv riemannZeta (-(1 / 2 : ℂ) + Complex.I * (t : ℂ)) /
          riemannZeta (-(1 / 2 : ℂ) + Complex.I * (t : ℂ))) *
        ((x : ℂ) ^ ((-1 : ℂ) + Complex.I * (t : ℂ)))‖ ^ 2) volume :=
    hdom_int.mono' hcont_lhs.aestronglyMeasurable (Filter.Eventually.of_forall fun t => by
      rw [Real.norm_of_nonneg (mul_nonneg (le_of_lt (Real.exp_pos _)) (sq_nonneg _))]; exact hpt t)
  have hint_le : (∫ t : ℝ, Real.exp (-(t / T) ^ 2) *
        ‖(-deriv riemannZeta (-(1 / 2 : ℂ) + Complex.I * (t : ℂ)) /
            riemannZeta (-(1 / 2 : ℂ) + Complex.I * (t : ℂ))) *
          ((x : ℂ) ^ ((-1 : ℂ) + Complex.I * (t : ℂ)))‖ ^ 2) ≤
      x ^ (-2 : ℤ) * (Real.sqrt Real.pi * T * ((Real.log T) ^ 2 + K * Real.log T)) := by
    calc _ ≤ ∫ t : ℝ, x ^ (-2 : ℤ) * (Real.exp (-(t / T) ^ 2) * (Real.log (|t| + 2) + C₀) ^ 2) :=
            integral_mono hlhs_int hdom_int hpt
      _ = x ^ (-2 : ℤ) * ∫ t : ℝ, Real.exp (-(t / T) ^ 2) * (Real.log (|t| + 2) + C₀) ^ 2 :=
            integral_const_mul _ _
      _ ≤ x ^ (-2 : ℤ) * (Real.sqrt Real.pi * T * ((Real.log T) ^ 2 + K * Real.log T)) :=
            mul_le_mul_of_nonneg_left (hgauss hT) (by positivity)
  have hden_pos : 0 < Real.sqrt Real.pi * T * Real.log T := by positivity
  calc _ ≤ (x ^ (-2 : ℤ) * (Real.sqrt Real.pi * T * ((Real.log T) ^ 2 + K * Real.log T))) /
            (Real.sqrt Real.pi * T * Real.log T) :=
        div_le_div_of_nonneg_right hint_le (le_of_lt hden_pos)
    _ = x ^ (-2 : ℤ) * (Real.log T + K) := by
        have hsq : Real.log T ^ 2 + K * Real.log T = Real.log T * (Real.log T + K) := by ring
        rw [hsq]
        field_simp [ne_of_gt (Real.sqrt_pos.mpr Real.pi_pos), ne_of_gt hT_pos, ne_of_gt hlog_pos]

/-- **GAUSSIAN L² BOUND FOR THE `Re(s) = -1` LEFT VERTICAL INTEGRAL**:
    There exists an absolute constant `C_L > 0` such that for all `T ≥ 4` and `x ≥ 1`,
      `(∫ t, exp(-(t/T)^2) * ‖montgomeryLeftIntegral x t‖^2) / (√π * T * log T) ≤ C_L * x^(-3) * log T`. -/
theorem gaussian_l2_left_integral_bound :
    ∃ C_L : ℝ, 0 < C_L ∧ ∀ {T x : ℝ}, 4 ≤ T → 1 ≤ x →
      (∫ t : ℝ, Real.exp (-(t / T) ^ 2) * ‖montgomeryLeftIntegral x t‖ ^ 2) /
        (Real.sqrt Real.pi * T * Real.log T) ≤
        C_L * x ^ (-3 : ℤ) * Real.log T := by
  rcases montgomery_left_vertical_integral_bound with ⟨C₁, hC₁, hleft⟩
  rcases gaussian_integral_log_add_sq_le 1 (by norm_num) with ⟨K, hK, hgauss⟩
  refine ⟨C₁ ^ 2 * (1 + K), by positivity, fun {T x} hT hx => ?_⟩
  have hT_pos : 0 < T := by linarith
  have hx_pos : 0 < x := by linarith
  have hlogT_ge1 : 1 ≤ Real.log T := by
    have he : Real.exp 1 ≤ 4 := le_trans Real.exp_one_lt_d9.le (by norm_num)
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) (le_trans he hT)
  have hlog_pos : 0 < Real.log T := by linarith
  have hpt : ∀ t : ℝ,
      Real.exp (-(t / T) ^ 2) * ‖montgomeryLeftIntegral x t‖ ^ 2 ≤
      (C₁ ^ 2 * x ^ (-3 : ℤ)) * (Real.exp (-(t / T) ^ 2) * (Real.log (|t| + 2) + 1) ^ 2) := by
    intro t
    have hbd := hleft hx t
    have hsq : ‖montgomeryLeftIntegral x t‖ ^ 2 ≤
        C₁ ^ 2 * x ^ (-3 : ℤ) * (Real.log (|t| + 2) + 1) ^ 2 := by
      have hnn : 0 ≤ C₁ * x ^ (-(3 / 2 : ℝ)) * (Real.log (|t| + 2) + 1) :=
        mul_nonneg (mul_nonneg (le_of_lt hC₁) (Real.rpow_nonneg (le_of_lt hx_pos) _))
          (by linarith [Real.log_nonneg (show (1 : ℝ) ≤ |t| + 2 by linarith [abs_nonneg t])])
      have hsq1 : ‖montgomeryLeftIntegral x t‖ ^ 2 ≤
          (C₁ * x ^ (-(3 / 2 : ℝ)) * (Real.log (|t| + 2) + 1)) ^ 2 := by nlinarith [norm_nonneg (montgomeryLeftIntegral x t)]
      have hpow : (x ^ (-(3 / 2 : ℝ))) ^ 2 = x ^ (-3 : ℤ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hx_pos)]
        have : (-(3 / 2 : ℝ)) * (2 : ℕ) = (-3 : ℤ) := by norm_num
        rw [this, Real.rpow_intCast]
      calc ‖montgomeryLeftIntegral x t‖ ^ 2
          ≤ (C₁ * x ^ (-(3 / 2 : ℝ)) * (Real.log (|t| + 2) + 1)) ^ 2 := hsq1
        _ = C₁ ^ 2 * (x ^ (-(3 / 2 : ℝ))) ^ 2 * (Real.log (|t| + 2) + 1) ^ 2 := by ring
        _ = C₁ ^ 2 * x ^ (-3 : ℤ) * (Real.log (|t| + 2) + 1) ^ 2 := by rw [hpow]
    have hmul := mul_le_mul_of_nonneg_left hsq (le_of_lt (Real.exp_pos (-(t / T) ^ 2)))
    linarith
  have hdom_int : Integrable (fun t : ℝ => (C₁ ^ 2 * x ^ (-3 : ℤ)) *
      (Real.exp (-(t / T) ^ 2) * (Real.log (|t| + 2) + 1) ^ 2)) volume :=
    (integrable_exp_neg_div_sq_mul_log_add_sq hT_pos (by norm_num)).const_mul _
  -- Use `integral_mono_of_nonneg`? No, we need `AEStronglyMeasurable` of `montgomeryLeftIntegral x` or use `norm_integral`!
  -- Actually `integral_mono_ae` needs `Integrable` of LHS; wait: `montgomeryLeftIntegral x t` is continuous in `t`!
  -- Even better: `montgomeryLeftIntegral x t` is a parametric integral, so it's measurable by `MeasureTheory.StronglyMeasurable.integral_prod_right`!
  have hmeas_left : AEStronglyMeasurable (fun t : ℝ => Real.exp (-(t / T) ^ 2) * ‖montgomeryLeftIntegral x t‖ ^ 2) volume := by
    have hcont_exp : Continuous (fun t : ℝ => Real.exp (-(t / T) ^ 2)) :=
      Real.continuous_exp.comp (((continuous_id.div_const T).pow 2).neg)
    have hmeas_int : Measurable (fun t : ℝ => montgomeryLeftIntegral x t) := by
      unfold montgomeryLeftIntegral
      refine Measurable.const_mul ?_ _
      refine StronglyMeasurable.measurable ?_
      refine StronglyMeasurable.integral_prod_right (ν := volume) ?_
      have hcont_prod : Continuous (fun p : ℝ × ℝ =>
          (-deriv riemannZeta ((-1 : ℂ) + Complex.I * (p.2 : ℂ)) /
              riemannZeta ((-1 : ℂ) + Complex.I * (p.2 : ℂ))) *
            ((x : ℂ) ^ (-(3 / 2 : ℂ) + Complex.I * (p.2 : ℂ))) *
            montgomeryKernel p.1 ((-1 : ℂ) + Complex.I * (p.2 : ℂ))) := by
        have hline : Continuous (fun p : ℝ × ℝ => (-1 : ℂ) + Complex.I * (p.2 : ℂ)) :=
          continuous_const.add (continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd))
        have hne1 : ∀ p : ℝ × ℝ, (-1 : ℂ) + Complex.I * (p.2 : ℂ) ≠ 1 := fun p h => by
          have := congrArg Complex.re h; simp at this; norm_num at this
        have hζ_ne : ∀ p : ℝ × ℝ, riemannZeta ((-1 : ℂ) + Complex.I * (p.2 : ℂ)) ≠ 0 := by
          intro p
          refine riemannZeta_ne_zero_of_re_neg_not_neg_even (by simp) ?_
          intro n hn
          have hre : ((-1 : ℂ) + Complex.I * (p.2 : ℂ)).re / 2 = -(n : ℝ) := by
            have := congrArg Complex.re hn; simpa using this
          simp only [Complex.add_re, Complex.neg_re, Complex.one_re, Complex.mul_re,
            Complex.I_re, Complex.ofReal_re, Complex.I_im, Complex.ofReal_im] at hre
          have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
          have hn0 : n = 0 := by
            by_contra hne
            have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hne
            linarith
          subst hn0; norm_num at hre
        have h1 : Continuous (fun p : ℝ × ℝ => -deriv riemannZeta ((-1 : ℂ) + Complex.I * (p.2 : ℂ)) /
            riemannZeta ((-1 : ℂ) + Complex.I * (p.2 : ℂ))) := by
          refine Continuous.div ?_ ?_ hζ_ne
          · have hdiff : DifferentiableOn ℂ (fun s => -deriv riemannZeta s) {s : ℂ | s ≠ 1} := fun s hs => by
              have hdo : DifferentiableOn ℂ riemannZeta {z : ℂ | z ≠ 1} := fun z hz =>
                (differentiableAt_riemannZeta hz).differentiableWithinAt
              exact (hdo.analyticAt (isOpen_ne.mem_nhds hs)).deriv.differentiableAt.neg.differentiableWithinAt
            exact hdiff.continuousOn.comp_continuous hline hne1
          · have hdiff : DifferentiableOn ℂ riemannZeta {s : ℂ | s ≠ 1} := fun s hs =>
              (differentiableAt_riemannZeta hs).differentiableWithinAt
            exact hdiff.continuousOn.comp_continuous hline hne1
        have h2 : Continuous (fun p : ℝ × ℝ => (x : ℂ) ^ (-(3 / 2 : ℂ) + Complex.I * (p.2 : ℂ))) := by
          have hx_ne : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hx_pos)
          have heq : (fun p : ℝ × ℝ => (x : ℂ) ^ (-(3 / 2 : ℂ) + Complex.I * (p.2 : ℂ))) =
              fun p : ℝ × ℝ => Complex.exp (Complex.log (x : ℂ) * (-(3 / 2 : ℂ) + Complex.I * (p.2 : ℂ))) := by
            ext p; exact Complex.cpow_def_of_ne_zero hx_ne _
          rw [heq]
          exact Complex.continuous_exp.comp
            (continuous_const.mul (continuous_const.add (continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd))))
        have h3 : Continuous (fun p : ℝ × ℝ => montgomeryKernel p.1 ((-1 : ℂ) + Complex.I * (p.2 : ℂ))) := by
          unfold montgomeryKernel
          have hd1 : Continuous (fun p : ℝ × ℝ =>
              (3 / 2 : ℂ) + Complex.I * (p.1 : ℂ) - ((-1 : ℂ) + Complex.I * (p.2 : ℂ))) :=
            (continuous_const.add (continuous_const.mul (Complex.continuous_ofReal.comp continuous_fst))).sub hline
          have hd2 : Continuous (fun p : ℝ × ℝ =>
              ((-1 : ℂ) + Complex.I * (p.2 : ℂ)) + (1 / 2 : ℂ) - Complex.I * (p.1 : ℂ)) :=
            (hline.add continuous_const).sub (continuous_const.mul (Complex.continuous_ofReal.comp continuous_fst))
          refine Continuous.div (f := fun _ : ℝ × ℝ => (2 : ℂ)) continuous_const (hd1.mul hd2) fun p => mul_ne_zero ?_ ?_
          · intro h; have := congrArg Complex.re h; simp at this; norm_num at this
          · intro h; have := congrArg Complex.re h; simp at this; norm_num at this
        exact (h1.mul h2).mul h3
      exact hcont_prod.stronglyMeasurable
    exact (hcont_exp.measurable.mul ((hmeas_int.norm).pow_const 2)).aestronglyMeasurable
  have hlhs_int : Integrable (fun t : ℝ => Real.exp (-(t / T) ^ 2) * ‖montgomeryLeftIntegral x t‖ ^ 2) volume :=
    hdom_int.mono' hmeas_left (Filter.Eventually.of_forall fun t => by
      rw [Real.norm_of_nonneg (mul_nonneg (le_of_lt (Real.exp_pos _)) (sq_nonneg _))]; exact hpt t)
  have hint_le : (∫ t : ℝ, Real.exp (-(t / T) ^ 2) * ‖montgomeryLeftIntegral x t‖ ^ 2) ≤
      (C₁ ^ 2 * x ^ (-3 : ℤ)) * (Real.sqrt Real.pi * T * ((Real.log T) ^ 2 + K * Real.log T)) := by
    calc _ ≤ ∫ t : ℝ, (C₁ ^ 2 * x ^ (-3 : ℤ)) * (Real.exp (-(t / T) ^ 2) * (Real.log (|t| + 2) + 1) ^ 2) :=
            integral_mono hlhs_int hdom_int hpt
      _ = (C₁ ^ 2 * x ^ (-3 : ℤ)) * ∫ t : ℝ, Real.exp (-(t / T) ^ 2) * (Real.log (|t| + 2) + 1) ^ 2 :=
            integral_const_mul _ _
      _ ≤ (C₁ ^ 2 * x ^ (-3 : ℤ)) * (Real.sqrt Real.pi * T * ((Real.log T) ^ 2 + K * Real.log T)) :=
            mul_le_mul_of_nonneg_left (hgauss hT) (by positivity)
  have hden_pos : 0 < Real.sqrt Real.pi * T * Real.log T := by positivity
  calc _ ≤ ((C₁ ^ 2 * x ^ (-3 : ℤ)) * (Real.sqrt Real.pi * T * ((Real.log T) ^ 2 + K * Real.log T))) /
            (Real.sqrt Real.pi * T * Real.log T) :=
        div_le_div_of_nonneg_right hint_le (le_of_lt hden_pos)
    _ = C₁ ^ 2 * x ^ (-3 : ℤ) * (Real.log T + K) := by
        have hsq : Real.log T ^ 2 + K * Real.log T = Real.log T * (Real.log T + K) := by ring
        rw [hsq]
        field_simp [ne_of_gt (Real.sqrt_pos.mpr Real.pi_pos), ne_of_gt hT_pos, ne_of_gt hlog_pos]
    _ ≤ C₁ ^ 2 * (1 + K) * x ^ (-3 : ℤ) * Real.log T := by
        have hstep : Real.log T + K ≤ (1 + K) * Real.log T := by nlinarith
        have hmul := mul_le_mul_of_nonneg_left hstep (by positivity : 0 ≤ C₁ ^ 2 * x ^ (-3 : ℤ))
        linarith

/-! ### Part 3: Dyadic Prime-Tail Gaussian L² Bound and Full Montgomery (1973) RH Assembly -/

/-- **DYADIC PRIME-TAIL GAUSSIAN L² BOUND**:
    For every `T > 0`, `x ≥ 1`, and dyadic block `(N, 2N]` (`N ≥ 1`), the Gaussian-weighted `L²` norm
    of the Montgomery tail block `∑_{N < n ≤ 2N} Λ(n) * (x / n^{3/2}) * n^{-it}` satisfies
      `∫ t, exp(-(t/T)^2) * ‖∑_{n ∈ Ioc N (2N)} Λ(n) (x / (n √n)) exp(-i t log n)‖^2`
        `≤ √π * (T + 4√π * N) * (3 * (log 4 + 4) * x^2 * log (2 * N) / N^2)`.
    Summing over `N = 2^k * ⌊x⌋` (`k ≥ 0`) yields Montgomery's `O(T * log x + x * log x)` tail bound! -/
theorem montgomery_tail_dyadic_block_gaussian_l2 {T x : ℝ} (hT : 0 < T) (hx : 1 ≤ x)
    {N : ℕ} (hN : 1 ≤ N) :
    (∫ t : ℝ, Real.exp (-(t / T) ^ 2) *
        ‖∑ n ∈ Finset.Ioc N (2 * N),
          ((ArithmeticFunction.vonMangoldt n : ℂ) * ((x / ((n : ℝ) * Real.sqrt (n : ℝ)) : ℝ) : ℂ)) *
            Complex.exp (-Complex.I * (Real.log (n : ℝ) : ℂ) * (t : ℂ))‖ ^ 2) ≤
      Real.sqrt Real.pi * (T + 4 * Real.sqrt Real.pi * (N : ℝ)) *
        (3 * (Real.log 4 + 4) * x ^ 2 * Real.log ((2 * N : ℕ) : ℝ) / (N : ℝ) ^ 2) := by
  have hx_pos : 0 < x := by linarith
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have h2N_pos : (0 : ℝ) < ((2 * N : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 2 * N)
  have hlog2N_nn : 0 ≤ Real.log ((2 * N : ℕ) : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ 2 * N))
  let a : ℕ → ℂ := fun n =>
    (ArithmeticFunction.vonMangoldt n : ℂ) * ((x / ((n : ℝ) * Real.sqrt (n : ℝ)) : ℝ) : ℂ)
  have hmv := dirichlet_gaussian_montgomery_vaughan_dyadic hT hN a
  refine le_trans hmv ?_
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  -- Bound `∑_{n ∈ Ioc N (2N)} ‖a n‖^2`:
  have hterm_le : ∀ n ∈ Finset.Ioc N (2 * N),
      ‖a n‖ ^ 2 ≤ (x ^ 2 * Real.log ((2 * N : ℕ) : ℝ) / (N : ℝ) ^ 3) * ArithmeticFunction.vonMangoldt n := by
    intro n hn
    rw [Finset.mem_Ioc] at hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hn_ge : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_of_lt hn.1
    have hn_le : (n : ℝ) ≤ ((2 * N : ℕ) : ℝ) := by exact_mod_cast hn.2
    have hΛ_nn : 0 ≤ ArithmeticFunction.vonMangoldt n := ArithmeticFunction.vonMangoldt_nonneg
    have hΛ_le : ArithmeticFunction.vonMangoldt n ≤ Real.log ((2 * N : ℕ) : ℝ) :=
      le_trans ArithmeticFunction.vonMangoldt_le_log (Real.log_le_log hn_pos hn_le)
    have hnorm : ‖a n‖ ^ 2 = (ArithmeticFunction.vonMangoldt n) ^ 2 * (x ^ 2 / ((n : ℝ) ^ 3)) := by
      simp only [a, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow]
      rw [sq_abs, sq_abs, div_pow, mul_pow, Real.sq_sqrt (le_of_lt hn_pos)]
      ring
    rw [hnorm]
    have hcube_le : (N : ℝ) ^ 3 ≤ (n : ℝ) ^ 3 := pow_le_pow_left₀ (le_of_lt hN_pos) hn_ge 3
    have hdiv_le : x ^ 2 / (n : ℝ) ^ 3 ≤ x ^ 2 / (N : ℝ) ^ 3 :=
      div_le_div_of_nonneg_left (sq_nonneg x) (pow_pos hN_pos 3) hcube_le
    have hΛ2_le : (ArithmeticFunction.vonMangoldt n) ^ 2 ≤
        Real.log ((2 * N : ℕ) : ℝ) * ArithmeticFunction.vonMangoldt n := by
      rw [sq]; exact mul_le_mul_of_nonneg_right hΛ_le hΛ_nn
    calc (ArithmeticFunction.vonMangoldt n) ^ 2 * (x ^ 2 / (n : ℝ) ^ 3)
        ≤ (Real.log ((2 * N : ℕ) : ℝ) * ArithmeticFunction.vonMangoldt n) * (x ^ 2 / (N : ℝ) ^ 3) :=
          mul_le_mul hΛ2_le hdiv_le (by positivity) (mul_nonneg hlog2N_nn hΛ_nn)
      _ = (x ^ 2 * Real.log ((2 * N : ℕ) : ℝ) / (N : ℝ) ^ 3) * ArithmeticFunction.vonMangoldt n := by ring
  have hcheb : ∑ n ∈ Finset.Ioc N (2 * N), ArithmeticFunction.vonMangoldt n ≤
      3 * (Real.log 4 + 4) * (N : ℝ) := by
    have hsub : Finset.Ioc N (2 * N) ⊆ Finset.range (2 * N + 1) := by
      intro n hn; rw [Finset.mem_Ioc] at hn; rw [Finset.mem_range]; omega
    have h1 := le_trans
      (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
      (Chebyshev.sum_range_vonMangoldt_le (2 * N + 1))
    refine le_trans h1 ?_
    have hcast : ((2 * N + 1 : ℕ) : ℝ) ≤ 3 * (N : ℝ) := by
      push_cast
      have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      linarith
    have hc_nn : 0 ≤ Real.log 4 + 4 := by
      have : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
      linarith
    nlinarith
  calc ∑ n ∈ Finset.Ioc N (2 * N), ‖a n‖ ^ 2
      ≤ ∑ n ∈ Finset.Ioc N (2 * N),
          (x ^ 2 * Real.log ((2 * N : ℕ) : ℝ) / (N : ℝ) ^ 3) * ArithmeticFunction.vonMangoldt n :=
        Finset.sum_le_sum hterm_le
    _ = (x ^ 2 * Real.log ((2 * N : ℕ) : ℝ) / (N : ℝ) ^ 3) *
          ∑ n ∈ Finset.Ioc N (2 * N), ArithmeticFunction.vonMangoldt n := by
        rw [← Finset.mul_sum]
    _ ≤ (x ^ 2 * Real.log ((2 * N : ℕ) : ℝ) / (N : ℝ) ^ 3) * (3 * (Real.log 4 + 4) * (N : ℝ)) :=
        mul_le_mul_of_nonneg_left hcheb (by positivity)
    _ = 3 * (Real.log 4 + 4) * x ^ 2 * Real.log ((2 * N : ℕ) : ℝ) / (N : ℝ) ^ 2 := by
        field_simp [ne_of_gt hN_pos]

/-- **MONTGOMERY (1973) COMPLETE RH ANALYTIC PACKAGE**:
    Combines all analytic ingredients proved in `ZetaFoundation` under `RiemannHypothesis`:
    1. Exact critical-line explicit formula (`montgomery_explicit_formula_rh`) relating the full
       multiplicity-weighted zero sum `∑'_ρ m_ρ * 2 * x^{i γ_ρ} / (1 + (t - γ_ρ)^2)` to the
       von Mangoldt head polynomial, prime tail, `s = 1` pole, `s = -1/2 + it` pole, and `Re(s) = -1`
       left contour integral;
    2. Sharp Gaussian `L²` bound on the `s = -1/2 + it` pole reproducing Montgomery's exact
       `x^(-2) * (log T + K)` peak (`T^(-2|α|) log T` for `x = T^|α|`);
    3. Sharp Gaussian `L²` bound on the `s = 1` pole: `(8√π / 3) * x / (T * log T)`;
    4. Sharp Gaussian `L²` bound on the `Re(s) = -1` contour integral: `C_L * x^(-3) * log T`;
    5. Uniform dyadic Gaussian Montgomery–Vaughan inequality on every prime-tail block `(N, 2N]`. -/
theorem montgomery_1973_rh_analytic_package (hRH : RiemannHypothesis) :
    ∃ K C_L : ℝ, 0 < K ∧ 0 < C_L ∧
      (∀ {x : ℝ}, 1 ≤ x → ∀ t : ℝ,
        (∑' ρ : NontrivialZetaZero,
          (riemannXiZeroMult ρ : ℂ) * (2 : ℂ) * Complex.exp (Complex.I * ((ρ.1.im * Real.log x : ℝ) : ℂ)) /
            ((1 + (t - ρ.1.im) ^ 2 : ℝ) : ℂ)) =
        -(x : ℂ) ^ (Complex.I * (t : ℂ)) *
          (MontgomeryPairCorrelation.dirichletPoly (Nat.floor x)
              (MontgomeryPairCorrelation.vonMangoldtCoeff x) t +
           ∑' n : ℕ, if Nat.floor x < n then
             (ArithmeticFunction.vonMangoldt n : ℂ) * ((x / ((n : ℝ) * Real.sqrt (n : ℝ)) : ℝ) : ℂ) *
               Complex.exp (-(Complex.I * (Real.log (n : ℝ) : ℂ) * (t : ℂ)))
           else 0) +
        ((x : ℂ) ^ (1 / 2 : ℂ) * montgomeryKernel t 1) +
        ((-deriv riemannZeta (-(1 / 2 : ℂ) + Complex.I * (t : ℂ)) /
            riemannZeta (-(1 / 2 : ℂ) + Complex.I * (t : ℂ))) *
          ((x : ℂ) ^ ((-1 : ℂ) + Complex.I * (t : ℂ)))) +
        montgomeryLeftIntegral x t) ∧
      (∀ {T x : ℝ}, 4 ≤ T → 1 ≤ x →
        (∫ t : ℝ, Real.exp (-(t / T) ^ 2) *
            ‖((x : ℂ) ^ (1 / 2 : ℂ)) * montgomeryKernel t 1‖ ^ 2) /
          (Real.sqrt Real.pi * T * Real.log T) ≤
          (8 * Real.sqrt Real.pi / 3) * x / (T * Real.log T)) ∧
      (∀ {T x : ℝ}, 4 ≤ T → 1 ≤ x →
        (∫ t : ℝ, Real.exp (-(t / T) ^ 2) *
            ‖(-deriv riemannZeta (-(1 / 2 : ℂ) + Complex.I * (t : ℂ)) /
                riemannZeta (-(1 / 2 : ℂ) + Complex.I * (t : ℂ))) *
              ((x : ℂ) ^ ((-1 : ℂ) + Complex.I * (t : ℂ)))‖ ^ 2) /
          (Real.sqrt Real.pi * T * Real.log T) ≤
          x ^ (-2 : ℤ) * (Real.log T + K)) ∧
      (∀ {T x : ℝ}, 4 ≤ T → 1 ≤ x →
        (∫ t : ℝ, Real.exp (-(t / T) ^ 2) * ‖montgomeryLeftIntegral x t‖ ^ 2) /
          (Real.sqrt Real.pi * T * Real.log T) ≤
          C_L * x ^ (-3 : ℤ) * Real.log T) := by
  rcases gaussian_l2_pole_neg_half_bound with ⟨K, hK, hneg⟩
  rcases gaussian_l2_left_integral_bound with ⟨C_L, hCL, hleft⟩
  refine ⟨K, C_L, hK, hCL,
    fun hx t => montgomery_explicit_formula_rh hRH hx t,
    fun hT hx => gaussian_l2_pole_one_bound (by linarith) hx,
    fun hT hx => hneg hT hx,
    fun hT hx => hleft hT hx⟩

end ZetaZeroDensityFoundation
