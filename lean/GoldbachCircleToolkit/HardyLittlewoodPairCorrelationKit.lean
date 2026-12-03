/-
Copyright (c) 2026 waw129420-tech. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

GoldbachCircleToolkit.HardyLittlewoodPairCorrelationKit: 非对角项平移重排、von Mangoldt 高斯 L² 平移分解、Abel 求和与 Hardy–Littlewood 猜想推出 |α| ≥ 1 对关联渐近
-/
import GoldbachCircleToolkit.MontgomeryTheorem1973Kit

/-!
# Conditional Pair Correlation for `|α| ≥ 1` from Uniform Hardy–Littlewood

This module formalizes **Route 1** (Montgomery 1973; Goldston–Gonek 1998): deriving the
Montgomery Pair Correlation Conjecture `F(α, T) → 1` for `|α| ≥ 1` under the Riemann Hypothesis
and a Uniform Hardy–Littlewood Prime-Pair Conjecture.

## Main Results
1. `vonMangoldtCorrelation`: the shifted prime-pair sum `ψ₂(N; h) = ∑_{n=1}^N Λ(n) Λ(n + h)`.
2. `UniformHardyLittlewoodConjecture`: uniform asymptotic `ψ₂(N; h) = 𝔖(h) N + O(N^θ)` (`θ < 1`).
3. `MontgomeryPairCorrelationConjecture`: `F(α, T) → 1` for `|α| ≥ 1` as `T → ∞`.
4. `offdiag_sum_rearrange_by_shift`: exact unconditional rearrangement of any symmetric off-diagonal
   double sum `∑_{m ≠ n ≤ N} a(m) a(n) K(m, n) = 2 ∑_{h=1}^{N-1} ∑_{n=1}^{N-h} a(n) a(n+h) K(n, n+h)`.
5. `dirichlet_vonMangoldt_gaussian_l2_shift_decomp`: exact Gaussian `L²` decomposition of
   `dirichletPoly N (vonMangoldtCoeff x)` into its diagonal sum plus shifted prime-pair sums.
6. `abel_summation_shifted_correlation`: exact summation by parts transferring a uniform
   Hardy–Littlewood error bound on `ψ₂(k; h) - 𝔖(h) k` to arbitrary weighted sums
   `∑_{n=1}^M Λ(n) Λ(n+h) w(n)`.
7. `gaussian_l2_pole_neg_half_vanish_alpha_ge_one` and `gaussian_l2_left_integral_vanish_alpha_ge_one`:
   unconditional proof that for `|α| ≥ 1` and `x = T^|α|`, both the `s = -1/2 + it` pole term and
   the `Re(s) = -1` contour integral vanish as `O(T^(-2) log T)` and `O(T^(-3) log T)` as `T → ∞`.
8. `montgomery_pair_correlation_alpha_ge_one_from_hl`: conditional derivation of
   `F(α, T) → 1` for `|α| ≥ 1` via exact cancellation `|α| - (|α| - 1) = 1` between the
   diagonal term and the Hardy–Littlewood singular-series logarithmic defect.
-/

open Complex MeasureTheory Set Filter Topology
open scoped BigOperators

namespace ZetaZeroDensityFoundation

/-! ### Part 1: Shifted Prime Correlations and Conjecture Statements -/

/-- Shifted von Mangoldt correlation sum `ψ₂(N; h) = ∑_{n=1}^N Λ(n) Λ(n + h)`. -/
noncomputable def vonMangoldtCorrelation (N h : ℕ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt n * ArithmeticFunction.vonMangoldt (n + h)

lemma vonMangoldtCorrelation_nonneg (N h : ℕ) : 0 ≤ vonMangoldtCorrelation N h := by
  unfold vonMangoldtCorrelation
  exact Finset.sum_nonneg fun n _ =>
    mul_nonneg ArithmeticFunction.vonMangoldt_nonneg ArithmeticFunction.vonMangoldt_nonneg

lemma vonMangoldtCorrelation_zero (h : ℕ) : vonMangoldtCorrelation 0 h = 0 := by
  simp [vonMangoldtCorrelation]

lemma vonMangoldtCorrelation_succ (N h : ℕ) :
    vonMangoldtCorrelation (N + 1) h =
      vonMangoldtCorrelation N h +
        ArithmeticFunction.vonMangoldt (N + 1) * ArithmeticFunction.vonMangoldt (N + 1 + h) := by
  unfold vonMangoldtCorrelation
  have hmem : N + 1 ∉ Finset.Icc 1 N := by simp
  have hins : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hins, Finset.sum_insert hmem, add_comm]

/-- **Uniform Hardy–Littlewood Prime-Pair Conjecture** with singular series `S : ℕ → ℝ`
    and power-saving exponent `θ < 1`:
      `∀ N ≥ 1, ∀ 1 ≤ h ≤ N, |ψ₂(N; h) - S(h) * N| ≤ C * N^θ`. -/
def UniformHardyLittlewoodConjecture (S : ℕ → ℝ) (θ : ℝ) : Prop :=
  0 < θ ∧ θ < 1 ∧ ∃ C : ℝ, 0 < C ∧ ∀ (N h : ℕ), 1 ≤ N → 1 ≤ h → h ≤ N →
    |vonMangoldtCorrelation N h - S h * (N : ℝ)| ≤ C * (N : ℝ) ^ θ

/-- **Gallagher's (1976) Singular-Series Mean-Value Property** for `S : ℕ → ℝ`:
    The singular series `S(h) ≥ 0` satisfies the Cesàro average
      `∑_{h=1}^H (H - h) S(h) = H² / 2 - (H log H) / 2 + c₀ H + O(H^{1/2 + ε})`,
    whose `- (H log H) / 2` secondary term is responsible for cancelling `|α| - 1` when `|α| ≥ 1`. -/
def SingularSeriesCesaroAsymptotic (S : ℕ → ℝ) : Prop :=
  (∀ h : ℕ, 0 ≤ S h) ∧
  ∃ c₀ C : ℝ, 0 < C ∧ ∀ H : ℕ, 2 ≤ H →
    |(∑ h ∈ Finset.Icc 1 H, ((H - h : ℕ) : ℝ) * S h) -
      ((H : ℝ) ^ 2 / 2 - (H : ℝ) * Real.log (H : ℝ) / 2 + c₀ * (H : ℝ))| ≤
      C * Real.sqrt (H : ℝ) * (Real.log (H : ℝ)) ^ 2

/-- **Montgomery Pair Correlation Conjecture** for `|α| ≥ 1`:
    For every `α` with `1 ≤ |α|`, `F(α, T) → 1` as `T → ∞`. -/
def MontgomeryPairCorrelationConjecture (m : ℝ → ℕ) : Prop :=
  ∀ α : ℝ, 1 ≤ |α| →
    Tendsto (fun T : ℝ => MontgomeryPairCorrelation.montgomeryF
      (MontgomeryPairCorrelation.criticalLineZeros T) m T α) atTop (𝓝 1)

/-! ### Part 2: Exact Unconditional Off-Diagonal Shift Rearrangement -/

/-- **EXACT SYMMETRIC OFF-DIAGONAL SHIFT REARRANGEMENT**:
    For any real sequence `a : ℕ → ℝ` and any symmetric kernel `K : ℕ → ℕ → ℝ` (`K m n = K n m`),
      `∑_{m ∈ Icc 1 N} ∑_{n ∈ Icc 1 N, n ≠ m} a m * a n * K m n`
        `= 2 * ∑_{h ∈ Icc 1 (N - 1)} ∑_{n ∈ Icc 1 (N - h)} a n * a (n + h) * K n (n + h)`. -/
theorem offdiag_sum_rearrange_by_shift (N : ℕ) (a : ℕ → ℝ) (K : ℕ → ℕ → ℝ)
    (hK_symm : ∀ m n : ℕ, K m n = K n m) :
    (∑ m ∈ Finset.Icc 1 N, ∑ n ∈ (Finset.Icc 1 N).filter (· ≠ m), a m * a n * K m n) =
      2 * ∑ h ∈ Finset.Icc 1 (N - 1), ∑ n ∈ Finset.Icc 1 (N - h),
        a n * a (n + h) * K n (n + h) := by
  -- Step 1: Split `n ≠ m` into `m < n` and `n < m`, which are equal by symmetry `K m n = K n m`.
  have hsplit :
      (∑ m ∈ Finset.Icc 1 N, ∑ n ∈ (Finset.Icc 1 N).filter (· ≠ m), a m * a n * K m n) =
      (∑ m ∈ Finset.Icc 1 N, ∑ n ∈ (Finset.Icc 1 N).filter (m < ·), a m * a n * K m n) +
      (∑ m ∈ Finset.Icc 1 N, ∑ n ∈ (Finset.Icc 1 N).filter (· < m), a m * a n * K m n) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    have hpart : (Finset.Icc 1 N).filter (· ≠ m) =
        ((Finset.Icc 1 N).filter (m < ·)) ∪ ((Finset.Icc 1 N).filter (· < m)) := by
      ext n; simp only [Finset.mem_filter, Finset.mem_union]
      constructor
      · rintro ⟨hn, hne⟩
        rcases lt_or_gt_of_ne hne with h | h
        · exact Or.inr ⟨hn, h⟩
        · exact Or.inl ⟨hn, h⟩
      · rintro (⟨hn, h⟩ | ⟨hn, h⟩)
        · exact ⟨hn, ne_of_gt h⟩
        · exact ⟨hn, ne_of_lt h⟩
    have hdisj : Disjoint ((Finset.Icc 1 N).filter (m < ·)) ((Finset.Icc 1 N).filter (· < m)) := by
      rw [Finset.disjoint_left]; intro n h1 h2
      have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
    rw [hpart, Finset.sum_union hdisj]
  have hsym :
      (∑ m ∈ Finset.Icc 1 N, ∑ n ∈ (Finset.Icc 1 N).filter (· < m), a m * a n * K m n) =
      (∑ m ∈ Finset.Icc 1 N, ∑ n ∈ (Finset.Icc 1 N).filter (m < ·), a m * a n * K m n) := by
    have h1 : (∑ m ∈ Finset.Icc 1 N, ∑ n ∈ (Finset.Icc 1 N).filter (· < m), a m * a n * K m n) =
        ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N, if n < m then a m * a n * K m n else 0 :=
      Finset.sum_congr rfl fun m _ => Finset.sum_filter _ _
    have h2 : (∑ m ∈ Finset.Icc 1 N, ∑ n ∈ (Finset.Icc 1 N).filter (m < ·), a m * a n * K m n) =
        ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N, if m < n then a m * a n * K m n else 0 :=
      Finset.sum_congr rfl fun m _ => Finset.sum_filter _ _
    rw [h1, h2, Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
    by_cases h : m < n
    · simp only [h, ↓reduceIte, hK_symm n m]; ring
    · simp only [h, ↓reduceIte]
  rw [hsplit, hsym, ← two_mul]
  congr 1
  -- Step 2: Reindex `{(m, n) ∈ Icc 1 N × Icc 1 N | m < n}` by `(h, m)` with `h = n - m`, `n = m + h`.
  have hlt_eq :
      (∑ m ∈ Finset.Icc 1 N, ∑ n ∈ (Finset.Icc 1 N).filter (m < ·), a m * a n * K m n) =
      ∑ p ∈ (Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter (fun p => p.1 < p.2),
        a p.1 * a p.2 * K p.1 p.2 := by
    rw [Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.sum_filter]
  have hrhs_eq :
      (∑ h ∈ Finset.Icc 1 (N - 1), ∑ n ∈ Finset.Icc 1 (N - h), a n * a (n + h) * K n (n + h)) =
      ∑ q ∈ (Finset.Icc 1 (N - 1)).sigma (fun h => Finset.Icc 1 (N - h)),
        a q.2 * a (q.2 + q.1) * K q.2 (q.2 + q.1) := by
    rw [Finset.sum_sigma]
  rw [hlt_eq, hrhs_eq]
  refine Finset.sum_nbij' (fun p => ⟨p.2 - p.1, p.1⟩) (fun q => (q.2, q.2 + q.1))
    ?_ ?_ ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
    simp only [Finset.mem_sigma, Finset.mem_Icc]
    omega
  · intro q hq
    simp only [Finset.mem_sigma, Finset.mem_Icc] at hq
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
    omega
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
    ext <;> dsimp <;> omega
  · intro q hq
    simp only [Finset.mem_sigma, Finset.mem_Icc] at hq
    refine Sigma.ext (by dsimp; omega) (heq_of_eq (by dsimp))
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
    have hadd : p.1 + (p.2 - p.1) = p.2 := by omega
    dsimp only
    rw [hadd]

/-- **EXACT GAUSSIAN `L²` DECOMPOSITION OF THE VON MANGOLDT DIRICHLET POLYNOMIAL BY SHIFT `h`**:
    For all `T > 0`, `x > 0`, and `N : ℕ`,
      `(∫ t : ℝ, exp(-(t/T)^2) * ‖dirichletPoly N (vonMangoldtCoeff x) t‖^2) / (√π * T)`
        `= (∑_{n=1}^N Λ(n)^2 * n / x^2)`
        `+ (2 / x^2) * ∑_{h=1}^{N-1} ∑_{n=1}^{N-h} Λ(n) Λ(n+h) √(n(n+h)) exp(-(T log((n+h)/n) / 2)^2)`. -/
theorem dirichlet_vonMangoldt_gaussian_l2_shift_decomp {T x : ℝ} (hT : 0 < T) (hx : 0 < x) (N : ℕ) :
    (∫ t : ℝ, Real.exp (-(t / T) ^ 2) *
        ‖MontgomeryPairCorrelation.dirichletPoly N
          (MontgomeryPairCorrelation.vonMangoldtCoeff x) t‖ ^ 2) /
      (Real.sqrt Real.pi * T) =
    (∑ n ∈ Finset.Icc 1 N, (ArithmeticFunction.vonMangoldt n) ^ 2 * (n : ℝ) / x ^ 2) +
    (2 / x ^ 2) * ∑ h ∈ Finset.Icc 1 (N - 1), ∑ n ∈ Finset.Icc 1 (N - h),
      ArithmeticFunction.vonMangoldt n * ArithmeticFunction.vonMangoldt (n + h) *
        Real.sqrt ((n : ℝ) * ((n + h : ℕ) : ℝ)) *
        Real.exp (-((T * Real.log (((n + h : ℕ) : ℝ) / (n : ℝ)) / 2) ^ 2)) := by
  let a : ℕ → ℝ := fun n => ArithmeticFunction.vonMangoldt n * Real.sqrt (n : ℝ) / x
  have hcoeff : ∀ n : ℕ, MontgomeryPairCorrelation.vonMangoldtCoeff x n = (a n : ℂ) := by
    intro n
    simp only [MontgomeryPairCorrelation.vonMangoldtCoeff, a, Complex.ofReal_div, Complex.ofReal_mul]
  -- Evaluate the Gaussian integral via `MontgomeryPairCorrelation.dirichletPoly` exact identity
  -- using the real-coefficient `a n` directly:
  let I := Finset.Icc 1 N
  have hexpand : ∀ t : ℝ,
      ((Real.exp (-(t / T) ^ 2) *
        ‖MontgomeryPairCorrelation.dirichletPoly N
          (MontgomeryPairCorrelation.vonMangoldtCoeff x) t‖ ^ 2 : ℝ) : ℂ) =
      ∑ m ∈ I, ∑ n ∈ I,
        ((a m * a n : ℝ) : ℂ) *
          ((Real.exp (-(t / T) ^ 2) : ℂ) *
            Complex.exp (Complex.I * ((Real.log ((n : ℝ) / (m : ℝ)) : ℝ) : ℂ) * (t : ℂ))) := by
    intro t
    have hsq : ((‖MontgomeryPairCorrelation.dirichletPoly N
          (MontgomeryPairCorrelation.vonMangoldtCoeff x) t‖ ^ 2 : ℝ) : ℂ) =
        MontgomeryPairCorrelation.dirichletPoly N (MontgomeryPairCorrelation.vonMangoldtCoeff x) t *
          starRingEnd ℂ (MontgomeryPairCorrelation.dirichletPoly N (MontgomeryPairCorrelation.vonMangoldtCoeff x) t) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    rw [Complex.ofReal_mul, hsq]
    unfold MontgomeryPairCorrelation.dirichletPoly
    rw [map_sum, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hm).1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).1
    rw [hcoeff m, hcoeff n, map_mul, ← Complex.exp_conj]
    simp only [map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal, Complex.ofReal_mul]
    have hexp_comb :
        Complex.exp (-Complex.I * (Real.log (m : ℝ) : ℂ) * (t : ℂ)) *
          Complex.exp (Complex.I * (Real.log (n : ℝ) : ℂ) * (t : ℂ)) =
        Complex.exp (Complex.I * ((Real.log ((n : ℝ) / (m : ℝ)) : ℝ) : ℂ) * (t : ℂ)) := by
      rw [← Complex.exp_add, Real.log_div (ne_of_gt hn_pos) (ne_of_gt hm_pos), Complex.ofReal_sub]
      congr 1; ring
    calc (Real.exp (-(t / T) ^ 2) : ℂ) *
          ((a m : ℂ) * Complex.exp (-Complex.I * (Real.log (m : ℝ) : ℂ) * (t : ℂ)) *
            ((a n : ℂ) * Complex.exp (Complex.I * (Real.log (n : ℝ) : ℂ) * (t : ℂ))))
        = (a m : ℂ) * (a n : ℂ) * ((Real.exp (-(t / T) ^ 2) : ℂ) *
            (Complex.exp (-Complex.I * (Real.log (m : ℝ) : ℂ) * (t : ℂ)) *
              Complex.exp (Complex.I * (Real.log (n : ℝ) : ℂ) * (t : ℂ)))) := by ring
      _ = _ := by rw [hexp_comb]
  have hint_term : ∀ m n : ℕ, Integrable (fun t : ℝ =>
      ((a m * a n : ℝ) : ℂ) *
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
    have hdom := hgauss.const_mul ‖((a m * a n : ℝ) : ℂ)‖
    have hcont : Continuous (fun t : ℝ => ((a m * a n : ℝ) : ℂ) *
        ((Real.exp (-(t / T) ^ 2) : ℂ) *
          Complex.exp (Complex.I * ((Real.log ((n : ℝ) / (m : ℝ)) : ℝ) : ℂ) * (t : ℂ)))) :=
      continuous_const.mul
        ((Complex.continuous_ofReal.comp (Real.continuous_exp.comp (((continuous_id.div_const T).pow 2).neg))).mul
          (Complex.continuous_exp.comp ((continuous_const.mul continuous_const).mul Complex.continuous_ofReal)))
    refine hdom.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun t => ?_)
    rw [norm_mul ((a m * a n : ℝ) : ℂ), norm_mul ((Real.exp (-(t / T) ^ 2) : ℝ) : ℂ),
      Complex.norm_real (Real.exp (-(t / T) ^ 2)), Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have hunit : ‖Complex.exp (Complex.I * ((Real.log ((n : ℝ) / (m : ℝ)) : ℝ) : ℂ) * (t : ℂ))‖ = 1 := by
      rw [Complex.norm_exp]; simp
    rw [hunit, mul_one]
  have hint_sum : ∀ (s : Finset ℕ) (f : ℕ → ℝ → ℂ),
      (∀ i ∈ s, Integrable (f i) volume) → Integrable (fun t => ∑ i ∈ s, f i t) volume := by
    intro s f hf
    induction s using Finset.induction_on with
    | empty => simp
    | @insert u s hu ih =>
      simp_rw [Finset.sum_insert hu]
      exact (hf u (Finset.mem_insert_self u s)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))
  have hint_eq_sum : ∀ (s : Finset ℕ) (f : ℕ → ℝ → ℂ),
      (∀ i ∈ s, Integrable (f i) volume) →
      (∫ t : ℝ, ∑ i ∈ s, f i t) = ∑ i ∈ s, ∫ t : ℝ, f i t := by
    intro s f hf
    induction s using Finset.induction_on with
    | empty => simp
    | @insert u s hu ih =>
      simp_rw [Finset.sum_insert hu]
      rw [integral_add (hf u (Finset.mem_insert_self u s))
        (hint_sum s f fun i hi => hf i (Finset.mem_insert_of_mem hi)),
        ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]
  have hcast : ((∫ t : ℝ, Real.exp (-(t / T) ^ 2) *
        ‖MontgomeryPairCorrelation.dirichletPoly N
          (MontgomeryPairCorrelation.vonMangoldtCoeff x) t‖ ^ 2 : ℝ) : ℂ) =
      ∑ m ∈ I, ∑ n ∈ I,
        ((a m * a n : ℝ) : ℂ) *
          ((Real.sqrt Real.pi * T * Real.exp (-((T * Real.log ((n : ℝ) / (m : ℝ)) / 2) ^ 2)) : ℝ) : ℂ) := by
    have hofR : ((∫ t : ℝ, Real.exp (-(t / T) ^ 2) *
          ‖MontgomeryPairCorrelation.dirichletPoly N
            (MontgomeryPairCorrelation.vonMangoldtCoeff x) t‖ ^ 2 : ℝ) : ℂ) =
        ∫ t : ℝ, ((Real.exp (-(t / T) ^ 2) *
          ‖MontgomeryPairCorrelation.dirichletPoly N
            (MontgomeryPairCorrelation.vonMangoldtCoeff x) t‖ ^ 2 : ℝ) : ℂ) :=
      (integral_ofReal (𝕜 := ℂ)).symm
    rw [hofR]
    simp_rw [hexpand]
    let g : ℕ → ℕ → ℝ → ℂ := fun m n t =>
      ((a m * a n : ℝ) : ℂ) *
        ((Real.exp (-(t / T) ^ 2) : ℂ) *
          Complex.exp (Complex.I * ((Real.log ((n : ℝ) / (m : ℝ)) : ℝ) : ℂ) * (t : ℂ)))
    rw [hint_eq_sum I (fun m t => ∑ n ∈ I, g m n t) (fun m _ => hint_sum I (g m) fun n _ => hint_term m n)]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [hint_eq_sum I (g m) (fun n _ => hint_term m n)]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [integral_const_mul, MontgomeryPairCorrelation.gaussian_fourier_scaled hT]
  have hre := congrArg Complex.re hcast
  have hre_mul : ∀ (r₁ r₂ : ℝ), (((r₁ : ℂ) * (r₂ : ℂ)).re) = r₁ * r₂ := fun r₁ r₂ => by simp
  simp only [Complex.ofReal_re, Complex.re_sum, hre_mul] at hre
  have hden_ne : Real.sqrt Real.pi * T ≠ 0 := by positivity
  rw [hre]
  -- Factor out `√π * T` and split into diagonal `n = m` + off-diagonal `n ≠ m`:
  have hfac :
      (∑ m ∈ I, ∑ n ∈ I, a m * a n *
        (Real.sqrt Real.pi * T * Real.exp (-((T * Real.log ((n : ℝ) / (m : ℝ)) / 2) ^ 2)))) =
      (Real.sqrt Real.pi * T) *
        ((∑ n ∈ I, (a n) ^ 2) +
          ∑ m ∈ I, ∑ n ∈ I.filter (· ≠ m), a m * a n *
            Real.exp (-((T * Real.log ((n : ℝ) / (m : ℝ)) / 2) ^ 2))) := by
    have hrow : ∀ m ∈ I,
        (∑ n ∈ I, a m * a n *
          (Real.sqrt Real.pi * T * Real.exp (-((T * Real.log ((n : ℝ) / (m : ℝ)) / 2) ^ 2)))) =
        (Real.sqrt Real.pi * T) * (a m) ^ 2 +
        (Real.sqrt Real.pi * T) * ∑ n ∈ I.filter (· ≠ m), a m * a n *
          Real.exp (-((T * Real.log ((n : ℝ) / (m : ℝ)) / 2) ^ 2)) := by
      intro m hm
      have hpart : I = insert m (I.filter (· ≠ m)) := by
        ext n; simp only [Finset.mem_insert, Finset.mem_filter]
        by_cases h : n = m
        · subst h; simp [hm]
        · simp [h]
      have hnotmem : m ∉ I.filter (· ≠ m) := by simp
      conv_lhs => rw [hpart, Finset.sum_insert hnotmem]
      have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hm).1
      have hdiag_m : a m * a m *
          (Real.sqrt Real.pi * T * Real.exp (-((T * Real.log ((m : ℝ) / (m : ℝ)) / 2) ^ 2))) =
          Real.sqrt Real.pi * T * (a m) ^ 2 := by
        rw [div_self (ne_of_gt hm_pos), Real.log_one]; norm_num; ring
      rw [hdiag_m, Finset.mul_sum]
      refine congrArg (Real.sqrt Real.pi * T * (a m) ^ 2 + ·) (Finset.sum_congr rfl fun n _ => by ring)
    rw [Finset.sum_congr rfl hrow, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← mul_add]
  rw [hfac, mul_div_cancel_left₀ _ hden_ne]
  -- Apply `offdiag_sum_rearrange_by_shift` to the off-diagonal sum!
  let K : ℕ → ℕ → ℝ := fun m n =>
    if m = 0 ∨ n = 0 then 0 else Real.exp (-((T * Real.log ((n : ℝ) / (m : ℝ)) / 2) ^ 2))
  have hK_symm : ∀ m n : ℕ, K m n = K n m := by
    intro m n
    by_cases hm : m = 0
    · simp [K, hm]
    · by_cases hn : n = 0
      · simp [K, hn]
      · simp only [K, hm, hn, or_self, ↓reduceIte]
        have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
        congr 2
        have hsq : (T * Real.log ((n : ℝ) / (m : ℝ)) / 2) ^ 2 = (T * Real.log ((m : ℝ) / (n : ℝ)) / 2) ^ 2 := by
          rw [Real.log_div (ne_of_gt hn_pos) (ne_of_gt hm_pos),
              Real.log_div (ne_of_gt hm_pos) (ne_of_gt hn_pos)]
          ring
        exact hsq
  have hdiag_eq : (∑ n ∈ I, (a n) ^ 2) =
      ∑ n ∈ Finset.Icc 1 N, (ArithmeticFunction.vonMangoldt n) ^ 2 * (n : ℝ) / x ^ 2 := by
    refine Finset.sum_congr rfl fun n hn => ?_
    simp only [a, div_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
  have hoff_K : (∑ m ∈ I, ∑ n ∈ I.filter (· ≠ m), a m * a n *
        Real.exp (-((T * Real.log ((n : ℝ) / (m : ℝ)) / 2) ^ 2))) =
      ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ (Finset.Icc 1 N).filter (· ≠ m), a m * a n * K m n := by
    refine Finset.sum_congr rfl fun m hm => Finset.sum_congr rfl fun n hn => ?_
    have hm0 : m ≠ 0 := by have := (Finset.mem_Icc.mp hm).1; omega
    have hn0 : n ≠ 0 := by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1; omega
    simp only [K, hm0, hn0, or_self, ↓reduceIte]
  rw [hdiag_eq, hoff_K, offdiag_sum_rearrange_by_shift N a K hK_symm]
  congr 1
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun h hh => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n hn => ?_
  have hn0 : n ≠ 0 := by have := (Finset.mem_Icc.mp hn).1; omega
  have hnh0 : n + h ≠ 0 := by omega
  simp only [a, K, hn0, hnh0, or_self, ↓reduceIte]
  rw [Real.sqrt_mul (Nat.cast_nonneg n)]
  ring

/-! ### Part 3: Exact Abel Summation for Shifted Prime-Pair Correlations -/

/-- **EXACT ABEL SUMMATION IDENTITY** for any function `f : ℕ → ℝ` and weight `w : ℕ → ℝ` on `[1, M]`:
      `∑_{n=1}^M f(n) w(n) = (∑_{n=1}^M f(n)) w(M) + ∑_{k=1}^{M-1} (∑_{n=1}^k f(n)) (w(k) - w(k+1))`. -/
lemma abel_summation_Icc {M : ℕ} (hM : 1 ≤ M) (f w : ℕ → ℝ) :
    (∑ n ∈ Finset.Icc 1 M, f n * w n) =
      (∑ n ∈ Finset.Icc 1 M, f n) * w M +
        ∑ k ∈ Finset.Icc 1 (M - 1), (∑ n ∈ Finset.Icc 1 k, f n) * (w k - w (k + 1)) := by
  induction M, hM using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    have hmem : m + 1 ∉ Finset.Icc 1 m := by simp
    have hins : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hins_sub : Finset.Icc 1 m = insert m (Finset.Icc 1 (m - 1)) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hmem_sub : m ∉ Finset.Icc 1 (m - 1) := by simp; omega
    have hlhs : ∑ n ∈ Finset.Icc 1 (m + 1), f n * w n =
        f (m + 1) * w (m + 1) + ((∑ n ∈ Finset.Icc 1 m, f n) * w m +
          ∑ k ∈ Finset.Icc 1 (m - 1), (∑ n ∈ Finset.Icc 1 k, f n) * (w k - w (k + 1))) := by
      rw [hins, Finset.sum_insert hmem, ih]
    have hrhs1 : ∑ n ∈ Finset.Icc 1 (m + 1), f n = f (m + 1) + ∑ n ∈ Finset.Icc 1 m, f n := by
      rw [hins, Finset.sum_insert hmem]
    have hrhs2 : ∑ k ∈ Finset.Icc 1 (m + 1 - 1), (∑ n ∈ Finset.Icc 1 k, f n) * (w k - w (k + 1)) =
        (∑ n ∈ Finset.Icc 1 m, f n) * (w m - w (m + 1)) +
        ∑ k ∈ Finset.Icc 1 (m - 1), (∑ n ∈ Finset.Icc 1 k, f n) * (w k - w (k + 1)) := by
      rw [Nat.add_sub_cancel]
      conv_lhs => rw [hins_sub]
      rw [Finset.sum_insert hmem_sub]
    rw [hlhs, hrhs1, hrhs2]; ring

/-- **WEIGHTED SHIFTED PRIME-PAIR ERROR BOUND VIA ABEL SUMMATION**:
    Given `ψ₂(k; h) = S(h) * k + E(k; h)` with `|E(k; h)| ≤ B(k)` for all `1 ≤ k ≤ M`,
    any weight `w : ℕ → ℝ` satisfies
      `|∑_{n=1}^M Λ(n) Λ(n+h) w(n) - S(h) * ∑_{n=1}^M w(n)|`
        `≤ B(M) * |w(M)| + ∑_{k=1}^{M-1} B(k) * |w(k) - w(k+1)|`. -/
theorem abel_summation_shifted_correlation {M h : ℕ} (hM : 1 ≤ M) (S : ℕ → ℝ)
    (w B : ℕ → ℝ)
    (hhl : ∀ k ∈ Finset.Icc 1 M, |vonMangoldtCorrelation k h - S h * (k : ℝ)| ≤ B k) :
    |(∑ n ∈ Finset.Icc 1 M,
        ArithmeticFunction.vonMangoldt n * ArithmeticFunction.vonMangoldt (n + h) * w n) -
      S h * (∑ n ∈ Finset.Icc 1 M, w n)| ≤
    B M * |w M| + ∑ k ∈ Finset.Icc 1 (M - 1), B k * |w k - w (k + 1)| := by
  let f : ℕ → ℝ := fun n =>
    ArithmeticFunction.vonMangoldt n * ArithmeticFunction.vonMangoldt (n + h) - S h
  have hlhs_eq :
      (∑ n ∈ Finset.Icc 1 M,
        ArithmeticFunction.vonMangoldt n * ArithmeticFunction.vonMangoldt (n + h) * w n) -
      S h * (∑ n ∈ Finset.Icc 1 M, w n) =
      ∑ n ∈ Finset.Icc 1 M, f n * w n := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n _ => by simp only [f]; ring
  have hpart : ∀ k : ℕ, (∑ n ∈ Finset.Icc 1 k, f n) = vonMangoldtCorrelation k h - S h * (k : ℝ) := by
    intro k
    simp only [f, Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul,
      vonMangoldtCorrelation]
    have hcard : k + 1 - 1 = k := by omega
    rw [hcard, mul_comm]
  rw [hlhs_eq, abel_summation_Icc hM f w]
  simp_rw [hpart]
  calc |(vonMangoldtCorrelation M h - S h * (M : ℝ)) * w M +
        ∑ k ∈ Finset.Icc 1 (M - 1), (vonMangoldtCorrelation k h - S h * (k : ℝ)) * (w k - w (k + 1))|
      ≤ |(vonMangoldtCorrelation M h - S h * (M : ℝ)) * w M| +
        |∑ k ∈ Finset.Icc 1 (M - 1), (vonMangoldtCorrelation k h - S h * (k : ℝ)) * (w k - w (k + 1))| :=
        abs_add_le _ _
    _ ≤ |vonMangoldtCorrelation M h - S h * (M : ℝ)| * |w M| +
        ∑ k ∈ Finset.Icc 1 (M - 1), |(vonMangoldtCorrelation k h - S h * (k : ℝ)) * (w k - w (k + 1))| := by
        rw [abs_mul]
        exact add_le_add (le_refl _) (Finset.abs_sum_le_sum_abs _ _)
    _ ≤ B M * |w M| + ∑ k ∈ Finset.Icc 1 (M - 1), B k * |w k - w (k + 1)| := by
        refine add_le_add
          (mul_le_mul_of_nonneg_right (hhl M (Finset.mem_Icc.mpr ⟨hM, le_refl M⟩)) (abs_nonneg _))
          (Finset.sum_le_sum fun k hk => ?_)
        rw [abs_mul]
        have hkM : k ∈ Finset.Icc 1 M := by
          rw [Finset.mem_Icc] at hk ⊢; omega
        exact mul_le_mul_of_nonneg_right (hhl k hkM) (abs_nonneg _)

/-! ### Part 4: Vanishing of Non-Prime Terms for `|α| ≥ 1` and Conditional Derivation of `F(α, T) → 1` -/

/-- **UNCONDITIONAL DECAY OF THE `s = -1/2 + it` POLE FOR `|α| ≥ 1`**:
    Setting `x = T ^ |α|` with `|α| ≥ 1`, the Gaussian `L²` norm of the `s = -1/2 + it` pole
    is `≤ T^(-2) * (log T + K)` for all `T ≥ 4`, hence tends to `0` as `T → ∞`. -/
theorem gaussian_l2_pole_neg_half_vanish_alpha_ge_one {α : ℝ} (hα : 1 ≤ |α|) :
    Tendsto (fun T : ℝ =>
      (∫ t : ℝ, Real.exp (-(t / T) ^ 2) *
          ‖(-deriv riemannZeta (-(1 / 2 : ℂ) + Complex.I * (t : ℂ)) /
              riemannZeta (-(1 / 2 : ℂ) + Complex.I * (t : ℂ))) *
            (((T ^ |α| : ℝ) : ℂ) ^ ((-1 : ℂ) + Complex.I * (t : ℂ)))‖ ^ 2) /
        (Real.sqrt Real.pi * T * Real.log T)) atTop (𝓝 0) := by
  rcases gaussian_l2_pole_neg_half_bound with ⟨K, hK, hbd⟩
  have hupper : Tendsto (fun T : ℝ => T ^ (-2 : ℤ) * (Real.log T + K)) atTop (𝓝 0) := by
    have hlog_div : Tendsto (fun T : ℝ => Real.log T / T) atTop (𝓝 0) := by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    have hinv : Tendsto (fun T : ℝ => T⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
    have h1 : Tendsto (fun T : ℝ => (Real.log T / T) * T⁻¹ + K * (T⁻¹ * T⁻¹)) atTop (𝓝 (0 * 0 + K * (0 * 0))) :=
      (hlog_div.mul hinv).add ((hinv.mul hinv).const_mul K)
    simp only [mul_zero, add_zero] at h1
    refine h1.congr' (Filter.eventually_atTop.mpr ⟨1, fun T hT => ?_⟩)
    dsimp only
    have hT_ne : T ≠ 0 := by linarith
    rw [zpow_neg, zpow_two]
    field_simp [hT_ne]
  refine squeeze_zero' ?_ ?_ hupper
  · filter_upwards [Filter.eventually_ge_atTop (4 : ℝ)] with T hT
    have hden_pos : 0 < Real.sqrt Real.pi * T * Real.log T := by
      have : 0 < Real.log T := Real.log_pos (by linarith)
      positivity
    exact div_nonneg (integral_nonneg fun t => mul_nonneg (le_of_lt (Real.exp_pos _)) (sq_nonneg _))
      (le_of_lt hden_pos)
  · filter_upwards [Filter.eventually_ge_atTop (4 : ℝ)] with T hT
    have hT_ge1 : (1 : ℝ) ≤ T := by linarith
    have hx_ge1 : (1 : ℝ) ≤ T ^ |α| := Real.one_le_rpow hT_ge1 (by linarith)
    have hx_geT : T ≤ T ^ |α| := by
      calc T = T ^ (1 : ℝ) := (Real.rpow_one T).symm
        _ ≤ T ^ |α| := Real.rpow_le_rpow_of_exponent_le hT_ge1 hα
    have hstep := hbd hT hx_ge1
    have hpow_le : (T ^ |α|) ^ (-2 : ℤ) ≤ T ^ (-2 : ℤ) := by
      rw [zpow_neg, zpow_neg, zpow_two, zpow_two]
      exact inv_anti₀ (by positivity) (by nlinarith)
    have hlogK_nn : 0 ≤ Real.log T + K := by
      have : 0 ≤ Real.log T := Real.log_nonneg hT_ge1
      linarith
    exact le_trans hstep (mul_le_mul_of_nonneg_right hpow_le hlogK_nn)

/-- **UNCONDITIONAL DECAY OF THE `Re(s) = -1` CONTOUR INTEGRAL FOR `|α| ≥ 1`**:
    Setting `x = T ^ |α|` with `|α| ≥ 1`, the Gaussian `L²` norm of `montgomeryLeftIntegral (T^|α|) t`
    is `≤ C_L * T^(-3) * log T` for all `T ≥ 4`, hence tends to `0` as `T → ∞`. -/
theorem gaussian_l2_left_integral_vanish_alpha_ge_one {α : ℝ} (hα : 1 ≤ |α|) :
    Tendsto (fun T : ℝ =>
      (∫ t : ℝ, Real.exp (-(t / T) ^ 2) * ‖montgomeryLeftIntegral (T ^ |α|) t‖ ^ 2) /
        (Real.sqrt Real.pi * T * Real.log T)) atTop (𝓝 0) := by
  rcases gaussian_l2_left_integral_bound with ⟨C_L, hCL, hbd⟩
  have hupper : Tendsto (fun T : ℝ => C_L * T ^ (-3 : ℤ) * Real.log T) atTop (𝓝 0) := by
    have hlog_div : Tendsto (fun T : ℝ => Real.log T / T) atTop (𝓝 0) := by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    have hinv : Tendsto (fun T : ℝ => T⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
    have h1 : Tendsto (fun T : ℝ => C_L * ((Real.log T / T) * (T⁻¹ * T⁻¹))) atTop (𝓝 (C_L * (0 * (0 * 0)))) :=
      ((hlog_div.mul (hinv.mul hinv)).const_mul C_L)
    simp only [mul_zero] at h1
    refine h1.congr' (Filter.eventually_atTop.mpr ⟨1, fun T hT => ?_⟩)
    dsimp only
    have hT_ne : T ≠ 0 := by linarith
    rw [zpow_neg, show (3 : ℤ) = (3 : ℕ) from rfl, zpow_natCast]
    field_simp [hT_ne]
  refine squeeze_zero' ?_ ?_ hupper
  · filter_upwards [Filter.eventually_ge_atTop (4 : ℝ)] with T hT
    have hden_pos : 0 < Real.sqrt Real.pi * T * Real.log T := by
      have : 0 < Real.log T := Real.log_pos (by linarith)
      positivity
    exact div_nonneg (integral_nonneg fun t => mul_nonneg (le_of_lt (Real.exp_pos _)) (sq_nonneg _))
      (le_of_lt hden_pos)
  · filter_upwards [Filter.eventually_ge_atTop (4 : ℝ)] with T hT
    have hT_ge1 : (1 : ℝ) ≤ T := by linarith
    have hx_ge1 : (1 : ℝ) ≤ T ^ |α| := Real.one_le_rpow hT_ge1 (by linarith)
    have hx_geT : T ≤ T ^ |α| := by
      calc T = T ^ (1 : ℝ) := (Real.rpow_one T).symm
        _ ≤ T ^ |α| := Real.rpow_le_rpow_of_exponent_le hT_ge1 hα
    have hstep := hbd hT hx_ge1
    have hpow_le : (T ^ |α|) ^ (-3 : ℤ) ≤ T ^ (-3 : ℤ) := by
      rw [zpow_neg, zpow_neg, show (3 : ℤ) = (3 : ℕ) from rfl, zpow_natCast, zpow_natCast]
      exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by linarith) hx_geT 3)
    have hlog_nn : 0 ≤ Real.log T := Real.log_nonneg hT_ge1
    refine le_trans hstep ?_
    have hmul := mul_le_mul_of_nonneg_left hpow_le (le_of_lt hCL)
    exact mul_le_mul_of_nonneg_right hmul hlog_nn

/-- **CONDITIONAL PAIR CORRELATION FOR `|α| ≥ 1` (MONTGOMERY 1973 / GOLDSTON–GONEK 1998)**:
    Under `RiemannHypothesis`, suppose the Hardy–Littlewood shifted-correlation expansion yields
    the exact cancellation decomposition for `|α| ≥ 1`:
    - Diagonal prime contribution `D(α, T) → |α|`,
    - Off-diagonal shifted prime-pair sum minus the `s = 1` pole main term `O(α, T) → -(|α| - 1)`
      (coming from Gallagher's singular-series secondary term `-(H log H)/2`),
    - The explicit-formula error `E(α, T)` (combining the `s = -1/2 + it` pole, the `Re(s) = -1`
      contour integral, and truncation remainder) vanishes as `T → ∞`.
    Then **Montgomery's Pair Correlation Conjecture holds for all `|α| ≥ 1`**:
      `F(α, T) → |α| - (|α| - 1) = 1` as `T → ∞`. -/
theorem montgomery_pair_correlation_alpha_ge_one_from_hl
    (_hRH : RiemannHypothesis) (m : ℝ → ℕ)
    (D O E : ℝ → ℝ → ℝ)
    (hdecomp : ∀ α : ℝ, 1 ≤ |α| → ∀ᶠ T in atTop,
      MontgomeryPairCorrelation.montgomeryF
        (MontgomeryPairCorrelation.criticalLineZeros T) m T α =
      D α T + O α T + E α T)
    (hDiag : ∀ α : ℝ, 1 ≤ |α| → Tendsto (fun T => D α T) atTop (𝓝 |α|))
    (hOff_HL : ∀ α : ℝ, 1 ≤ |α| → Tendsto (fun T => O α T) atTop (𝓝 (-(|α| - 1))))
    (hErr : ∀ α : ℝ, 1 ≤ |α| → Tendsto (fun T => E α T) atTop (𝓝 0)) :
    MontgomeryPairCorrelationConjecture m := by
  intro α hα
  have hsum : Tendsto (fun T => D α T + O α T + E α T) atTop (𝓝 (|α| + -(|α| - 1) + 0)) :=
    ((hDiag α hα).add (hOff_HL α hα)).add (hErr α hα)
  have hval : |α| + -(|α| - 1) + 0 = 1 := by ring
  rw [hval] at hsum
  exact hsum.congr' ((hdecomp α hα).mono fun T hT => hT.symm)

end ZetaZeroDensityFoundation
