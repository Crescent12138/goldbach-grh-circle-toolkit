/-
Copyright (c) 2026 Goldbach Circle Toolkit Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Explicit Chebyshev psi-theta bridges, Mertens Abel summation with limit closure
to the Meissel-Mertens constant, strict/closed step-sum endpoint reduction, and
the missing-residue-class rational Fourier peak lower bound.

Standalone pure-Mathlib module (`import Mathlib` only, zero external axioms,
zero `sorry`).

Upstream Provenance & Problems Solved:
1. Section 1 (`chebyshev_psi_sub_theta_bounds`, `theta_err_le_of_psi_err`,
   `schoenfeld_theta_transfer`):
   Distilled and refactored into standalone pure Mathlib from
   `Conjectures.Goldbach.ExplicitPsiSubTheta` and
   `Conjectures.Goldbach.RhThetaBound` in `lean-goldbach-proofs` (`3f0615adc`).
   Solves the explicit prime-power gap `0 <= psi(x) - theta(x) <= (log 4) sqrt(x)
   + 2 x^(1/3) log x` and transfers Schoenfeld-type RH `psi(x)` error bounds to
   prime-only `theta(x)` bounds without external RH module imports.
2. Section 2 (`primeRecipSumIoc_abel_eq`, `mertens_relative_error_envelope`,
   `mertens_absolute_limit_closure_of_tendsto`,
   `mertens_absolute_from_div_log_envelope`,
   `mertens_absolute_from_rpow_envelope`):
   Distilled and extended from `Conjectures.Goldbach.MertensAbelBridge`
   (`@yanshiqwq` / `lean-goldbach-proofs`) and the `b -> infty` limit-closure
   architecture of `MertensRHLimit` (Discussion #7128 / PR #7174).
   Solves the bridge from `|theta(t) - t| <= E(t)` to both relative interval
   bounds on `sum_{x0 < p <= x} 1/p - (log log x - log log x0)` and absolute
   bounds against the Meissel-Mertens constant `M0` via closed-form primitives
   (no improper integrals required), covering both `c * t / log t` (PNT-type)
   and `c * t^alpha` (`alpha < 1`, RH-type) error envelopes.
3. Section 3 (`strictSupportSum_bounds_iff_endpoints`,
   `closedSupportSum_bounds_iff_endpoints`, `closedSupportSum_bounds_Icc_of_endpoints`):
   In [upstream PR #7110](https://github.com/CGandGameEngineLearner/goldbach-proofs/pull/7110), `@yousizaitianqiong` gave the strict prime-sum criterion
   [`Conjectures.Goldbach.StrictSumEndpointCriterion`](https://github.com/yousizaitianqiong/goldbach-proofs/blob/3a273ecfc83f5f827733cfedddd5be590232fb5e/lean/Conjectures/Goldbach/StrictSumEndpointCriterion.lean#L118), which `@Crescent12138` generalized here.
   Solves continuous-interval verification of step-function bounds (such as
   prime-counting, Chebyshev, and Mertens inequalities on `[a, b]`) by reducing
   uncountable checks to finitely many jump points plus interval endpoints.
4. Section 4 (`missing_residue_class_fourier_l1_lower`,
   `missing_residue_class_weighted_fourier_peak`,
   `missing_residue_class_fourier_peak`,
   `missing_residue_class_fourier_peak_nat`,
   `missing_zero_class_fourier_peak_nat`):
   Distilled and generalized to nonnegative weights from
   `Conjectures.Goldbach.MissingResidueFourier` in `lean-goldbach-proofs`.
   Solves the converse of additive orthogonality: if a weighted finite set omits
   any residue class `r (mod d)` (`d >= 2`), some nonzero frequency
   `1 <= h < d` exhibits a rational Fourier peak `>= (sum w) / (d - 1)`.
-/
import Mathlib

namespace GoldbachCircleToolkit

open Finset MeasureTheory
open scoped BigOperators Interval

noncomputable section

/-! ## Section 1: Explicit Chebyshev `psi - theta` Bridge & Conditional `theta`-Transfer -/

/-- Explicit finite-sum form of the Chebyshev function `psi(x) = sum_{1 <= n <= floor x} Lambda(n)`. -/
def chebPsiSum (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ArithmeticFunction.vonMangoldt n

/-- Explicit finite-sum form of the Chebyshev function `theta(x) = sum_{p <= x} log p`. -/
def chebThetaSum (x : ℝ) : ℝ :=
  ∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime, Real.log (p : ℝ)

/-- Equivalence between `chebPsiSum` and Mathlib's `Chebyshev.psi`. -/
theorem chebPsiSum_eq_chebyshev (x : ℝ) : chebPsiSum x = Chebyshev.psi x := by
  have hIcc : Finset.Icc (1 : ℕ) ⌊x⌋₊ = Finset.Ioc 0 ⌊x⌋₊ := by
    simpa using Finset.Icc_succ_left_eq_Ioc (0 : ℕ) ⌊x⌋₊
  rw [chebPsiSum, Chebyshev.psi, hIcc]

/-- Equivalence between `chebThetaSum` and Mathlib's `Chebyshev.theta`. -/
theorem chebThetaSum_eq_chebyshev (x : ℝ) : chebThetaSum x = Chebyshev.theta x := by
  have hIcc : Finset.Icc (1 : ℕ) ⌊x⌋₊ = Finset.Ioc 0 ⌊x⌋₊ := by
    simpa using Finset.Icc_succ_left_eq_Ioc (0 : ℕ) ⌊x⌋₊
  rw [chebThetaSum, Chebyshev.theta]
  simp only [Finset.sum_filter]
  rw [hIcc]

/-- Unconditional explicit prime-power gap between Chebyshev's `psi` and `theta`:
for all `x >= 2`,
`0 <= psi(x) - theta(x) <= (log 4) * sqrt(x) + 2 * x^(1/3) * log x`. -/
theorem chebyshev_psi_sub_theta_bounds {x : ℝ} (hx : 2 ≤ x) :
    0 ≤ chebPsiSum x - chebThetaSum x ∧
      chebPsiSum x - chebThetaSum x ≤
        Real.log 4 * Real.sqrt x + 2 * x ^ (1 / 3 : ℝ) * Real.log x := by
  rw [chebPsiSum_eq_chebyshev, chebThetaSum_eq_chebyshev]
  have hx0 : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have hlog : 0 ≤ Real.log x := Real.log_nonneg hx1
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hdiv : 0 ≤ Real.log x / Real.log 2 := div_nonneg hlog hlog2.le
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    ring
  set N : ℕ := ⌊Real.log x / Real.log 2⌋₊
  have hNle : (N : ℝ) ≤ Real.log x / Real.log 2 := Nat.floor_le hdiv
  have hdiff : Chebyshev.psi x - Chebyshev.theta x =
      ∑ k ∈ Finset.Icc 2 N, Chebyshev.theta (x ^ ((1 : ℝ) / (k : ℝ))) := by
    rw [Chebyshev.psi_eq_theta_add_sum_theta hx]
    ring
  have hsplit : (∑ k ∈ Finset.Icc 2 N, Chebyshev.theta (x ^ ((1 : ℝ) / (k : ℝ)))) ≤
      Chebyshev.theta (x ^ ((1 : ℝ) / 2)) +
        ∑ k ∈ Finset.Icc 3 N, Chebyshev.theta (x ^ ((1 : ℝ) / (k : ℝ))) := by
    let f : ℕ → ℝ := fun k => Chebyshev.theta (x ^ ((1 : ℝ) / (k : ℝ)))
    by_cases hN : 2 ≤ N
    · have hIcc : Finset.Icc 3 N = Finset.Ioc 2 N := Finset.Icc_succ_left_eq_Ioc 2 N
      calc (∑ k ∈ Finset.Icc 2 N, f k)
          = f 2 + ∑ k ∈ Finset.Ioc 2 N, f k := (Finset.add_sum_Ioc_eq_sum_Icc (f := f) hN).symm
        _ = Chebyshev.theta (x ^ ((1 : ℝ) / 2)) + ∑ k ∈ Finset.Icc 3 N, f k := by
            rw [hIcc]
            norm_num [f]
        _ ≤ _ := le_rfl
    · have hempty : Finset.Icc 2 N = ∅ := Finset.Icc_eq_empty (by omega)
      rw [hempty, Finset.sum_empty]
      exact add_nonneg (Chebyshev.theta_nonneg _)
        (Finset.sum_nonneg fun _ _ => Chebyshev.theta_nonneg _)
  have hsq : Chebyshev.theta (x ^ ((1 : ℝ) / 2)) ≤ Real.log 4 * Real.sqrt x := by
    calc Chebyshev.theta (x ^ ((1 : ℝ) / 2))
        ≤ Real.log 4 * x ^ ((1 : ℝ) / 2) :=
          Chebyshev.theta_le_log4_mul_x (Real.rpow_nonneg hx0.le ((1 : ℝ) / 2))
      _ = Real.log 4 * Real.sqrt x := by rw [Real.sqrt_eq_rpow]
  have hhigh : (∑ k ∈ Finset.Icc 3 N, Chebyshev.theta (x ^ ((1 : ℝ) / (k : ℝ)))) ≤
      (Real.log x / Real.log 2) * (Real.log 4 * x ^ (1 / 3 : ℝ)) := by
    have hterm : ∀ k ∈ Finset.Icc 3 N,
        Chebyshev.theta (x ^ ((1 : ℝ) / (k : ℝ))) ≤ Real.log 4 * x ^ (1 / 3 : ℝ) := by
      intro k hk
      have hk3 : (3 : ℕ) ≤ k := (Finset.mem_Icc.mp hk).1
      have hk3r : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk3
      have hkpos : (0 : ℝ) < (k : ℝ) := by linarith
      have hexp : (1 : ℝ) / (k : ℝ) ≤ 1 / 3 := by
        rw [div_le_div_iff₀ hkpos (by norm_num)]
        linarith
      calc Chebyshev.theta (x ^ ((1 : ℝ) / (k : ℝ)))
          ≤ Real.log 4 * x ^ ((1 : ℝ) / (k : ℝ)) :=
            Chebyshev.theta_le_log4_mul_x (Real.rpow_nonneg hx0.le ((1 : ℝ) / (k : ℝ)))
        _ ≤ Real.log 4 * x ^ (1 / 3 : ℝ) := by gcongr
    have hcard : ((Finset.Icc 3 N).card : ℝ) ≤ Real.log x / Real.log 2 := by
      rw [Nat.card_Icc]
      have hc : ((N + 1 - 3 : ℕ) : ℝ) ≤ (N : ℝ) := by
        exact_mod_cast (by omega : N + 1 - 3 ≤ N)
      linarith
    calc (∑ k ∈ Finset.Icc 3 N, Chebyshev.theta (x ^ ((1 : ℝ) / (k : ℝ))))
        ≤ ∑ _k ∈ Finset.Icc 3 N, Real.log 4 * x ^ (1 / 3 : ℝ) := Finset.sum_le_sum hterm
      _ = ((Finset.Icc 3 N).card : ℝ) * (Real.log 4 * x ^ (1 / 3 : ℝ)) := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (Real.log x / Real.log 2) * (Real.log 4 * x ^ (1 / 3 : ℝ)) := by gcongr
  have hmain : Chebyshev.psi x - Chebyshev.theta x ≤
      Real.log 4 * Real.sqrt x + 2 * x ^ (1 / 3 : ℝ) * Real.log x := by
    calc Chebyshev.psi x - Chebyshev.theta x
        = ∑ k ∈ Finset.Icc 2 N, Chebyshev.theta (x ^ ((1 : ℝ) / (k : ℝ))) := hdiff
      _ ≤ Chebyshev.theta (x ^ ((1 : ℝ) / 2)) +
            ∑ k ∈ Finset.Icc 3 N, Chebyshev.theta (x ^ ((1 : ℝ) / (k : ℝ))) := hsplit
      _ ≤ Real.log 4 * Real.sqrt x +
            (Real.log x / Real.log 2) * (Real.log 4 * x ^ (1 / 3 : ℝ)) := by gcongr
      _ = Real.log 4 * Real.sqrt x + 2 * x ^ (1 / 3 : ℝ) * Real.log x := by
          rw [hlog4]
          field_simp [hlog2.ne']
  exact ⟨sub_nonneg.mpr (Chebyshev.theta_le_psi x), hmain⟩

/-- Generic transfer from an explicit error bound on `psi(x) - x` to an explicit
error bound on `theta(x) - x` for all `x >= 2`. -/
theorem theta_err_le_of_psi_err {x E : ℝ} (hx : 2 ≤ x) (hpsi : |chebPsiSum x - x| ≤ E) :
    |chebThetaSum x - x| ≤
      E + Real.log 4 * Real.sqrt x + 2 * x ^ (1 / 3 : ℝ) * Real.log x := by
  have hgap := chebyshev_psi_sub_theta_bounds hx
  have hdiff : |chebThetaSum x - chebPsiSum x| ≤
      Real.log 4 * Real.sqrt x + 2 * x ^ (1 / 3 : ℝ) * Real.log x := by
    rw [abs_of_nonpos (by linarith [hgap.1])]
    linarith [hgap.2]
  have htri := abs_sub_le (chebThetaSum x) (chebPsiSum x) x
  linarith

/-- Schoenfeld-type RH `theta` transfer: given the RH bound
`|psi(x) - x| <= sqrt(x) * (log x)^2 / (8 pi)`, deduces the corresponding
explicit `theta(x)` error bound without needing any conditional RH module. -/
theorem schoenfeld_theta_transfer {x : ℝ} (hx : 2 ≤ x)
    (hpsi : |chebPsiSum x - x| ≤ Real.sqrt x * (Real.log x) ^ 2 / (8 * Real.pi)) :
    |chebThetaSum x - x| ≤
      Real.sqrt x * (Real.log x) ^ 2 / (8 * Real.pi) +
        Real.log 4 * Real.sqrt x + 2 * x ^ (1 / 3 : ℝ) * Real.log x :=
  theta_err_le_of_psi_err hx hpsi

/-! ## Section 2: Mertens Abel Summation, Error Envelope & Limit Closure -/

/-- Prime reciprocal cumulative sum `sum_{p <= x} 1 / p`. -/
def primeRecipSum (x : ℝ) : ℝ :=
  ∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ)

/-- Prime reciprocal sum over the half-open floor window `(floor a, floor b]`. -/
def primeRecipSumIoc (a b : ℝ) : ℝ :=
  ∑ p ∈ (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ)

/-- Difference identity for `primeRecipSum`. -/
theorem primeRecipSum_sub_eq_Ioc {a b : ℝ} (hab : a ≤ b) :
    primeRecipSum b - primeRecipSum a = primeRecipSumIoc a b := by
  have hfl : ⌊a⌋₊ ≤ ⌊b⌋₊ := Nat.floor_mono hab
  have hunion :
      (Finset.Icc 1 ⌊b⌋₊).filter Nat.Prime =
        (Finset.Icc 1 ⌊a⌋₊).filter Nat.Prime ∪ (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc]
    constructor
    · rintro ⟨⟨h1, h2⟩, hp⟩
      by_cases hpa : p ≤ ⌊a⌋₊
      · exact Or.inl ⟨⟨h1, hpa⟩, hp⟩
      · exact Or.inr ⟨⟨by omega, h2⟩, hp⟩
    · rintro (⟨⟨h1, h2⟩, hp⟩ | ⟨⟨h1, h2⟩, hp⟩)
      · exact ⟨⟨h1, h2.trans hfl⟩, hp⟩
      · exact ⟨⟨by omega, h2⟩, hp⟩
  have hdisj :
      Disjoint ((Finset.Icc 1 ⌊a⌋₊).filter Nat.Prime)
        ((Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    have h1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp1).1).2
    have h2 := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp2).1).1
    omega
  rw [primeRecipSum, primeRecipSum, primeRecipSumIoc, hunion, Finset.sum_union hdisj]
  ring

private def primeLogCoeff (p : ℕ) : ℝ :=
  if Nat.Prime p then Real.log (p : ℝ) else 0

private def mertensWeight (t : ℝ) : ℝ :=
  1 / (t * Real.log t)

private def mertensKernel (t : ℝ) : ℝ :=
  (Real.log t + 1) / (t ^ 2 * (Real.log t) ^ 2)

private theorem chebThetaSum_eq_Icc_zero (t : ℝ) :
    chebThetaSum t = ∑ p ∈ Finset.Icc 0 ⌊t⌋₊, primeLogCoeff p := by
  have h : Finset.Icc 0 ⌊t⌋₊ = insert 0 (Finset.Icc 1 ⌊t⌋₊) := by
    ext p
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  rw [chebThetaSum, Finset.sum_filter, h, Finset.sum_insert (by simp)]
  simp [primeLogCoeff, Nat.not_prime_zero]

private theorem hasDerivAt_mertensWeight {t : ℝ} (ht : 2 ≤ t) :
    HasDerivAt mertensWeight (-mertensKernel t) t := by
  have ht0 : t ≠ 0 := by linarith
  have hlog : Real.log t ≠ 0 := (Real.log_pos (by linarith : 1 < t)).ne'
  have hden : HasDerivAt (fun y : ℝ => y * Real.log y) (Real.log t + 1) t := by
    simpa only [id_eq, one_mul, mul_inv_cancel₀ ht0] using
      (hasDerivAt_id t).fun_mul (Real.hasDerivAt_log ht0)
  change HasDerivAt (fun y : ℝ => 1 / (y * Real.log y)) (-mertensKernel t) t
  simpa only [mertensKernel, mul_pow, zero_mul, zero_sub, one_mul, neg_div] using
    (hasDerivAt_const t (1 : ℝ)).fun_div hden (mul_ne_zero ht0 hlog)

private theorem continuousOn_mertensKernel {a b : ℝ} (ha : 2 ≤ a) :
    ContinuousOn mertensKernel (Set.Icc a b) := by
  intro t ht
  have ht1 : 1 < t := by linarith [ht.1]
  have ht0 : t ≠ 0 := by linarith
  have hlog : Real.log t ≠ 0 := (Real.log_pos ht1).ne'
  have hden : t ^ 2 * Real.log t ^ 2 ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ ht0) (pow_ne_zero _ hlog)
  unfold mertensKernel
  exact ContinuousAt.continuousWithinAt (by fun_prop)

private theorem intervalIntegrable_theta_mul_kernel {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable (fun t => chebThetaSum t * mertensKernel t) volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
  have hg : IntegrableOn mertensKernel (Set.Icc a b) := (continuousOn_mertensKernel ha).integrableOn_Icc
  have h := integrableOn_mul_sum_Icc (m := 0) primeLogCoeff (show 0 ≤ a by linarith) hg
  simpa only [← chebThetaSum_eq_Icc_zero, mul_comm] using h

private theorem intervalIntegrable_id_mul_kernel {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable (fun t => t * mertensKernel t) volume a b := by
  apply ContinuousOn.intervalIntegrable
  rw [Set.uIcc_of_le hab]
  exact continuousOn_id.mul (continuousOn_mertensKernel ha)

/-- Exact Abel summation formula for the reciprocal prime sum over `(floor a, floor b]`
in terms of `chebThetaSum`. -/
theorem primeRecipSumIoc_abel_eq {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) :
    primeRecipSumIoc a b =
      chebThetaSum b / (b * Real.log b) - chebThetaSum a / (a * Real.log a) +
        ∫ t in a..b, chebThetaSum t * ((Real.log t + 1) / (t ^ 2 * (Real.log t) ^ 2)) := by
  have hsum :
      primeRecipSumIoc a b = ∑ p ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, mertensWeight p * primeLogCoeff p := by
    rw [primeRecipSumIoc, Finset.sum_filter]
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases hp : Nat.Prime p
    · have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
      have hlog : Real.log (p : ℝ) ≠ 0 :=
        (Real.log_pos (by exact_mod_cast hp.one_lt)).ne'
      simp only [hp, ↓reduceIte, mertensWeight, primeLogCoeff]
      field_simp
    · simp [hp, primeLogCoeff]
  have hdiff : ∀ t ∈ Set.Icc a b, DifferentiableAt ℝ mertensWeight t :=
    fun t ht => (hasDerivAt_mertensWeight (ha.trans ht.1)).differentiableAt
  have hderiv : IntegrableOn (deriv mertensWeight) (Set.Icc a b) := by
    apply ((continuousOn_mertensKernel ha).neg.congr ?_).integrableOn_Icc
    intro t ht
    exact (hasDerivAt_mertensWeight (ha.trans ht.1)).deriv
  have hform := sum_mul_eq_sub_sub_integral_mul primeLogCoeff (show 0 ≤ a by linarith)
    hab hdiff hderiv
  rw [← intervalIntegral.integral_of_le hab] at hform
  simp_rw [← chebThetaSum_eq_Icc_zero] at hform
  have hint :
      (∫ t in a..b, deriv mertensWeight t * chebThetaSum t) =
        -(∫ t in a..b, chebThetaSum t * mertensKernel t) := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun t ht => ?_
    have hta : a ≤ t := by
      rw [Set.uIcc_of_le hab] at ht
      exact ht.1
    change deriv mertensWeight t * chebThetaSum t = -(chebThetaSum t * mertensKernel t)
    rw [(hasDerivAt_mertensWeight (ha.trans hta)).deriv]
    ring
  rw [hsum, hform, hint]
  simp only [mertensWeight, mertensKernel]
  ring

/-- Smooth baseline identity for the Mertens Abel integral: replacing `theta(t)` by `t`
produces `log(log b) - log(log a)` identically. -/
theorem mertens_smooth_baseline_eq {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) :
    b / (b * Real.log b) - a / (a * Real.log a) +
      (∫ t in a..b, t * ((Real.log t + 1) / (t ^ 2 * (Real.log t) ^ 2))) =
      Real.log (Real.log b) - Real.log (Real.log a) := by
  have hPrim : ∀ t ∈ Set.uIcc a b,
      HasDerivAt (fun x : ℝ => Real.log (Real.log x) - 1 / Real.log x)
        (t * mertensKernel t) t := by
    intro t ht
    rw [Set.uIcc_of_le hab] at ht
    have ht2 : 2 ≤ t := ha.trans ht.1
    have htn : t ≠ 0 := by linarith
    have hln : Real.log t ≠ 0 := (Real.log_pos (by linarith)).ne'
    have hLogLog := Real.hasDerivAt_log_log htn (by linarith : t ≠ 1) (by linarith : t ≠ -1)
    have hInv := (hasDerivAt_const t (1 : ℝ)).div (Real.hasDerivAt_log htn) hln
    convert hLogLog.sub hInv using 1
    simp only [mertensKernel]
    field_simp [htn, hln]
    ring
  have hEnd : ∀ t : ℝ, 2 ≤ t → t / (t * Real.log t) = 1 / Real.log t := by
    intro t ht
    have htn : t ≠ 0 := by linarith
    have hln : Real.log t ≠ 0 := (Real.log_pos (by linarith)).ne'
    field_simp [htn, hln]
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hPrim
    (intervalIntegrable_id_mul_kernel ha hab)
  simp only [mertensKernel] at hint
  rw [hint, hEnd b (ha.trans hab), hEnd a ha]
  ring

/-- Relative Mertens error envelope on `[x0, x]`: any continuous envelope `|theta(t) - t| <= E(t)`
controls `|sum_{x0 < p <= x} 1/p - (log log x - log log x0)|`. -/
theorem mertens_relative_error_envelope {x₀ x : ℝ} {E : ℝ → ℝ}
    (hx₀ : 2 ≤ x₀) (hxx : x₀ ≤ x)
    (hE : ContinuousOn E (Set.Icc x₀ x))
    (hBound : ∀ t ∈ Set.Icc x₀ x, |chebThetaSum t - t| ≤ E t) :
    |primeRecipSumIoc x₀ x - (Real.log (Real.log x) - Real.log (Real.log x₀))| ≤
      E x / (x * Real.log x) + E x₀ / (x₀ * Real.log x₀) +
        ∫ t in x₀..x, E t * ((Real.log t + 1) / (t ^ 2 * (Real.log t) ^ 2)) := by
  have hPos : ∀ t ∈ Set.Icc x₀ x, 0 < t ∧ 0 < Real.log t := by
    intro t ht
    have ht2 : 2 ≤ t := hx₀.trans ht.1
    exact ⟨by linarith, Real.log_pos (by linarith)⟩
  have hg : ∀ t ∈ Set.Icc x₀ x, 0 ≤ mertensKernel t := by
    intro t ht
    obtain ⟨htP, hlogP⟩ := hPos t ht
    change 0 ≤ (Real.log t + 1) / (t ^ 2 * (Real.log t) ^ 2)
    positivity
  have hEInt : IntervalIntegrable (fun t => E t * mertensKernel t) volume x₀ x :=
    ContinuousOn.intervalIntegrable_of_Icc hxx (hE.mul (continuousOn_mertensKernel hx₀))
  have hInt : |∫ t in x₀..x, (chebThetaSum t - t) * mertensKernel t| ≤
      ∫ t in x₀..x, E t * mertensKernel t := by
    rw [← Real.norm_eq_abs]
    refine intervalIntegral.norm_integral_le_of_norm_le hxx ?_ hEInt
    refine Filter.Eventually.of_forall fun t ht => ?_
    have ht' : t ∈ Set.Icc x₀ x := ⟨ht.1.le, ht.2⟩
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hg t ht')]
    exact mul_le_mul_of_nonneg_right (hBound t ht') (hg t ht')
  have hEnd : ∀ t ∈ Set.Icc x₀ x,
      |(chebThetaSum t - t) / (t * Real.log t)| ≤ E t / (t * Real.log t) := by
    intro t ht
    obtain ⟨htP, hlogP⟩ := hPos t ht
    have hden : 0 < t * Real.log t := mul_pos htP hlogP
    rw [abs_div, abs_of_pos hden]
    exact div_le_div_of_nonneg_right (hBound t ht) hden.le
  have hAbel := primeRecipSumIoc_abel_eq hx₀ hxx
  have hSmooth := mertens_smooth_baseline_eq hx₀ hxx
  have hSubInt :
      (∫ t in x₀..x, (chebThetaSum t - t) * mertensKernel t) =
        (∫ t in x₀..x, chebThetaSum t * mertensKernel t) -
          (∫ t in x₀..x, t * mertensKernel t) := by
    simp only [sub_mul]
    exact intervalIntegral.integral_sub
      (intervalIntegrable_theta_mul_kernel hx₀ hxx)
      (intervalIntegrable_id_mul_kernel hx₀ hxx)
  have hErr :
      primeRecipSumIoc x₀ x - (Real.log (Real.log x) - Real.log (Real.log x₀)) =
        (chebThetaSum x - x) / (x * Real.log x) -
          (chebThetaSum x₀ - x₀) / (x₀ * Real.log x₀) +
            ∫ t in x₀..x, (chebThetaSum t - t) * mertensKernel t := by
    rw [hAbel, ← hSmooth]
    simp only [mertensKernel] at hSubInt ⊢
    rw [hSubInt]
    ring
  rw [hErr]
  have h1 := abs_add_le
    ((chebThetaSum x - x) / (x * Real.log x) - (chebThetaSum x₀ - x₀) / (x₀ * Real.log x₀))
    (∫ t in x₀..x, (chebThetaSum t - t) * mertensKernel t)
  have h2 : |(chebThetaSum x - x) / (x * Real.log x) -
      (chebThetaSum x₀ - x₀) / (x₀ * Real.log x₀)| ≤
      |(chebThetaSum x - x) / (x * Real.log x)| +
        |(chebThetaSum x₀ - x₀) / (x₀ * Real.log x₀)| := by
    simpa only [sub_zero, zero_sub, abs_neg] using
      abs_sub_le ((chebThetaSum x - x) / (x * Real.log x)) (0 : ℝ)
        ((chebThetaSum x₀ - x₀) / (x₀ * Real.log x₀))
  have hEx := hEnd x ⟨hxx, le_rfl⟩
  have hEx0 := hEnd x₀ ⟨le_rfl, hxx⟩
  simp only [mertensKernel] at hInt h1 ⊢
  linarith

/-- Limit-closure bridge to the Meissel-Mertens constant `M0`:
if `primeRecipSum b - log(log b) -> M0` as `b -> infty` and the finite-interval
Mertens envelope on `[x0, b]` is dominated by `B(b)` with `B(b) -> B_lim`, then
`|primeRecipSum x0 - log(log x0) - M0| <= B_lim`, without needing improper integrals. -/
theorem mertens_absolute_limit_closure_of_tendsto
    {x₀ M₀ B_lim : ℝ} {E B : ℝ → ℝ} (hx₀ : 2 ≤ x₀)
    (hE_cont : ∀ b, x₀ ≤ b → ContinuousOn E (Set.Icc x₀ b))
    (hBound : ∀ t, x₀ ≤ t → |chebThetaSum t - t| ≤ E t)
    (hM : Filter.Tendsto (fun b : ℝ => primeRecipSum b - Real.log (Real.log b))
      Filter.atTop (nhds M₀))
    (hMaj : ∀ b, x₀ ≤ b →
      E b / (b * Real.log b) + E x₀ / (x₀ * Real.log x₀) +
        ∫ t in x₀..b, E t * ((Real.log t + 1) / (t ^ 2 * (Real.log t) ^ 2)) ≤ B b)
    (hB : Filter.Tendsto B Filter.atTop (nhds B_lim)) :
    |primeRecipSum x₀ - Real.log (Real.log x₀) - M₀| ≤ B_lim := by
  let c₀ : ℝ := primeRecipSum x₀ - Real.log (Real.log x₀)
  have hTendL :
      Filter.Tendsto (fun b : ℝ => |(primeRecipSum b - Real.log (Real.log b)) - c₀|)
        Filter.atTop (nhds |M₀ - c₀|) :=
    (hM.sub tendsto_const_nhds).abs
  have hEv : ∀ᶠ b in Filter.atTop,
      |(primeRecipSum b - Real.log (Real.log b)) - c₀| ≤ B b := by
    refine Filter.eventually_atTop.mpr ⟨x₀, fun b hb => ?_⟩
    have hEq :
        (primeRecipSum b - Real.log (Real.log b)) - c₀ =
          primeRecipSumIoc x₀ b - (Real.log (Real.log b) - Real.log (Real.log x₀)) := by
      rw [← primeRecipSum_sub_eq_Ioc hb]
      simp only [c₀]
      ring
    rw [hEq]
    exact (mertens_relative_error_envelope hx₀ hb (hE_cont b hb)
      (fun t ht => hBound t ht.1)).trans (hMaj b hb)
  have hle := le_of_tendsto_of_tendsto hTendL hB hEv
  simpa only [c₀, abs_sub_comm] using hle

/-- Constant-majorant specialization of `mertens_absolute_limit_closure_of_tendsto`. -/
theorem mertens_absolute_limit_closure
    {x₀ M₀ B : ℝ} {E : ℝ → ℝ} (hx₀ : 2 ≤ x₀)
    (hE_cont : ∀ b, x₀ ≤ b → ContinuousOn E (Set.Icc x₀ b))
    (hBound : ∀ t, x₀ ≤ t → |chebThetaSum t - t| ≤ E t)
    (hM : Filter.Tendsto (fun b : ℝ => primeRecipSum b - Real.log (Real.log b))
      Filter.atTop (nhds M₀))
    (hMaj : ∀ b, x₀ ≤ b →
      E b / (b * Real.log b) + E x₀ / (x₀ * Real.log x₀) +
        ∫ t in x₀..b, E t * ((Real.log t + 1) / (t ^ 2 * (Real.log t) ^ 2)) ≤ B) :
    |primeRecipSum x₀ - Real.log (Real.log x₀) - M₀| ≤ B :=
  mertens_absolute_limit_closure_of_tendsto hx₀ hE_cont hBound hM hMaj tendsto_const_nhds

/-- Closed-form Mertens constant bound from a PNT-style envelope `|theta(t) - t| <= c * t / log t`:
yields `|sum_{p <= x0} 1/p - log(log x0) - M0| <= c * (1 / log x0 + 3 / (2 * (log x0)^2))`
via the exact elementary antiderivative `-1 / log t - 1 / (2 * (log t)^2)`. -/
theorem mertens_absolute_from_div_log_envelope
    {x₀ M₀ c : ℝ} (hx₀ : 2 ≤ x₀)
    (hBound : ∀ t, x₀ ≤ t → |chebThetaSum t - t| ≤ c * t / Real.log t)
    (hM : Filter.Tendsto (fun b : ℝ => primeRecipSum b - Real.log (Real.log b))
      Filter.atTop (nhds M₀)) :
    |primeRecipSum x₀ - Real.log (Real.log x₀) - M₀| ≤
      c * (1 / Real.log x₀ + 3 / (2 * (Real.log x₀) ^ 2)) := by
  let E : ℝ → ℝ := fun t => c * t / Real.log t
  let B : ℝ → ℝ := fun b =>
    c * (1 / Real.log x₀ + 3 / (2 * (Real.log x₀) ^ 2) -
      1 / Real.log b + 1 / (2 * (Real.log b) ^ 2))
  have hE_cont : ∀ b, x₀ ≤ b → ContinuousOn E (Set.Icc x₀ b) := by
    intro b _ t ht
    have ht2 : 2 ≤ t := hx₀.trans ht.1
    have htn : t ≠ 0 := by linarith
    have hln : Real.log t ≠ 0 := (Real.log_pos (by linarith)).ne'
    unfold E
    exact ContinuousAt.continuousWithinAt (by fun_prop)
  have hMaj : ∀ b, x₀ ≤ b →
      E b / (b * Real.log b) + E x₀ / (x₀ * Real.log x₀) +
        ∫ t in x₀..b, E t * ((Real.log t + 1) / (t ^ 2 * (Real.log t) ^ 2)) ≤ B b := by
    intro b hb
    have hPrim : ∀ t ∈ Set.uIcc x₀ b,
        HasDerivAt (fun y : ℝ => c * (-1 / Real.log y - 1 / (2 * (Real.log y) ^ 2)))
          (E t * ((Real.log t + 1) / (t ^ 2 * (Real.log t) ^ 2))) t := by
      intro t ht
      rw [Set.uIcc_of_le hb] at ht
      have ht2 : 2 ≤ t := hx₀.trans ht.1
      have htn : t ≠ 0 := by linarith
      have hln : Real.log t ≠ 0 := (Real.log_pos (by linarith)).ne'
      have hL : HasDerivAt Real.log t⁻¹ t := Real.hasDerivAt_log htn
      have h1 : HasDerivAt (fun y : ℝ => (-1 : ℝ) / Real.log y)
          (1 / (t * (Real.log t) ^ 2)) t := by
        convert (hasDerivAt_const t (-1 : ℝ)).div hL hln using 1
        field_simp [htn, hln]
        ring
      have h2den : HasDerivAt (fun y : ℝ => 2 * (Real.log y) ^ 2)
          (4 * Real.log t * t⁻¹) t := by
        have hsq : HasDerivAt (fun y : ℝ => (Real.log y) ^ 2)
            (2 * (Real.log t) ^ (2 - 1) * t⁻¹) t := hL.pow 2
        convert hsq.const_mul 2 using 1
        ring
      have h2 : HasDerivAt (fun y : ℝ => (1 : ℝ) / (2 * (Real.log y) ^ 2))
          (-(1 / (t * (Real.log t) ^ 3))) t := by
        have hden0 : 2 * (Real.log t) ^ 2 ≠ 0 := by positivity
        convert (hasDerivAt_const t (1 : ℝ)).div h2den hden0 using 1
        field_simp [htn, hln]
        ring
      convert (h1.sub h2).const_mul c using 1
      simp only [E]
      field_simp [htn, hln]
      ring
    have hInt : IntervalIntegrable
        (fun t => E t * ((Real.log t + 1) / (t ^ 2 * (Real.log t) ^ 2))) volume x₀ b :=
      ContinuousOn.intervalIntegrable_of_Icc hb
        ((hE_cont b hb).mul (continuousOn_mertensKernel hx₀))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hPrim hInt]
    have hx₀_ne : x₀ ≠ 0 := by linarith
    have hb_ne : b ≠ 0 := by linarith
    have hlogx₀ : Real.log x₀ ≠ 0 := (Real.log_pos (by linarith)).ne'
    have hlogb : Real.log b ≠ 0 := (Real.log_pos (by linarith)).ne'
    have hEq :
        E b / (b * Real.log b) + E x₀ / (x₀ * Real.log x₀) +
          (c * (-1 / Real.log b - 1 / (2 * (Real.log b) ^ 2)) -
            c * (-1 / Real.log x₀ - 1 / (2 * (Real.log x₀) ^ 2))) = B b := by
      simp only [E, B]
      field_simp [hx₀_ne, hb_ne, hlogx₀, hlogb]
      ring
    linarith
  have hB : Filter.Tendsto B Filter.atTop
      (nhds (c * (1 / Real.log x₀ + 3 / (2 * (Real.log x₀) ^ 2)))) := by
    have hinv : Filter.Tendsto (fun b : ℝ => 1 / Real.log b) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
    have hinv2 : Filter.Tendsto (fun b : ℝ => 1 / (2 * (Real.log b) ^ 2)) Filter.atTop (nhds 0) := by
      have hsq : Filter.Tendsto (fun b : ℝ => 2 * (Real.log b) ^ 2) Filter.atTop Filter.atTop :=
        Filter.Tendsto.const_mul_atTop (by norm_num)
          ((Filter.tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp Real.tendsto_log_atTop)
      exact tendsto_const_nhds.div_atTop hsq
    have hcomb := ((tendsto_const_nhds (x := 1 / Real.log x₀ + 3 / (2 * (Real.log x₀) ^ 2))).sub
      hinv).add hinv2
    simpa only [B, sub_zero, add_zero] using hcomb.const_mul c
  exact mertens_absolute_limit_closure_of_tendsto hx₀ hE_cont hBound hM hMaj hB

/-- Closed-form Mertens constant bound from a power-saving RH-style envelope
`|theta(t) - t| <= c * t^alpha` (`c >= 0`, `alpha < 1`):
yields `|sum_{p <= x0} 1/p - log(log x0) - M0| <=
c * x0^(alpha - 1) * (1 / log x0 + (1 / log x0 + 1 / (log x0)^2) / (1 - alpha))`. -/
theorem mertens_absolute_from_rpow_envelope
    {x₀ M₀ c α : ℝ} (hx₀ : 2 ≤ x₀) (hc : 0 ≤ c) (hα : α < 1)
    (hBound : ∀ t, x₀ ≤ t → |chebThetaSum t - t| ≤ c * t ^ α)
    (hM : Filter.Tendsto (fun b : ℝ => primeRecipSum b - Real.log (Real.log b))
      Filter.atTop (nhds M₀)) :
    |primeRecipSum x₀ - Real.log (Real.log x₀) - M₀| ≤
      c * x₀ ^ (α - 1) *
        (1 / Real.log x₀ + (1 / Real.log x₀ + 1 / (Real.log x₀) ^ 2) / (1 - α)) := by
  let E : ℝ → ℝ := fun t => c * t ^ α
  let K : ℝ := 1 / Real.log x₀ + 1 / (Real.log x₀) ^ 2
  let B : ℝ → ℝ := fun b =>
    c * b ^ (α - 1) / Real.log b + c * x₀ ^ (α - 1) / Real.log x₀ +
      c * K * (x₀ ^ (α - 1) - b ^ (α - 1)) / (1 - α)
  have hlogx₀_pos : 0 < Real.log x₀ := Real.log_pos (by linarith)
  have h1α_pos : 0 < 1 - α := by linarith
  have hK_nonneg : 0 ≤ K := by positivity
  have hE_cont : ∀ b, x₀ ≤ b → ContinuousOn E (Set.Icc x₀ b) := by
    intro b _ t ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    unfold E
    exact (continuousAt_const.mul (Real.continuousAt_rpow_const t α (Or.inl ht0))).continuousWithinAt
  have hMaj : ∀ b, x₀ ≤ b →
      E b / (b * Real.log b) + E x₀ / (x₀ * Real.log x₀) +
        ∫ t in x₀..b, E t * ((Real.log t + 1) / (t ^ 2 * (Real.log t) ^ 2)) ≤ B b := by
    intro b hb
    have hEndEq : ∀ t : ℝ, 0 < t →
        E t / (t * Real.log t) = c * t ^ (α - 1) / Real.log t := by
      intro t ht
      have hrp : t ^ α / t = t ^ (α - 1) := by
        rw [Real.rpow_sub ht, Real.rpow_one]
      simp only [E]
      calc c * t ^ α / (t * Real.log t) = c * (t ^ α / t) / Real.log t := by ring
        _ = c * t ^ (α - 1) / Real.log t := by rw [hrp]
    have hIntLHS : IntervalIntegrable
        (fun t => E t * ((Real.log t + 1) / (t ^ 2 * (Real.log t) ^ 2))) volume x₀ b :=
      ContinuousOn.intervalIntegrable_of_Icc hb
        ((hE_cont b hb).mul (continuousOn_mertensKernel hx₀))
    have hIntRHS : IntervalIntegrable (fun t => c * K * t ^ (α - 2)) volume x₀ b := by
      apply ContinuousOn.intervalIntegrable_of_Icc hb
      intro t ht
      have ht0 : t ≠ 0 := by linarith [ht.1]
      exact (continuousAt_const.mul
        (Real.continuousAt_rpow_const t (α - 2) (Or.inl ht0))).continuousWithinAt
    have hPt : ∀ t ∈ Set.Icc x₀ b,
        E t * ((Real.log t + 1) / (t ^ 2 * (Real.log t) ^ 2)) ≤ c * K * t ^ (α - 2) := by
      intro t ht
      have ht_pos : 0 < t := by linarith [ht.1]
      have hlogt_ge : Real.log x₀ ≤ Real.log t := Real.log_le_log (by linarith) ht.1
      have hlogt_pos : 0 < Real.log t := lt_of_lt_of_le hlogx₀_pos hlogt_ge
      have h1 : 1 / Real.log t ≤ 1 / Real.log x₀ :=
        one_div_le_one_div_of_le hlogx₀_pos hlogt_ge
      have h2 : 1 / (Real.log t) ^ 2 ≤ 1 / (Real.log x₀) ^ 2 := by
        refine one_div_le_one_div_of_le (sq_pos_of_pos hlogx₀_pos) ?_
        nlinarith
      have hfrac : (Real.log t + 1) / (Real.log t) ^ 2 ≤ K := by
        have hsplit : (Real.log t + 1) / (Real.log t) ^ 2 =
            1 / Real.log t + 1 / (Real.log t) ^ 2 := by
          field_simp [hlogt_pos.ne']
        rw [hsplit]
        exact add_le_add h1 h2
      have hrp2 : t ^ α / t ^ 2 = t ^ (α - 2) := by
        rw [← Real.rpow_natCast t 2, ← Real.rpow_sub ht_pos]
        norm_num
      have hLHS_rw : E t * ((Real.log t + 1) / (t ^ 2 * (Real.log t) ^ 2)) =
          (c * t ^ (α - 2)) * ((Real.log t + 1) / (Real.log t) ^ 2) := by
        simp only [E, ← hrp2]
        ring
      rw [hLHS_rw]
      have hct : 0 ≤ c * t ^ (α - 2) := mul_nonneg hc (Real.rpow_nonneg ht_pos.le _)
      calc (c * t ^ (α - 2)) * ((Real.log t + 1) / (Real.log t) ^ 2)
          ≤ (c * t ^ (α - 2)) * K := mul_le_mul_of_nonneg_left hfrac hct
        _ = c * K * t ^ (α - 2) := by ring
    have hIntLe :
        (∫ t in x₀..b, E t * ((Real.log t + 1) / (t ^ 2 * (Real.log t) ^ 2))) ≤
          ∫ t in x₀..b, c * K * t ^ (α - 2) :=
      intervalIntegral.integral_mono_on hb hIntLHS hIntRHS hPt
    have hPrim : ∀ t ∈ Set.uIcc x₀ b,
        HasDerivAt (fun y : ℝ => c * K * (-(y ^ (α - 1)) / (1 - α)))
          (c * K * t ^ (α - 2)) t := by
      intro t ht
      rw [Set.uIcc_of_le hb] at ht
      have ht0 : t ≠ 0 := by linarith [ht.1]
      have hpow : HasDerivAt (fun y : ℝ => y ^ (α - 1)) ((α - 1) * t ^ ((α - 1) - 1)) t :=
        Real.hasDerivAt_rpow_const (Or.inl ht0)
      have hneg := hpow.neg.div_const (1 - α)
      convert hneg.const_mul (c * K) using 1
      have hαeq : (α - 1) - 1 = α - 2 := by ring
      rw [hαeq]
      field_simp [h1α_pos.ne']
      ring
    have hEval : (∫ t in x₀..b, c * K * t ^ (α - 2)) =
        c * K * (x₀ ^ (α - 1) - b ^ (α - 1)) / (1 - α) := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hPrim hIntRHS]
      ring
    rw [hEndEq b (by linarith), hEndEq x₀ (by linarith)]
    simp only [B]
    linarith [hIntLe, hEval]
  have hB : Filter.Tendsto B Filter.atTop
      (nhds (c * x₀ ^ (α - 1) *
        (1 / Real.log x₀ + (1 / Real.log x₀ + 1 / (Real.log x₀) ^ 2) / (1 - α)))) := by
    have hrp0 : Filter.Tendsto (fun b : ℝ => b ^ (α - 1)) Filter.atTop (nhds 0) :=
      tendsto_rpow_neg_atTop (show 0 < -(α - 1) by linarith) |> fun h => by
        simpa only [neg_neg] using h
    have hinvLog : Filter.Tendsto (fun b : ℝ => 1 / Real.log b) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
    have hterm1 : Filter.Tendsto (fun b : ℝ => c * b ^ (α - 1) / Real.log b)
        Filter.atTop (nhds 0) := by
      have h1 := (hrp0.const_mul c).mul hinvLog
      simpa only [mul_zero, div_eq_mul_inv, one_div, one_mul] using h1
    have hterm3 : Filter.Tendsto
        (fun b : ℝ => c * K * (x₀ ^ (α - 1) - b ^ (α - 1)) / (1 - α))
        Filter.atTop (nhds (c * K * x₀ ^ (α - 1) / (1 - α))) := by
      have h3 := (((tendsto_const_nhds (x := x₀ ^ (α - 1))).sub hrp0).const_mul (c * K)).div_const (1 - α)
      simpa only [sub_zero] using h3
    have htot := (hterm1.add (tendsto_const_nhds (x := c * x₀ ^ (α - 1) / Real.log x₀))).add hterm3
    convert htot using 2
    simp only [K]
    ring
  exact mertens_absolute_limit_closure_of_tendsto hx₀ hE_cont hBound hM hMaj hB

/-! ## Section 3: Strict & Closed Step-Sum Endpoint Reduction -/

/-- Strict left-open support sum `S(x) = sum_{q in Q, q < x} w(q)` (left-continuous step function). -/
def strictSupportSum (Q : Finset ℝ) (w : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∑ q ∈ Q.filter (fun q => q < x), w q

/-- Closed support sum `C(x) = sum_{q in Q, q <= x} w(q)` (right-continuous step function). -/
def closedSupportSum (Q : Finset ℝ) (w : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∑ q ∈ Q.filter (fun q => q ≤ x), w q

/-- Jump-point relation: at any `q in Q`, `closedSupportSum` exceeds `strictSupportSum` by `w q`. -/
theorem closedSupportSum_eq_strict_add {Q : Finset ℝ} {w : ℝ → ℝ} {q : ℝ} (hq : q ∈ Q) :
    closedSupportSum Q w q = strictSupportSum Q w q + w q := by
  have hset : Q.filter (fun y => y ≤ q) = insert q (Q.filter (fun y => y < q)) := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨hyQ, hyq⟩
      rcases eq_or_lt_of_le hyq with rfl | hlt
      · exact Or.inl rfl
      · exact Or.inr ⟨hyQ, hlt⟩
    · rintro (rfl | ⟨hyQ, hlt⟩)
      · exact ⟨hq, le_rfl⟩
      · exact ⟨hyQ, hlt.le⟩
  have hnotmem : q ∉ Q.filter (fun y => y < q) := by
    simp
  rw [closedSupportSum, strictSupportSum, hset, Finset.sum_insert hnotmem, add_comm]

/-- Away from `Q`, `closedSupportSum` equals `strictSupportSum`. -/
theorem closedSupportSum_eq_strict_of_not_mem {Q : Finset ℝ} {w : ℝ → ℝ} {x : ℝ} (hx : x ∉ Q) :
    closedSupportSum Q w x = strictSupportSum Q w x := by
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  ext y
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hyQ, hyx⟩
    refine ⟨hyQ, lt_of_le_of_ne hyx ?_⟩
    rintro rfl
    exact hx hyQ
  · rintro ⟨hyQ, hyx⟩
    exact ⟨hyQ, hyx.le⟩

/-- Constancy of `strictSupportSum` across any gap `[u, v)` containing no elements of `Q`. -/
theorem strictSupportSum_eq_of_no_jump {Q : Finset ℝ} {w : ℝ → ℝ} {u v : ℝ}
    (huv : u ≤ v) (hno : ∀ q ∈ Q, ¬ (u ≤ q ∧ q < v)) :
    strictSupportSum Q w v = strictSupportSum Q w u := by
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  ext q
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hqQ, hqv⟩
    refine ⟨hqQ, ?_⟩
    by_contra h
    push Not at h
    exact hno q hqQ ⟨h, hqv⟩
  · rintro ⟨hqQ, hqu⟩
    exact ⟨hqQ, lt_of_lt_of_le hqu huv⟩

/-- Step equality: if `u < v` and no element of `Q` lies strictly in `(u, v)`, then
`strictSupportSum Q w v = closedSupportSum Q w u`. -/
theorem strictSupportSum_eq_closed_of_no_open_jump {Q : Finset ℝ} {w : ℝ → ℝ} {u v : ℝ}
    (huv : u < v) (hno : ∀ q ∈ Q, ¬ (u < q ∧ q < v)) :
    strictSupportSum Q w v = closedSupportSum Q w u := by
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  ext q
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hqQ, hqv⟩
    refine ⟨hqQ, ?_⟩
    by_contra h
    push Not at h
    exact hno q hqQ ⟨h, hqv⟩
  · rintro ⟨hqQ, hqu⟩
    exact ⟨hqQ, lt_of_le_of_lt hqu huv⟩

/-- Exact finite-endpoint criterion for a strict step sum on `(a, b]`:
when `L, U` are monotone on `[a, b]` and `U` is continuous on `[a, b]`,
`L x <= strictSupportSum Q w x <= U x` holds for every `x in (a, b]` if and only if
the lower bound holds at `b` and every `q in Q` with `a < q <= b`, and the right-limit
upper bound `closedSupportSum Q w u <= U u` holds at `a` and every `q in Q` with `a < q < b`. -/
theorem strictSupportSum_bounds_iff_endpoints
    {Q : Finset ℝ} {w L U : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hL : MonotoneOn L (Set.Icc a b))
    (hU : MonotoneOn U (Set.Icc a b))
    (hU_cont : ContinuousOn U (Set.Icc a b)) :
    (∀ x ∈ Set.Ioc a b, L x ≤ strictSupportSum Q w x ∧ strictSupportSum Q w x ≤ U x) ↔
      (∀ q ∈ Q, a < q → q ≤ b → L q ≤ strictSupportSum Q w q) ∧
        L b ≤ strictSupportSum Q w b ∧
        closedSupportSum Q w a ≤ U a ∧
        (∀ q ∈ Q, a < q → q < b → closedSupportSum Q w q ≤ U q) := by
  constructor
  · intro hAll
    have hRightLim : ∀ u : ℝ, a ≤ u → u < b → closedSupportSum Q w u ≤ U u := by
      intro u hau hub
      let R : Finset ℝ := insert b (Q.filter (fun q => u < q ∧ q ≤ b))
      have hRne : R.Nonempty := ⟨b, Finset.mem_insert_self b _⟩
      let r : ℝ := R.min' hRne
      have hr_mem : r ∈ R := Finset.min'_mem R hRne
      have hur : u < r := by
        rcases Finset.mem_insert.mp hr_mem with hrb | hq
        · linarith
        · exact (Finset.mem_filter.mp hq).2.1
      have hrb : r ≤ b := Finset.min'_le R b (Finset.mem_insert_self b _)
      have hno : ∀ q ∈ Q, ¬ (u < q ∧ q < r) := by
        intro q hq ⟨huq, hqr⟩
        have hqR : q ∈ R := Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hq, huq, hqr.le.trans hrb⟩)
        exact not_lt_of_ge (Finset.min'_le R q hqR) hqr
      have hSeq : ∀ n : ℕ,
          closedSupportSum Q w u ≤ U (u + (r - u) / ((n : ℝ) + 2)) := by
        intro n
        have hpos : 0 < (r - u) / ((n : ℝ) + 2) := div_pos (by linarith) (by positivity)
        have hlt : (r - u) / ((n : ℝ) + 2) < r - u := by
          rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 2)]
          nlinarith
        let x : ℝ := u + (r - u) / ((n : ℝ) + 2)
        have hux : u < x := by linarith
        have hxr : x < r := by linarith
        have hxIoc : x ∈ Set.Ioc a b := ⟨lt_of_le_of_lt hau hux, hxr.le.trans hrb⟩
        have hstep : strictSupportSum Q w x = closedSupportSum Q w u :=
          strictSupportSum_eq_closed_of_no_open_jump hux
            (fun q hq ⟨huq, hqx⟩ => hno q hq ⟨huq, hqx.trans hxr⟩)
        rw [← hstep]
        exact (hAll x hxIoc).2
      have hTendX : Filter.Tendsto (fun n : ℕ => u + (r - u) / ((n : ℝ) + 2))
          Filter.atTop (nhds u) := by
        have h0 : Filter.Tendsto (fun n : ℕ => (r - u) / ((n : ℝ) + 2)) Filter.atTop (nhds 0) :=
          tendsto_const_nhds.div_atTop
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        simpa only [add_zero] using tendsto_const_nhds.add h0
      have hMem : ∀ n : ℕ, u + (r - u) / ((n : ℝ) + 2) ∈ Set.Icc a b := by
        intro n
        have hpos : 0 < (r - u) / ((n : ℝ) + 2) := div_pos (by linarith) (by positivity)
        have hlt : (r - u) / ((n : ℝ) + 2) < r - u := by
          rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 2)]
          nlinarith
        exact ⟨by linarith, by linarith⟩
      have hTendWithin : Filter.Tendsto (fun n : ℕ => u + (r - u) / ((n : ℝ) + 2))
          Filter.atTop (nhdsWithin u (Set.Icc a b)) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hTendX
          (Filter.Eventually.of_forall hMem)
      have hTendU : Filter.Tendsto (fun n : ℕ => U (u + (r - u) / ((n : ℝ) + 2)))
          Filter.atTop (nhds (U u)) :=
        (hU_cont u ⟨hau, hub.le⟩).tendsto.comp hTendWithin
      exact ge_of_tendsto hTendU (Filter.Eventually.of_forall hSeq)
    refine ⟨?_, (hAll b ⟨hab, le_rfl⟩).1, hRightLim a le_rfl hab, ?_⟩
    · intro q _ haq hqb
      exact (hAll q ⟨haq, hqb⟩).1
    · intro q _ haq hqb
      exact hRightLim q haq.le hqb
  · rintro ⟨hLq, hLb, hUa, hUq⟩ x ⟨hax, hxb⟩
    constructor
    · let R : Finset ℝ := insert b (Q.filter (fun q => x ≤ q ∧ q ≤ b))
      have hRne : R.Nonempty := ⟨b, Finset.mem_insert_self b _⟩
      let v : ℝ := R.min' hRne
      have hv_mem : v ∈ R := Finset.min'_mem R hRne
      have hxv : x ≤ v := by
        rcases Finset.mem_insert.mp hv_mem with hvb_eq | hq
        · rw [hvb_eq]; exact hxb
        · exact (Finset.mem_filter.mp hq).2.1
      have hvb : v ≤ b := Finset.min'_le R b (Finset.mem_insert_self b _)
      have hno : ∀ q ∈ Q, ¬ (x ≤ q ∧ q < v) := by
        intro q hq ⟨hxq, hqv⟩
        have hqR : q ∈ R := Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hq, hxq, hqv.le.trans hvb⟩)
        exact not_lt_of_ge (Finset.min'_le R q hqR) hqv
      have hSv : strictSupportSum Q w v = strictSupportSum Q w x :=
        strictSupportSum_eq_of_no_jump hxv hno
      have hLv : L v ≤ strictSupportSum Q w v := by
        rcases Finset.mem_insert.mp hv_mem with hvb_eq | hq
        · rw [hvb_eq]; exact hLb
        · obtain ⟨hqQ, hxq, hqb⟩ := Finset.mem_filter.mp hq
          exact hLq v hqQ (lt_of_lt_of_le hax hxq) hqb
      calc L x ≤ L v := hL ⟨hax.le, hxb⟩ ⟨hax.le.trans hxv, hvb⟩ hxv
        _ ≤ strictSupportSum Q w v := hLv
        _ = strictSupportSum Q w x := hSv
    · let P : Finset ℝ := insert a (Q.filter (fun q => a ≤ q ∧ q < x))
      have hPne : P.Nonempty := ⟨a, Finset.mem_insert_self a _⟩
      let u : ℝ := P.max' hPne
      have hu_mem : u ∈ P := Finset.max'_mem P hPne
      have hau : a ≤ u := Finset.le_max' P a (Finset.mem_insert_self a _)
      have hux : u < x := by
        rcases Finset.mem_insert.mp hu_mem with hua_eq | hq
        · rw [hua_eq]; exact hax
        · exact (Finset.mem_filter.mp hq).2.2
      have hno : ∀ q ∈ Q, ¬ (u < q ∧ q < x) := by
        intro q hq ⟨huq, hqx⟩
        have hqP : q ∈ P := Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hq, hau.trans huq.le, hqx⟩)
        exact not_lt_of_ge (Finset.le_max' P q hqP) huq
      have hSx : strictSupportSum Q w x = closedSupportSum Q w u :=
        strictSupportSum_eq_closed_of_no_open_jump hux hno
      have hUu : closedSupportSum Q w u ≤ U u := by
        rcases Finset.mem_insert.mp hu_mem with hua_eq | hq
        · rw [hua_eq]; exact hUa
        · obtain ⟨hqQ, haq, hqx⟩ := Finset.mem_filter.mp hq
          rcases eq_or_lt_of_le haq with haq_eq | haq_lt
          · rw [← haq_eq]; exact hUa
          · exact hUq u hqQ haq_lt (lt_of_lt_of_le hqx hxb)
      calc strictSupportSum Q w x = closedSupportSum Q w u := hSx
        _ ≤ U u := hUu
        _ ≤ U x := hU ⟨hau, hux.le.trans hxb⟩ ⟨hax.le, hxb⟩ hux.le

/-- Constancy of `closedSupportSum` across any half-open gap `(u, v]` containing no elements of `Q`. -/
theorem closedSupportSum_eq_of_no_jump {Q : Finset ℝ} {w : ℝ → ℝ} {u v : ℝ}
    (huv : u ≤ v) (hno : ∀ q ∈ Q, ¬ (u < q ∧ q ≤ v)) :
    closedSupportSum Q w v = closedSupportSum Q w u := by
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  ext q
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hqQ, hqv⟩
    refine ⟨hqQ, ?_⟩
    by_contra h
    push Not at h
    exact hno q hqQ ⟨h, hqv⟩
  · rintro ⟨hqQ, hqu⟩
    exact ⟨hqQ, hqu.trans huv⟩

/-- Sufficient finite-endpoint criterion for a closed step sum `C(x) = sum_{q in Q, q <= x} w(q)`
on the closed interval `[a, b]` (directly applicable to prime-counting, Chebyshev, and Mertens
inequalities): when `L, U` are monotone on `[a, b]`, it suffices to check `L <= strictSupportSum`
at `b` and every `q in Q` in `(a, b]`, `L b <= closedSupportSum b`, and `closedSupportSum <= U`
at `a` and every `q in Q` in `(a, b]`. -/
theorem closedSupportSum_bounds_Icc_of_endpoints
    {Q : Finset ℝ} {w L U : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hL : MonotoneOn L (Set.Icc a b))
    (hU : MonotoneOn U (Set.Icc a b))
    (hLa : L a ≤ closedSupportSum Q w a)
    (hLq : ∀ q ∈ Q, a < q → q ≤ b → L q ≤ strictSupportSum Q w q)
    (hLb_strict : a < b → L b ≤ strictSupportSum Q w b)
    (hLb : L b ≤ closedSupportSum Q w b)
    (hUa : closedSupportSum Q w a ≤ U a)
    (hUq : ∀ q ∈ Q, a < q → q ≤ b → closedSupportSum Q w q ≤ U q) :
    ∀ x ∈ Set.Icc a b, L x ≤ closedSupportSum Q w x ∧ closedSupportSum Q w x ≤ U x := by
  intro x ⟨hax, hxb⟩
  rcases eq_or_lt_of_le hab with rfl | hab_lt
  · have hxa : x = a := le_antisymm hxb hax
    subst hxa
    exact ⟨hLa, hUa⟩
  · constructor
    · by_cases hxb_eq : x = b
      · subst hxb_eq
        exact hLb
      · have hxb_lt : x < b := lt_of_le_of_ne hxb hxb_eq
        let R : Finset ℝ := insert b (Q.filter (fun q => x < q ∧ q ≤ b))
        have hRne : R.Nonempty := ⟨b, Finset.mem_insert_self b _⟩
        let v : ℝ := R.min' hRne
        have hv_mem : v ∈ R := Finset.min'_mem R hRne
        have hxv : x < v := by
          rcases Finset.mem_insert.mp hv_mem with hvb_eq | hq
          · rw [hvb_eq]; exact hxb_lt
          · exact (Finset.mem_filter.mp hq).2.1
        have hvb : v ≤ b := Finset.min'_le R b (Finset.mem_insert_self b _)
        have hno : ∀ q ∈ Q, ¬ (x < q ∧ q < v) := by
          intro q hq ⟨hxq, hqv⟩
          have hqR : q ∈ R := Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hq, hxq, hqv.le.trans hvb⟩)
          exact not_lt_of_ge (Finset.min'_le R q hqR) hqv
        have hSv : strictSupportSum Q w v = closedSupportSum Q w x :=
          strictSupportSum_eq_closed_of_no_open_jump hxv hno
        have hLv : L v ≤ strictSupportSum Q w v := by
          rcases Finset.mem_insert.mp hv_mem with hvb_eq | hq
          · rw [hvb_eq]; exact hLb_strict hab_lt
          · obtain ⟨hqQ, hxq, hqb⟩ := Finset.mem_filter.mp hq
            exact hLq v hqQ (lt_of_le_of_lt hax hxq) hqb
        calc L x ≤ L v := hL ⟨hax, hxb⟩ ⟨hax.trans hxv.le, hvb⟩ hxv.le
          _ ≤ strictSupportSum Q w v := hLv
          _ = closedSupportSum Q w x := hSv
    · let P : Finset ℝ := insert a (Q.filter (fun q => a ≤ q ∧ q ≤ x))
      have hPne : P.Nonempty := ⟨a, Finset.mem_insert_self a _⟩
      let u : ℝ := P.max' hPne
      have hu_mem : u ∈ P := Finset.max'_mem P hPne
      have hau : a ≤ u := Finset.le_max' P a (Finset.mem_insert_self a _)
      have hux : u ≤ x := by
        rcases Finset.mem_insert.mp hu_mem with hua_eq | hq
        · rw [hua_eq]; exact hax
        · exact (Finset.mem_filter.mp hq).2.2
      have hno : ∀ q ∈ Q, ¬ (u < q ∧ q ≤ x) := by
        intro q hq ⟨huq, hqx⟩
        have hqP : q ∈ P := Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hq, hau.trans huq.le, hqx⟩)
        exact not_lt_of_ge (Finset.le_max' P q hqP) huq
      have hCx : closedSupportSum Q w x = closedSupportSum Q w u :=
        closedSupportSum_eq_of_no_jump hux hno
      have hUu : closedSupportSum Q w u ≤ U u := by
        rcases Finset.mem_insert.mp hu_mem with hua_eq | hq
        · rw [hua_eq]; exact hUa
        · obtain ⟨hqQ, haq, hqx⟩ := Finset.mem_filter.mp hq
          rcases eq_or_lt_of_le haq with haq_eq | haq_lt
          · rw [← haq_eq]; exact hUa
          · exact hUq u hqQ haq_lt (hqx.trans hxb)
      calc closedSupportSum Q w x = closedSupportSum Q w u := hCx
        _ ≤ U u := hUu
        _ ≤ U x := hU ⟨hau, hux.trans hxb⟩ ⟨hax, hxb⟩ hux

/-! ## Section 4: Missing Residue Class Implies Rational Fourier Peak -/

/-- Rational additive phase `e(h * n / d) = exp(2 pi i * (h * n) / d)`. -/
def rationalPhase (d : ℕ) (h n : ℤ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * ((h * n : ℤ) : ℂ) / (d : ℂ))

private theorem norm_rationalPhase (d : ℕ) (h n : ℤ) : ‖rationalPhase d h n‖ = 1 := by
  unfold rationalPhase
  have hrew :
      2 * (Real.pi : ℂ) * Complex.I * ((h * n : ℤ) : ℂ) / (d : ℂ) =
        (((2 * Real.pi * ((h * n : ℤ) : ℝ) / (d : ℝ)) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [hrew, Complex.norm_exp_ofReal_mul_I]

private theorem rationalPhase_zero_left (d : ℕ) (n : ℤ) : rationalPhase d 0 n = 1 := by
  simp [rationalPhase]

private theorem rationalPhase_mul_add (d : ℕ) (h a b : ℤ) :
    rationalPhase d h a * rationalPhase d h b = rationalPhase d h (a + b) := by
  unfold rationalPhase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private theorem rationalPhase_pow_nat (d : ℕ) (k : ℕ) (m : ℤ) :
    (rationalPhase d 1 m) ^ k = rationalPhase d (k : ℤ) m := by
  unfold rationalPhase
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

/-- Additive character orthogonality modulo `d >= 1`:
`sum_{h=0}^{d-1} e(h * m / d) = d` if `d | m`, and `0` otherwise. -/
theorem sum_rationalPhase_range {d : ℕ} (hd : 1 ≤ d) (m : ℤ) :
    (∑ h ∈ Finset.range d, rationalPhase d (h : ℤ) m) =
      if (d : ℤ) ∣ m then (d : ℂ) else 0 := by
  have hd_ne : (d : ℂ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  have hpow : ∀ h : ℕ, rationalPhase d (h : ℤ) m = (rationalPhase d 1 m) ^ h :=
    fun h => (rationalPhase_pow_nat d h m).symm
  simp_rw [hpow]
  by_cases hdiv : (d : ℤ) ∣ m
  · simp only [hdiv, ↓reduceIte]
    rcases hdiv with ⟨k, rfl⟩
    have hz1 : rationalPhase d 1 ((d : ℤ) * k) = 1 := by
      unfold rationalPhase
      rw [Complex.exp_eq_one_iff]
      refine ⟨k, ?_⟩
      push_cast
      field_simp [hd_ne]
    simp [hz1]
  · simp only [hdiv, ↓reduceIte]
    have hz_ne : rationalPhase d 1 m ≠ 1 := by
      intro h1
      rw [rationalPhase, Complex.exp_eq_one_iff] at h1
      rcases h1 with ⟨k, hk⟩
      have h2piI : (2 : ℂ) * Real.pi * Complex.I ≠ 0 := by
        refine mul_ne_zero (mul_ne_zero two_ne_zero ?_) Complex.I_ne_zero
        exact_mod_cast Real.pi_ne_zero
      have hcast : ((m : ℤ) : ℂ) = ((d : ℤ) * k : ℤ) := by
        have hmul : (2 : ℂ) * Real.pi * Complex.I * (m : ℂ) =
            (2 : ℂ) * Real.pi * Complex.I * ((d : ℂ) * (k : ℂ)) := by
          have hk' : (2 : ℂ) * Real.pi * Complex.I * (m : ℂ) / (d : ℂ) =
              (k : ℂ) * (2 * Real.pi * Complex.I) := by
            simpa only [one_mul] using hk
          calc (2 : ℂ) * Real.pi * Complex.I * (m : ℂ)
              = ((2 : ℂ) * Real.pi * Complex.I * (m : ℂ) / (d : ℂ)) * (d : ℂ) := by
                field_simp [hd_ne]
            _ = ((k : ℂ) * (2 * Real.pi * Complex.I)) * (d : ℂ) := by rw [hk']
            _ = (2 : ℂ) * Real.pi * Complex.I * ((d : ℂ) * (k : ℂ)) := by ring
        have hcancel := mul_left_cancel₀ h2piI hmul
        push_cast
        exact hcancel
      have hm : m = (d : ℤ) * k := by exact_mod_cast hcast
      exact hdiv ⟨k, hm⟩
    have hzd : (rationalPhase d 1 m) ^ d = 1 := by
      rw [rationalPhase_pow_nat, rationalPhase, Complex.exp_eq_one_iff]
      refine ⟨m, ?_⟩
      push_cast
      field_simp [hd_ne]
    rw [geom_sum_eq hz_ne, hzd, sub_self, zero_div]

/-- Weighted L1 Fourier lower bound from a missing residue class:
if `w >= 0` on `P : Finset Int` and no `n in P` satisfies `d | (n - r)`, then
`sum_{n in P} w(n) <= sum_{h=1}^{d-1} |sum_{n in P} w(n) e(h n / d)|`. -/
theorem missing_residue_class_fourier_l1_lower
    {d : ℕ} (hd : 1 ≤ d) (r : ℤ) (P : Finset ℤ) (w : ℤ → ℝ)
    (hw : ∀ n ∈ P, 0 ≤ w n)
    (hmiss : ∀ n ∈ P, ¬ ((d : ℤ) ∣ (n - r))) :
    (∑ n ∈ P, w n) ≤
      ∑ h ∈ Finset.Ico 1 d, ‖∑ n ∈ P, (w n : ℂ) * rationalPhase d (h : ℤ) n‖ := by
  have hzero :
      (∑ h ∈ Finset.range d,
        rationalPhase d (h : ℤ) (-r) * (∑ n ∈ P, (w n : ℂ) * rationalPhase d (h : ℤ) n)) = 0 := by
    calc (∑ h ∈ Finset.range d,
            rationalPhase d (h : ℤ) (-r) * (∑ n ∈ P, (w n : ℂ) * rationalPhase d (h : ℤ) n))
        = ∑ h ∈ Finset.range d, ∑ n ∈ P,
            (w n : ℂ) * (rationalPhase d (h : ℤ) (-r) * rationalPhase d (h : ℤ) n) := by
          refine Finset.sum_congr rfl fun h _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun n _ => by ring
      _ = ∑ n ∈ P, (w n : ℂ) * ∑ h ∈ Finset.range d, rationalPhase d (h : ℤ) (n - r) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun n _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun h _ => ?_
          rw [rationalPhase_mul_add, show -r + n = n - r by ring]
      _ = ∑ n ∈ P, (w n : ℂ) * 0 := by
          refine Finset.sum_congr rfl fun n hn => ?_
          rw [sum_rationalPhase_range hd (n - r)]
          simp [hmiss n hn]
      _ = 0 := by simp
  have hsplit : Finset.range d = insert 0 (Finset.Ico 1 d) := by
    ext h
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
    omega
  rw [hsplit, Finset.sum_insert (by simp)] at hzero
  simp only [Nat.cast_zero] at hzero
  have h0term :
      rationalPhase d (0 : ℤ) (-r) * (∑ n ∈ P, (w n : ℂ) * rationalPhase d (0 : ℤ) n) =
        ((∑ n ∈ P, w n : ℝ) : ℂ) := by
    simp [rationalPhase_zero_left]
  rw [h0term] at hzero
  have hsum_eq :
      ((∑ n ∈ P, w n : ℝ) : ℂ) =
        -(∑ h ∈ Finset.Ico 1 d,
          rationalPhase d (h : ℤ) (-r) * (∑ n ∈ P, (w n : ℂ) * rationalPhase d (h : ℤ) n)) :=
    eq_neg_of_add_eq_zero_left hzero
  have hnonneg : 0 ≤ ∑ n ∈ P, w n := Finset.sum_nonneg hw
  calc ∑ n ∈ P, w n
      = ‖((∑ n ∈ P, w n : ℝ) : ℂ)‖ := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnonneg]
    _ = ‖∑ h ∈ Finset.Ico 1 d,
          rationalPhase d (h : ℤ) (-r) * (∑ n ∈ P, (w n : ℂ) * rationalPhase d (h : ℤ) n)‖ := by
        rw [hsum_eq, norm_neg]
    _ ≤ ∑ h ∈ Finset.Ico 1 d,
          ‖rationalPhase d (h : ℤ) (-r) * (∑ n ∈ P, (w n : ℂ) * rationalPhase d (h : ℤ) n)‖ :=
        norm_sum_le _ _
    _ = ∑ h ∈ Finset.Ico 1 d, ‖∑ n ∈ P, (w n : ℂ) * rationalPhase d (h : ℤ) n‖ := by
        refine Finset.sum_congr rfl fun h _ => ?_
        rw [norm_mul, norm_rationalPhase, one_mul]

/-- Weighted missing-residue-class Fourier peak:
for `d >= 2`, if `w >= 0` on `P : Finset Int` and `P` omits the residue class `r (mod d)`,
then there exists a nonzero frequency `h in Ico 1 d` with
`(sum_{n in P} w(n)) / (d - 1) <= |sum_{n in P} w(n) e(h n / d)|`. -/
theorem missing_residue_class_weighted_fourier_peak
    {d : ℕ} (hd : 2 ≤ d) (r : ℤ) (P : Finset ℤ) (w : ℤ → ℝ)
    (hw : ∀ n ∈ P, 0 ≤ w n)
    (hmiss : ∀ n ∈ P, ¬ ((d : ℤ) ∣ (n - r))) :
    ∃ h ∈ Finset.Ico 1 d,
      (∑ n ∈ P, w n) / ((d - 1 : ℕ) : ℝ) ≤
        ‖∑ n ∈ P, (w n : ℂ) * rationalPhase d (h : ℤ) n‖ := by
  have hL1 := missing_residue_class_fourier_l1_lower (by omega : 1 ≤ d) r P w hw hmiss
  have hcard : (Finset.Ico 1 d).card = d - 1 := Nat.card_Ico 1 d
  have hpos : (0 : ℝ) < ((d - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < d - 1)
  by_contra hnone
  push Not at hnone
  have hne : (Finset.Ico 1 d).Nonempty := ⟨1, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩⟩
  have hstrict :
      (∑ h ∈ Finset.Ico 1 d, ‖∑ n ∈ P, (w n : ℂ) * rationalPhase d (h : ℤ) n‖) <
        ∑ _h ∈ Finset.Ico 1 d, (∑ n ∈ P, w n) / ((d - 1 : ℕ) : ℝ) :=
    Finset.sum_lt_sum_of_nonempty hne hnone
  have hrhs :
      (∑ _h ∈ Finset.Ico 1 d, (∑ n ∈ P, w n) / ((d - 1 : ℕ) : ℝ)) = ∑ n ∈ P, w n := by
    rw [Finset.sum_const, hcard, nsmul_eq_mul, mul_div_cancel₀ _ hpos.ne']
  linarith

/-- Unweighted missing-residue-class Fourier peak on `P : Finset Int`:
if `P` omits any residue class `r (mod d)` (`d >= 2`), then some `1 <= h < d` achieves
`|P| / (d - 1) <= |sum_{n in P} e(h n / d)|`. -/
theorem missing_residue_class_fourier_peak
    {d : ℕ} (hd : 2 ≤ d) (r : ℤ) (P : Finset ℤ)
    (hmiss : ∀ n ∈ P, ¬ ((d : ℤ) ∣ (n - r))) :
    ∃ h ∈ Finset.Ico 1 d,
      (P.card : ℝ) / ((d - 1 : ℕ) : ℝ) ≤ ‖∑ n ∈ P, rationalPhase d (h : ℤ) n‖ := by
  have h := missing_residue_class_weighted_fourier_peak hd r P (fun _ => 1)
    (fun _ _ => zero_le_one) hmiss
  simpa only [Finset.sum_const, nsmul_eq_mul, mul_one, Complex.ofReal_one, one_mul] using h

/-- Natural-number missing-residue-class Fourier peak:
if `P : Finset Nat` contains no `n` congruent to `r` modulo `d` (`d >= 2`), then
some `1 <= h < d` achieves `|P| / (d - 1) <= |sum_{n in P} e(h n / d)|`. -/
theorem missing_residue_class_fourier_peak_nat
    {d : ℕ} (hd : 2 ≤ d) (r : ℕ) (P : Finset ℕ)
    (hmiss : ∀ n ∈ P, Nat.mod n d ≠ Nat.mod r d) :
    ∃ h ∈ Finset.Ico 1 d,
      (P.card : ℝ) / ((d - 1 : ℕ) : ℝ) ≤ ‖∑ n ∈ P, rationalPhase d (h : ℤ) (n : ℤ)‖ := by
  let Pz : Finset ℤ := P.image (Nat.cast : ℕ → ℤ)
  have hmissZ : ∀ z ∈ Pz, ¬ ((d : ℤ) ∣ (z - (r : ℤ))) := by
    intro z hz hdiv
    rcases Finset.mem_image.mp hz with ⟨n, hn, rfl⟩
    rcases hdiv with ⟨k, hk⟩
    have hmodeq : (n : ℤ) ≡ (r : ℤ) [ZMOD (d : ℤ)] :=
      Int.modEq_iff_dvd.mpr ⟨-k, by linarith⟩
    have hnat : n ≡ r [MOD d] := Int.natCast_modEq_iff.mp hmodeq
    exact hmiss n hn hnat
  obtain ⟨h, hh, hbound⟩ := missing_residue_class_fourier_peak hd (r : ℤ) Pz hmissZ
  have hcard : Pz.card = P.card := Finset.card_image_of_injective P Nat.cast_injective
  have hsum : (∑ z ∈ Pz, rationalPhase d (h : ℤ) z) = ∑ n ∈ P, rationalPhase d (h : ℤ) (n : ℤ) :=
    Finset.sum_image (fun _ _ _ _ hEq => Nat.cast_injective hEq)
  refine ⟨h, hh, ?_⟩
  simpa only [hcard, hsum] using hbound

/-- Zero-residue corollary: if no element of `P : Finset Nat` is divisible by `d >= 2`
(for example, primes exceeding `d`), then some `1 <= h < d` achieves
`|P| / (d - 1) <= |sum_{n in P} e(h n / d)|`. -/
theorem missing_zero_class_fourier_peak_nat
    {d : ℕ} (hd : 2 ≤ d) (P : Finset ℕ)
    (hmiss : ∀ n ∈ P, ¬ (d ∣ n)) :
    ∃ h ∈ Finset.Ico 1 d,
      (P.card : ℝ) / ((d - 1 : ℕ) : ℝ) ≤ ‖∑ n ∈ P, rationalPhase d (h : ℤ) (n : ℤ)‖ := by
  refine missing_residue_class_fourier_peak_nat hd 0 P fun n hn hmod => ?_
  have h0 : Nat.mod 0 d = 0 := Nat.zero_mod d
  rw [h0] at hmod
  exact hmiss n hn (Nat.dvd_of_mod_eq_zero hmod)

end

end GoldbachCircleToolkit
