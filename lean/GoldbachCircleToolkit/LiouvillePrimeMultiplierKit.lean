/-
Copyright (c) 2026 waw129420-tech. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Pure-Mathlib circle-method reduction kit for `P01-lemma-M-liouville-prime-multipliers`:
exact Fourier representation and major/minor-arc `L^∞ × L²` reduction of the
weighted multiplier-averaged reflected Liouville correlation
  `∑ p ∈ S, w p * C(p * N)`
where `C(M) = ∑ m ∈ Finset.Ico 1 M, λ(m) * λ(M - m)`.

Scope & Accuracy Notice:
- Formalizes unconditionally the exact Fourier integral identity for `C(M)` and
  `∑ p ∈ S, w p * C(p * N)`, the exact `L²` Parseval identity
  `∫ α in 0..1, ‖L_X(α)‖^2 = X - 1`, the global `L^∞ × L²` bound, and the
  measurable major/minor-arc decomposition on `Ioc 0 1`.
- Does NOT prove the analytic GRH major-arc bound on `L_X(α)` or the Vinogradov
  minor-arc prime exponential-sum bound on `W_{S,N}(α)`; those are kept as
  explicit hypotheses to the reduction theorems.
-/
import GoldbachCircleToolkit.ContinuousParsevalTrigKit

open scoped BigOperators
open Complex MeasureTheory ArithmeticFunction
open GoldbachCircleToolkit.ContinuousParseval

namespace GoldbachCircleToolkit.LiouvillePrimeMultiplier

/-- Reflected binary Liouville correlation `C(M) = ∑_{1 ≤ m < M} λ(m) λ(M - m)`. -/
def reflectedLiouvilleCorr (M : ℕ) : ℤ :=
  ∑ m ∈ Finset.Ico 1 M, liouville m * liouville (M - m)

/-- Truncated Liouville exponential sum `L_X(α) = ∑_{1 ≤ m < X} λ(m) e(m α)`. -/
noncomputable def liouvilleExpSum (X : ℕ) (α : ℝ) : ℂ :=
  ∑ m ∈ Finset.Ico 1 X, (liouville m : ℂ) * eChar ((m : ℝ) * α)

/-- Weighted multiplier exponential sum `W_{S,N}(α) = ∑_{p ∈ S} w(p) e(-p N α)`. -/
noncomputable def multiplierExpSum (S : Finset ℕ) (N : ℕ) (w : ℕ → ℂ) (α : ℝ) : ℂ :=
  ∑ p ∈ S, w p * eChar (-((p * N : ℕ) : ℝ) * α)

private lemma continuous_eChar_mul (c : ℝ) : Continuous (fun α : ℝ => eChar (c * α)) :=
  continuous_eChar.comp (continuous_const.mul continuous_id)

private lemma continuous_sum_nat (s : Finset ℕ) (f : ℕ → ℝ → ℂ)
    (hf : ∀ k ∈ s, Continuous (f k)) :
    Continuous (fun α : ℝ => ∑ k ∈ s, f k α) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert x s hx ih =>
    simp_rw [Finset.sum_insert hx]
    exact (hf x (Finset.mem_insert_self x s)).add
      (ih fun k hk => hf k (Finset.mem_insert_of_mem hk))

private lemma intervalIntegrable_sum_nat {a b : ℝ} (s : Finset ℕ) (f : ℕ → ℝ → ℂ)
    (hf : ∀ k ∈ s, IntervalIntegrable (f k) volume a b) :
    IntervalIntegrable (fun t : ℝ => ∑ k ∈ s, f k t) volume a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    simp_rw [Finset.sum_insert hx]
    exact (hf x (Finset.mem_insert_self x s)).add
      (ih fun k hk => hf k (Finset.mem_insert_of_mem hk))

private lemma intervalIntegral_sum_nat {a b : ℝ} (s : Finset ℕ) (f : ℕ → ℝ → ℂ)
    (hf : ∀ k ∈ s, IntervalIntegrable (f k) volume a b) :
    (∫ t : ℝ in a..b, ∑ k ∈ s, f k t) = ∑ k ∈ s, ∫ t : ℝ in a..b, f k t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    simp_rw [Finset.sum_insert hx]
    rw [intervalIntegral.integral_add (hf x (Finset.mem_insert_self x s))
      (intervalIntegrable_sum_nat s f fun k hk => hf k (Finset.mem_insert_of_mem hk)),
      ih (fun k hk => hf k (Finset.mem_insert_of_mem hk))]

lemma continuous_liouvilleExpSum (X : ℕ) : Continuous (liouvilleExpSum X) := by
  unfold liouvilleExpSum
  exact continuous_sum_nat _ _ fun m _ => continuous_const.mul (continuous_eChar_mul (m : ℝ))

lemma continuous_multiplierExpSum (S : Finset ℕ) (N : ℕ) (w : ℕ → ℂ) :
    Continuous (multiplierExpSum S N w) := by
  unfold multiplierExpSum
  exact continuous_sum_nat _ _ fun p _ =>
    continuous_const.mul (continuous_eChar_mul (-((p * N : ℕ) : ℝ)))

lemma norm_sq_liouville_of_pos {m : ℕ} (hm : 1 ≤ m) :
    ‖(liouville m : ℂ)‖ ^ 2 = 1 := by
  have hm0 : m ≠ 0 := by omega
  simp [liouville_apply, hm0]

/-- Exact Fourier integral representation of `C(M)` for any cutoff `X ≥ M`:
    `∫ α in 0..1, L_X(α)^2 * e(-M α) = C(M)`. -/
theorem reflectedLiouvilleCorr_eq_integral {M X : ℕ} (hMX : M ≤ X) :
    (∫ α in (0 : ℝ)..1, liouvilleExpSum X α ^ 2 * eChar (-(M : ℝ) * α)) =
      (reflectedLiouvilleCorr M : ℂ) := by
  have hexpand : ∀ α : ℝ,
      liouvilleExpSum X α ^ 2 * eChar (-(M : ℝ) * α) =
        ∑ m ∈ Finset.Ico 1 X, ∑ n ∈ Finset.Ico 1 X,
          ((liouville m : ℂ) * (liouville n : ℂ)) *
            eChar ((((m : ℤ) + (n : ℤ) - (M : ℤ) : ℤ) : ℝ) * α) := by
    intro α
    rw [sq, liouvilleExpSum, Finset.sum_mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun n _ => ?_
    have he : eChar ((m : ℝ) * α) * eChar ((n : ℝ) * α) * eChar (-(M : ℝ) * α) =
        eChar ((((m : ℤ) + (n : ℤ) - (M : ℤ) : ℤ) : ℝ) * α) := by
      rw [← eChar_add, ← eChar_add]
      congr 1
      push_cast
      ring
    calc
      (liouville m : ℂ) * eChar ((m : ℝ) * α) * ((liouville n : ℂ) * eChar ((n : ℝ) * α)) *
          eChar (-(M : ℝ) * α)
          = ((liouville m : ℂ) * (liouville n : ℂ)) *
              (eChar ((m : ℝ) * α) * eChar ((n : ℝ) * α) * eChar (-(M : ℝ) * α)) := by ring
      _ = ((liouville m : ℂ) * (liouville n : ℂ)) *
            eChar ((((m : ℤ) + (n : ℤ) - (M : ℤ) : ℤ) : ℝ) * α) := by rw [he]
  simp_rw [hexpand]
  have hint_inner : ∀ m n : ℕ, IntervalIntegrable
      (fun α : ℝ => ((liouville m : ℂ) * (liouville n : ℂ)) *
        eChar ((((m : ℤ) + (n : ℤ) - (M : ℤ) : ℤ) : ℝ) * α)) volume 0 1 := by
    intro m n
    exact (continuous_const.mul (continuous_eChar_mul _)).intervalIntegrable 0 1
  rw [intervalIntegral_sum_nat (Finset.Ico 1 X) _
    (fun m _ => intervalIntegrable_sum_nat (Finset.Ico 1 X) _ fun n _ => hint_inner m n)]
  have hterm : ∀ m ∈ Finset.Ico 1 X,
      (∫ α in (0 : ℝ)..1, ∑ n ∈ Finset.Ico 1 X,
        ((liouville m : ℂ) * (liouville n : ℂ)) *
          eChar ((((m : ℤ) + (n : ℤ) - (M : ℤ) : ℤ) : ℝ) * α)) =
        if m < M then (liouville m : ℂ) * (liouville (M - m) : ℂ) else 0 := by
    intro m hm
    have hm1 : 1 ≤ m := (Finset.mem_Ico.mp hm).1
    rw [intervalIntegral_sum_nat (Finset.Ico 1 X) _ fun n _ => hint_inner m n]
    have hinner : ∀ n ∈ Finset.Ico 1 X,
        (∫ α in (0 : ℝ)..1,
          ((liouville m : ℂ) * (liouville n : ℂ)) *
            eChar ((((m : ℤ) + (n : ℤ) - (M : ℤ) : ℤ) : ℝ) * α)) =
          if n = M - m ∧ m < M then (liouville m : ℂ) * (liouville n : ℂ) else 0 := by
      intro n hn
      have hn1 : 1 ≤ n := (Finset.mem_Ico.mp hn).1
      rw [intervalIntegral.integral_const_mul, integral_eChar_int_unit]
      by_cases hcond : n = M - m ∧ m < M
      · have hzero : (m : ℤ) + (n : ℤ) - (M : ℤ) = 0 := by omega
        rw [hzero]; simp only [↓reduceIte, mul_one, hcond, and_self]
      · have hne : (m : ℤ) + (n : ℤ) - (M : ℤ) ≠ 0 := by omega
        simp only [hne, hcond, ↓reduceIte, mul_zero]
    rw [Finset.sum_congr rfl hinner]
    by_cases hmM : m < M
    · have hmem : M - m ∈ Finset.Ico 1 X := by
        rw [Finset.mem_Ico]
        omega
      simp [hmM, hmem]
    · simp [hmM]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
  have hfilt : (Finset.Ico 1 X).filter (fun m => m < M) = Finset.Ico 1 M := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_Ico]
    omega
  rw [hfilt, reflectedLiouvilleCorr]
  push_cast
  rfl

/-- Exact circle-method representation of the weighted multiplier average
    `∑ p ∈ S, w p * C(p * N)` as `∫ α in 0..1, L_X(α)^2 * W_{S,N}(α)`. -/
theorem weighted_multiplier_liouville_avg_eq_integral
    {S : Finset ℕ} {N X : ℕ} (w : ℕ → ℂ) (hX : ∀ p ∈ S, p * N ≤ X) :
    (∑ p ∈ S, w p * (reflectedLiouvilleCorr (p * N) : ℂ)) =
      ∫ α in (0 : ℝ)..1, liouvilleExpSum X α ^ 2 * multiplierExpSum S N w α := by
  have hexp : ∀ α : ℝ,
      liouvilleExpSum X α ^ 2 * multiplierExpSum S N w α =
        ∑ p ∈ S, w p * (liouvilleExpSum X α ^ 2 * eChar (-((p * N : ℕ) : ℝ) * α)) := by
    intro α
    rw [multiplierExpSum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => by ring
  simp_rw [hexp]
  rw [intervalIntegral_sum_nat S
    (fun p α => w p * (liouvilleExpSum X α ^ 2 * eChar (-((p * N : ℕ) : ℝ) * α)))
    (fun p _ =>
      (continuous_const.mul
        (((continuous_liouvilleExpSum X).pow 2).mul (continuous_eChar_mul _))).intervalIntegrable 0 1)]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [intervalIntegral.integral_const_mul, reflectedLiouvilleCorr_eq_integral (hX p hp)]

/-- Exact `L²` Parseval identity for `L_X`: `∫ α in 0..1, ‖L_X(α)‖^2 = X - 1`. -/
theorem liouvilleExpSum_parseval (X : ℕ) :
    (∫ α in (0 : ℝ)..1, ‖liouvilleExpSum X α‖ ^ 2) = ((X - 1 : ℕ) : ℝ) := by
  have hP := continuous_parseval_nat (Finset.Ico 1 X) (fun m => (liouville m : ℂ))
  have heq : (fun α => ‖∑ n ∈ Finset.Ico 1 X, (liouville n : ℂ) * eChar ((n : ℝ) * α)‖ ^ 2) =
      (fun α => ‖liouvilleExpSum X α‖ ^ 2) := rfl
  rw [heq] at hP
  rw [hP]
  have hsum : (∑ m ∈ Finset.Ico 1 X, ‖(liouville m : ℂ)‖ ^ 2) =
      ∑ _m ∈ Finset.Ico 1 X, (1 : ℝ) := by
    refine Finset.sum_congr rfl fun m hm => norm_sq_liouville_of_pos (Finset.mem_Ico.mp hm).1
  rw [hsum, Finset.sum_const, nsmul_eq_mul, mul_one, Nat.card_Ico]

/-- Unconditional global `L^∞ × L²` reduction: if `‖W_{S,N}(α)‖ ≤ B` for all `α ∈ [0, 1]`,
    then `‖∑ p ∈ S, w p * C(p * N)‖ ≤ B * (X - 1)`. -/
theorem weighted_multiplier_liouville_avg_le_sup_mul_parseval
    {S : Finset ℕ} {N X : ℕ} {B : ℝ}
    (w : ℕ → ℂ) (hX : ∀ p ∈ S, p * N ≤ X)
    (hW : ∀ α ∈ Set.Icc (0 : ℝ) 1, ‖multiplierExpSum S N w α‖ ≤ B) :
    ‖∑ p ∈ S, w p * (reflectedLiouvilleCorr (p * N) : ℂ)‖ ≤ B * ((X - 1 : ℕ) : ℝ) := by
  rw [weighted_multiplier_liouville_avg_eq_integral w hX]
  have h1 : ‖∫ α in (0 : ℝ)..1, liouvilleExpSum X α ^ 2 * multiplierExpSum S N w α‖ ≤
      ∫ α in (0 : ℝ)..1, ‖liouvilleExpSum X α ^ 2 * multiplierExpSum S N w α‖ :=
    intervalIntegral.norm_integral_le_integral_norm (by norm_num)
  have h2 : (∫ α in (0 : ℝ)..1, ‖liouvilleExpSum X α ^ 2 * multiplierExpSum S N w α‖) ≤
      ∫ α in (0 : ℝ)..1, B * ‖liouvilleExpSum X α‖ ^ 2 := by
    refine intervalIntegral.integral_mono_on (by norm_num) ?_ ?_ fun α hα => ?_
    · exact ((((continuous_liouvilleExpSum X).pow 2).mul
        (continuous_multiplierExpSum S N w)).norm).intervalIntegrable 0 1
    · exact (continuous_const.mul (((continuous_liouvilleExpSum X).norm).pow 2)).intervalIntegrable 0 1
    · rw [norm_mul, norm_pow, mul_comm]
      exact mul_le_mul_of_nonneg_right (hW α hα) (sq_nonneg _)
  calc
    ‖∫ α in (0 : ℝ)..1, liouvilleExpSum X α ^ 2 * multiplierExpSum S N w α‖
        ≤ ∫ α in (0 : ℝ)..1, ‖liouvilleExpSum X α ^ 2 * multiplierExpSum S N w α‖ := h1
    _ ≤ ∫ α in (0 : ℝ)..1, B * ‖liouvilleExpSum X α‖ ^ 2 := h2
    _ = B * ∫ α in (0 : ℝ)..1, ‖liouvilleExpSum X α‖ ^ 2 := intervalIntegral.integral_const_mul _ _
    _ = B * ((X - 1 : ℕ) : ℝ) := by rw [liouvilleExpSum_parseval X]

/-- Unconditional major/minor-arc `L^∞ × L²` reduction on `Ioc 0 1` (the exact Lemma M
    circle-method split): given a measurable major-arc set `major ⊆ Ioc 0 1`, a major-arc
    bound `‖L_X(α)‖ ≤ M_L` and `‖W_{S,N}(α)‖ ≤ B_maj` on `major`, and a minor-arc bound
    `‖W_{S,N}(α)‖ ≤ B_min` on `Ioc 0 1 \ major`, we have
      `‖∑ p ∈ S, w p * C(p * N)‖ ≤ (volume major).toReal * M_L^2 * B_maj + B_min * (X - 1)`. -/
theorem weighted_multiplier_liouville_avg_major_minor_split
    {S : Finset ℕ} {N X : ℕ} {M_L B_maj B_min : ℝ}
    (hBmin : 0 ≤ B_min)
    (w : ℕ → ℂ) (hX : ∀ p ∈ S, p * N ≤ X)
    {major : Set ℝ} (hmaj_meas : MeasurableSet major) (hmaj_sub : major ⊆ Set.Ioc (0 : ℝ) 1)
    (hL_maj : ∀ α ∈ major, ‖liouvilleExpSum X α‖ ≤ M_L)
    (hW_maj : ∀ α ∈ major, ‖multiplierExpSum S N w α‖ ≤ B_maj)
    (hW_min : ∀ α ∈ Set.Ioc (0 : ℝ) 1 \ major, ‖multiplierExpSum S N w α‖ ≤ B_min) :
    ‖∑ p ∈ S, w p * (reflectedLiouvilleCorr (p * N) : ℂ)‖ ≤
      (volume major).toReal * M_L ^ 2 * B_maj + B_min * ((X - 1 : ℕ) : ℝ) := by
  rw [weighted_multiplier_liouville_avg_eq_integral w hX]
  rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  let f : ℝ → ℝ := fun α => ‖liouvilleExpSum X α ^ 2 * multiplierExpSum S N w α‖
  let g : ℝ → ℝ := fun α => ‖liouvilleExpSum X α‖ ^ 2
  have hf_cont : Continuous f :=
    (((continuous_liouvilleExpSum X).pow 2).mul (continuous_multiplierExpSum S N w)).norm
  have hg_cont : Continuous g := ((continuous_liouvilleExpSum X).norm).pow 2
  have hf_int : IntegrableOn f (Set.Ioc (0 : ℝ) 1) volume :=
    (hf_cont.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  have hg_int : IntegrableOn g (Set.Ioc (0 : ℝ) 1) volume :=
    (hg_cont.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  have hBg_int : IntegrableOn (fun α => B_min * g α) (Set.Ioc (0 : ℝ) 1) volume :=
    hg_int.const_mul B_min
  have hnorm_le : ‖∫ α in Set.Ioc (0 : ℝ) 1, liouvilleExpSum X α ^ 2 * multiplierExpSum S N w α‖ ≤
      ∫ α in Set.Ioc (0 : ℝ) 1, f α :=
    norm_integral_le_integral_norm _
  have hsplit : (∫ α in Set.Ioc (0 : ℝ) 1, f α) =
      (∫ α in major, f α) + (∫ α in Set.Ioc (0 : ℝ) 1 \ major, f α) := by
    have hunion : major ∪ (Set.Ioc (0 : ℝ) 1 \ major) = Set.Ioc (0 : ℝ) 1 :=
      Set.union_sdiff_cancel hmaj_sub
    have hdisj : Disjoint major (Set.Ioc (0 : ℝ) 1 \ major) := disjoint_sdiff_self_right
    conv_lhs => rw [← hunion]
    exact setIntegral_union hdisj (measurableSet_Ioc.diff hmaj_meas)
      (hf_int.mono_set hmaj_sub) (hf_int.mono_set Set.sdiff_subset)
  have hmaj_fin : volume major ≠ ⊤ := by
    have hle : volume major ≤ volume (Set.Ioc (0 : ℝ) 1) := measure_mono hmaj_sub
    rw [Real.volume_Ioc] at hle
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle
  have hmaj_bound : (∫ α in major, f α) ≤ (volume major).toReal * M_L ^ 2 * B_maj := by
    have hconst_int : IntegrableOn (fun _ : ℝ => M_L ^ 2 * B_maj) major volume :=
      integrableOn_const (hs := hmaj_fin)
    have hmono : (∫ α in major, f α) ≤ ∫ _α in major, (M_L ^ 2 * B_maj) := by
      refine setIntegral_mono_on (hf_int.mono_set hmaj_sub) hconst_int hmaj_meas fun α hα => ?_
      change ‖liouvilleExpSum X α ^ 2 * multiplierExpSum S N w α‖ ≤ M_L ^ 2 * B_maj
      rw [norm_mul, norm_pow]
      have hsq : ‖liouvilleExpSum X α‖ ^ 2 ≤ M_L ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (hL_maj α hα) 2
      exact mul_le_mul hsq (hW_maj α hα) (norm_nonneg _) (sq_nonneg _)
    calc
      (∫ α in major, f α) ≤ ∫ _α in major, (M_L ^ 2 * B_maj) := hmono
      _ = (volume major).toReal * (M_L ^ 2 * B_maj) := by
            rw [setIntegral_const, smul_eq_mul, Measure.real]
      _ = (volume major).toReal * M_L ^ 2 * B_maj := by ring
  have hmin_bound : (∫ α in Set.Ioc (0 : ℝ) 1 \ major, f α) ≤ B_min * ((X - 1 : ℕ) : ℝ) := by
    have hmono1 : (∫ α in Set.Ioc (0 : ℝ) 1 \ major, f α) ≤
        ∫ α in Set.Ioc (0 : ℝ) 1 \ major, B_min * g α := by
      refine setIntegral_mono_on (hf_int.mono_set Set.sdiff_subset)
        (hBg_int.mono_set Set.sdiff_subset)
        (measurableSet_Ioc.diff hmaj_meas) fun α hα => ?_
      change ‖liouvilleExpSum X α ^ 2 * multiplierExpSum S N w α‖ ≤
        B_min * ‖liouvilleExpSum X α‖ ^ 2
      rw [norm_mul, norm_pow, mul_comm]
      exact mul_le_mul_of_nonneg_right (hW_min α hα) (sq_nonneg _)
    have hmono2 : (∫ α in Set.Ioc (0 : ℝ) 1 \ major, B_min * g α) ≤
        ∫ α in Set.Ioc (0 : ℝ) 1, B_min * g α := by
      refine setIntegral_mono_set hBg_int ?_ ?_
      · exact Filter.Eventually.of_forall fun α => mul_nonneg hBmin (sq_nonneg _)
      · exact Filter.Eventually.of_forall fun α hα => hα.1
    have hparseval : (∫ α in Set.Ioc (0 : ℝ) 1, B_min * g α) = B_min * ((X - 1 : ℕ) : ℝ) := by
      rw [integral_const_mul, ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
      exact congrArg (B_min * ·) (liouvilleExpSum_parseval X)
    linarith
  linarith

end GoldbachCircleToolkit.LiouvillePrimeMultiplier
