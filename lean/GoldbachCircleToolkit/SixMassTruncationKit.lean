/-
Copyright (c) 2026 Crescent12138. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

六幂截断：把二幂和截到 ε log₂ N 之后，六项质量的上界与元组计数损失。

Six-power truncation: mass bound and tuple-count loss after truncating the lacunary sum
at length ε log₂ N.  This is the bookkeeping half of the subpower-shift task; it contains
no analytic estimate and no GRH input.

Contents:
  - `truncLen`: the truncation length `⌊min (ε/2) (1/4) · log₂ N⌋`.
  - `mass_le_six_mul`: six exponents below `L` give total mass at most `6 * 2 ^ L`
    (tight: attained when every exponent is `L - 1`).
  - `two_pow_truncLen_le`, `exists_six_mul_le_rpow`: `2 ^ truncLen ≤ N ^ min (ε/2) (1/4)`,
    and `6 * 2 ^ truncLen ≤ N ^ ε` beyond the explicit threshold `max 2 (⌈6 ^ (2/ε)⌉ + 1)`.
  - `exists_mass_le_rpow`, `exists_fin_mass_le_rpow`: the truncated six-power mass is at
    most `N ^ ε`; the second version takes exponents directly in `Fin (truncLen ε N)`.
  - `card_trunc_tuples`, `truncation_loss_le`: `(L+1)^6` admissible tuples, and shrinking the
    exponent bound from `A` to `L` drops at most `6 (A+1)^5 (A - L)` of them.

Proof idea: the factor `6` is absorbed by halving the exponent: `L ≤ (ε/2) log₂ N` gives
`6 · 2^L ≤ 6 · N ^ (ε/2) ≤ N ^ ε` exactly when `N ^ (ε/2) ≥ 6`, i.e. `N ≥ 6 ^ (2/ε)`.
The counting loss is the difference of sixth powers, factored and bounded termwise.

Attribution: independently authored for this toolkit (zero upstream module dependencies,
pure Mathlib). The ε-bookkeeping mirrors the window-length step used by the platform
subpower-shift task; the module proves only the mass side, not the existence side.
Depends ONLY on Mathlib (zero external axioms; strictly [propext, Classical.choice, Quot.sound]).
Static-guard clean: no double quotes, no guillemets, no percent operator.
-/
import Mathlib

noncomputable section

open Real

section SixMassTruncationKitSection

namespace GoldbachCircleToolkit

/-- 截断长度：`⌊min (ε/2) (1/4) · log₂ N⌋`。 -/
def truncLen (ε : ℝ) (N : ℕ) : ℕ :=
  Nat.floor (min (ε / 2) (1 / 4) * (Real.log (N : ℝ) / Real.log 2))

/-- **质量上界**：六项指数都不超过 `L - 1` 时，总质量 ≤ `6 * 2 ^ L`。 -/
theorem mass_le_six_mul (a : Fin 6 → ℕ) (L : ℕ) (h : ∀ i, a i + 1 ≤ L) :
    (∑ i : Fin 6, 2 ^ (a i + 1)) ≤ 6 * 2 ^ L := by
  calc (∑ i : Fin 6, 2 ^ (a i + 1)) ≤ ∑ _i : Fin 6, 2 ^ L := by
        refine Finset.sum_le_sum (fun i _ => ?_)
        gcongr
        exact h i
    _ = 6 * 2 ^ L := by simp

/-- `2 ^ truncLen ≤ N ^ min (ε/2) (1/4)`。 -/
theorem two_pow_truncLen_le (ε : ℝ) (hε : 0 < ε) (N : ℕ) (hN : 1 ≤ N) :
    (2 : ℝ) ^ truncLen ε N ≤ (N : ℝ) ^ min (ε / 2) (1 / 4) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hlogN : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN)
  have hx : 0 ≤ Real.log (N : ℝ) / Real.log 2 := div_nonneg hlogN hlog2.le
  have hδpos : 0 < min (ε / 2) (1 / 4) := lt_min (by linarith) (by norm_num)
  have hL : (truncLen ε N : ℝ) ≤ min (ε / 2) (1 / 4) * (Real.log (N : ℝ) / Real.log 2) :=
    Nat.floor_le (mul_nonneg hδpos.le hx)
  have hrpow : (2 : ℝ) ^ (min (ε / 2) (1 / 4) * (Real.log (N : ℝ) / Real.log 2))
      = (N : ℝ) ^ min (ε / 2) (1 / 4) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
        Real.rpow_def_of_pos hNpos]
    congr 1
    field_simp
  calc (2 : ℝ) ^ truncLen ε N = (2 : ℝ) ^ ((truncLen ε N : ℕ) : ℝ) := by
        rw [Real.rpow_natCast]
    _ ≤ (2 : ℝ) ^ (min (ε / 2) (1 / 4) * (Real.log (N : ℝ) / Real.log 2)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hL
    _ = (N : ℝ) ^ min (ε / 2) (1 / 4) := hrpow

/-- **常数吸收**：`ε > 0` 时存在阈值使 `6 · 2 ^ truncLen ≤ N ^ ε`。 -/
theorem exists_six_mul_le_rpow (ε : ℝ) (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ((6 * 2 ^ truncLen ε N : ℕ) : ℝ) ≤ (N : ℝ) ^ ε := by
  refine ⟨max 2 (Nat.ceil ((6 : ℝ) ^ (2 / ε)) + 1), ?_⟩
  intro N hN
  have hN2 : 2 ≤ N := le_trans (le_max_left _ _) hN
  have hN1 : 1 ≤ N := le_trans (by norm_num) hN2
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
  have hNge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
  set δ : ℝ := min (ε / 2) (1 / 4) with hδ
  have hδpos : 0 < δ := lt_min (by linarith) (by norm_num)
  have hδle : δ ≤ ε / 2 := min_le_left _ _
  have hL : (2 : ℝ) ^ truncLen ε N ≤ (N : ℝ) ^ δ := two_pow_truncLen_le ε hε N hN1
  have hLe : (N : ℝ) ^ δ ≤ (N : ℝ) ^ (ε / 2) :=
    Real.rpow_le_rpow_of_exponent_le hNge1 hδle
  have h6 : (6 : ℝ) ≤ (N : ℝ) ^ (ε / 2) := by
    have hbase : (6 : ℝ) ^ (2 / ε) ≤ (N : ℝ) := by
      have h1 : (6 : ℝ) ^ (2 / ε) ≤ ((Nat.ceil ((6 : ℝ) ^ (2 / ε)) : ℕ) : ℝ) :=
        Nat.le_ceil _
      have h2 : ((Nat.ceil ((6 : ℝ) ^ (2 / ε)) : ℕ) : ℝ) ≤ (N : ℝ) := by
        have h3 : Nat.ceil ((6 : ℝ) ^ (2 / ε)) + 1 ≤ N :=
          le_trans (le_max_right _ _) hN
        have h4 : Nat.ceil ((6 : ℝ) ^ (2 / ε)) ≤ N := le_trans (Nat.le_succ _) h3
        exact_mod_cast h4
      linarith only [h1, h2]
    have hmono : ((6 : ℝ) ^ (2 / ε)) ^ (ε / 2) ≤ (N : ℝ) ^ (ε / 2) :=
      Real.rpow_le_rpow (by positivity) hbase (by positivity)
    have heq : ((6 : ℝ) ^ (2 / ε)) ^ (ε / 2) = 6 := by
      rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 6)]
      have h2 : 2 / ε * (ε / 2) = 1 := by field_simp
      rw [h2, Real.rpow_one]
    rwa [heq] at hmono
  have hcast : ((6 * 2 ^ truncLen ε N : ℕ) : ℝ) = 6 * (2 : ℝ) ^ truncLen ε N := by
    push_cast
    ring
  rw [hcast]
  have hstep : 6 * (2 : ℝ) ^ truncLen ε N ≤ 6 * (N : ℝ) ^ (ε / 2) := by
    have h := le_trans hL hLe
    nlinarith only [h]
  have hfinal : 6 * (N : ℝ) ^ (ε / 2) ≤ (N : ℝ) ^ ε := by
    have hsplit : (N : ℝ) ^ ε = (N : ℝ) ^ (ε / 2) * (N : ℝ) ^ (ε / 2) := by
      rw [← Real.rpow_add hNpos]
      ring_nf
    rw [hsplit]
    have hnn : 0 ≤ (N : ℝ) ^ (ε / 2) := Real.rpow_nonneg hNpos.le _
    nlinarith only [h6, hnn]
  linarith only [hstep, hfinal]

/-- **主交付**：截断到 `truncLen ε N` 后，六幂总和 ≤ `N ^ ε`。 -/
theorem exists_mass_le_rpow (ε : ℝ) (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ a : Fin 6 → ℕ,
      (∀ i, a i + 1 ≤ truncLen ε N) →
      ((∑ i : Fin 6, 2 ^ (a i + 1) : ℕ) : ℝ) ≤ (N : ℝ) ^ ε := by
  obtain ⟨N₀, hN₀⟩ := exists_six_mul_le_rpow ε hε
  refine ⟨N₀, fun N hN a ha => ?_⟩
  have h1 : (∑ i : Fin 6, 2 ^ (a i + 1)) ≤ 6 * 2 ^ truncLen ε N :=
    mass_le_six_mul a (truncLen ε N) ha
  have h2 : ((∑ i : Fin 6, 2 ^ (a i + 1) : ℕ) : ℝ) ≤ ((6 * 2 ^ truncLen ε N : ℕ) : ℝ) := by
    exact_mod_cast h1
  exact le_trans h2 (hN₀ N hN)

/-- **配套主交付**：指数直接取在 `Fin (truncLen ε N)`（每个 `a i < truncLen`）时，
六幂总和 ≤ `N ^ ε`。调用方不必再做 `±1` 换算。 -/
theorem exists_fin_mass_le_rpow (ε : ℝ) (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ a : Fin 6 → Fin (truncLen ε N),
      ((∑ i : Fin 6, 2 ^ ((a i : ℕ) + 1) : ℕ) : ℝ) ≤ (N : ℝ) ^ ε := by
  obtain ⟨N₀, hN₀⟩ := exists_mass_le_rpow ε hε
  refine ⟨N₀, fun N hN a => hN₀ N hN (fun i => (a i : ℕ)) ?_⟩
  intro i
  exact Nat.succ_le_of_lt (a i).isLt

/-- 可采纳的指数元组数：六项各取 `0..L`，共 `(L+1)^6`。 -/
theorem card_trunc_tuples (L : ℕ) :
    Fintype.card (Fin 6 → Fin (L + 1)) = (L + 1) ^ 6 := by
  rw [Fintype.card_fun]
  simp

/-- **计数损失**：上界从 `A` 收到 `L`（`L ≤ A`）时，丢掉的元组数 ≤ `6 (A+1)^5 (A-L)`。 -/
theorem truncation_loss_le (A L : ℕ) (hLA : L ≤ A) :
    ((A + 1 : ℝ) ^ 6 - (L + 1 : ℝ) ^ 6) ≤ 6 * (A + 1 : ℝ) ^ 5 * ((A - L : ℕ) : ℝ) := by
  have hx : (0 : ℝ) ≤ (L + 1 : ℝ) := by positivity
  have hy : (0 : ℝ) ≤ (A + 1 : ℝ) := by positivity
  have hxy : (L + 1 : ℝ) ≤ (A + 1 : ℝ) := by exact_mod_cast Nat.succ_le_succ hLA
  have hdiff : ((A + 1 : ℝ) - (L + 1 : ℝ)) = ((A - L : ℕ) : ℝ) := by
    rw [Nat.cast_sub hLA]
    ring
  have hfac : (A + 1 : ℝ) ^ 6 - (L + 1 : ℝ) ^ 6
      = ((A + 1 : ℝ) - (L + 1 : ℝ)) *
        ((A + 1 : ℝ) ^ 5 + (A + 1 : ℝ) ^ 4 * (L + 1 : ℝ)
          + (A + 1 : ℝ) ^ 3 * (L + 1 : ℝ) ^ 2 + (A + 1 : ℝ) ^ 2 * (L + 1 : ℝ) ^ 3
          + (A + 1 : ℝ) * (L + 1 : ℝ) ^ 4 + (L + 1 : ℝ) ^ 5) := by
    ring
  have h1 : (A + 1 : ℝ) ^ 4 * (L + 1 : ℝ) ≤ (A + 1 : ℝ) ^ 5 := by
    calc (A + 1 : ℝ) ^ 4 * (L + 1 : ℝ) ≤ (A + 1 : ℝ) ^ 4 * (A + 1 : ℝ) := by gcongr
      _ = (A + 1 : ℝ) ^ 5 := by ring
  have h2 : (A + 1 : ℝ) ^ 3 * (L + 1 : ℝ) ^ 2 ≤ (A + 1 : ℝ) ^ 5 := by
    calc (A + 1 : ℝ) ^ 3 * (L + 1 : ℝ) ^ 2 ≤ (A + 1 : ℝ) ^ 3 * (A + 1 : ℝ) ^ 2 := by gcongr
      _ = (A + 1 : ℝ) ^ 5 := by ring
  have h3 : (A + 1 : ℝ) ^ 2 * (L + 1 : ℝ) ^ 3 ≤ (A + 1 : ℝ) ^ 5 := by
    calc (A + 1 : ℝ) ^ 2 * (L + 1 : ℝ) ^ 3 ≤ (A + 1 : ℝ) ^ 2 * (A + 1 : ℝ) ^ 3 := by gcongr
      _ = (A + 1 : ℝ) ^ 5 := by ring
  have h4 : (A + 1 : ℝ) * (L + 1 : ℝ) ^ 4 ≤ (A + 1 : ℝ) ^ 5 := by
    calc (A + 1 : ℝ) * (L + 1 : ℝ) ^ 4 ≤ (A + 1 : ℝ) * (A + 1 : ℝ) ^ 4 := by gcongr
      _ = (A + 1 : ℝ) ^ 5 := by ring
  have h5 : (L + 1 : ℝ) ^ 5 ≤ (A + 1 : ℝ) ^ 5 := by gcongr
  have hsum : (A + 1 : ℝ) ^ 5 + (A + 1 : ℝ) ^ 4 * (L + 1 : ℝ)
      + (A + 1 : ℝ) ^ 3 * (L + 1 : ℝ) ^ 2 + (A + 1 : ℝ) ^ 2 * (L + 1 : ℝ) ^ 3
      + (A + 1 : ℝ) * (L + 1 : ℝ) ^ 4 + (L + 1 : ℝ) ^ 5
      ≤ 6 * (A + 1 : ℝ) ^ 5 := by
    linarith only [h1, h2, h3, h4, h5]
  rw [hfac, hdiff]
  have hnonneg : (0 : ℝ) ≤ ((A - L : ℕ) : ℝ) := by positivity
  simpa [mul_comm, mul_left_comm, mul_assoc] using
    mul_le_mul_of_nonneg_left hsum hnonneg

end GoldbachCircleToolkit

end SixMassTruncationKitSection
