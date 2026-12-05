/-
Copyright (c) 2026 ElixirTradingSystem. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Far-window zero class for integral cubic curves.

Let `P = a*X^3 + b*X^2 + g*X + n` be an integral cubic and let the window
`[X, X + L]` satisfy the derivative-dominance condition

  `4 * |3a*X + b| * L^2 + 4 * |a| * L^3 < |P'(X)|`,

where `P'(X) = 3a*X^2 + 2b*X + g`. Then for every ambient bound `M` and every
set `A subset [X, X + L]` of arbitrary density, the frozen mother-motif set
`MSet P M A` (two halves of four coordinates with equal `sum P`, pairwise
distinct, non-degenerate sums, and a fourth condition on the ambient range) is
empty: `mother_zero_of_far_window`.

The mechanism is a single Taylor expansion at the window centre: writing
`a_i = X + u_i`, `b_j = X + v_j` with `0 <= u_i, v_j <= L`, the condition
`sum P(a) = sum P(b)` becomes the integer linear relation
`P'(X) * D1 + (3a*X + b) * D2 + a * D3 = 0` with `|D2| <= 4 L^2`,
`|D3| <= 4 L^3`, while a nonzero `D1` satisfies `|D1| >= 1`.

Provenance: written from scratch by the contributor handle `ElixirTradingSystem`;
the arithmetic proceeds entirely through integer Taylor expansion and triangle
inequalities, with no appeal to any external estimate.

Relation to existing toolkit modules: the repository's window tools
(`FareySobolevKit.short_window_sobolev_envelope`,
`WindowCorrectionKit.window_correction_le`,
`PartialSummationKit.windowCount`) are analytic/PTE statements about prime
exponential sums, not a vanishing criterion for an eight-coordinate motif
count on a cubic window, so this criterion is not available elsewhere.

公理审计：仅 [propext, Classical.choice, Quot.sound]；打印命令与逐条结果见
`docs/attribution.d/FarWindowZeroClassKit.md`。
-/

import Mathlib

namespace GoldbachCircleToolkit.FarWindowZeroClass

open Polynomial

/-- **母题集合**（冻结陈述原文，字面量逐字对应）。 -/
abbrev MSet (P : Polynomial ℤ) (M : ℕ) (A : Finset ℕ) : Finset ((Fin 4 → ℕ) × (Fin 4 → ℕ)) :=
  {x11 ∈ {x11 ∈ {x11 ∈ {x11 ∈ (Fintype.piFinset fun (_ : Fin (4 : ℕ)) => A).product (Fintype.piFinset fun (_ : Fin (4 : ℕ)) => A) | ∑ x12 : Fin (4 : ℕ), Polynomial.eval (↑(x11.1 x12) : ℤ) P = ∑ x12 : Fin (4 : ℕ), Polynomial.eval (↑(x11.2 x12) : ℤ) P ∧ ∀ (x12 : Fin (4 : ℕ) × Fin (4 : ℕ)), x11.1 x12.1 ≠ x11.2 x12.2} | ∀ (x12 x13 : Fin (4 : ℕ) × Fin (4 : ℕ)), x12.1 ≠ x12.2 → x13.1 ≠ x13.2 → x11.1 x12.1 + x11.1 x12.2 ≠ x11.2 x13.1 + x11.2 x13.2 ∧ x11.1 x12.1 ^ (2 : ℕ) + x11.1 x12.2 ^ (2 : ℕ) ≠ x11.2 x13.1 ^ (2 : ℕ) + x11.2 x13.2 ^ (2 : ℕ)} | (Finset.image x11.1 Finset.univ ∪ Finset.image x11.2 Finset.univ).card = (8 : ℕ) ∧ ∑ x12 : Fin (4 : ℕ), x11.1 x12 ≠ ∑ x12 : Fin (4 : ℕ), x11.2 x12} | {x12 ∈ Finset.Icc (1 : ℤ) (Int.ofNat M) | Polynomial.eval x12 P = Polynomial.eval (↑(x11.1 (0 : Fin (4 : ℕ))) : ℤ) P + Polynomial.eval (↑(x11.1 (1 : Fin (4 : ℕ))) : ℤ) P + Polynomial.eval (↑(x11.1 (2 : Fin (4 : ℕ))) : ℤ) P}.card = (0 : ℕ)}

/-- 4 元组的 P 值和：Σᵢ P(uᵢ)。 -/
def sval4 (P : Polynomial ℤ) (u : Fin 4 → ℕ) : ℤ :=
  ∑ i : Fin 4, P.eval ((u i : ℕ) : ℤ)

/-- 母题解的提取事实：两半都在 A 中、P 和相等、坐标和不相等。 -/
lemma mem_MSet_facts (P : Polynomial ℤ) (M : ℕ) (A : Finset ℕ)
    {x : (Fin 4 → ℕ) × (Fin 4 → ℕ)} (hx : x ∈ MSet P M A) :
    (∀ i, x.1 i ∈ A) ∧ (∀ i, x.2 i ∈ A) ∧ sval4 P x.1 = sval4 P x.2
      ∧ (∑ i : Fin 4, x.1 i) ≠ (∑ i : Fin 4, x.2 i) := by
  unfold MSet at hx
  simp only [Finset.mem_filter] at hx
  obtain ⟨⟨⟨⟨hbase, hsum, -⟩, -⟩, -, hne⟩, -⟩ := hx
  refine ⟨?_, ?_, hsum, hne⟩
  · intro i
    exact (Fintype.mem_piFinset.mp (Finset.mem_product.mp hbase).1) i
  · intro i
    exact (Fintype.mem_piFinset.mp (Finset.mem_product.mp hbase).2) i

/-- 三次多项式的系数分解：P = αX³ + βX² + γX + ν（α = P.coeff 3 等）。 -/
lemma cubic_decomp (P : Polynomial ℤ) (hdeg : P.natDegree = 3) :
    P = C (P.coeff 3) * X ^ 3 + C (P.coeff 2) * X ^ 2 + C (P.coeff 1) * X + C (P.coeff 0) := by
  conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow P]
  rw [hdeg]
  simp [Finset.sum_range_succ]
  ring

/-- 三次多项式的取值公式：P(t) = αt³ + βt² + γt + ν。 -/
lemma eval_cubic (P : Polynomial ℤ) (hdeg : P.natDegree = 3) (t : ℤ) :
    P.eval t = P.coeff 3 * t ^ 3 + P.coeff 2 * t ^ 2 + P.coeff 1 * t + P.coeff 0 := by
  have hP := cubic_decomp P hdeg
  conv_lhs => rw [hP]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C,
    Polynomial.eval_X]

/-- 三次多项式的导数取值：P'(t) = 3αt² + 2βt + γ（α = P.coeff 3 等）。 -/
lemma derivative_eval_cubic (P : Polynomial ℤ) (hdeg : P.natDegree = 3) (t : ℤ) :
    P.derivative.eval t = 3 * P.coeff 3 * t ^ 2 + 2 * P.coeff 2 * t + P.coeff 1 := by
  have hP := cubic_decomp P hdeg
  conv_lhs => rw [hP]
  simp only [Polynomial.derivative_add, Polynomial.derivative_C_mul, Polynomial.derivative_X_pow,
    Polynomial.derivative_X, Polynomial.derivative_C, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one,
    Polynomial.eval_zero]
  ring

/-- 平移展开（坐标 x = X + u）：P(X+u) − P(X) = P'(X)u + (3αX+β)u² + αu³。 -/
lemma eval_shift (P : Polynomial ℤ) (hdeg : P.natDegree = 3) (Xz u : ℤ) :
    P.eval (Xz + u) = P.eval Xz
      + (3 * P.coeff 3 * Xz ^ 2 + 2 * P.coeff 2 * Xz + P.coeff 1) * u
      + (3 * P.coeff 3 * Xz + P.coeff 2) * u ^ 2 + P.coeff 3 * u ^ 3 := by
  rw [eval_cubic P hdeg (Xz + u), eval_cubic P hdeg Xz]
  ring

/-- 四点求和展开：Σᵢ P(X+wᵢ) 的三次展开（四项逐项相加）。 -/
lemma sum_eval_shift (P : Polynomial ℤ) (hdeg : P.natDegree = 3) (Xz : ℤ) (w : Fin 4 → ℤ) :
    (∑ i, P.eval (Xz + w i)) = 4 * P.eval Xz
      + (3 * P.coeff 3 * Xz ^ 2 + 2 * P.coeff 2 * Xz + P.coeff 1) * (∑ i, w i)
      + (3 * P.coeff 3 * Xz + P.coeff 2) * (∑ i, (w i) ^ 2)
      + P.coeff 3 * (∑ i, (w i) ^ 3) := by
  have hpt : ∀ i, P.eval (Xz + w i) = P.eval Xz
      + (3 * P.coeff 3 * Xz ^ 2 + 2 * P.coeff 2 * Xz + P.coeff 1) * w i
      + (3 * P.coeff 3 * Xz + P.coeff 2) * (w i) ^ 2 + P.coeff 3 * (w i) ^ 3 :=
    fun i => eval_shift P hdeg Xz (w i)
  simp only [hpt, Fin.sum_univ_four]
  ring

/-- **核心数值引理**：若 Δ₁ ≠ 0 且线性关系成立，则 |P'(X)| 有上界。 -/
private lemma core_bound (c3 c2 c1 Xz Lz : ℤ) (_hL0 : 0 ≤ Lz) (u v : Fin 4 → ℤ)
    (hu0 : ∀ i, 0 ≤ u i) (huL : ∀ i, u i ≤ Lz)
    (hv0 : ∀ i, 0 ≤ v i) (hvL : ∀ i, v i ≤ Lz)
    (hd1 : (∑ i, u i) - (∑ i, v i) ≠ 0)
    (hkey : (3 * c3 * Xz ^ 2 + 2 * c2 * Xz + c1) * ((∑ i, u i) - (∑ i, v i))
        + (3 * c3 * Xz + c2) * ((∑ i, (u i) ^ 2) - (∑ i, (v i) ^ 2))
        + c3 * ((∑ i, (u i) ^ 3) - (∑ i, (v i) ^ 3)) = 0) :
    |3 * c3 * Xz ^ 2 + 2 * c2 * Xz + c1|
      ≤ 4 * |3 * c3 * Xz + c2| * Lz ^ 2 + 4 * |c3| * Lz ^ 3 := by
  -- 二次部分的上界：两侧各自 ≤ 4L²
  have hu2le : (∑ i, (u i) ^ 2) ≤ 4 * Lz ^ 2 := by
    calc (∑ i, (u i) ^ 2) ≤ ∑ _i : Fin 4, Lz ^ 2 :=
          Finset.sum_le_sum (fun i _ => pow_le_pow_left₀ (hu0 i) (huL i) 2)
      _ = 4 * Lz ^ 2 := by simp
  have hv2le : (∑ i, (v i) ^ 2) ≤ 4 * Lz ^ 2 := by
    calc (∑ i, (v i) ^ 2) ≤ ∑ _i : Fin 4, Lz ^ 2 :=
          Finset.sum_le_sum (fun i _ => pow_le_pow_left₀ (hv0 i) (hvL i) 2)
      _ = 4 * Lz ^ 2 := by simp
  have hu2nn : 0 ≤ (∑ i, (u i) ^ 2) := Finset.sum_nonneg (fun i _ => pow_nonneg (hu0 i) 2)
  have hv2nn : 0 ≤ (∑ i, (v i) ^ 2) := Finset.sum_nonneg (fun i _ => pow_nonneg (hv0 i) 2)
  have hD2 : |(∑ i, (u i) ^ 2) - (∑ i, (v i) ^ 2)| ≤ 4 * Lz ^ 2 := by
    refine abs_le.mpr ⟨?_, ?_⟩ <;> linarith
  -- 三次部分的上界：两侧各自 ≤ 4L³
  have hu3le : (∑ i, (u i) ^ 3) ≤ 4 * Lz ^ 3 := by
    calc (∑ i, (u i) ^ 3) ≤ ∑ _i : Fin 4, Lz ^ 3 :=
          Finset.sum_le_sum (fun i _ => pow_le_pow_left₀ (hu0 i) (huL i) 3)
      _ = 4 * Lz ^ 3 := by simp
  have hv3le : (∑ i, (v i) ^ 3) ≤ 4 * Lz ^ 3 := by
    calc (∑ i, (v i) ^ 3) ≤ ∑ _i : Fin 4, Lz ^ 3 :=
          Finset.sum_le_sum (fun i _ => pow_le_pow_left₀ (hv0 i) (hvL i) 3)
      _ = 4 * Lz ^ 3 := by simp
  have hu3nn : 0 ≤ (∑ i, (u i) ^ 3) := Finset.sum_nonneg (fun i _ => pow_nonneg (hu0 i) 3)
  have hv3nn : 0 ≤ (∑ i, (v i) ^ 3) := Finset.sum_nonneg (fun i _ => pow_nonneg (hv0 i) 3)
  have hD3 : |(∑ i, (u i) ^ 3) - (∑ i, (v i) ^ 3)| ≤ 4 * Lz ^ 3 := by
    refine abs_le.mpr ⟨?_, ?_⟩ <;> linarith
  -- Δ₁ 是正整数，故 |Δ₁| ≥ 1
  have hD1 : 1 ≤ |(∑ i, u i) - (∑ i, v i)| := Int.one_le_abs hd1
  -- 乘积恒等式：|P'(X)|·|Δ₁| = |(3αX+β)Δ₂ + αΔ₃|
  have hprod : |3 * c3 * Xz ^ 2 + 2 * c2 * Xz + c1| * |(∑ i, u i) - (∑ i, v i)|
      = |(3 * c3 * Xz + c2) * ((∑ i, (u i) ^ 2) - (∑ i, (v i) ^ 2))
          + c3 * ((∑ i, (u i) ^ 3) - (∑ i, (v i) ^ 3))| := by
    rw [← abs_mul]
    have hneg : (3 * c3 * Xz ^ 2 + 2 * c2 * Xz + c1) * ((∑ i, u i) - (∑ i, v i))
        = -((3 * c3 * Xz + c2) * ((∑ i, (u i) ^ 2) - (∑ i, (v i) ^ 2))
            + c3 * ((∑ i, (u i) ^ 3) - (∑ i, (v i) ^ 3))) := by
      linarith [hkey]
    rw [hneg, abs_neg]
  calc |3 * c3 * Xz ^ 2 + 2 * c2 * Xz + c1|
      = |3 * c3 * Xz ^ 2 + 2 * c2 * Xz + c1| * 1 := by ring
    _ ≤ |3 * c3 * Xz ^ 2 + 2 * c2 * Xz + c1| * |(∑ i, u i) - (∑ i, v i)| :=
          mul_le_mul_of_nonneg_left hD1 (abs_nonneg _)
    _ = |(3 * c3 * Xz + c2) * ((∑ i, (u i) ^ 2) - (∑ i, (v i) ^ 2))
          + c3 * ((∑ i, (u i) ^ 3) - (∑ i, (v i) ^ 3))| := hprod
    _ ≤ 4 * |3 * c3 * Xz + c2| * Lz ^ 2 + 4 * |c3| * Lz ^ 3 := by
          have hsum : |(3 * c3 * Xz + c2) * ((∑ i, (u i) ^ 2) - (∑ i, (v i) ^ 2))
              + c3 * ((∑ i, (u i) ^ 3) - (∑ i, (v i) ^ 3))|
              ≤ |(3 * c3 * Xz + c2) * ((∑ i, (u i) ^ 2) - (∑ i, (v i) ^ 2))|
                + |c3 * ((∑ i, (u i) ^ 3) - (∑ i, (v i) ^ 3))| := abs_add_le _ _
          have hmul1 : |(3 * c3 * Xz + c2) * ((∑ i, (u i) ^ 2) - (∑ i, (v i) ^ 2))|
              = |3 * c3 * Xz + c2| * |(∑ i, (u i) ^ 2) - (∑ i, (v i) ^ 2)| := abs_mul _ _
          have hmul2 : |c3 * ((∑ i, (u i) ^ 3) - (∑ i, (v i) ^ 3))|
              = |c3| * |(∑ i, (u i) ^ 3) - (∑ i, (v i) ^ 3)| := abs_mul _ _
          have hb1 := mul_le_mul_of_nonneg_left hD2 (abs_nonneg (3 * c3 * Xz + c2))
          have hb2 := mul_le_mul_of_nonneg_left hD3 (abs_nonneg c3)
          rw [hmul1, hmul2] at hsum
          nlinarith [hsum, hb1, hb2]

/-- **远窗零类**：窗口 [X, X+L] 上导数足够大时，母题集合为空。
`α = P.coeff 3`、`β = P.coeff 2`、`γ = P.coeff 1`，`P'(X) = 3αX² + 2βX + γ`。 -/
theorem mother_zero_of_far_window
    (P : Polynomial ℤ) (hdeg : P.natDegree = 3)
    (X L : ℕ) (A : Finset ℕ)
    (hsub : ∀ a ∈ A, X ≤ a ∧ a ≤ X + L)
    (hcond : 4 * |3 * (P.coeff 3) * (X : ℤ) + (P.coeff 2)| * (L : ℤ) ^ 2
        + 4 * |(P.coeff 3)| * (L : ℤ) ^ 3
        < |3 * (P.coeff 3) * (X : ℤ) ^ 2 + 2 * (P.coeff 2) * (X : ℤ) + (P.coeff 1)|) :
    ∀ M : ℕ, (MSet P M A).card = 0 := by
  intro M
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro x hx
  obtain ⟨hA1, hA2, hsum, hne⟩ := mem_MSet_facts P M A hx
  -- 窗口上与下的整数换算
  have hle : ∀ i, X ≤ x.1 i := fun i => (hsub (x.1 i) (hA1 i)).1
  have hup : ∀ i, ((x.1 i : ℕ) : ℤ) ≤ (X : ℤ) + (L : ℤ) := by
    intro i
    have h' : ((x.1 i : ℕ) : ℤ) ≤ ((X + L : ℕ) : ℤ) := by
      exact_mod_cast (hsub (x.1 i) (hA1 i)).2
    simpa using h'
  have hle2 : ∀ i, X ≤ x.2 i := fun i => (hsub (x.2 i) (hA2 i)).1
  have hup2 : ∀ i, ((x.2 i : ℕ) : ℤ) ≤ (X : ℤ) + (L : ℤ) := by
    intro i
    have h' : ((x.2 i : ℕ) : ℤ) ≤ ((X + L : ℕ) : ℤ) := by
      exact_mod_cast (hsub (x.2 i) (hA2 i)).2
    simpa using h'
  -- 偏移量
  set u : Fin 4 → ℤ := fun i => ((x.1 i : ℕ) : ℤ) - (X : ℤ) with hu
  set v : Fin 4 → ℤ := fun i => ((x.2 i : ℕ) : ℤ) - (X : ℤ) with hv
  have hcoord1 : ∀ i, ((x.1 i : ℕ) : ℤ) = (X : ℤ) + u i := by
    intro i
    simp only [hu]
    ring
  have hcoord2 : ∀ i, ((x.2 i : ℕ) : ℤ) = (X : ℤ) + v i := by
    intro i
    simp only [hv]
    ring
  have hu0 : ∀ i, 0 ≤ u i := by
    intro i
    have h1 : ((X : ℕ) : ℤ) ≤ ((x.1 i : ℕ) : ℤ) := by exact_mod_cast hle i
    simp only [hu]
    linarith
  have huL : ∀ i, u i ≤ (L : ℤ) := by
    intro i
    simp only [hu]
    linarith [hup i]
  have hv0 : ∀ i, 0 ≤ v i := by
    intro i
    have h1 : ((X : ℕ) : ℤ) ≤ ((x.2 i : ℕ) : ℤ) := by exact_mod_cast hle2 i
    simp only [hv]
    linarith
  have hvL : ∀ i, v i ≤ (L : ℤ) := by
    intro i
    simp only [hv]
    linarith [hup2 i]
  -- P 和相等的展开
  have hL1 : (∑ i, P.eval ((x.1 i : ℕ) : ℤ)) = 4 * P.eval (X : ℤ)
      + (3 * P.coeff 3 * (X : ℤ) ^ 2 + 2 * P.coeff 2 * (X : ℤ) + P.coeff 1) * (∑ i, u i)
      + (3 * P.coeff 3 * (X : ℤ) + P.coeff 2) * (∑ i, (u i) ^ 2)
      + P.coeff 3 * (∑ i, (u i) ^ 3) := by
    rw [show (∑ i, P.eval ((x.1 i : ℕ) : ℤ)) = ∑ i, P.eval ((X : ℤ) + u i) from
      Finset.sum_congr rfl (fun i _ => by rw [hcoord1 i])]
    exact sum_eval_shift P hdeg (X : ℤ) u
  have hL2 : (∑ i, P.eval ((x.2 i : ℕ) : ℤ)) = 4 * P.eval (X : ℤ)
      + (3 * P.coeff 3 * (X : ℤ) ^ 2 + 2 * P.coeff 2 * (X : ℤ) + P.coeff 1) * (∑ i, v i)
      + (3 * P.coeff 3 * (X : ℤ) + P.coeff 2) * (∑ i, (v i) ^ 2)
      + P.coeff 3 * (∑ i, (v i) ^ 3) := by
    rw [show (∑ i, P.eval ((x.2 i : ℕ) : ℤ)) = ∑ i, P.eval ((X : ℤ) + v i) from
      Finset.sum_congr rfl (fun i _ => by rw [hcoord2 i])]
    exact sum_eval_shift P hdeg (X : ℤ) v
  -- 母题的线性关系
  have hkey : (3 * P.coeff 3 * (X : ℤ) ^ 2 + 2 * P.coeff 2 * (X : ℤ) + P.coeff 1)
        * ((∑ i, u i) - (∑ i, v i))
      + (3 * P.coeff 3 * (X : ℤ) + P.coeff 2) * ((∑ i, (u i) ^ 2) - (∑ i, (v i) ^ 2))
      + P.coeff 3 * ((∑ i, (u i) ^ 3) - (∑ i, (v i) ^ 3)) = 0 := by
    have h0 : (∑ i, P.eval ((x.1 i : ℕ) : ℤ)) = ∑ i, P.eval ((x.2 i : ℕ) : ℤ) := hsum
    rw [hL1, hL2] at h0
    linarith
  -- Δ₁ ≠ 0：坐标和不相等
  have hd1 : (∑ i, u i) - (∑ i, v i) ≠ 0 := by
    intro hzero
    have hz : (∑ i, u i) = (∑ i, v i) := by linarith
    have h1 : ((∑ i : Fin 4, x.1 i : ℕ) : ℤ) = 4 * (X : ℤ) + (∑ i, u i) := by
      push_cast
      rw [show (∑ i : Fin 4, ((x.1 i : ℕ) : ℤ)) = ∑ i, ((X : ℤ) + u i) from
        Finset.sum_congr rfl (fun i _ => hcoord1 i)]
      simp only [Fin.sum_univ_four]
      ring
    have h2 : ((∑ i : Fin 4, x.2 i : ℕ) : ℤ) = 4 * (X : ℤ) + (∑ i, v i) := by
      push_cast
      rw [show (∑ i : Fin 4, ((x.2 i : ℕ) : ℤ)) = ∑ i, ((X : ℤ) + v i) from
        Finset.sum_congr rfl (fun i _ => hcoord2 i)]
      simp only [Fin.sum_univ_four]
      ring
    refine hne ?_
    have hcast : ((∑ i : Fin 4, x.1 i : ℕ) : ℤ) = ((∑ i : Fin 4, x.2 i : ℕ) : ℤ) := by
      rw [h1, h2, hz]
    exact_mod_cast hcast
  -- 数值引理与矛盾
  have hcore := core_bound (P.coeff 3) (P.coeff 2) (P.coeff 1) (X : ℤ) (L : ℤ)
    (Int.natCast_nonneg L) u v hu0 huL hv0 hvL hd1 hkey
  linarith [hcond, hcore]

/-- **远窗零类（P'(X) 形式）**：假设里的 `P'(X)` 直接写成导数在 X 处的取值，
其余与 `mother_zero_of_far_window` 完全相同。 -/
theorem mother_zero_of_far_window_deriv
    (P : Polynomial ℤ) (hdeg : P.natDegree = 3)
    (X L : ℕ) (A : Finset ℕ)
    (hsub : ∀ a ∈ A, X ≤ a ∧ a ≤ X + L)
    (hcond : 4 * |3 * (P.coeff 3) * (X : ℤ) + (P.coeff 2)| * (L : ℤ) ^ 2
        + 4 * |(P.coeff 3)| * (L : ℤ) ^ 3
        < |P.derivative.eval (X : ℤ)|) :
    ∀ M : ℕ, (MSet P M A).card = 0 := by
  have h2 : 4 * |3 * (P.coeff 3) * (X : ℤ) + (P.coeff 2)| * (L : ℤ) ^ 2
      + 4 * |(P.coeff 3)| * (L : ℤ) ^ 3
      < |3 * (P.coeff 3) * (X : ℤ) ^ 2 + 2 * (P.coeff 2) * (X : ℤ) + (P.coeff 1)| := by
    rw [← derivative_eval_cubic P hdeg (X : ℤ)]
    exact hcond
  exact mother_zero_of_far_window P hdeg X L A hsub h2


end GoldbachCircleToolkit.FarWindowZeroClass
