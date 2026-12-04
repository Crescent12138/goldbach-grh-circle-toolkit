/-
Copyright (c) 2026 ElixirTradingSystem. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Cubic-layer divisor engine for the cubic case of the difference-weight (CDW)
problem: fibre counting on the layers of an integral cubic curve.

The "CDW" here is Adam Cushman, Ciprian Demeter and Shukun Wu, `Near optimal
three-fold additive energy bound for points on convex curves`, arXiv:2608.12316
[math.CA] (v3, 24 Aug 2026); this module is a from-scratch engine built for the
strictly cubic case of the same two-condition counting problem, not a copy of
that paper (see `docs/attribution.d/CubicLayerDivisorKit.md` for the full source
and the exact relation). The related upstream issue
`CGandGameEngineLearner/goldbach-proofs#7953` is NOT closed or solved here.

For an integral cubic `P(X) = a*X^3 + b*X^2 + g*X + n` and a triple
`(x, y, z)` on a fixed layer (`sum x = S`, `sum P(x) = t`), the substitution
`u = a + b`, `w = a - b` turns the layer condition into the exact identity

  `(3a*u + 2b) * (u^2 - w^2) = 4 * (P(u) + n + P(S - u) - t)`,

so the integer `z := 3a*u + 2b` divides the layer constant `G(0)`, which does
not depend on the individual coordinates (`z_dvd_G0`). This module converts
that single divisibility into sharp fibre-counting bounds:

- `fiber_z_le_two`: at most two `(u, w)` per layer and per `z`;
- `fiber_nonzero_part_le_4tau`: at most `4 * tau(|G(0)|)` triples with `z != 0`;
- `fiber_card_le_3n` and `fiber_E_part_le_n`: the `G(0) = 0` and `z = 0`
  degeneracies contribute at most `3 |A|` and `|A|` respectively;
- `G0zero_tuples_le` and `E_card_le`: at most `3 |A|^2` degenerate layers;
- `tau_bound_pointwise` and `fiber_nonzero_bound_pointwise`: the pointwise
  `M^eps` form obtained from `divisor_card_rpow`.

The engine is reusable on its own: any layer or fibre count for an integral
cubic curve can consume these bounds without the energy conclusion.

Provenance: written from scratch by the contributor handle `ElixirTradingSystem`
as part of an independent elementary proof of the cubic case of the CDW
theorem. The classical divisor bound `tau n <= C * n^eps` is deliberately NOT
re-proved here: the module imports the repository's own
`ArithmeticDivisorConstantsKit.divisor_card_le_rpow` and only re-states it as
`divisor_card_rpow` in the argument order used below. `eval_natAbs_le`
(monomial growth of an integral cubic on `[1, M]`) is proved here because it is
polynomial-specific.

Relation to existing toolkit modules: this is the polynomial-specific
counterpart of `QuadraticStructuralDecompKit.heavy_divisor_fiber_peeling`
(which peels heavy divisor fibres of an arbitrary set, not the fixed layer
constant `G(0)` of a cubic curve), and it depends on
`ArithmeticDivisorConstantsKit` for the divisor bound instead of duplicating it.
Likewise the short generic name `collisionCount` is NOT redefined here: the
repository already declares it verbatim in `PolynomialMomentBarrierKit` (same
namespace root `GoldbachCircleToolkit`), so this module imports that module and
reuses the definition, contributing only the first-coordinate fibre expansion
`collisionCount_eq_sum`.
The cubic layer identity and the fibre bounds below are not available elsewhere
in the repository.

公理审计：仅 [propext, Classical.choice, Quot.sound]；打印命令与逐条结果见
`docs/attribution.d/CubicLayerDivisorKit.md`。
-/

import Mathlib
import GoldbachCircleToolkit.ArithmeticDivisorConstantsKit
import GoldbachCircleToolkit.PolynomialMomentBarrierKit

/- ============================================================
   第 0 部分：除数函数 τ(n) ≤ C·n^ε（复用仓内 ArithmeticDivisorConstantsKit）
   ============================================================ -/

open Finset

namespace GoldbachCircleToolkit.CubicLayerDivisor

/-- `tau n <= C * n^eps` with an explicit constant. This is the repository's
`ArithmeticDivisorConstantsKit.divisor_card_le_rpow` re-stated in the argument
order used by the layer engine below; it is not re-proved here. -/
theorem divisor_card_rpow (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → ((Nat.divisors n).card : ℝ) ≤ C * (n : ℝ) ^ ε :=
  divisor_card_le_rpow hε

/- ============================================================
   第 1 部分：三次多项式的基本引理
   ============================================================ -/

open Polynomial

/-- 三次多项式由四个系数决定。 -/
lemma eq_cubic_of_natDegree_eq_three {p : ℤ[X]} (hp : p.natDegree = 3) :
    p = C (p.coeff 3) * X ^ 3 + C (p.coeff 2) * X ^ 2 + C (p.coeff 1) * X + C (p.coeff 0) := by
  conv_lhs => rw [p.as_sum_range_C_mul_X_pow, hp]
  simp [Finset.sum_range_succ]
  abel

/-- 三次多项式在整数点的取值展开。 -/
lemma eval_cubic {p : ℤ[X]} (hp : p.natDegree = 3) (x : ℤ) :
    p.eval x = p.coeff 3 * x ^ 3 + p.coeff 2 * x ^ 2 + p.coeff 1 * x + p.coeff 0 := by
  conv_lhs => rw [eq_cubic_of_natDegree_eq_three hp]
  simp

/-- 次数至多 2 的非零整系数多项式的整数根至多 2 个。 -/
lemma card_roots_le_two {Q : ℤ[X]} (hQ : Q ≠ 0) (hdeg : Q.natDegree ≤ 2)
    (s : Finset ℤ) (hs : ∀ x ∈ s, Q.eval x = 0) : s.card ≤ 2 := by
  have hsub : s ⊆ Q.roots.toFinset := by
    intro x hx
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hQ]
    exact Polynomial.IsRoot.def.mpr (hs x hx)
  calc s.card ≤ Q.roots.toFinset.card := Finset.card_le_card hsub
    _ ≤ Q.roots.card := Multiset.toFinset_card_le Q.roots
    _ ≤ Q.natDegree := Polynomial.card_roots' Q
    _ ≤ 2 := hdeg

/-- 前四个系数的绝对值之和。 -/
def coefSum (P : ℤ[X]) : ℕ :=
  (P.coeff 0).natAbs + (P.coeff 1).natAbs + (P.coeff 2).natAbs + (P.coeff 3).natAbs

/-- 值界：`1 ≤ x ≤ M` 时 `|P(x)| ≤ coefSum P · M³`。 -/
lemma eval_natAbs_le {P : ℤ[X]} (hdegP : P.natDegree = 3) {M : ℕ} (hM : 1 ≤ M) {x : ℕ}
    (hx : x ≤ M) : (P.eval (x : ℤ)).natAbs ≤ coefSum P * M ^ 3 := by
  have hM3 : M ≤ M ^ 3 := by
    have h := pow_le_pow_right₀ (a := M) hM (by norm_num : 1 ≤ 3)
    simpa using h
  have hx3 : x ^ 3 ≤ M ^ 3 := Nat.pow_le_pow_left hx 3
  have hx2 : x ^ 2 ≤ M ^ 3 := (Nat.pow_le_pow_left hx 2).trans (by
    have h := pow_le_pow_right₀ (a := M) hM (by norm_num : 2 ≤ 3)
    simpa using h)
  have hx1 : x ≤ M ^ 3 := hx.trans hM3
  have hx0 : 1 ≤ M ^ 3 := Nat.one_le_pow 3 M (by omega)
  have t3 : (P.coeff 3 * (x : ℤ) ^ 3).natAbs = (P.coeff 3).natAbs * x ^ 3 := by
    rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
  have t2 : (P.coeff 2 * (x : ℤ) ^ 2).natAbs = (P.coeff 2).natAbs * x ^ 2 := by
    rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
  have t1 : (P.coeff 1 * (x : ℤ)).natAbs = (P.coeff 1).natAbs * x := by
    rw [Int.natAbs_mul, Int.natAbs_natCast]
  have hsum : (P.coeff 3 * (x : ℤ) ^ 3 + P.coeff 2 * (x : ℤ) ^ 2 + P.coeff 1 * (x : ℤ)
        + P.coeff 0).natAbs
      ≤ (P.coeff 3).natAbs * x ^ 3 + (P.coeff 2).natAbs * x ^ 2 + (P.coeff 1).natAbs * x
        + (P.coeff 0).natAbs := by
    have a1 := Int.natAbs_add_le
      (P.coeff 3 * (x : ℤ) ^ 3 + P.coeff 2 * (x : ℤ) ^ 2 + P.coeff 1 * (x : ℤ)) (P.coeff 0)
    have a2 := Int.natAbs_add_le
      (P.coeff 3 * (x : ℤ) ^ 3 + P.coeff 2 * (x : ℤ) ^ 2) (P.coeff 1 * (x : ℤ))
    have a3 := Int.natAbs_add_le (P.coeff 3 * (x : ℤ) ^ 3) (P.coeff 2 * (x : ℤ) ^ 2)
    rw [t3, t2] at a3
    rw [t1] at a2
    omega
  have hstep : (P.coeff 3).natAbs * x ^ 3 + (P.coeff 2).natAbs * x ^ 2 + (P.coeff 1).natAbs * x
        + (P.coeff 0).natAbs
      ≤ (P.coeff 3).natAbs * M ^ 3 + (P.coeff 2).natAbs * M ^ 3 + (P.coeff 1).natAbs * M ^ 3
        + (P.coeff 0).natAbs * M ^ 3 := by
    have s3 : (P.coeff 3).natAbs * x ^ 3 ≤ (P.coeff 3).natAbs * M ^ 3 := Nat.mul_le_mul_left _ hx3
    have s2 : (P.coeff 2).natAbs * x ^ 2 ≤ (P.coeff 2).natAbs * M ^ 3 := Nat.mul_le_mul_left _ hx2
    have s1 : (P.coeff 1).natAbs * x ≤ (P.coeff 1).natAbs * M ^ 3 := Nat.mul_le_mul_left _ hx1
    have s0 : (P.coeff 0).natAbs ≤ (P.coeff 0).natAbs * M ^ 3 := by
      calc (P.coeff 0).natAbs = (P.coeff 0).natAbs * 1 := (Nat.mul_one _).symm
        _ ≤ (P.coeff 0).natAbs * M ^ 3 := Nat.mul_le_mul_left _ hx0
    omega
  rw [eval_cubic hdegP]
  calc (P.coeff 3 * (x : ℤ) ^ 3 + P.coeff 2 * (x : ℤ) ^ 2 + P.coeff 1 * (x : ℤ)
        + P.coeff 0).natAbs
      ≤ (P.coeff 3).natAbs * x ^ 3 + (P.coeff 2).natAbs * x ^ 2 + (P.coeff 1).natAbs * x
        + (P.coeff 0).natAbs := hsum
    _ ≤ (P.coeff 3).natAbs * M ^ 3 + (P.coeff 2).natAbs * M ^ 3 + (P.coeff 1).natAbs * M ^ 3
        + (P.coeff 0).natAbs * M ^ 3 := hstep
    _ = coefSum P * M ^ 3 := by
        simp only [coefSum]
        ring

/- ============================================================
   第 2 部分：碰撞计数（复用仓内 PolynomialMomentBarrierKit）
   ============================================================ -/

/- `collisionCount` 不是本模块的新定义：仓内 `PolynomialMomentBarrierKit`
（命名空间 `GoldbachCircleToolkit`）已给出有序碰撞对计数的同一份定义，
本模块只 `import` 并直接复用（本命名空间 `GoldbachCircleToolkit.CubicLayerDivisor`
嵌套于 `GoldbachCircleToolkit`，无需桥接）。下面给出的是本模块自己的
按第一坐标纤维的展开式。 -/

/-- 碰撞计数按纤维展开：`#{(x,y) : F x = F y} = Σ_x #{y : F y = F x}`。 -/
lemma collisionCount_eq_sum {α β : Type*} [DecidableEq α] [DecidableEq β]
    (S : Finset α) (F : α → β) :
    collisionCount S F = ∑ x ∈ S, (S.filter (fun y => F y = F x)).card := by
  classical
  unfold collisionCount
  have hfib : ((S ×ˢ S).filter (fun z => F z.1 = F z.2)).card
      = ∑ x ∈ S, (((S ×ˢ S).filter (fun z => F z.1 = F z.2)).filter (fun z => z.1 = x)).card := by
    refine Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := S) ?_
    intro z hz
    exact (Finset.mem_product.mp (Finset.mem_filter.mp hz).1).1
  rw [hfib]
  refine Finset.sum_congr rfl ?_
  intro x hx
  refine Finset.card_bij (fun z hz => z.2) ?_ ?_ ?_
  · intro z hz
    rw [Finset.mem_filter] at hz ⊢
    rcases hz with ⟨hz1, hz2⟩
    rw [Finset.mem_filter] at hz1
    rcases hz1 with ⟨hzP, hzF⟩
    rw [Finset.mem_product] at hzP
    rcases hzP with ⟨hzxS, hzyS⟩
    refine ⟨hzyS, ?_⟩
    exact hzF.symm.trans (congrArg F hz2)
  · intro z hz z' hz'
    rw [Finset.mem_filter] at hz hz'
    rcases hz with ⟨hz1, hz2⟩
    rcases hz' with ⟨hz'1, hz'2⟩
    intro hzz
    exact Prod.ext (hz2.trans hz'2.symm) hzz
  · intro y hy
    rw [Finset.mem_filter] at hy
    rcases hy with ⟨hyS, hyF⟩
    refine ⟨(x, y), ?_, rfl⟩
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx, hyS⟩, hyF.symm⟩, rfl⟩

/- ============================================================
   第 3 部分：层结构、层恒等式与整除
   ============================================================ -/

namespace J3CDW

/-- 三元组的坐标和。 -/
def tripSum (x : ℕ × ℕ × ℕ) : ℕ := x.1 + x.2.1 + x.2.2

/-- 三元组的 P 值和。 -/
def tripPSum (P : Polynomial ℤ) (x : ℕ × ℕ × ℕ) : ℤ :=
  P.eval (x.1 : ℤ) + P.eval (x.2.1 : ℤ) + P.eval (x.2.2 : ℤ)

/-- 层标签 σ(x) = (Σx, ΣP(x))。 -/
def sigma (P : Polynomial ℤ) (x : ℕ × ℕ × ℕ) : ℤ × ℤ :=
  ((tripSum x : ℤ), tripPSum P x)

/-- 三元组集合 A³。 -/
def T (A : Finset ℕ) : Finset (ℕ × ℕ × ℕ) := A ×ˢ A ×ˢ A

/-- 层纤维。 -/
def Fiber (P : Polynomial ℤ) (A : Finset ℕ) (σ₀ : ℤ × ℤ) : Finset (ℕ × ℕ × ℕ) :=
  (T A).filter (fun x => sigma P x = σ₀)

/-- u = a+b。 -/
def uval (x : ℕ × ℕ × ℕ) : ℤ := (x.1 : ℤ) + (x.2.1 : ℤ)

/-- w = a−b。 -/
def wval (x : ℕ × ℕ × ℕ) : ℤ := (x.1 : ℤ) - (x.2.1 : ℤ)

/-- z = 3α(a+b)+2β。 -/
def zval (P : Polynomial ℤ) (x : ℕ × ℕ × ℕ) : ℤ :=
  3 * P.coeff 3 * ((x.1 : ℤ) + (x.2.1 : ℤ)) + 2 * P.coeff 2

/-- G(0)（整除目标）。 -/
def G0val (P : Polynomial ℤ) (S t : ℤ) : ℤ :=
  16 * (P.coeff 2) ^ 3 + 4 * (3 * P.coeff 3 * S + 2 * P.coeff 2) ^ 3
    + 12 * P.coeff 2 * (3 * P.coeff 3 * S + 2 * P.coeff 2) ^ 2
    + 108 * (P.coeff 3) ^ 2 * P.coeff 1 * S
    + 324 * (P.coeff 3) ^ 2 * P.coeff 0
    - 108 * (P.coeff 3) ^ 2 * t

/-- 例外集 E = {x : z(x) = 0}。 -/
def E (P : Polynomial ℤ) (A : Finset ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (T A).filter (fun x => zval P x = 0)

/-- 三次多项式的首系数非零。 -/
lemma coeff_three_ne_zero (P : ℤ[X]) (hdeg : P.natDegree = 3) : P.coeff 3 ≠ 0 := by
  have hP : P ≠ 0 := by
    intro h
    rw [h] at hdeg
    simp at hdeg
  rw [← hdeg, Polynomial.coeff_natDegree]
  exact Polynomial.leadingCoeff_ne_zero.mpr hP

/-- 层恒等式 (I₁)：层内三元组满足 (3αu+2β)(u²−w²) = 4(P(u)+ν+P(S−u)−t)。 -/
lemma layer_identity (P : ℤ[X]) (hdeg : P.natDegree = 3) {S t a b c : ℤ}
    (hS : a + b + c = S) (ht : t = P.eval a + P.eval b + P.eval c) :
    (3 * P.coeff 3 * (a + b) + 2 * P.coeff 2) * ((a + b) ^ 2 - (a - b) ^ 2)
      = 4 * (P.eval (a + b) + P.coeff 0 + P.eval (S - a - b) - t) := by
  rw [eval_cubic hdeg a, eval_cubic hdeg b, eval_cubic hdeg c] at ht
  rw [eval_cubic hdeg (a + b), eval_cubic hdeg (S - a - b)]
  subst S
  rw [ht]
  ring

/-- (I₂) 与 z | G(0)：αβγν 显式版。给定 z·(u²−w²) = 4(Q(u)+P(S−u)−t)，有 z | G(0)。 -/
lemma z_dvd_G0_coeff (α β γ ν S t u w : ℤ)
    (hI₁ : (3 * α * u + 2 * β) * (u ^ 2 - w ^ 2)
      = 4 * (α * u ^ 3 + β * u ^ 2 + γ * u + ν + ν
        + (α * (S - u) ^ 3 + β * (S - u) ^ 2 + γ * (S - u) + ν) - t)) :
    (3 * α * u + 2 * β) ∣
      16 * β ^ 3 + 4 * (3 * α * S + 2 * β) ^ 3 + 12 * β * (3 * α * S + 2 * β) ^ 2
        + 108 * α ^ 2 * γ * S + 324 * α ^ 2 * ν - 108 * α ^ 2 * t := by
  refine ⟨3 * ((3 * α * u + 2 * β) - 2 * β - 3 * α * w) * ((3 * α * u + 2 * β) - 2 * β + 3 * α * w)
      - (12 * (3 * α * S + 2 * β) * (3 * α * u + 2 * β)
        - 12 * (3 * α * S + 2 * β) ^ 2 - 24 * β * (3 * α * S + 2 * β)), ?_⟩
  have hGz : 4 * ((3 * α * u + 2 * β) - 2 * β) ^ 3 + 12 * β * ((3 * α * u + 2 * β) - 2 * β) ^ 2
        + 36 * α * γ * ((3 * α * u + 2 * β) - 2 * β) + 216 * α ^ 2 * ν
        + 4 * ((3 * α * S + 2 * β) - (3 * α * u + 2 * β)) ^ 3
        + 12 * β * ((3 * α * S + 2 * β) - (3 * α * u + 2 * β)) ^ 2
        + 36 * α * γ * ((3 * α * S + 2 * β) - (3 * α * u + 2 * β)) + 108 * α ^ 2 * ν
        - 108 * α ^ 2 * t
      = 3 * (3 * α * u + 2 * β) * ((3 * α * u + 2 * β) - 2 * β - 3 * α * w)
          * ((3 * α * u + 2 * β) - 2 * β + 3 * α * w) := by
    calc
      4 * ((3 * α * u + 2 * β) - 2 * β) ^ 3 + 12 * β * ((3 * α * u + 2 * β) - 2 * β) ^ 2
          + 36 * α * γ * ((3 * α * u + 2 * β) - 2 * β) + 216 * α ^ 2 * ν
          + 4 * ((3 * α * S + 2 * β) - (3 * α * u + 2 * β)) ^ 3
          + 12 * β * ((3 * α * S + 2 * β) - (3 * α * u + 2 * β)) ^ 2
          + 36 * α * γ * ((3 * α * S + 2 * β) - (3 * α * u + 2 * β)) + 108 * α ^ 2 * ν
          - 108 * α ^ 2 * t
        = 4 * (3 * α * u) ^ 3 + 12 * β * (3 * α * u) ^ 2 + 36 * α * γ * (3 * α * u) + 216 * α ^ 2 * ν
          + 4 * (3 * α * (S - u)) ^ 3 + 12 * β * (3 * α * (S - u)) ^ 2
          + 36 * α * γ * (3 * α * (S - u)) + 108 * α ^ 2 * ν
          - 108 * α ^ 2 * (α * u ^ 3 + β * u ^ 2 + γ * u + ν + ν
              + (α * (S - u) ^ 3 + β * (S - u) ^ 2 + γ * (S - u) + ν))
          + 27 * α ^ 2 * (4 * (α * u ^ 3 + β * u ^ 2 + γ * u + ν + ν
              + (α * (S - u) ^ 3 + β * (S - u) ^ 2 + γ * (S - u) + ν) - t)) := by
            ring
      _ = 4 * (3 * α * u) ^ 3 + 12 * β * (3 * α * u) ^ 2 + 36 * α * γ * (3 * α * u) + 216 * α ^ 2 * ν
          + 4 * (3 * α * (S - u)) ^ 3 + 12 * β * (3 * α * (S - u)) ^ 2
          + 36 * α * γ * (3 * α * (S - u)) + 108 * α ^ 2 * ν
          - 108 * α ^ 2 * (α * u ^ 3 + β * u ^ 2 + γ * u + ν + ν
              + (α * (S - u) ^ 3 + β * (S - u) ^ 2 + γ * (S - u) + ν))
          + 27 * α ^ 2 * ((3 * α * u + 2 * β) * (u ^ 2 - w ^ 2)) := by
            rw [← hI₁]
      _ = 3 * (3 * α * u + 2 * β) * ((3 * α * u + 2 * β) - 2 * β - 3 * α * w)
          * ((3 * α * u + 2 * β) - 2 * β + 3 * α * w) := by
            ring
  have hG0 : 16 * β ^ 3 + 4 * (3 * α * S + 2 * β) ^ 3 + 12 * β * (3 * α * S + 2 * β) ^ 2
        + 108 * α ^ 2 * γ * S + 324 * α ^ 2 * ν - 108 * α ^ 2 * t
      = 4 * ((3 * α * u + 2 * β) - 2 * β) ^ 3 + 12 * β * ((3 * α * u + 2 * β) - 2 * β) ^ 2
        + 36 * α * γ * ((3 * α * u + 2 * β) - 2 * β) + 216 * α ^ 2 * ν
        + 4 * ((3 * α * S + 2 * β) - (3 * α * u + 2 * β)) ^ 3
        + 12 * β * ((3 * α * S + 2 * β) - (3 * α * u + 2 * β)) ^ 2
        + 36 * α * γ * ((3 * α * S + 2 * β) - (3 * α * u + 2 * β)) + 108 * α ^ 2 * ν
        - 108 * α ^ 2 * t
        - (3 * α * u + 2 * β) * (12 * (3 * α * S + 2 * β) * (3 * α * u + 2 * β)
            - 12 * (3 * α * S + 2 * β) ^ 2 - 24 * β * (3 * α * S + 2 * β)) := by
    ring
  rw [hG0, hGz]
  ring

/-- z | G(0)：P 版本。 -/
lemma z_dvd_G0 (P : ℤ[X]) (hdeg : P.natDegree = 3) {S t u w : ℤ}
    (hI₁ : (3 * P.coeff 3 * u + 2 * P.coeff 2) * (u ^ 2 - w ^ 2)
      = 4 * (P.eval u + P.coeff 0 + P.eval (S - u) - t)) :
    (3 * P.coeff 3 * u + 2 * P.coeff 2) ∣ G0val P S t := by
  have hI₁' : (3 * P.coeff 3 * u + 2 * P.coeff 2) * (u ^ 2 - w ^ 2)
      = 4 * (P.coeff 3 * u ^ 3 + P.coeff 2 * u ^ 2 + P.coeff 1 * u + P.coeff 0 + P.coeff 0
        + (P.coeff 3 * (S - u) ^ 3 + P.coeff 2 * (S - u) ^ 2 + P.coeff 1 * (S - u) + P.coeff 0) - t) := by
    rw [eval_cubic hdeg u, eval_cubic hdeg (S - u)] at hI₁
    exact hI₁
  have hd := z_dvd_G0_coeff (P.coeff 3) (P.coeff 2) (P.coeff 1) (P.coeff 0) S t u w hI₁'
  simpa [G0val] using hd

/-- 层内元素的层恒等式（u,w 形式）。 -/
lemma layer_identity_of_fiber (P : ℤ[X]) (hdeg : P.natDegree = 3) (A : Finset ℕ)
    {S t : ℤ} {x : ℕ × ℕ × ℕ} (hx : x ∈ Fiber P A (S, t)) :
    zval P x * ((uval x) ^ 2 - (wval x) ^ 2)
      = 4 * (P.eval (uval x) + P.coeff 0 + P.eval (S - uval x) - t) := by
  have hxσ : sigma P x = (S, t) := (Finset.mem_filter.mp hx).2
  have hS : (x.1 : ℤ) + (x.2.1 : ℤ) + (x.2.2 : ℤ) = S := by
    have h := congrArg Prod.fst hxσ
    simpa [sigma, tripSum] using h
  have ht : t = tripPSum P x := by
    have h := congrArg Prod.snd hxσ
    simpa [sigma] using h.symm
  have hli := layer_identity P hdeg hS (by simpa [tripPSum] using ht)
  have hc' : S - (x.1 : ℤ) - (x.2.1 : ℤ) = (x.2.2 : ℤ) := by nlinarith [hS]
  rw [hc'] at hli
  have hc : S - uval x = (x.2.2 : ℤ) := by
    rw [uval]
    nlinarith [hS]
  rw [hc]
  simpa [zval, uval, wval] using hli

/-- u ↦ 3αu+2β 单射（α ≠ 0）。 -/
lemma uval_eq_of_zval_eq (P : ℤ[X]) (hdeg : P.natDegree = 3) {x y : ℕ × ℕ × ℕ}
    (hz : zval P x = zval P y) : uval x = uval y := by
  have hα : P.coeff 3 ≠ 0 := coeff_three_ne_zero P hdeg
  have h3α : (3 : ℤ) * P.coeff 3 ≠ 0 := mul_ne_zero (by norm_num) hα
  have hmain : (3 : ℤ) * P.coeff 3 * (uval x - uval y) = 0 := by
    have hz' : 3 * P.coeff 3 * uval x + 2 * P.coeff 2 = 3 * P.coeff 3 * uval y + 2 * P.coeff 2 := by
      simpa [zval, uval] using hz
    nlinarith
  have hsub : uval x - uval y = 0 :=
    (mul_eq_zero.mp hmain).resolve_left h3α
  nlinarith

/-- 同层同 z（且 z ≠ 0）⟹ w² 相等。 -/
lemma w_sq_eq_of_same_layer (P : ℤ[X]) (hdeg : P.natDegree = 3) (A : Finset ℕ)
    {S t : ℤ} {x y : ℕ × ℕ × ℕ} (hx : x ∈ Fiber P A (S, t)) (hy : y ∈ Fiber P A (S, t))
    (hz : zval P x = zval P y) (hzn : zval P x ≠ 0) :
    (wval x) ^ 2 = (wval y) ^ 2 := by
  have hIx := layer_identity_of_fiber P hdeg A hx
  have hIy := layer_identity_of_fiber P hdeg A hy
  have hu : uval x = uval y := uval_eq_of_zval_eq P hdeg hz
  have hIy' : zval P x * ((uval x) ^ 2 - (wval y) ^ 2)
      = 4 * (P.eval (uval x) + P.coeff 0 + P.eval (S - uval x) - t) := by
    rw [← hu, ← hz] at hIy
    exact hIy
  have hzero : zval P x * ((wval y) ^ 2 - (wval x) ^ 2) = 0 := by
    nlinarith [hIx, hIy']
  have hsub : (wval y) ^ 2 - (wval x) ^ 2 = 0 :=
    (mul_eq_zero.mp hzero).resolve_left hzn
  nlinarith

/-- 同层且 u、w 相同 ⟹ 三元组相同。 -/
lemma eq_of_same_u_w {x y : ℕ × ℕ × ℕ} {S t : ℤ} {P : ℤ[X]} (A : Finset ℕ)
    (hx : x ∈ Fiber P A (S, t)) (hy : y ∈ Fiber P A (S, t))
    (hu : uval x = uval y) (hw : wval x = wval y) : x = y := by
  have hSx : (x.1 : ℤ) + (x.2.1 : ℤ) + (x.2.2 : ℤ) = S := by
    have h := congrArg Prod.fst (Finset.mem_filter.mp hx).2
    simpa [sigma, tripSum] using h
  have hSy : (y.1 : ℤ) + (y.2.1 : ℤ) + (y.2.2 : ℤ) = S := by
    have h := congrArg Prod.fst (Finset.mem_filter.mp hy).2
    simpa [sigma, tripSum] using h
  have ha : x.1 = y.1 := by
    have h1 : (2 : ℤ) * (x.1 : ℤ) = (2 : ℤ) * (y.1 : ℤ) := by
      have hu' : (x.1 : ℤ) + (x.2.1 : ℤ) = (y.1 : ℤ) + (y.2.1 : ℤ) := by simpa [uval] using hu
      have hw' : (x.1 : ℤ) - (x.2.1 : ℤ) = (y.1 : ℤ) - (y.2.1 : ℤ) := by simpa [wval] using hw
      nlinarith
    exact_mod_cast mul_left_cancel₀ (by norm_num : (2 : ℤ) ≠ 0) h1
  have hb : x.2.1 = y.2.1 := by
    have hu' : (x.1 : ℤ) + (x.2.1 : ℤ) = (y.1 : ℤ) + (y.2.1 : ℤ) := by simpa [uval] using hu
    have ha' : (x.1 : ℤ) = (y.1 : ℤ) := by exact_mod_cast ha
    have hz : (x.2.1 : ℤ) = (y.2.1 : ℤ) := by nlinarith
    exact_mod_cast hz
  have hc : x.2.2 = y.2.2 := by
    have ha' : (x.1 : ℤ) = (y.1 : ℤ) := by exact_mod_cast ha
    have hb' : (x.2.1 : ℤ) = (y.2.1 : ℤ) := by exact_mod_cast hb
    have hz : (x.2.2 : ℤ) = (y.2.2 : ℤ) := by nlinarith
    exact_mod_cast hz
  exact Prod.ext ha (Prod.ext hb hc)

/-- 同层且 u 相同、w 反号 ⟹ x = (b,a,c)。 -/
lemma eq_swap_of_same_u_neg_w {x y : ℕ × ℕ × ℕ} {S t : ℤ} {P : ℤ[X]} (A : Finset ℕ)
    (hx : x ∈ Fiber P A (S, t)) (hy : y ∈ Fiber P A (S, t))
    (hu : uval x = uval y) (hw : wval x = - wval y) :
    x = (y.2.1, y.1, y.2.2) := by
  have hSx : (x.1 : ℤ) + (x.2.1 : ℤ) + (x.2.2 : ℤ) = S := by
    have h := congrArg Prod.fst (Finset.mem_filter.mp hx).2
    simpa [sigma, tripSum] using h
  have hSy : (y.1 : ℤ) + (y.2.1 : ℤ) + (y.2.2 : ℤ) = S := by
    have h := congrArg Prod.fst (Finset.mem_filter.mp hy).2
    simpa [sigma, tripSum] using h
  have ha : x.1 = y.2.1 := by
    have h1 : (2 : ℤ) * (x.1 : ℤ) = (2 : ℤ) * (y.2.1 : ℤ) := by
      have hu' : (x.1 : ℤ) + (x.2.1 : ℤ) = (y.1 : ℤ) + (y.2.1 : ℤ) := by simpa [uval] using hu
      have hw' : (x.1 : ℤ) - (x.2.1 : ℤ) = -((y.1 : ℤ) - (y.2.1 : ℤ)) := by simpa [wval] using hw
      nlinarith
    exact_mod_cast mul_left_cancel₀ (by norm_num : (2 : ℤ) ≠ 0) h1
  have hb : x.2.1 = y.1 := by
    have hu' : (x.1 : ℤ) + (x.2.1 : ℤ) = (y.1 : ℤ) + (y.2.1 : ℤ) := by simpa [uval] using hu
    have ha' : (x.1 : ℤ) = (y.2.1 : ℤ) := by exact_mod_cast ha
    have hz : (x.2.1 : ℤ) = (y.1 : ℤ) := by nlinarith
    exact_mod_cast hz
  have hc : x.2.2 = y.2.2 := by
    have ha' : (x.1 : ℤ) = (y.2.1 : ℤ) := by exact_mod_cast ha
    have hb' : (x.2.1 : ℤ) = (y.1 : ℤ) := by exact_mod_cast hb
    have hz : (x.2.2 : ℤ) = (y.2.2 : ℤ) := by nlinarith
    exact_mod_cast hz
  exact Prod.ext ha (Prod.ext hb hc)

/-- 固定 z（≠ 0）的层纤维至多 2 个元素。 -/
lemma fiber_z_le_two (P : ℤ[X]) (hdeg : P.natDegree = 3) (A : Finset ℕ)
    {S t z : ℤ} (hz : z ≠ 0) :
    ((Fiber P A (S, t)).filter (fun x => zval P x = z)).card ≤ 2 := by
  classical
  set F : Finset (ℕ × ℕ × ℕ) := (Fiber P A (S, t)).filter (fun x => zval P x = z) with hF
  by_cases hS : F.Nonempty
  · obtain ⟨x₀, hx₀⟩ := hS
    have hx₀mem : x₀ ∈ (Fiber P A (S, t)).filter (fun x => zval P x = z) := by simpa [hF] using hx₀
    have hx₀F : x₀ ∈ Fiber P A (S, t) := (Finset.mem_filter.mp hx₀mem).1
    have hx₀z : zval P x₀ = z := (Finset.mem_filter.mp hx₀mem).2
    have herase : (F.erase x₀).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro x hx y hy
      rw [Finset.mem_erase] at hx hy
      by_contra hxy
      have hxmem : x ∈ (Fiber P A (S, t)).filter (fun x => zval P x = z) := by simpa [hF] using hx.2
      have hymem : y ∈ (Fiber P A (S, t)).filter (fun x => zval P x = z) := by simpa [hF] using hy.2
      have hxF : x ∈ Fiber P A (S, t) := (Finset.mem_filter.mp hxmem).1
      have hyF : y ∈ Fiber P A (S, t) := (Finset.mem_filter.mp hymem).1
      have hxz : zval P x = z := (Finset.mem_filter.mp hxmem).2
      have hyz : zval P y = z := (Finset.mem_filter.mp hymem).2
      have hw2 := w_sq_eq_of_same_layer P hdeg A hxF hyF (hxz.trans hyz.symm)
        (by simpa [hxz] using hz)
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hw2 with hw | hw
      · have hxy' : x = y := eq_of_same_u_w A hxF hyF
          (uval_eq_of_zval_eq P hdeg (hxz.trans hyz.symm)) hw
        exact hxy hxy'
      · have hw0 := w_sq_eq_of_same_layer P hdeg A hx₀F hxF (hx₀z.trans hxz.symm)
          (by simpa [hx₀z] using hz)
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hw0 with hw0 | hw0
        · have hx0x : x₀ = x := eq_of_same_u_w A hx₀F hxF
            (uval_eq_of_zval_eq P hdeg (hx₀z.trans hxz.symm)) hw0
          exact hx.1 hx0x.symm
        · have hx0y : x₀ = y := by
            have hw0y : wval x₀ = wval y := by
              rw [hw0, hw]
              simp
            exact eq_of_same_u_w A hx₀F hyF (uval_eq_of_zval_eq P hdeg (hx₀z.trans hyz.symm)) hw0y
          exact hy.1 hx0y.symm
    calc F.card = (insert x₀ (F.erase x₀)).card := by rw [Finset.insert_erase (by simpa [hF] using hx₀)]
      _ ≤ (F.erase x₀).card + 1 := Finset.card_insert_le _ _
      _ ≤ 2 := by omega
  · have hFe : F = ∅ := Finset.not_nonempty_iff_eq_empty.mp hS
    calc F.card = 0 := by rw [hFe]; rfl
      _ ≤ 2 := by norm_num

/-- G0 ≠ 0 时，纤维中 z ≠ 0 的部分 ≤ 4τ(|G0|)。 -/
lemma fiber_nonzero_part_le_4tau (P : ℤ[X]) (hdeg : P.natDegree = 3) (A : Finset ℕ)
    {S t : ℤ} (hG0 : G0val P S t ≠ 0) :
    ((Fiber P A (S, t)).filter (fun x => zval P x ≠ 0)).card
      ≤ 4 * (Nat.divisors (G0val P S t).natAbs).card := by
  classical
  set F : Finset (ℕ × ℕ × ℕ) := (Fiber P A (S, t)).filter (fun x => zval P x ≠ 0) with hF
  set D : Finset ℤ := (Nat.divisors (G0val P S t).natAbs).image (fun k : ℕ => (k : ℤ))
      ∪ (Nat.divisors (G0val P S t).natAbs).image (fun k : ℕ => -(k : ℤ)) with hD
  have hG0nab : (G0val P S t).natAbs ≠ 0 := by
    rw [Int.natAbs_ne_zero]
    exact hG0
  have hmemD : Set.MapsTo (fun x : ℕ × ℕ × ℕ => zval P x) ↑F ↑D := by
    intro x hx
    have hxFmem : x ∈ (Fiber P A (S, t)).filter (fun x => zval P x ≠ 0) := by simpa [hF] using hx
    have hzF : x ∈ Fiber P A (S, t) := (Finset.mem_filter.mp hxFmem).1
    have hdvd : zval P x ∣ G0val P S t := z_dvd_G0 P hdeg (layer_identity_of_fiber P hdeg A hzF)
    have hmem : (zval P x).natAbs ∈ Nat.divisors (G0val P S t).natAbs := by
      rw [Nat.mem_divisors]
      exact ⟨Int.natAbs_dvd_natAbs.mpr hdvd, hG0nab⟩
    rw [hD]
    change zval P x ∈ (Nat.divisors (G0val P S t).natAbs).image (fun k : ℕ => (k : ℤ))
        ∪ (Nat.divisors (G0val P S t).natAbs).image (fun k : ℕ => -(k : ℤ))
    rw [Finset.mem_union, Finset.mem_image, Finset.mem_image]
    rcases Int.natAbs_eq (zval P x) with h | h
    · exact Or.inl ⟨_, hmem, h.symm⟩
    · exact Or.inr ⟨_, hmem, h.symm⟩
  have hfiber : ∀ z ∈ D, (F.filter (fun x : ℕ × ℕ × ℕ => zval P x = z)).card ≤ 2 := by
    intro z hzD
    have hzne : z ≠ 0 := by
      rw [hD, Finset.mem_union, Finset.mem_image, Finset.mem_image] at hzD
      rcases hzD with ⟨k, hk, hkz⟩ | ⟨k, hk, hkz⟩
      · rw [← hkz]
        have hk' : k ∣ (G0val P S t).natAbs := (Nat.mem_divisors.mp hk).1
        have hkne : k ≠ 0 := (Nat.pos_of_dvd_of_pos hk' (Nat.pos_of_ne_zero hG0nab)).ne'
        exact_mod_cast hkne
      · rw [← hkz]
        have hk' : k ∣ (G0val P S t).natAbs := (Nat.mem_divisors.mp hk).1
        have hkne : k ≠ 0 := (Nat.pos_of_dvd_of_pos hk' (Nat.pos_of_ne_zero hG0nab)).ne'
        exact neg_ne_zero.mpr (by exact_mod_cast hkne)
    have hle : ((Fiber P A (S, t)).filter (fun x => zval P x = z)).card ≤ 2 :=
      fiber_z_le_two P hdeg A hzne
    have hsub : (F.filter (fun x : ℕ × ℕ × ℕ => zval P x = z))
        ⊆ (Fiber P A (S, t)).filter (fun x => zval P x = z) := by
      intro y hy
      have hy' : y ∈ F.filter (fun x : ℕ × ℕ × ℕ => zval P x = z) := by simpa using hy
      rw [Finset.mem_filter] at hy'
      have hymem : y ∈ (Fiber P A (S, t)).filter (fun x => zval P x ≠ 0) := by simpa [hF] using hy'.1
      have hygoal : y ∈ (Fiber P A (S, t)).filter (fun x => zval P x = z) := by
        rw [Finset.mem_filter]
        exact ⟨(Finset.mem_filter.mp hymem).1, hy'.2⟩
      simpa using hygoal
    exact le_trans (Finset.card_le_card hsub) hle
  have hmain : F.card ≤ 2 * D.card := by
    refine Finset.card_le_mul_card_image_of_maps_to (f := fun x : ℕ × ℕ × ℕ => zval P x) hmemD 2 hfiber
  have hDcard : D.card ≤ 2 * (Nat.divisors (G0val P S t).natAbs).card := by
    have h1 : ((Nat.divisors (G0val P S t).natAbs).image (fun k : ℕ => (k : ℤ))).card
        ≤ (Nat.divisors (G0val P S t).natAbs).card := Finset.card_image_le
    have h2 : ((Nat.divisors (G0val P S t).natAbs).image (fun k : ℕ => -(k : ℤ))).card
        ≤ (Nat.divisors (G0val P S t).natAbs).card := Finset.card_image_le
    calc D.card = ((Nat.divisors (G0val P S t).natAbs).image (fun k : ℕ => (k : ℤ)) ∪
          (Nat.divisors (G0val P S t).natAbs).image (fun k : ℕ => -(k : ℤ))).card := by rw [hD]
      _ ≤ ((Nat.divisors (G0val P S t).natAbs).image (fun k : ℕ => (k : ℤ))).card
            + ((Nat.divisors (G0val P S t).natAbs).image (fun k : ℕ => -(k : ℤ))).card :=
          Finset.card_union_le _ _
      _ ≤ 2 * (Nat.divisors (G0val P S t).natAbs).card := by omega
  have hres : F.card ≤ 4 * (Nat.divisors (G0val P S t).natAbs).card := by
    calc F.card ≤ 2 * D.card := hmain
      _ ≤ 2 * (2 * (Nat.divisors (G0val P S t).natAbs).card) := Nat.mul_le_mul_left 2 hDcard
      _ = 4 * (Nat.divisors (G0val P S t).natAbs).card := by ring
  simpa [hF] using hres

/-- 纤维中 z = 0 的部分 ≤ n。 -/
lemma fiber_E_part_le_n (P : ℤ[X]) (hdeg : P.natDegree = 3) (A : Finset ℕ) {S t : ℤ} :
    ((Fiber P A (S, t)).filter (fun x => zval P x = 0)).card ≤ A.card := by
  classical
  set Fz : Finset (ℕ × ℕ × ℕ) := (Fiber P A (S, t)).filter (fun x => zval P x = 0) with hFz
  have hmap : Set.MapsTo (fun x : ℕ × ℕ × ℕ => x.1) ↑Fz ↑A := by
    intro x hx
    have hxmem : x ∈ (Fiber P A (S, t)).filter (fun x => zval P x = 0) := by simpa [hFz] using hx
    have hxF : x ∈ Fiber P A (S, t) := (Finset.mem_filter.mp hxmem).1
    have hxTf : x ∈ (T A).filter (fun y => sigma P y = (S, t)) := by simpa [Fiber] using hxF
    have hxT : x ∈ T A := (Finset.mem_filter.mp hxTf).1
    exact (Finset.mem_product.mp hxT).1
  have hinj : ∀ a ∈ A, (Fz.filter (fun x => x.1 = a)).card ≤ 1 := by
    intro a ha
    rw [Finset.card_le_one]
    intro x hx y hy
    rw [Finset.mem_filter] at hx hy
    have hxmem : x ∈ (Fiber P A (S, t)).filter (fun x => zval P x = 0) := by simpa [hFz] using hx.1
    have hymem : y ∈ (Fiber P A (S, t)).filter (fun x => zval P x = 0) := by simpa [hFz] using hy.1
    have hxz : zval P x = 0 := (Finset.mem_filter.mp hxmem).2
    have hyz : zval P y = 0 := (Finset.mem_filter.mp hymem).2
    have hxy1 : x.1 = a := hx.2
    have hyy1 : y.1 = a := hy.2
    have hb : x.2.1 = y.2.1 := by
      have hα : P.coeff 3 ≠ 0 := coeff_three_ne_zero P hdeg
      have h3α : (3 : ℤ) * P.coeff 3 ≠ 0 := mul_ne_zero (by norm_num) hα
      have hmain : (3 : ℤ) * P.coeff 3 * ((x.2.1 : ℤ) - (y.2.1 : ℤ)) = 0 := by
        have hxz' : 3 * P.coeff 3 * ((x.1 : ℤ) + (x.2.1 : ℤ)) + 2 * P.coeff 2 = 0 := by
          simpa [zval] using hxz
        have hyz' : 3 * P.coeff 3 * ((y.1 : ℤ) + (y.2.1 : ℤ)) + 2 * P.coeff 2 = 0 := by
          simpa [zval] using hyz
        have hxy1' : (x.1 : ℤ) = (y.1 : ℤ) := by exact_mod_cast (hxy1.trans hyy1.symm)
        have hdiff : 3 * P.coeff 3 * ((x.1 : ℤ) + (x.2.1 : ℤ) - ((y.1 : ℤ) + (y.2.1 : ℤ))) = 0 := by
          nlinarith [hxz', hyz']
        rw [show (x.1 : ℤ) + (x.2.1 : ℤ) - ((y.1 : ℤ) + (y.2.1 : ℤ))
            = (x.1 : ℤ) - (y.1 : ℤ) + ((x.2.1 : ℤ) - (y.2.1 : ℤ)) by ring] at hdiff
        rw [sub_eq_zero.mpr hxy1'] at hdiff
        simpa using hdiff
      have hsub : (x.2.1 : ℤ) - (y.2.1 : ℤ) = 0 := (mul_eq_zero.mp hmain).resolve_left h3α
      have hz' : (x.2.1 : ℤ) = (y.2.1 : ℤ) := sub_eq_zero.mp hsub
      exact_mod_cast hz'
    have hc : x.2.2 = y.2.2 := by
      have hSx : (x.1 : ℤ) + (x.2.1 : ℤ) + (x.2.2 : ℤ) = S := by
        have hxmem' : x ∈ (Fiber P A (S, t)).filter (fun x => zval P x = 0) := by simpa [hFz] using hx.1
        have hxF' : x ∈ Fiber P A (S, t) := (Finset.mem_filter.mp hxmem').1
        have h := congrArg Prod.fst (Finset.mem_filter.mp hxF').2
        simpa [sigma, tripSum] using h
      have hSy : (y.1 : ℤ) + (y.2.1 : ℤ) + (y.2.2 : ℤ) = S := by
        have hymem' : y ∈ (Fiber P A (S, t)).filter (fun x => zval P x = 0) := by simpa [hFz] using hy.1
        have hyF' : y ∈ Fiber P A (S, t) := (Finset.mem_filter.mp hymem').1
        have h := congrArg Prod.fst (Finset.mem_filter.mp hyF').2
        simpa [sigma, tripSum] using h
      have hxy1' : (x.1 : ℤ) = (y.1 : ℤ) := by exact_mod_cast (hxy1.trans hyy1.symm)
      have hb' : (x.2.1 : ℤ) = (y.2.1 : ℤ) := by exact_mod_cast hb
      have hz : (x.2.2 : ℤ) = (y.2.2 : ℤ) := by nlinarith
      exact_mod_cast hz
    exact Prod.ext (hxy1.trans hyy1.symm) (Prod.ext hb hc)
  have hcard := Finset.card_le_mul_card_image_of_maps_to (f := fun x : ℕ × ℕ × ℕ => x.1) hmap 1 hinj
  have hres : Fz.card ≤ A.card := by
    calc Fz.card ≤ 1 * A.card := hcard
      _ = A.card := by simp
  simpa [hFz] using hres

/-- 例外集 E 的大小 ≤ n²。 -/
lemma E_card_le (P : ℤ[X]) (hdeg : P.natDegree = 3) (A : Finset ℕ) :
    (E P A).card ≤ A.card * A.card := by
  classical
  set Eset : Finset (ℕ × ℕ × ℕ) := E P A with hE
  have hmap : Set.MapsTo (fun x : ℕ × ℕ × ℕ => x.1) ↑Eset ↑A := by
    intro x hx
    have hxE : x ∈ E P A := by simpa [hE] using hx
    have hxTf : x ∈ (T A).filter (fun y => zval P y = 0) := by simpa [E] using hxE
    have hxT : x ∈ T A := (Finset.mem_filter.mp hxTf).1
    exact (Finset.mem_product.mp hxT).1
  have hfib : ∀ a ∈ A, (Eset.filter (fun x => x.1 = a)).card ≤ A.card := by
    intro a ha
    set Sa : Finset (ℕ × ℕ × ℕ) := Eset.filter (fun x => x.1 = a) with hSa
    have hinj : Set.InjOn (fun x : ℕ × ℕ × ℕ => x.2.2) ↑Sa := by
      intro x hx y hy hxy
      have hx' : x ∈ Eset.filter (fun x => x.1 = a) := by simpa [hSa] using hx
      have hy' : y ∈ Eset.filter (fun x => x.1 = a) := by simpa [hSa] using hy
      rw [Finset.mem_filter] at hx' hy'
      have hx1 : x.1 = a := hx'.2
      have hy1 : y.1 = a := hy'.2
      have hxmem : x ∈ (T A).filter (fun y => zval P y = 0) := by
        simpa [hE, E] using hx'.1
      have hymem : y ∈ (T A).filter (fun y => zval P y = 0) := by
        simpa [hE, E] using hy'.1
      have hxz : zval P x = 0 := (Finset.mem_filter.mp hxmem).2
      have hyz : zval P y = 0 := (Finset.mem_filter.mp hymem).2
      have hb : x.2.1 = y.2.1 := by
        have hα : P.coeff 3 ≠ 0 := coeff_three_ne_zero P hdeg
        have h3α : (3 : ℤ) * P.coeff 3 ≠ 0 := mul_ne_zero (by norm_num) hα
        have hmain : (3 : ℤ) * P.coeff 3 * ((x.2.1 : ℤ) - (y.2.1 : ℤ)) = 0 := by
          have hxz' : 3 * P.coeff 3 * ((x.1 : ℤ) + (x.2.1 : ℤ)) + 2 * P.coeff 2 = 0 := by
            simpa [zval] using hxz
          have hyz' : 3 * P.coeff 3 * ((y.1 : ℤ) + (y.2.1 : ℤ)) + 2 * P.coeff 2 = 0 := by
            simpa [zval] using hyz
          have hxy1' : (x.1 : ℤ) = (y.1 : ℤ) := by exact_mod_cast (hx1.trans hy1.symm)
          have hdiff : 3 * P.coeff 3 * ((x.1 : ℤ) + (x.2.1 : ℤ) - ((y.1 : ℤ) + (y.2.1 : ℤ))) = 0 := by
            nlinarith [hxz', hyz']
          rw [show (x.1 : ℤ) + (x.2.1 : ℤ) - ((y.1 : ℤ) + (y.2.1 : ℤ))
              = (x.1 : ℤ) - (y.1 : ℤ) + ((x.2.1 : ℤ) - (y.2.1 : ℤ)) by ring] at hdiff
          rw [sub_eq_zero.mpr hxy1'] at hdiff
          simpa using hdiff
        have hsub : (x.2.1 : ℤ) - (y.2.1 : ℤ) = 0 := (mul_eq_zero.mp hmain).resolve_left h3α
        have hz' : (x.2.1 : ℤ) = (y.2.1 : ℤ) := sub_eq_zero.mp hsub
        exact_mod_cast hz'
      exact Prod.ext (hx1.trans hy1.symm) (Prod.ext hb hxy)
    have himg : (Sa.image (fun x : ℕ × ℕ × ℕ => x.2.2)).card = Sa.card :=
      Finset.card_image_of_injOn hinj
    have hsub : Sa.image (fun x : ℕ × ℕ × ℕ => x.2.2) ⊆ A := by
      intro c hc
      obtain ⟨x, hxSa, rfl⟩ := Finset.mem_image.mp hc
      have hxSa' : x ∈ Eset.filter (fun x => x.1 = a) := by simpa [hSa] using hxSa
      have hxE : x ∈ E P A := by simpa [hE] using (Finset.mem_filter.mp hxSa').1
      have hxTf : x ∈ (T A).filter (fun y => zval P y = 0) := by simpa [E] using hxE
      have hxT : x ∈ T A := (Finset.mem_filter.mp hxTf).1
      exact (Finset.mem_product.mp (Finset.mem_product.mp hxT).2).2
    calc Sa.card = (Sa.image (fun x : ℕ × ℕ × ℕ => x.2.2)).card := himg.symm
      _ ≤ A.card := Finset.card_le_card hsub
  have hmain := Finset.card_le_mul_card_image_of_maps_to (f := fun x : ℕ × ℕ × ℕ => x.1)
    hmap (A.card) hfib
  simpa [hE] using hmain

-- 层 (S,t) 内固定 a 的两个解 b₁,b₂：b₂ = b₁ 或 b₂ = S−a−b₁。
set_option maxHeartbeats 400000 in
lemma b_eq_or_eq_S_sub (P : ℤ[X]) (hdeg : P.natDegree = 3) {S t : ℤ} {a : ℕ}
    {b₁ c₁ b₂ c₂ : ℕ} (ha : (a : ℤ) + (b₁ : ℤ) + (c₁ : ℤ) = S)
    (ht₁ : P.eval (a : ℤ) + P.eval (b₁ : ℤ) + P.eval (c₁ : ℤ) = t)
    (hb₂ : (a : ℤ) + (b₂ : ℤ) + (c₂ : ℤ) = S)
    (ht₂ : P.eval (a : ℤ) + P.eval (b₂ : ℤ) + P.eval (c₂ : ℤ) = t)
    (hαβ : 3 * P.coeff 3 * (S - (a : ℤ)) + 2 * P.coeff 2 ≠ 0) :
    (b₂ : ℤ) = (b₁ : ℤ) ∨ (b₂ : ℤ) = S - (a : ℤ) - (b₁ : ℤ) := by
  have hc₁ : (c₁ : ℤ) = S - (a : ℤ) - (b₁ : ℤ) := by nlinarith
  have hc₂ : (c₂ : ℤ) = S - (a : ℤ) - (b₂ : ℤ) := by nlinarith
  have hsub : P.eval (b₁ : ℤ) - P.eval (b₂ : ℤ)
      = P.eval (S - (a : ℤ) - (b₂ : ℤ)) - P.eval (S - (a : ℤ) - (b₁ : ℤ)) := by
    rw [eval_cubic hdeg (a : ℤ), eval_cubic hdeg (b₁ : ℤ), eval_cubic hdeg (c₁ : ℤ)] at ht₁
    rw [eval_cubic hdeg (a : ℤ), eval_cubic hdeg (b₂ : ℤ), eval_cubic hdeg (c₂ : ℤ)] at ht₂
    rw [hc₁] at ht₁
    rw [hc₂] at ht₂
    rw [eval_cubic hdeg (b₁ : ℤ), eval_cubic hdeg (b₂ : ℤ),
      eval_cubic hdeg (S - (a : ℤ) - (b₂ : ℤ)), eval_cubic hdeg (S - (a : ℤ) - (b₁ : ℤ))]
    nlinarith [ht₁, ht₂]
  have hzero : P.eval (b₁ : ℤ) - P.eval (b₂ : ℤ)
      - (P.eval (S - (a : ℤ) - (b₂ : ℤ)) - P.eval (S - (a : ℤ) - (b₁ : ℤ))) = 0 := by
    nlinarith [hsub]
  rw [eval_cubic hdeg (b₁ : ℤ), eval_cubic hdeg (b₂ : ℤ),
    eval_cubic hdeg (S - (a : ℤ) - (b₂ : ℤ)), eval_cubic hdeg (S - (a : ℤ) - (b₁ : ℤ))] at hzero
  have hfac :
      P.coeff 3 * (b₁ : ℤ) ^ 3 + P.coeff 2 * (b₁ : ℤ) ^ 2 + P.coeff 1 * (b₁ : ℤ) + P.coeff 0
        - (P.coeff 3 * (b₂ : ℤ) ^ 3 + P.coeff 2 * (b₂ : ℤ) ^ 2 + P.coeff 1 * (b₂ : ℤ) + P.coeff 0)
        - (P.coeff 3 * (S - (a : ℤ) - (b₂ : ℤ)) ^ 3 + P.coeff 2 * (S - (a : ℤ) - (b₂ : ℤ)) ^ 2
            + P.coeff 1 * (S - (a : ℤ) - (b₂ : ℤ)) + P.coeff 0
          - (P.coeff 3 * (S - (a : ℤ) - (b₁ : ℤ)) ^ 3 + P.coeff 2 * (S - (a : ℤ) - (b₁ : ℤ)) ^ 2
            + P.coeff 1 * (S - (a : ℤ) - (b₁ : ℤ)) + P.coeff 0))
      = ((b₁ : ℤ) - (b₂ : ℤ)) * (3 * P.coeff 3 * (S - (a : ℤ)) + 2 * P.coeff 2)
          * ((b₁ : ℤ) + (b₂ : ℤ) + (a : ℤ) - S) := by
    ring
  have hprod : ((b₁ : ℤ) - (b₂ : ℤ)) * (3 * P.coeff 3 * (S - (a : ℤ)) + 2 * P.coeff 2)
      * ((b₁ : ℤ) + (b₂ : ℤ) + (a : ℤ) - S) = 0 := by
    rw [← hfac]
    exact hzero
  rcases mul_eq_zero.mp hprod with hz | hz
  · rcases mul_eq_zero.mp hz with hd | hαβ0
    · left
      nlinarith
    · exfalso
      exact hαβ hαβ0
  · right
    nlinarith

/-- 层 (S,t) 内固定 a（且 3α(S−a)+2β ≠ 0）的解至多 2 个。 -/
lemma fiber_a_le_two (P : ℤ[X]) (hdeg : P.natDegree = 3) (A : Finset ℕ) {S t : ℤ} {a : ℕ}
    (hαβ : 3 * P.coeff 3 * (S - (a : ℤ)) + 2 * P.coeff 2 ≠ 0) :
    ((Fiber P A (S, t)).filter (fun x => x.1 = a)).card ≤ 2 := by
  classical
  set Sa : Finset (ℕ × ℕ × ℕ) := (Fiber P A (S, t)).filter (fun x => x.1 = a) with hSa
  set Ba : Finset ℕ := Sa.image (fun x => x.2.1) with hBa
  have hBij : Ba.card = Sa.card := by
    rw [hBa]
    refine Finset.card_image_of_injOn ?_
    intro x hx y hy hxy
    have hx' : x ∈ Sa := by simpa [hSa] using hx
    have hy' : y ∈ Sa := by simpa [hSa] using hy
    rw [Finset.mem_filter] at hx' hy'
    have hx1 : x.1 = a := hx'.2
    have hy1 : y.1 = a := hy'.2
    have hSx : (x.1 : ℤ) + (x.2.1 : ℤ) + (x.2.2 : ℤ) = S := by
      have h := congrArg Prod.fst (Finset.mem_filter.mp hx'.1).2
      simpa [sigma, tripSum] using h
    have hSy : (y.1 : ℤ) + (y.2.1 : ℤ) + (y.2.2 : ℤ) = S := by
      have h := congrArg Prod.fst (Finset.mem_filter.mp hy'.1).2
      simpa [sigma, tripSum] using h
    have hxy1 : (x.1 : ℤ) = (y.1 : ℤ) := by exact_mod_cast (hx1.trans hy1.symm)
    have hc : x.2.2 = y.2.2 := by
      have hb : (x.2.1 : ℤ) = (y.2.1 : ℤ) := by exact_mod_cast hxy
      have hz : (x.2.2 : ℤ) = (y.2.2 : ℤ) := by nlinarith
      exact_mod_cast hz
    exact Prod.ext (hx1.trans hy1.symm) (Prod.ext hxy hc)
  have hcard : Ba.card ≤ 2 := by
    by_cases hne : Ba.Nonempty
    · obtain ⟨b₀, hb₀⟩ := hne
      have hall : ∀ b ∈ Ba, b = b₀ ∨ (b : ℤ) = S - (a : ℤ) - (b₀ : ℤ) := by
        intro b hb
        have hb₀' : b₀ ∈ Ba := hb₀
        rw [hBa, Finset.mem_image] at hb₀' hb
        obtain ⟨x₀, hx₀Sa, rfl⟩ := hb₀'
        obtain ⟨x, hxSa, rfl⟩ := hb
        have hx₀' : x₀ ∈ Sa := by simpa [hSa] using hx₀Sa
        have hx' : x ∈ Sa := by simpa [hSa] using hxSa
        have hx₀F : x₀ ∈ Fiber P A (S, t) := (Finset.mem_filter.mp hx₀').1
        have hxF : x ∈ Fiber P A (S, t) := (Finset.mem_filter.mp hx').1
        have hSx₀ : (x₀.1 : ℤ) + (x₀.2.1 : ℤ) + (x₀.2.2 : ℤ) = S := by
          have h := congrArg Prod.fst (Finset.mem_filter.mp hx₀F).2
          simpa [sigma, tripSum] using h
        have hSx : (x.1 : ℤ) + (x.2.1 : ℤ) + (x.2.2 : ℤ) = S := by
          have h := congrArg Prod.fst (Finset.mem_filter.mp hxF).2
          simpa [sigma, tripSum] using h
        have htx₀ : tripPSum P x₀ = t := by
          have h := congrArg Prod.snd (Finset.mem_filter.mp hx₀F).2
          simpa [sigma] using h
        have htx : tripPSum P x = t := by
          have h := congrArg Prod.snd (Finset.mem_filter.mp hxF).2
          simpa [sigma] using h
        have hx₀a : (x₀.1 : ℤ) = (a : ℤ) := by exact_mod_cast (Finset.mem_filter.mp hx₀').2
        have hxa : (x.1 : ℤ) = (a : ℤ) := by exact_mod_cast (Finset.mem_filter.mp hx').2
        have hrel := b_eq_or_eq_S_sub P hdeg (by simpa [hx₀a] using hSx₀)
          (by simpa [tripPSum, hx₀a] using htx₀) (by simpa [hxa] using hSx)
          (by simpa [tripPSum, hxa] using htx) hαβ
        simpa using hrel
      have herase : (Ba.erase b₀).card ≤ 1 := by
        rw [Finset.card_le_one]
        intro b hb c hc
        rw [Finset.mem_erase] at hb hc
        rcases hall b hb.2 with hb0 | hb0
        · exact False.elim (hb.1 hb0)
        rcases hall c hc.2 with hc0 | hc0
        · exact False.elim (hc.1 hc0)
        exact_mod_cast hb0.trans hc0.symm
      calc Ba.card = (insert b₀ (Ba.erase b₀)).card := by rw [Finset.insert_erase hb₀]
        _ ≤ (Ba.erase b₀).card + 1 := Finset.card_insert_le _ _
        _ ≤ 2 := by omega
    · have hBe : Ba = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      rw [hBe]
      norm_num
  calc Sa.card = Ba.card := hBij.symm
    _ ≤ 2 := hcard

/-- 整层纤维 ≤ 3n（对任意 (S,t) 成立；在 G0 = 0 时使用）。 -/
lemma fiber_card_le_3n (P : ℤ[X]) (hdeg : P.natDegree = 3) (A : Finset ℕ) {S t : ℤ} :
    (Fiber P A (S, t)).card ≤ 3 * A.card := by
  classical
  set F : Finset (ℕ × ℕ × ℕ) := Fiber P A (S, t) with hF
  set A₀ : Finset ℕ := A.filter (fun a => 3 * P.coeff 3 * (S - (a : ℤ)) + 2 * P.coeff 2 = 0) with hA₀
  have hmap : Set.MapsTo (fun x : ℕ × ℕ × ℕ => x.1) ↑F ↑A := by
    intro x hx
    have hxF : x ∈ Fiber P A (S, t) := by simpa [hF] using hx
    have hxTf : x ∈ (T A).filter (fun y => sigma P y = (S, t)) := by simpa [Fiber] using hxF
    have hxT : x ∈ T A := (Finset.mem_filter.mp hxTf).1
    exact (Finset.mem_product.mp hxT).1
  have hfib : ∀ a ∈ A, (F.filter (fun x => x.1 = a)).card ≤
      (if 3 * P.coeff 3 * (S - (a : ℤ)) + 2 * P.coeff 2 = 0 then A.card else 2) := by
    intro a ha
    by_cases hαβ : 3 * P.coeff 3 * (S - (a : ℤ)) + 2 * P.coeff 2 = 0
    · simp only [hαβ]
      have hle : (F.filter (fun x => x.1 = a)).card ≤ A.card := by
        rw [← Finset.card_image_of_injOn (f := fun x : ℕ × ℕ × ℕ => x.2.2)]
        · refine Finset.card_le_card ?_
          intro c hc
          have hc' : c ∈ (F.filter (fun x => x.1 = a)).image (fun x : ℕ × ℕ × ℕ => x.2.2) := by
            simpa using hc
          obtain ⟨y, hyF, rfl⟩ := Finset.mem_image.mp hc'
          rw [Finset.mem_filter] at hyF
          have hyF' : y ∈ Fiber P A (S, t) := by simpa [hF] using hyF.1
          have hyTf : y ∈ (T A).filter (fun z => sigma P z = (S, t)) := by simpa [Fiber] using hyF'
          have hyT : y ∈ T A := (Finset.mem_filter.mp hyTf).1
          exact (Finset.mem_product.mp (Finset.mem_product.mp hyT).2).2
        · intro y hy z hz hyz
          have hy' : y ∈ F.filter (fun x => x.1 = a) := by simpa using hy
          have hz' : z ∈ F.filter (fun x => x.1 = a) := by simpa using hz
          rw [Finset.mem_filter] at hy' hz'
          have hy1 : y.1 = a := hy'.2
          have hz1 : z.1 = a := hz'.2
          have hyS : (y.1 : ℤ) + (y.2.1 : ℤ) + (y.2.2 : ℤ) = S := by
            have hyF' : y ∈ Fiber P A (S, t) := by simpa [hF] using hy'.1
            have h := congrArg Prod.fst (Finset.mem_filter.mp hyF').2
            simpa [sigma, tripSum] using h
          have hzS : (z.1 : ℤ) + (z.2.1 : ℤ) + (z.2.2 : ℤ) = S := by
            have hzF' : z ∈ Fiber P A (S, t) := by simpa [hF] using hz'.1
            have h := congrArg Prod.fst (Finset.mem_filter.mp hzF').2
            simpa [sigma, tripSum] using h
          have hyc : (y.2.2 : ℤ) = (z.2.2 : ℤ) := by exact_mod_cast hyz
          have hy1' : (y.1 : ℤ) = (z.1 : ℤ) := by exact_mod_cast (hy1.trans hz1.symm)
          have hb : y.2.1 = z.2.1 := by
            have hz' : (y.2.1 : ℤ) = (z.2.1 : ℤ) := by nlinarith
            exact_mod_cast hz'
          exact Prod.ext (hy1.trans hz1.symm) (Prod.ext hb hyz)
      exact hle
    · simp only [hαβ]
      have hle : ((Fiber P A (S, t)).filter (fun x => x.1 = a)).card ≤ 2 :=
        fiber_a_le_two P hdeg A hαβ
      have hsub : (F.filter (fun x => x.1 = a))
          ⊆ (Fiber P A (S, t)).filter (fun x => x.1 = a) := by
        intro y hy
        have hy' : y ∈ F.filter (fun x => x.1 = a) := by simpa using hy
        have hy'' : y ∈ (Fiber P A (S, t)).filter (fun x => x.1 = a) := by
          simpa [hF] using hy'
        simpa using hy''
      exact le_trans (Finset.card_le_card hsub) hle
  have hsum : F.card = ∑ a ∈ A, (F.filter (fun x => x.1 = a)).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun x : ℕ × ℕ × ℕ => x.1) hmap]
  have hA₀card : A₀.card ≤ 1 := by
    rw [hA₀]
    rw [Finset.card_le_one]
    intro a ha b hb
    rw [Finset.mem_filter] at ha hb
    have hα : P.coeff 3 ≠ 0 := coeff_three_ne_zero P hdeg
    have h3α : (3 : ℤ) * P.coeff 3 ≠ 0 := mul_ne_zero (by norm_num) hα
    have hmain : (3 : ℤ) * P.coeff 3 * ((a : ℤ) - (b : ℤ)) = 0 := by
      have ha' : 3 * P.coeff 3 * (S - (a : ℤ)) + 2 * P.coeff 2 = 0 := ha.2
      have hb' : 3 * P.coeff 3 * (S - (b : ℤ)) + 2 * P.coeff 2 = 0 := hb.2
      nlinarith
    have hsub : (a : ℤ) - (b : ℤ) = 0 := (mul_eq_zero.mp hmain).resolve_left h3α
    have hz : (a : ℤ) = (b : ℤ) := sub_eq_zero.mp hsub
    exact_mod_cast hz
  have hsplit : F.card ≤ A₀.card * A.card + 2 * (A \ A₀).card := by
    rw [hsum]
    calc ∑ a ∈ A, (F.filter (fun x => x.1 = a)).card
        = (∑ a ∈ A \ A₀, (F.filter (fun x => x.1 = a)).card)
            + ∑ a ∈ A₀, (F.filter (fun x => x.1 = a)).card := by
            exact (Finset.sum_sdiff (s₁ := A₀) (s₂ := A)
              (f := fun a => (F.filter (fun x => x.1 = a)).card) (by
                rw [hA₀]
                exact Finset.filter_subset _ _)).symm
        _ ≤ (∑ _a ∈ A \ A₀, 2) + (∑ _a ∈ A₀, A.card) := by
            refine Nat.add_le_add ?_ ?_
            · refine Finset.sum_le_sum ?_
              intro a ha
              rw [Finset.mem_sdiff] at ha
              have hneq : 3 * P.coeff 3 * (S - (a : ℤ)) + 2 * P.coeff 2 ≠ 0 := by
                intro h
                exact ha.2 (by rw [hA₀]; exact Finset.mem_filter.mpr ⟨ha.1, h⟩)
              simpa [hneq] using hfib a ha.1
            · refine Finset.sum_le_sum ?_
              intro a ha
              rw [hA₀, Finset.mem_filter] at ha
              simpa [ha.2] using hfib a ha.1
        _ = A₀.card * A.card + 2 * (A \ A₀).card := by
            rw [Finset.sum_const_nat (fun _ _ => rfl), Finset.sum_const_nat (fun _ _ => rfl)]
            ring
  have hres : F.card ≤ 3 * A.card := by
    calc F.card ≤ A₀.card * A.card + 2 * (A \ A₀).card := hsplit
      _ ≤ 1 * A.card + 2 * A.card := by
          refine Nat.add_le_add ?_ ?_
          · exact Nat.mul_le_mul_right A.card hA₀card
          · exact Nat.mul_le_mul_left 2 (Finset.card_le_card (by
              intro x hx
              exact (Finset.mem_sdiff.mp hx).1))
      _ = 3 * A.card := by omega
  simpa [hF] using hres

/- ============================================================
   第 4 部分：G0 = 0 元组计数、值界、逐点界与双重计数
   ============================================================ -/

/-- A(S)（G0 中与 S 有关的部分）。 -/
def Aexpr (P : Polynomial ℤ) (x : ℤ) : ℤ :=
  16 * (P.coeff 2) ^ 3 + 4 * (3 * P.coeff 3 * x + 2 * P.coeff 2) ^ 3
    + 12 * P.coeff 2 * (3 * P.coeff 3 * x + 2 * P.coeff 2) ^ 2
    + 108 * (P.coeff 3) ^ 2 * P.coeff 1 * x
    + 324 * (P.coeff 3) ^ 2 * P.coeff 0

/-- G0 = A − 108α²t。 -/
lemma G0val_eq (P : ℤ[X]) {S t : ℤ} :
    G0val P S t = Aexpr P S - 108 * (P.coeff 3) ^ 2 * t := by
  unfold G0val Aexpr
  ring

-- F(c) = A(a+b+c) − 108α²(P a + P b + P c) 的差分因式分解。
set_option maxHeartbeats 400000 in
lemma G0_difference_factor (P : ℤ[X]) (hdeg : P.natDegree = 3) {a b c₁ c₂ : ℤ} :
    (Aexpr P (a + b + c₁) - 108 * (P.coeff 3) ^ 2 * (P.eval a + P.eval b + P.eval c₁))
      - (Aexpr P (a + b + c₂) - 108 * (P.coeff 3) ^ 2 * (P.eval a + P.eval b + P.eval c₂))
    = 3 * P.coeff 3 * (c₁ - c₂)
        * (108 * (P.coeff 3) ^ 2 * (a + b) ^ 2 + 108 * (P.coeff 3) ^ 2 * (a + b) * (c₁ + c₂)
            + 216 * P.coeff 2 * P.coeff 3 * (a + b) + 72 * P.coeff 2 * P.coeff 3 * (c₁ + c₂)
            + 96 * (P.coeff 2) ^ 2) := by
  unfold Aexpr
  rw [eval_cubic hdeg a, eval_cubic hdeg b, eval_cubic hdeg c₁, eval_cubic hdeg c₂]
  ring

-- 固定 (a,b) 且 z(a,b) ≠ 0 时，G0 = 0 的解 c 至多 2 个。
set_option maxHeartbeats 800000 in
lemma G0_pair_le_two (P : ℤ[X]) (hdeg : P.natDegree = 3) (A : Finset ℕ) {a b : ℕ}
    (hz : 3 * P.coeff 3 * ((a : ℤ) + (b : ℤ)) + 2 * P.coeff 2 ≠ 0) :
    ((T A).filter (fun x => x.1 = a ∧ x.2.1 = b ∧ G0val P (tripSum x : ℤ) (tripPSum P x) = 0)).card
      ≤ 2 := by
  classical
  set X : Finset (ℕ × ℕ × ℕ) :=
    (T A).filter (fun x => x.1 = a ∧ x.2.1 = b ∧ G0val P (tripSum x : ℤ) (tripPSum P x) = 0) with hX
  set C : Finset ℕ := X.image (fun x => x.2.2) with hC
  have hBij : C.card = X.card := by
    rw [hC]
    refine Finset.card_image_of_injOn ?_
    intro x hx y hy hxy
    have hx' : x ∈ X := by simpa [hX] using hx
    have hy' : y ∈ X := by simpa [hX] using hy
    rw [hX, Finset.mem_filter] at hx' hy'
    exact Prod.ext (hx'.2.1.trans hy'.2.1.symm) (Prod.ext (hx'.2.2.1.trans hy'.2.2.1.symm) hxy)
  have hmain : C.card ≤ 2 := by
    by_cases hne : C.Nonempty
    · obtain ⟨c₀, hc₀⟩ := hne
      have hpair : ∀ c ∈ C, c ≠ c₀ →
          36 * P.coeff 3 * (3 * P.coeff 3 * ((a : ℤ) + (b : ℤ)) + 2 * P.coeff 2)
              * ((c : ℤ) + (c₀ : ℤ))
          = -(108 * (P.coeff 3) ^ 2 * ((a : ℤ) + (b : ℤ)) ^ 2
              + 216 * P.coeff 2 * P.coeff 3 * ((a : ℤ) + (b : ℤ)) + 96 * (P.coeff 2) ^ 2) := by
        intro c hc hcc₀
        have hc₀' : c₀ ∈ C := hc₀
        rw [hC, Finset.mem_image] at hc₀' hc
        obtain ⟨x₀, hx₀, rfl⟩ := hc₀'
        obtain ⟨x, hx, rfl⟩ := hc
        have hx₀' : x₀ ∈ X := by simpa [hX] using hx₀
        have hx' : x ∈ X := by simpa [hX] using hx
        rw [hX, Finset.mem_filter] at hx₀' hx'
        have hx₀ab : x₀.1 = a ∧ x₀.2.1 = b := ⟨hx₀'.2.1, hx₀'.2.2.1⟩
        have hxab : x.1 = a ∧ x.2.1 = b := ⟨hx'.2.1, hx'.2.2.1⟩
        have hF₀ : Aexpr P ((a : ℤ) + (b : ℤ) + (x₀.2.2 : ℤ)) - 108 * (P.coeff 3) ^ 2 * tripPSum P x₀ = 0 := by
          have hG := hx₀'.2.2.2
          rw [G0val_eq P] at hG
          simpa [tripSum, hx₀ab.1, hx₀ab.2] using hG
        have hF : Aexpr P ((a : ℤ) + (b : ℤ) + (x.2.2 : ℤ)) - 108 * (P.coeff 3) ^ 2 * tripPSum P x = 0 := by
          have hG := hx'.2.2.2
          rw [G0val_eq P] at hG
          simpa [tripSum, hxab.1, hxab.2] using hG
        have hF₀' : Aexpr P ((a : ℤ) + (b : ℤ) + (x₀.2.2 : ℤ)) - 108 * (P.coeff 3) ^ 2
            * (P.eval (a : ℤ) + P.eval (b : ℤ) + P.eval (x₀.2.2 : ℤ)) = 0 := by
          simpa [tripPSum, hx₀ab.1, hx₀ab.2] using hF₀
        have hF' : Aexpr P ((a : ℤ) + (b : ℤ) + (x.2.2 : ℤ)) - 108 * (P.coeff 3) ^ 2
            * (P.eval (a : ℤ) + P.eval (b : ℤ) + P.eval (x.2.2 : ℤ)) = 0 := by
          simpa [tripPSum, hxab.1, hxab.2] using hF
        have hdiff := G0_difference_factor P hdeg (a := (a : ℤ)) (b := (b : ℤ))
          (c₁ := (x₀.2.2 : ℤ)) (c₂ := (x.2.2 : ℤ))
        have hzero : 3 * P.coeff 3 * ((x₀.2.2 : ℤ) - (x.2.2 : ℤ))
            * (108 * (P.coeff 3) ^ 2 * ((a : ℤ) + (b : ℤ)) ^ 2
              + 108 * (P.coeff 3) ^ 2 * ((a : ℤ) + (b : ℤ)) * ((x₀.2.2 : ℤ) + (x.2.2 : ℤ))
              + 216 * P.coeff 2 * P.coeff 3 * ((a : ℤ) + (b : ℤ))
              + 72 * P.coeff 2 * P.coeff 3 * ((x₀.2.2 : ℤ) + (x.2.2 : ℤ))
              + 96 * (P.coeff 2) ^ 2) = 0 := by
          rw [← hdiff]
          nlinarith [hF₀', hF']
        have hα : P.coeff 3 ≠ 0 := coeff_three_ne_zero P hdeg
        have h3α : (3 : ℤ) * P.coeff 3 ≠ 0 := mul_ne_zero (by norm_num) hα
        have hne : (x₀.2.2 : ℤ) - (x.2.2 : ℤ) ≠ 0 := by
          intro h
          exact hcc₀ (by exact_mod_cast (sub_eq_zero.mp h).symm)
        have hB : 108 * (P.coeff 3) ^ 2 * ((a : ℤ) + (b : ℤ)) ^ 2
            + 108 * (P.coeff 3) ^ 2 * ((a : ℤ) + (b : ℤ)) * ((x₀.2.2 : ℤ) + (x.2.2 : ℤ))
            + 216 * P.coeff 2 * P.coeff 3 * ((a : ℤ) + (b : ℤ))
            + 72 * P.coeff 2 * P.coeff 3 * ((x₀.2.2 : ℤ) + (x.2.2 : ℤ))
            + 96 * (P.coeff 2) ^ 2 = 0 :=
          (mul_eq_zero.mp hzero).resolve_left (mul_ne_zero h3α hne)
        have hrel : 36 * P.coeff 3 * (3 * P.coeff 3 * ((a : ℤ) + (b : ℤ)) + 2 * P.coeff 2)
            * ((x₀.2.2 : ℤ) + (x.2.2 : ℤ))
            = -(108 * (P.coeff 3) ^ 2 * ((a : ℤ) + (b : ℤ)) ^ 2
                + 216 * P.coeff 2 * P.coeff 3 * ((a : ℤ) + (b : ℤ)) + 96 * (P.coeff 2) ^ 2) := by
          nlinarith [hB]
        simpa [add_comm] using hrel
      have herase : (C.erase c₀).card ≤ 1 := by
        rw [Finset.card_le_one]
        intro c hc c' hc'
        rw [Finset.mem_erase] at hc hc'
        have hα : P.coeff 3 ≠ 0 := coeff_three_ne_zero P hdeg
        have hz36 : 36 * P.coeff 3 * (3 * P.coeff 3 * ((a : ℤ) + (b : ℤ)) + 2 * P.coeff 2) ≠ 0 :=
          mul_ne_zero (mul_ne_zero (by norm_num) hα) hz
        have hrelc := hpair c hc.2 hc.1
        have hrelc' := hpair c' hc'.2 hc'.1
        have hlin : 36 * P.coeff 3 * (3 * P.coeff 3 * ((a : ℤ) + (b : ℤ)) + 2 * P.coeff 2)
            * ((c : ℤ) + (c₀ : ℤ))
            = 36 * P.coeff 3 * (3 * P.coeff 3 * ((a : ℤ) + (b : ℤ)) + 2 * P.coeff 2)
            * ((c' : ℤ) + (c₀ : ℤ)) := by
          rw [hrelc, hrelc']
        have hsum : (c : ℤ) + (c₀ : ℤ) = (c' : ℤ) + (c₀ : ℤ) :=
          mul_left_cancel₀ hz36 hlin
        have hz' : (c : ℤ) = (c' : ℤ) := by nlinarith
        exact_mod_cast hz'
      calc C.card = (insert c₀ (C.erase c₀)).card := by rw [Finset.insert_erase hc₀]
        _ ≤ (C.erase c₀).card + 1 := Finset.card_insert_le _ _
        _ ≤ 2 := by omega
    · have hCe : C = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      rw [hCe]
      norm_num
  calc X.card = C.card := hBij.symm
    _ ≤ 2 := hmain

-- G0 = 0 的三元组总数 ≤ 3n²。
set_option maxHeartbeats 400000 in
lemma G0zero_tuples_le (P : ℤ[X]) (hdeg : P.natDegree = 3) (A : Finset ℕ) :
    ((T A).filter (fun x => G0val P (tripSum x : ℤ) (tripPSum P x) = 0)).card
      ≤ 3 * (A.card * A.card) := by
  classical
  set X : Finset (ℕ × ℕ × ℕ) := (T A).filter (fun x => G0val P (tripSum x : ℤ) (tripPSum P x) = 0) with hX
  set Xz : Finset (ℕ × ℕ × ℕ) :=
    X.filter (fun x => 3 * P.coeff 3 * ((x.1 : ℤ) + (x.2.1 : ℤ)) + 2 * P.coeff 2 = 0) with hXz
  set Xn : Finset (ℕ × ℕ × ℕ) :=
    X.filter (fun x => 3 * P.coeff 3 * ((x.1 : ℤ) + (x.2.1 : ℤ)) + 2 * P.coeff 2 ≠ 0) with hXn
  have hpart : X.card = Xz.card + Xn.card := by
    have h := Finset.card_filter_add_card_filter_not (s := X)
      (p := fun x => 3 * P.coeff 3 * ((x.1 : ℤ) + (x.2.1 : ℤ)) + 2 * P.coeff 2 = 0)
    rw [hXz, hXn]
    exact h.symm
  have hXzE : Xz ⊆ E P A := by
    intro x hx
    have hx' : x ∈ Xz := by simpa using hx
    rw [hXz, Finset.mem_filter] at hx'
    have hxX : x ∈ X := hx'.1
    rw [hX, Finset.mem_filter] at hxX
    have hgoal : x ∈ E P A := by
      change x ∈ (T A).filter (fun y => zval P y = 0)
      rw [Finset.mem_filter]
      exact ⟨hxX.1, hx'.2⟩
    simpa using hgoal
  have hXn_le : Xn.card ≤ 2 * (A.card * A.card) := by
    have hmap : Set.MapsTo (fun x : ℕ × ℕ × ℕ => (x.1, x.2.1)) ↑Xn ↑(A ×ˢ A) := by
      intro x hx
      have hx' : x ∈ Xn := by simpa using hx
      rw [hXn, Finset.mem_filter] at hx'
      have hxX : x ∈ X := hx'.1
      rw [hX, Finset.mem_filter] at hxX
      have hgoal : (x.1, x.2.1) ∈ A ×ˢ A := Finset.mem_product.mpr
        ⟨(Finset.mem_product.mp hxX.1).1, (Finset.mem_product.mp (Finset.mem_product.mp hxX.1).2).1⟩
      simpa using hgoal
    have hfib : ∀ p ∈ (A ×ˢ A), (Xn.filter (fun x => x.1 = p.1 ∧ x.2.1 = p.2)).card ≤ 2 := by
      intro p hp
      by_cases hne : (Xn.filter (fun x => x.1 = p.1 ∧ x.2.1 = p.2)).Nonempty
      · obtain ⟨x₀, hx₀⟩ := hne
        have hx₀' : x₀ ∈ Xn.filter (fun x => x.1 = p.1 ∧ x.2.1 = p.2) := hx₀
        rw [hXn, Finset.mem_filter] at hx₀'
        have hx₀ab : x₀.1 = p.1 ∧ x₀.2.1 = p.2 := ⟨hx₀'.2.1, hx₀'.2.2⟩
        have hx₀ne : 3 * P.coeff 3 * ((x₀.1 : ℤ) + (x₀.2.1 : ℤ)) + 2 * P.coeff 2 ≠ 0 :=
          (Finset.mem_filter.mp hx₀'.1).2
        have hz : 3 * P.coeff 3 * ((p.1 : ℤ) + (p.2 : ℤ)) + 2 * P.coeff 2 ≠ 0 := by
          simpa [hx₀ab.1, hx₀ab.2] using hx₀ne
        have hsub : (Xn.filter (fun x => x.1 = p.1 ∧ x.2.1 = p.2))
            ⊆ (T A).filter (fun x => x.1 = p.1 ∧ x.2.1 = p.2 ∧
              G0val P (tripSum x : ℤ) (tripPSum P x) = 0) := by
          intro x hx
          have hx' : x ∈ Xn.filter (fun x => x.1 = p.1 ∧ x.2.1 = p.2) := by simpa using hx
          rw [hXn, Finset.mem_filter] at hx'
          have hxXf : x ∈ X.filter (fun x =>
              3 * P.coeff 3 * ((x.1 : ℤ) + (x.2.1 : ℤ)) + 2 * P.coeff 2 ≠ 0) := hx'.1
          have hxX : x ∈ X := (Finset.mem_filter.mp hxXf).1
          rw [hX, Finset.mem_filter] at hxX
          have hgoal : x ∈ (T A).filter (fun x => x.1 = p.1 ∧ x.2.1 = p.2 ∧
              G0val P (tripSum x : ℤ) (tripPSum P x) = 0) := by
            rw [Finset.mem_filter]
            exact ⟨hxX.1, hx'.2.1, hx'.2.2, hxX.2⟩
          simpa using hgoal
        have hle2 := G0_pair_le_two P hdeg A hz
        exact le_trans (Finset.card_le_card hsub) hle2
      · have hXe : (Xn.filter (fun x => x.1 = p.1 ∧ x.2.1 = p.2)) = ∅ :=
          Finset.not_nonempty_iff_eq_empty.mp hne
        rw [hXe]
        norm_num
    have hmain := Finset.card_le_mul_card_image_of_maps_to
      (f := fun x : ℕ × ℕ × ℕ => (x.1, x.2.1)) hmap 2 hfib
    simpa [hXn, Finset.card_product] using hmain
  have hres : X.card ≤ 3 * (A.card * A.card) := by
    calc X.card = Xz.card + Xn.card := hpart
      _ ≤ (E P A).card + 2 * (A.card * A.card) := by
          refine Nat.add_le_add ?_ ?_
          · exact Finset.card_le_card hXzE
          · exact hXn_le
      _ ≤ A.card * A.card + 2 * (A.card * A.card) := by
          refine Nat.add_le_add_right ?_ _
          exact E_card_le P hdeg A
      _ = 3 * (A.card * A.card) := by ring
  simpa [hX] using hres

/-- |G0| 的常数界系数。 -/
def C_G (P : ℤ[X]) : ℕ :=
  16 * (P.coeff 2).natAbs ^ 3
    + 4 * (9 * (P.coeff 3).natAbs + 2 * (P.coeff 2).natAbs) ^ 3
    + 12 * (P.coeff 2).natAbs * (9 * (P.coeff 3).natAbs + 2 * (P.coeff 2).natAbs) ^ 2
    + 324 * (P.coeff 3).natAbs ^ 2 * (P.coeff 1).natAbs
    + 324 * (P.coeff 3).natAbs ^ 2 * (P.coeff 0).natAbs
    + 324 * (P.coeff 3).natAbs ^ 2 * coefSum P

/-- |G0(S,t)| ≤ C_G · M³（S、t 来自 A ⊆ [1,M] 的三元组）。 -/
lemma G0_natAbs_le (P : ℤ[X]) (hdeg : P.natDegree = 3) {M : ℕ} (hM : 1 ≤ M) {a b c : ℕ}
    (ha : a ≤ M) (hb : b ≤ M) (hc : c ≤ M) :
    (G0val P ((a : ℤ) + (b : ℤ) + (c : ℤ)) (P.eval (a : ℤ) + P.eval (b : ℤ) + P.eval (c : ℤ))).natAbs
      ≤ C_G P * M ^ 3 := by
  set S : ℤ := (a : ℤ) + (b : ℤ) + (c : ℤ) with hS
  set t : ℤ := P.eval (a : ℤ) + P.eval (b : ℤ) + P.eval (c : ℤ) with ht
  have hSpos : 0 ≤ S := by
    rw [hS]
    positivity
  have hSle : S.natAbs ≤ 3 * M := by
    rw [hS]
    have hsum : ((a : ℤ) + (b : ℤ) + (c : ℤ)) = ((a + b + c : ℕ) : ℤ) := by norm_num
    rw [hsum]
    simp
    have habc : a + b + c ≤ 3 * M := by omega
    exact habc
  have htle : t.natAbs ≤ 3 * (coefSum P * M ^ 3) := by
    have ha' := eval_natAbs_le hdeg hM ha
    have hb' := eval_natAbs_le hdeg hM hb
    have hc' := eval_natAbs_le hdeg hM hc
    have h1 := Int.natAbs_add_le (P.eval (a : ℤ)) (P.eval (b : ℤ))
    have h2 := Int.natAbs_add_le (P.eval (a : ℤ) + P.eval (b : ℤ)) (P.eval (c : ℤ))
    rw [ht]
    calc (P.eval (a : ℤ) + P.eval (b : ℤ) + P.eval (c : ℤ)).natAbs
        ≤ (P.eval (a : ℤ) + P.eval (b : ℤ)).natAbs + (P.eval (c : ℤ)).natAbs := h2
      _ ≤ (P.eval (a : ℤ)).natAbs + (P.eval (b : ℤ)).natAbs + (P.eval (c : ℤ)).natAbs :=
          Nat.add_le_add_right h1 _
      _ ≤ 3 * (coefSum P * M ^ 3) := by omega
  have hZ : (3 * P.coeff 3 * S + 2 * P.coeff 2).natAbs
      ≤ (9 * (P.coeff 3).natAbs + 2 * (P.coeff 2).natAbs) * M := by
    have h1 := Int.natAbs_add_le (3 * P.coeff 3 * S) (2 * P.coeff 2)
    have h2 : (3 * P.coeff 3 * S).natAbs = 3 * (P.coeff 3).natAbs * S.natAbs := by
      rw [Int.natAbs_mul, Int.natAbs_mul]
      simp
    have h3 : (2 * P.coeff 2).natAbs = 2 * (P.coeff 2).natAbs := by
      rw [Int.natAbs_mul]
      simp
    calc (3 * P.coeff 3 * S + 2 * P.coeff 2).natAbs
        ≤ (3 * P.coeff 3 * S).natAbs + (2 * P.coeff 2).natAbs := h1
      _ = 3 * (P.coeff 3).natAbs * S.natAbs + 2 * (P.coeff 2).natAbs := by rw [h2, h3]
      _ ≤ 3 * (P.coeff 3).natAbs * (3 * M) + 2 * (P.coeff 2).natAbs := by
          refine Nat.add_le_add_right ?_ _
          exact Nat.mul_le_mul_left _ hSle
      _ ≤ 9 * (P.coeff 3).natAbs * M + 2 * (P.coeff 2).natAbs * M := by
          have hm : 2 * (P.coeff 2).natAbs ≤ 2 * (P.coeff 2).natAbs * M := by
            calc 2 * (P.coeff 2).natAbs = 2 * (P.coeff 2).natAbs * 1 := by simp
              _ ≤ 2 * (P.coeff 2).natAbs * M := Nat.mul_le_mul_left _ hM
          have h9 : 3 * (P.coeff 3).natAbs * (3 * M) = 9 * (P.coeff 3).natAbs * M := by ring
          rw [h9]
          exact Nat.add_le_add (le_rfl) hm
      _ = (9 * (P.coeff 3).natAbs + 2 * (P.coeff 2).natAbs) * M := by ring
  have h1 : (16 * (P.coeff 2) ^ 3).natAbs = 16 * (P.coeff 2).natAbs ^ 3 := by
    rw [Int.natAbs_mul, Int.natAbs_pow]
    simp
  have h2 : (4 * (3 * P.coeff 3 * S + 2 * P.coeff 2) ^ 3).natAbs
      = 4 * (3 * P.coeff 3 * S + 2 * P.coeff 2).natAbs ^ 3 := by
    rw [Int.natAbs_mul, Int.natAbs_pow]
    simp
  have h3 : (12 * P.coeff 2 * (3 * P.coeff 3 * S + 2 * P.coeff 2) ^ 2).natAbs
      = 12 * (P.coeff 2).natAbs * (3 * P.coeff 3 * S + 2 * P.coeff 2).natAbs ^ 2 := by
    rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_pow]
    simp
  have h4 : (108 * (P.coeff 3) ^ 2 * P.coeff 1 * S).natAbs
      = 108 * (P.coeff 3).natAbs ^ 2 * (P.coeff 1).natAbs * S.natAbs := by
    rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_pow]
    simp
  have h5 : (324 * (P.coeff 3) ^ 2 * P.coeff 0).natAbs
      = 324 * (P.coeff 3).natAbs ^ 2 * (P.coeff 0).natAbs := by
    rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_pow]
    simp
  have h6 : (108 * (P.coeff 3) ^ 2 * t).natAbs = 108 * (P.coeff 3).natAbs ^ 2 * t.natAbs := by
    rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_pow]
    simp
  have hZ3 : (3 * P.coeff 3 * S + 2 * P.coeff 2).natAbs ^ 3
      ≤ ((9 * (P.coeff 3).natAbs + 2 * (P.coeff 2).natAbs) * M) ^ 3 :=
    Nat.pow_le_pow_left hZ 3
  have hZ2 : (3 * P.coeff 3 * S + 2 * P.coeff 2).natAbs ^ 2
      ≤ ((9 * (P.coeff 3).natAbs + 2 * (P.coeff 2).natAbs) * M) ^ 2 :=
    Nat.pow_le_pow_left hZ 2
  have hsub := Int.natAbs_sub_le
    (16 * (P.coeff 2) ^ 3 + 4 * (3 * P.coeff 3 * S + 2 * P.coeff 2) ^ 3
      + 12 * P.coeff 2 * (3 * P.coeff 3 * S + 2 * P.coeff 2) ^ 2
      + 108 * (P.coeff 3) ^ 2 * P.coeff 1 * S + 324 * (P.coeff 3) ^ 2 * P.coeff 0)
    (108 * (P.coeff 3) ^ 2 * t)
  have hA4 := Int.natAbs_add_le
    (16 * (P.coeff 2) ^ 3 + 4 * (3 * P.coeff 3 * S + 2 * P.coeff 2) ^ 3
      + 12 * P.coeff 2 * (3 * P.coeff 3 * S + 2 * P.coeff 2) ^ 2
      + 108 * (P.coeff 3) ^ 2 * P.coeff 1 * S)
    (324 * (P.coeff 3) ^ 2 * P.coeff 0)
  have hA3 := Int.natAbs_add_le
    (16 * (P.coeff 2) ^ 3 + 4 * (3 * P.coeff 3 * S + 2 * P.coeff 2) ^ 3
      + 12 * P.coeff 2 * (3 * P.coeff 3 * S + 2 * P.coeff 2) ^ 2)
    (108 * (P.coeff 3) ^ 2 * P.coeff 1 * S)
  have hA2 := Int.natAbs_add_le
    (16 * (P.coeff 2) ^ 3 + 4 * (3 * P.coeff 3 * S + 2 * P.coeff 2) ^ 3)
    (12 * P.coeff 2 * (3 * P.coeff 3 * S + 2 * P.coeff 2) ^ 2)
  have hA1 := Int.natAbs_add_le
    (16 * (P.coeff 2) ^ 3) (4 * (3 * P.coeff 3 * S + 2 * P.coeff 2) ^ 3)
  have hG : (G0val P S t).natAbs
      ≤ 16 * (P.coeff 2).natAbs ^ 3
        + 4 * ((9 * (P.coeff 3).natAbs + 2 * (P.coeff 2).natAbs) * M) ^ 3
        + 12 * (P.coeff 2).natAbs * ((9 * (P.coeff 3).natAbs + 2 * (P.coeff 2).natAbs) * M) ^ 2
        + 108 * (P.coeff 3).natAbs ^ 2 * (P.coeff 1).natAbs * (3 * M)
        + 324 * (P.coeff 3).natAbs ^ 2 * (P.coeff 0).natAbs
        + 108 * (P.coeff 3).natAbs ^ 2 * (3 * (coefSum P * M ^ 3)) := by
    unfold G0val
    have hstep0 : (16 * (P.coeff 2) ^ 3 + 4 * (3 * P.coeff 3 * S + 2 * P.coeff 2) ^ 3
            + 12 * P.coeff 2 * (3 * P.coeff 3 * S + 2 * P.coeff 2) ^ 2
            + 108 * (P.coeff 3) ^ 2 * P.coeff 1 * S + 324 * (P.coeff 3) ^ 2 * P.coeff 0
            - 108 * (P.coeff 3) ^ 2 * t).natAbs
        ≤ (16 * (P.coeff 2) ^ 3).natAbs + (4 * (3 * P.coeff 3 * S + 2 * P.coeff 2) ^ 3).natAbs
            + (12 * P.coeff 2 * (3 * P.coeff 3 * S + 2 * P.coeff 2) ^ 2).natAbs
            + (108 * (P.coeff 3) ^ 2 * P.coeff 1 * S).natAbs
            + (324 * (P.coeff 3) ^ 2 * P.coeff 0).natAbs + (108 * (P.coeff 3) ^ 2 * t).natAbs := by
      omega
    have hstep1 : (16 * (P.coeff 2) ^ 3).natAbs + (4 * (3 * P.coeff 3 * S + 2 * P.coeff 2) ^ 3).natAbs
            + (12 * P.coeff 2 * (3 * P.coeff 3 * S + 2 * P.coeff 2) ^ 2).natAbs
            + (108 * (P.coeff 3) ^ 2 * P.coeff 1 * S).natAbs
            + (324 * (P.coeff 3) ^ 2 * P.coeff 0).natAbs + (108 * (P.coeff 3) ^ 2 * t).natAbs
        ≤ 16 * (P.coeff 2).natAbs ^ 3
            + 4 * ((9 * (P.coeff 3).natAbs + 2 * (P.coeff 2).natAbs) * M) ^ 3
            + 12 * (P.coeff 2).natAbs * ((9 * (P.coeff 3).natAbs + 2 * (P.coeff 2).natAbs) * M) ^ 2
            + 108 * (P.coeff 3).natAbs ^ 2 * (P.coeff 1).natAbs * (3 * M)
            + 324 * (P.coeff 3).natAbs ^ 2 * (P.coeff 0).natAbs
            + 108 * (P.coeff 3).natAbs ^ 2 * (3 * (coefSum P * M ^ 3)) := by
      have hZ3' : 4 * (3 * P.coeff 3 * S + 2 * P.coeff 2).natAbs ^ 3
          ≤ 4 * ((9 * (P.coeff 3).natAbs + 2 * (P.coeff 2).natAbs) * M) ^ 3 :=
        Nat.mul_le_mul_left 4 hZ3
      have hZ2' : 12 * (P.coeff 2).natAbs * (3 * P.coeff 3 * S + 2 * P.coeff 2).natAbs ^ 2
          ≤ 12 * (P.coeff 2).natAbs * ((9 * (P.coeff 3).natAbs + 2 * (P.coeff 2).natAbs) * M) ^ 2 :=
        Nat.mul_le_mul_left (12 * (P.coeff 2).natAbs) hZ2
      have hS' : 108 * (P.coeff 3).natAbs ^ 2 * (P.coeff 1).natAbs * S.natAbs
          ≤ 108 * (P.coeff 3).natAbs ^ 2 * (P.coeff 1).natAbs * (3 * M) :=
        Nat.mul_le_mul_left (108 * (P.coeff 3).natAbs ^ 2 * (P.coeff 1).natAbs) hSle
      have ht' : 108 * (P.coeff 3).natAbs ^ 2 * t.natAbs
          ≤ 108 * (P.coeff 3).natAbs ^ 2 * (3 * (coefSum P * M ^ 3)) :=
        Nat.mul_le_mul_left (108 * (P.coeff 3).natAbs ^ 2) htle
      rw [h1, h2, h3, h4, h5, h6]
      omega
    exact le_trans hstep0 hstep1
  have hfin : 16 * (P.coeff 2).natAbs ^ 3
        + 4 * ((9 * (P.coeff 3).natAbs + 2 * (P.coeff 2).natAbs) * M) ^ 3
        + 12 * (P.coeff 2).natAbs * ((9 * (P.coeff 3).natAbs + 2 * (P.coeff 2).natAbs) * M) ^ 2
        + 108 * (P.coeff 3).natAbs ^ 2 * (P.coeff 1).natAbs * (3 * M)
        + 324 * (P.coeff 3).natAbs ^ 2 * (P.coeff 0).natAbs
        + 108 * (P.coeff 3).natAbs ^ 2 * (3 * (coefSum P * M ^ 3))
      ≤ C_G P * M ^ 3 := by
    unfold C_G
    have hM13 : M ≤ M ^ 3 := by
      have h := pow_le_pow_right₀ (a := M) hM (by norm_num : 1 ≤ 3)
      simpa using h
    have hM3₁ : 1 ≤ M ^ 3 := le_trans hM hM13
    have hM2₃ : M ^ 2 ≤ M ^ 3 := by
      have h := pow_le_pow_right₀ (a := M) hM (by norm_num : 2 ≤ 3)
      simpa using h
    have ht1 : 16 * (P.coeff 2).natAbs ^ 3 ≤ 16 * (P.coeff 2).natAbs ^ 3 * M ^ 3 := by
      calc 16 * (P.coeff 2).natAbs ^ 3 = 16 * (P.coeff 2).natAbs ^ 3 * 1 := by simp
        _ ≤ 16 * (P.coeff 2).natAbs ^ 3 * M ^ 3 := Nat.mul_le_mul_left _ hM3₁
    have ht2 : 4 * ((9 * (P.coeff 3).natAbs + 2 * (P.coeff 2).natAbs) * M) ^ 3
        = 4 * (9 * (P.coeff 3).natAbs + 2 * (P.coeff 2).natAbs) ^ 3 * M ^ 3 := by ring
    have ht3 : 12 * (P.coeff 2).natAbs * ((9 * (P.coeff 3).natAbs + 2 * (P.coeff 2).natAbs) * M) ^ 2
        ≤ 12 * (P.coeff 2).natAbs * (9 * (P.coeff 3).natAbs + 2 * (P.coeff 2).natAbs) ^ 2 * M ^ 3 := by
      have hx : 12 * (P.coeff 2).natAbs * ((9 * (P.coeff 3).natAbs + 2 * (P.coeff 2).natAbs) * M) ^ 2
          = 12 * (P.coeff 2).natAbs * (9 * (P.coeff 3).natAbs + 2 * (P.coeff 2).natAbs) ^ 2 * M ^ 2 := by
        ring
      rw [hx]
      exact Nat.mul_le_mul_left _ hM2₃
    have ht4 : 108 * (P.coeff 3).natAbs ^ 2 * (P.coeff 1).natAbs * (3 * M)
        ≤ 324 * (P.coeff 3).natAbs ^ 2 * (P.coeff 1).natAbs * M ^ 3 := by
      have hx : 108 * (P.coeff 3).natAbs ^ 2 * (P.coeff 1).natAbs * (3 * M)
          = 324 * (P.coeff 3).natAbs ^ 2 * (P.coeff 1).natAbs * M := by ring
      rw [hx]
      exact Nat.mul_le_mul_left _ hM13
    have ht5 : 324 * (P.coeff 3).natAbs ^ 2 * (P.coeff 0).natAbs
        ≤ 324 * (P.coeff 3).natAbs ^ 2 * (P.coeff 0).natAbs * M ^ 3 := by
      calc 324 * (P.coeff 3).natAbs ^ 2 * (P.coeff 0).natAbs
          = 324 * (P.coeff 3).natAbs ^ 2 * (P.coeff 0).natAbs * 1 := by simp
        _ ≤ 324 * (P.coeff 3).natAbs ^ 2 * (P.coeff 0).natAbs * M ^ 3 := Nat.mul_le_mul_left _ hM3₁
    have ht6 : 108 * (P.coeff 3).natAbs ^ 2 * (3 * (coefSum P * M ^ 3))
        ≤ 324 * (P.coeff 3).natAbs ^ 2 * coefSum P * M ^ 3 := by
      have hx : 108 * (P.coeff 3).natAbs ^ 2 * (3 * (coefSum P * M ^ 3))
          = 324 * (P.coeff 3).natAbs ^ 2 * coefSum P * M ^ 3 := by ring
      rw [hx]
    rw [show (16 * (P.coeff 2).natAbs ^ 3 + 4 * (9 * (P.coeff 3).natAbs + 2 * (P.coeff 2).natAbs) ^ 3
        + 12 * (P.coeff 2).natAbs * (9 * (P.coeff 3).natAbs + 2 * (P.coeff 2).natAbs) ^ 2
        + 324 * (P.coeff 3).natAbs ^ 2 * (P.coeff 1).natAbs
        + 324 * (P.coeff 3).natAbs ^ 2 * (P.coeff 0).natAbs
        + 324 * (P.coeff 3).natAbs ^ 2 * coefSum P) * M ^ 3
        = 16 * (P.coeff 2).natAbs ^ 3 * M ^ 3
          + 4 * (9 * (P.coeff 3).natAbs + 2 * (P.coeff 2).natAbs) ^ 3 * M ^ 3
          + 12 * (P.coeff 2).natAbs * (9 * (P.coeff 3).natAbs + 2 * (P.coeff 2).natAbs) ^ 2 * M ^ 3
          + 324 * (P.coeff 3).natAbs ^ 2 * (P.coeff 1).natAbs * M ^ 3
          + 324 * (P.coeff 3).natAbs ^ 2 * (P.coeff 0).natAbs * M ^ 3
          + 324 * (P.coeff 3).natAbs ^ 2 * coefSum P * M ^ 3 by ring]
    omega
  rw [hS, ht]
  calc (G0val P S t).natAbs
      ≤ 16 * (P.coeff 2).natAbs ^ 3
        + 4 * ((9 * (P.coeff 3).natAbs + 2 * (P.coeff 2).natAbs) * M) ^ 3
        + 12 * (P.coeff 2).natAbs * ((9 * (P.coeff 3).natAbs + 2 * (P.coeff 2).natAbs) * M) ^ 2
        + 108 * (P.coeff 3).natAbs ^ 2 * (P.coeff 1).natAbs * (3 * M)
        + 324 * (P.coeff 3).natAbs ^ 2 * (P.coeff 0).natAbs
        + 108 * (P.coeff 3).natAbs ^ 2 * (3 * (coefSum P * M ^ 3)) := hG
    _ ≤ C_G P * M ^ 3 := hfin

/-- 逐点 τ 界：4τ(|G0|)·1[G0≠0] ≤ 4·Cτ·(C_G·M³)^{ε/3}。 -/
lemma tau_bound_pointwise (P : ℤ[X]) (hdeg : P.natDegree = 3) {M : ℕ} (hM : 1 ≤ M)
    (A : Finset ℕ) (hA : A ⊆ Finset.Icc 1 M) (ε : ℝ) (hε : 0 < ε) (Cτ : ℝ) (hCτpos : 0 < Cτ)
    (hCτ : ∀ n : ℕ, 1 ≤ n → ((Nat.divisors n).card : ℝ) ≤ Cτ * (n : ℝ) ^ (ε / 3))
    (x : ℕ × ℕ × ℕ) (hx : x ∈ T A) :
    ((4 * (Nat.divisors (G0val P (sigma P x).1 (sigma P x).2).natAbs).card
        * (if G0val P (sigma P x).1 (sigma P x).2 = 0 then 0 else 1) : ℕ) : ℝ)
      ≤ 4 * Cτ * ((C_G P * M ^ 3 : ℕ) : ℝ) ^ (ε / 3) := by
  by_cases hG0 : G0val P (sigma P x).1 (sigma P x).2 = 0
  · have h0 : ((4 * (Nat.divisors (G0val P (sigma P x).1 (sigma P x).2).natAbs).card
        * (if G0val P (sigma P x).1 (sigma P x).2 = 0 then 0 else 1) : ℕ) : ℝ) = 0 := by
      simp [hG0]
    rw [h0]
    positivity
  · have h1 : ((4 * (Nat.divisors (G0val P (sigma P x).1 (sigma P x).2).natAbs).card
        * (if G0val P (sigma P x).1 (sigma P x).2 = 0 then 0 else 1) : ℕ) : ℝ)
        = 4 * ((Nat.divisors (G0val P (sigma P x).1 (sigma P x).2).natAbs).card : ℝ) := by
      simp [hG0]
    rw [h1]
    have hnpos : 1 ≤ (G0val P (sigma P x).1 (sigma P x).2).natAbs := by
      exact Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hG0)
    have hτ := hCτ (G0val P (sigma P x).1 (sigma P x).2).natAbs hnpos
    have hG0bd : (G0val P (sigma P x).1 (sigma P x).2).natAbs ≤ C_G P * M ^ 3 := by
      have hxcomp : x.1 ∈ A ∧ x.2.1 ∈ A ∧ x.2.2 ∈ A := by
        have hxx : x ∈ A ×ˢ (A ×ˢ A) := by simpa [T] using hx
        rcases Finset.mem_product.mp hxx with ⟨h1, h2⟩
        rcases Finset.mem_product.mp h2 with ⟨h21, h22⟩
        exact ⟨h1, h21, h22⟩
      have hx1M : x.1 ≤ M := (Finset.mem_Icc.mp (hA hxcomp.1)).2
      have hx2M : x.2.1 ≤ M := (Finset.mem_Icc.mp (hA hxcomp.2.1)).2
      have hx3M : x.2.2 ≤ M := (Finset.mem_Icc.mp (hA hxcomp.2.2)).2
      simpa [sigma, tripSum, tripPSum] using
        (G0_natAbs_le P hdeg hM hx1M hx2M hx3M :
          (G0val P ((x.1 : ℤ) + (x.2.1 : ℤ) + (x.2.2 : ℤ))
            (P.eval (x.1 : ℤ) + P.eval (x.2.1 : ℤ) + P.eval (x.2.2 : ℤ))).natAbs ≤ C_G P * M ^ 3)
    have hcast : ((G0val P (sigma P x).1 (sigma P x).2).natAbs : ℝ) ≤ ((C_G P * M ^ 3 : ℕ) : ℝ) := by
      exact_mod_cast hG0bd
    have hδ : 0 ≤ ε / 3 := by linarith
    have hrpow : ((G0val P (sigma P x).1 (sigma P x).2).natAbs : ℝ) ^ (ε / 3)
        ≤ ((C_G P * M ^ 3 : ℕ) : ℝ) ^ (ε / 3) := by
      refine Real.rpow_le_rpow (Nat.cast_nonneg _) hcast hδ
    have hτ' : ((Nat.divisors (G0val P (sigma P x).1 (sigma P x).2).natAbs).card : ℝ)
        ≤ Cτ * ((C_G P * M ^ 3 : ℕ) : ℝ) ^ (ε / 3) := by
      calc ((Nat.divisors (G0val P (sigma P x).1 (sigma P x).2).natAbs).card : ℝ)
          ≤ Cτ * ((G0val P (sigma P x).1 (sigma P x).2).natAbs : ℝ) ^ (ε / 3) := hτ
        _ ≤ Cτ * ((C_G P * M ^ 3 : ℕ) : ℝ) ^ (ε / 3) :=
            mul_le_mul_of_nonneg_left hrpow hCτpos.le
    nlinarith [hτ']

/-- 纤维中 z ≠ 0 部分的逐点界（ℕ）。 -/
lemma fiber_nonzero_bound_pointwise (P : ℤ[X]) (hdeg : P.natDegree = 3) (A : Finset ℕ)
    (x : ℕ × ℕ × ℕ) :
    ((Fiber P A (sigma P x)).filter (fun y => zval P y ≠ 0)).card ≤
      4 * (Nat.divisors (G0val P (sigma P x).1 (sigma P x).2).natAbs).card
        * (if G0val P (sigma P x).1 (sigma P x).2 = 0 then 0 else 1)
      + 4 * A.card * (if G0val P (sigma P x).1 (sigma P x).2 = 0 then 1 else 0) := by
  by_cases hG0 : G0val P (sigma P x).1 (sigma P x).2 = 0
  · simp [hG0]
    have hle' : ((Fiber P A ((sigma P x).1, (sigma P x).2)).filter (fun y => zval P y ≠ 0)).card
        ≤ (Fiber P A ((sigma P x).1, (sigma P x).2)).card :=
      Finset.card_le_card (Finset.filter_subset _ _)
    have h3n' : (Fiber P A ((sigma P x).1, (sigma P x).2)).card ≤ 3 * A.card :=
      fiber_card_le_3n P hdeg A (S := (sigma P x).1) (t := (sigma P x).2)
    change ((Fiber P A ((sigma P x).1, (sigma P x).2)).filter (fun y => zval P y ≠ 0)).card
      ≤ 4 * A.card
    omega
  · simp [hG0]
    exact fiber_nonzero_part_le_4tau P hdeg A hG0

/-- 双重计数：Σ_x #(F_{σ(x)}∩E) = Σ_{y∈E} r_{σ(y)}。 -/
lemma sum_card_inter_E_eq (P : Polynomial ℤ) (A : Finset ℕ) :
    (∑ x ∈ T A, ((Fiber P A (sigma P x)).filter (fun y => zval P y = 0)).card)
      = ∑ y ∈ E P A, (Fiber P A (sigma P y)).card := by
  classical
  calc (∑ x ∈ T A, ((Fiber P A (sigma P x)).filter (fun y => zval P y = 0)).card)
      = ∑ x ∈ T A, ∑ y ∈ T A, (if sigma P y = sigma P x ∧ zval P y = 0 then 1 else 0) := by
          refine Finset.sum_congr rfl ?_
          intro x hx
          have h1 : ((Fiber P A (sigma P x)).filter (fun y => zval P y = 0)).card
              = ∑ y ∈ Fiber P A (sigma P x), (if zval P y = 0 then 1 else 0) := by
            exact (Finset.sum_boole (s := Fiber P A (sigma P x)) (p := fun y => zval P y = 0)).symm
          rw [h1]
          rw [Fiber, Finset.sum_filter (s := T A) (p := fun y => sigma P y = sigma P x)
            (f := fun y => (if zval P y = 0 then 1 else 0))]
          refine Finset.sum_congr rfl ?_
          intro y hy
          by_cases hz : zval P y = 0
          · simp [hz, eq_comm]
          · simp [hz]
      _ = ∑ y ∈ T A, ∑ x ∈ T A, (if sigma P y = sigma P x ∧ zval P y = 0 then 1 else 0) := by
          rw [Finset.sum_comm]
      _ = ∑ y ∈ T A, (if zval P y = 0 then
          (∑ x ∈ T A, (if sigma P x = sigma P y then 1 else 0)) else 0) := by
          refine Finset.sum_congr rfl ?_
          intro y hy
          by_cases hz : zval P y = 0
          · simp [hz, eq_comm]
          · simp [hz]
      _ = ∑ y ∈ T A, (if zval P y = 0 then (Fiber P A (sigma P y)).card else 0) := by
          refine Finset.sum_congr rfl ?_
          intro y hy
          by_cases hz : zval P y = 0
          · simp only [hz, ite_true]
            rw [Finset.sum_boole (s := T A) (p := fun x => sigma P x = sigma P y)]
            rfl
          · simp [hz]
      _ = ∑ y ∈ E P A, (Fiber P A (sigma P y)).card := by
          rw [← Finset.sum_filter (s := T A) (p := fun y => zval P y = 0)]
          rfl

end J3CDW

end GoldbachCircleToolkit.CubicLayerDivisor
