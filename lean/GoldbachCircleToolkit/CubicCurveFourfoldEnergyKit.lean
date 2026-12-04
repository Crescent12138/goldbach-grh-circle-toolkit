/-
Copyright (c) 2026 ElixirTradingSystem. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Two-dimensional fourfold energy on a cubic curve, and the exact inequality
`J4 <= |A|^2 * J3`.

The CDW reference behind the surrounding family is Adam Cushman, Ciprian Demeter
and Shukun Wu, `Near optimal three-fold additive energy bound for points on
convex curves`, arXiv:2608.12316 [math.CA] (v3, 24 Aug 2026); that paper proves
the THREEFOLD bound, so the fourfold identity `J4 <= |A|^2 * J3` and the
4-vs-4 theorem below are NOT its theorems. Nothing is copied from it; see
`docs/attribution.d/CubicCurveFourfoldEnergyKit.md`. The related upstream issue
`CGandGameEngineLearner/goldbach-proofs#7953` is NOT closed or solved here.

For every integral cubic `P`, every `eps > 0` there is `C > 0` such that for
every `M >= 2` and every `A subset [1, M]`

  `#{(x, y) in (A^4)^2 : sum x = sum y and sum P(x) = sum P(y)} <= C * M^eps * |A|^5`

(`two_dim_quad_energy_le`). The mechanism is the exact fibre identity
`J4_le_sq_mul_J3`: every solution of the fourfold layer system splits as a free
choice of one coordinate together with a solution of the threefold system on the
shifted layer, hence `J4 <= |A|^2 * J3`, and the threefold bound of
`CubicCurveThreefoldEnergyKit` closes the estimate.

Provenance: written from scratch by the contributor handle `ElixirTradingSystem`
as the fourfold companion of the same independent elementary proof of the cubic
case of the CDW theorem.

Relation to existing toolkit modules: `J4_le_sq_mul_J3` is proved here for the
two-condition (sum and sum-of-P) cubic setting; the repository's quadratic
two-condition energies (`PolynomialEnergyKit.vinogradov2DEnergy_two_le`,
`PolynomialEnergyKit.vinogradov2DEnergy_three_le`) and the one-condition
`PolynomialMomentBarrierKit.collisionCount_eq_sum_fiber_sq` do not provide this
cubic fourfold count.

公理审计：仅 [propext, Classical.choice, Quot.sound]；打印命令与逐条结果见
`docs/attribution.d/CubicCurveFourfoldEnergyKit.md`。
-/

import Mathlib
import GoldbachCircleToolkit.CubicLayerDivisorKit
import GoldbachCircleToolkit.CubicCurveThreefoldEnergyKit

open Finset Polynomial
open GoldbachCircleToolkit.CubicLayerDivisor
open GoldbachCircleToolkit.CubicLayerDivisor.J3CDW
open GoldbachCircleToolkit.CubicCurveThreefold

namespace GoldbachCircleToolkit.CubicCurveFourfold

/- ============================================================
   第 6 部分：二维四重能量的上界 J₄ ≤ C·M^ε·|A|⁵
   ============================================================ -/

open Finset

namespace Quad2D

/-- 四元组的坐标和。 -/
def quadSum (x : ℕ × ℕ × ℕ × ℕ) : ℕ := x.1 + x.2.1 + x.2.2.1 + x.2.2.2

/-- 四元组的 P 值和。 -/
def quadPSum (P : Polynomial ℤ) (x : ℕ × ℕ × ℕ × ℕ) : ℤ :=
  P.eval (x.1 : ℤ) + P.eval (x.2.1 : ℤ) + P.eval (x.2.2.1 : ℤ) + P.eval (x.2.2.2 : ℤ)

/-- 四元组的层标签 (Σx, ΣP(x))。 -/
def quadSig (P : Polynomial ℤ) (x : ℕ × ℕ × ℕ × ℕ) : ℤ × ℤ :=
  ((quadSum x : ℤ), quadPSum P x)

/-- 单元标签 e(a) = (a, P(a))。 -/
def eP (P : Polynomial ℤ) (a : ℕ) : ℤ × ℤ := ((a : ℤ), P.eval (a : ℤ))

/-- 四元组集合 A⁴（右结合形式 A × A³）。 -/
def Quad (A : Finset ℕ) : Finset (ℕ × ℕ × ℕ × ℕ) := A ×ˢ A ×ˢ A ×ˢ A

/-- 四元层纤维 {(x₁,x₂,x₃,x₄) ∈ A⁴ : Σx = σ₁, ΣP(x) = σ₂}。 -/
def QuadFiber (P : Polynomial ℤ) (A : Finset ℕ) (σ₀ : ℤ × ℤ) : Finset (ℕ × ℕ × ℕ × ℕ) :=
  (Quad A).filter (fun x => quadSig P x = σ₀)

/-- 四元纤维的大小 R(σ)。 -/
def R4 (P : Polynomial ℤ) (A : Finset ℕ) (σ : ℤ × ℤ) : ℕ := (QuadFiber P A σ).card

/-- 三元纤维的大小 r(τ)（沿用 J3CDW 的 Fiber）。 -/
def r3 (P : Polynomial ℤ) (A : Finset ℕ) (τ : ℤ × ℤ) : ℕ := (J3CDW.Fiber P A τ).card

/-- 四元层标签集合 Σ₄ = quadSig(A⁴)。 -/
def Sig4 (P : Polynomial ℤ) (A : Finset ℕ) : Finset (ℤ × ℤ) := (Quad A).image (quadSig P)

/-- 三元层标签集合 Σ₃ = sigma(A³)。 -/
def Sig3 (P : Polynomial ℤ) (A : Finset ℕ) : Finset (ℤ × ℤ) :=
  (J3CDW.T A).image (J3CDW.sigma P)

lemma quad_eq_prod (A : Finset ℕ) : Quad A = A ×ˢ J3CDW.T A := rfl

/-- 拆解：quadSig(a, y) = e(a) + sigma(y)。 -/
lemma quadSig_mk (P : Polynomial ℤ) (a : ℕ) (y : ℕ × ℕ × ℕ) :
    quadSig P (a, y) = eP P a + J3CDW.sigma P y := by
  refine Prod.ext ?_ ?_
  · simp only [quadSig, quadSum, eP, J3CDW.sigma, J3CDW.tripSum, Prod.fst_add]
    push_cast
    ring
  · simp only [quadSig, quadPSum, eP, J3CDW.sigma, J3CDW.tripPSum, Prod.snd_add]
    ring

/-- 四元纤维按第一坐标展开成三元纤维之和：
`R(σ) = Σ_{a∈A} r(σ − e(a))`。 -/
lemma quadFiber_card_eq_sum (P : Polynomial ℤ) (A : Finset ℕ) (σ₀ : ℤ × ℤ) :
    (QuadFiber P A σ₀).card = ∑ a ∈ A, r3 P A (σ₀ - eP P a) := by
  classical
  have hQ : Quad A = A ×ˢ J3CDW.T A := quad_eq_prod A
  rw [QuadFiber, hQ, Finset.card_filter, Finset.sum_product]
  refine Finset.sum_congr rfl ?_
  intro a ha
  have hiff : ∀ y : ℕ × ℕ × ℕ,
      (quadSig P (a, y) = σ₀) ↔ (J3CDW.sigma P y = σ₀ - eP P a) := by
    intro y
    rw [quadSig_mk P a y, add_comm (eP P a) (J3CDW.sigma P y)]
    exact (eq_sub_iff_add_eq).symm
  simp only [hiff, r3, J3CDW.Fiber]
  rw [← Finset.card_filter]

/-- 不在 Σ₃ 中的标签，其三元纤维为空。 -/
lemma fiber_eq_empty_of_notMem (P : Polynomial ℤ) (A : Finset ℕ) {τ : ℤ × ℤ}
    (hτ : τ ∉ Sig3 P A) : J3CDW.Fiber P A τ = ∅ := by
  rw [J3CDW.Fiber]
  apply Finset.filter_false_of_mem
  intro y hy hysig
  exact hτ (hysig ▸ Finset.mem_image_of_mem (J3CDW.sigma P) hy)

lemma ite_mul_card {α : Type*} (s : Finset α) (p : α → Prop) [DecidablePred p] (c : ℕ) :
    ∑ x ∈ s, (if p x then c else 0) = c * (s.filter p).card := by
  rw [Finset.card_filter, Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro x _
  split_ifs <;> ring

/-- 按 f 的纤维重排求和。 -/
lemma sum_image_fiber {α β : Type*} [DecidableEq α] [DecidableEq β]
    (s : Finset α) (f : α → β) (h : β → ℕ) :
    ∑ x ∈ s, h (f x) = ∑ b ∈ s.image f, h b * (s.filter (fun x => f x = b)).card := by
  classical
  have key : ∀ x ∈ s, h (f x) = ∑ b ∈ s.image f, (if f x = b then h b else 0) := by
    intro x hx
    have h1 : ∑ b ∈ s.image f, (if f x = b then h b else 0)
        = (if f x = f x then h (f x) else 0) :=
      Finset.sum_eq_single (s := s.image f) (a := f x)
        (f := fun b => if f x = b then h b else 0)
        (fun b _ hb => by simp [Ne.symm hb])
        (fun hc => absurd (Finset.mem_image_of_mem f hx) hc)
    rw [h1]
    simp
  rw [Finset.sum_congr rfl key, Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro b hb
  rw [ite_mul_card]

/-- 平移求和的单调性：`Σ_{σ∈Q} f(σ − e) ≤ Σ_{τ∈T} f τ`，只要 `f` 在 T 之外为 0。 -/
lemma sum_shift_le {T Q : Finset (ℤ × ℤ)} (e : ℤ × ℤ) (f : ℤ × ℤ → ℕ)
    (hf : ∀ τ, τ ∉ T → f τ = 0) :
    ∑ σ ∈ Q, f (σ - e) ≤ ∑ τ ∈ T, f τ := by
  classical
  have hinj : Set.InjOn (fun σ : ℤ × ℤ => σ - e) ↑Q := by
    intro x _ y _ hxy
    have h2 : (fun σ : ℤ × ℤ => σ - e) x + e = (fun σ : ℤ × ℤ => σ - e) y + e :=
      congrArg (fun t => t + e) hxy
    simpa using h2
  have h1 : ∑ σ ∈ Q, f (σ - e) = ∑ τ ∈ Q.image (fun σ => σ - e), f τ := by
    rw [Finset.sum_image]
    intro x hx y hy hxy
    exact hinj hx hy hxy
  have h2 : ∑ τ ∈ T, f τ = ∑ τ ∈ Q.image (fun σ => σ - e) ∪ T, f τ := by
    refine Finset.sum_subset (s₁ := T) (s₂ := Q.image (fun σ => σ - e) ∪ T)
      (Finset.subset_union_right) ?_
    intro τ hτ hτnot
    exact hf τ hτnot
  rw [h1, h2]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_union_left)
    (fun _ _ _ => Nat.zero_le _)

/-- `J₄ = Σ_σ R(σ)²`。 -/
lemma J4_eq_sum_sq (P : Polynomial ℤ) (A : Finset ℕ) :
    (((Quad A) ×ˢ (Quad A)).filter (fun xy => quadSig P xy.1 = quadSig P xy.2)).card
      = ∑ σ ∈ Sig4 P A, R4 P A σ ^ 2 := by
  classical
  have hcc : collisionCount (Quad A) (quadSig P)
      = (((Quad A) ×ˢ (Quad A)).filter
          (fun xy => quadSig P xy.1 = quadSig P xy.2)).card := rfl
  rw [← hcc, collisionCount_eq_sum]
  calc ∑ x ∈ Quad A, ((Quad A).filter (fun y => quadSig P y = quadSig P x)).card
      = ∑ x ∈ Quad A, R4 P A (quadSig P x) :=
        Finset.sum_congr rfl (fun x _ => rfl)
    _ = ∑ σ ∈ (Quad A).image (quadSig P),
          R4 P A σ * ((Quad A).filter (fun x => quadSig P x = σ)).card :=
        sum_image_fiber (Quad A) (quadSig P) (R4 P A)
    _ = ∑ σ ∈ Sig4 P A, R4 P A σ ^ 2 := by
        refine Finset.sum_congr rfl ?_
        intro σ hσ
        rw [sq]
        rfl

/-- `J₃ = Σ_τ r(τ)²`。 -/
lemma J3_eq_sum_sq (P : Polynomial ℤ) (A : Finset ℕ) :
    (((J3CDW.T A) ×ˢ (J3CDW.T A)).filter
        (fun xy => J3CDW.sigma P xy.1 = J3CDW.sigma P xy.2)).card
      = ∑ τ ∈ Sig3 P A, r3 P A τ ^ 2 := by
  classical
  have hcc : collisionCount (J3CDW.T A) (J3CDW.sigma P)
      = (((J3CDW.T A) ×ˢ (J3CDW.T A)).filter
          (fun xy => J3CDW.sigma P xy.1 = J3CDW.sigma P xy.2)).card := rfl
  rw [← hcc, collisionCount_eq_sum]
  calc ∑ x ∈ J3CDW.T A, ((J3CDW.T A).filter (fun y => J3CDW.sigma P y = J3CDW.sigma P x)).card
      = ∑ x ∈ J3CDW.T A, r3 P A (J3CDW.sigma P x) :=
        Finset.sum_congr rfl (fun x _ => rfl)
    _ = ∑ τ ∈ (J3CDW.T A).image (J3CDW.sigma P),
          r3 P A τ * ((J3CDW.T A).filter (fun x => J3CDW.sigma P x = τ)).card :=
        sum_image_fiber (J3CDW.T A) (J3CDW.sigma P) (r3 P A)
    _ = ∑ τ ∈ Sig3 P A, r3 P A τ ^ 2 := by
        refine Finset.sum_congr rfl ?_
        intro τ hτ
        rw [sq]
        rfl

/-- 关键不等式 `J₄ ≤ |A|² · J₃`（Cauchy–Schwarz + 平移换元）。 -/
lemma J4_le_sq_mul_J3 (P : Polynomial ℤ) (A : Finset ℕ) :
    (((Quad A) ×ˢ (Quad A)).filter (fun xy => quadSig P xy.1 = quadSig P xy.2)).card
      ≤ A.card ^ 2 * (((J3CDW.T A) ×ˢ (J3CDW.T A)).filter
          (fun xy => J3CDW.sigma P xy.1 = J3CDW.sigma P xy.2)).card := by
  classical
  have hJ4 := J4_eq_sum_sq P A
  have hJ3 := J3_eq_sum_sq P A
  rw [hJ4, hJ3]
  have hR : ∀ σ : ℤ × ℤ, R4 P A σ = ∑ a ∈ A, r3 P A (σ - eP P a) :=
    fun σ => quadFiber_card_eq_sum P A σ
  have hCS : ∀ σ ∈ Sig4 P A,
      R4 P A σ ^ 2 ≤ A.card * ∑ a ∈ A, r3 P A (σ - eP P a) ^ 2 := by
    intro σ _
    rw [hR σ]
    exact sq_sum_le_card_mul_sum_sq
  calc ∑ σ ∈ Sig4 P A, R4 P A σ ^ 2
      ≤ ∑ σ ∈ Sig4 P A, A.card * ∑ a ∈ A, r3 P A (σ - eP P a) ^ 2 :=
        Finset.sum_le_sum hCS
    _ = A.card * ∑ σ ∈ Sig4 P A, ∑ a ∈ A, r3 P A (σ - eP P a) ^ 2 := by
        rw [Finset.mul_sum]
    _ = A.card * ∑ a ∈ A, ∑ σ ∈ Sig4 P A, r3 P A (σ - eP P a) ^ 2 := by
        rw [Finset.sum_comm]
    _ ≤ A.card * ∑ a ∈ A, ∑ τ ∈ Sig3 P A, r3 P A τ ^ 2 := by
        refine Nat.mul_le_mul_left _ ?_
        refine Finset.sum_le_sum ?_
        intro a _
        exact sum_shift_le (T := Sig3 P A) (Q := Sig4 P A) (e := eP P a)
          (f := fun τ => r3 P A τ ^ 2)
          (fun τ hτ => by
            show (J3CDW.Fiber P A τ).card ^ 2 = 0
            rw [fiber_eq_empty_of_notMem P A hτ]
            simp)
    _ = A.card * (A.card * ∑ τ ∈ Sig3 P A, r3 P A τ ^ 2) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        simp
    _ = A.card ^ 2 * ∑ τ ∈ Sig3 P A, r3 P A τ ^ 2 := by ring

/-- 把命题中的双条件过滤集换成层标签形式。 -/
lemma quadBig_eq (P : Polynomial ℤ) (A : Finset ℕ) :
    (((A ×ˢ A ×ˢ A ×ˢ A) ×ˢ (A ×ˢ A ×ˢ A ×ˢ A)).filter
        (fun xy : (ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ) ↦
          (xy.1.1 + xy.1.2.1 + xy.1.2.2.1 + xy.1.2.2.2 = xy.2.1 + xy.2.2.1 + xy.2.2.2.1 + xy.2.2.2.2) ∧
          (P.eval (xy.1.1 : ℤ) + P.eval (xy.1.2.1 : ℤ) + P.eval (xy.1.2.2.1 : ℤ) + P.eval (xy.1.2.2.2 : ℤ)
            = P.eval (xy.2.1 : ℤ) + P.eval (xy.2.2.1 : ℤ) + P.eval (xy.2.2.2.1 : ℤ)
              + P.eval (xy.2.2.2.2 : ℤ)))).card
      = (((Quad A) ×ˢ (Quad A)).filter (fun xy => quadSig P xy.1 = quadSig P xy.2)).card := by
  have hQ : Quad A = A ×ˢ A ×ˢ A ×ˢ A := rfl
  rw [hQ]
  congr 1
  apply Finset.filter_congr
  intro xy _
  simp only [quadSig, quadSum, quadPSum, Prod.mk.injEq, Nat.cast_inj]

end Quad2D

open Quad2D

/-- **二维四重能量上界**：x 和与 P 和同时相等的 8 元组对数 ≤ C·M^ε·|A|⁵。 -/
theorem two_dim_quad_energy_le (P : Polynomial ℤ) (hdeg : P.natDegree = 3)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (M : ℕ), 2 ≤ M → ∀ (A : Finset ℕ), A ⊆ Finset.Icc 1 M →
      ((((A ×ˢ A ×ˢ A ×ˢ A) ×ˢ (A ×ˢ A ×ˢ A ×ˢ A)).filter
          (fun xy : (ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ) ↦
            (xy.1.1 + xy.1.2.1 + xy.1.2.2.1 + xy.1.2.2.2 = xy.2.1 + xy.2.2.1 + xy.2.2.2.1 + xy.2.2.2.2) ∧
            (P.eval (xy.1.1 : ℤ) + P.eval (xy.1.2.1 : ℤ) + P.eval (xy.1.2.2.1 : ℤ) + P.eval (xy.1.2.2.2 : ℤ)
              = P.eval (xy.2.1 : ℤ) + P.eval (xy.2.2.1 : ℤ) + P.eval (xy.2.2.2.1 : ℤ)
                + P.eval (xy.2.2.2.2 : ℤ)))).card : ℝ)
        ≤ C * (M : ℝ) ^ ε * (A.card : ℝ) ^ 5 := by
  obtain ⟨C3, hC3pos, hC3b⟩ := cubic_curve_threefold_energy_le P hdeg ε hε
  refine ⟨C3, hC3pos, ?_⟩
  intro M hM A hA
  rw [quadBig_eq P A]
  have hJ4 := J4_le_sq_mul_J3 P A
  have hJ3b := hC3b M hM A hA
  have hcast : ((((Quad A) ×ˢ (Quad A)).filter
        (fun xy => quadSig P xy.1 = quadSig P xy.2)).card : ℝ)
      ≤ (A.card : ℝ) ^ 2 * ((((J3CDW.T A) ×ˢ (J3CDW.T A)).filter
          (fun xy => J3CDW.sigma P xy.1 = J3CDW.sigma P xy.2)).card : ℝ) := by
    exact_mod_cast hJ4
  calc ((((Quad A) ×ˢ (Quad A)).filter
        (fun xy => quadSig P xy.1 = quadSig P xy.2)).card : ℝ)
      ≤ (A.card : ℝ) ^ 2 * ((((J3CDW.T A) ×ˢ (J3CDW.T A)).filter
          (fun xy => J3CDW.sigma P xy.1 = J3CDW.sigma P xy.2)).card : ℝ) := hcast
    _ ≤ (A.card : ℝ) ^ 2 * (C3 * (M : ℝ) ^ ε * (A.card : ℝ) ^ 3) := by
        refine mul_le_mul_of_nonneg_left hJ3b (by positivity)
    _ = C3 * (M : ℝ) ^ ε * (A.card : ℝ) ^ 5 := by ring

end GoldbachCircleToolkit.CubicCurveFourfold
