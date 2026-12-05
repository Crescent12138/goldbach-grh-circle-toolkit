/-
Copyright (c) 2026 ElixirTradingSystem. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Two-dimensional triple energy on a cubic curve: the CDW cubic case.

The "CDW" of the title is Adam Cushman, Ciprian Demeter and Shukun Wu,
`Near optimal three-fold additive energy bound for points on convex curves`,
arXiv:2608.12316 [math.CA] (v3, 24 Aug 2026), whose theorem is
`J_3(gamma(X)) <<_eps |X|^(3 + eps)` for `gamma(t) = (t, f(t))` with `f` strictly
convex. The theorem below is an INDEPENDENT elementary proof of the same
two-condition 3-vs-3 count in the strictly cubic case (`deg P = 3`); nothing is
copied from that paper, whose method (decoupling / determinant) is different, and
`docs/attribution.d/CubicCurveThreefoldEnergyKit.md` records the full source and
the exact relation. The related upstream issue
`CGandGameEngineLearner/goldbach-proofs#7953` is NOT closed or solved here.

For every integral cubic `P`, every `eps > 0` there is `C > 0` such that for
every `M >= 2` and every `A subset [1, M]`

  `#{(x, y) in (A^3)^2 : sum x = sum y and sum P(x) = sum P(y)} <= C * M^eps * |A|^3`

(`cubic_curve_threefold_energy_le`). The proof is elementary and uses only the
layer divisor engine of `CubicLayerDivisorKit`: split into layers
`(S, t) = (sum x, sum P(x))`, bound each fibre by
`2 * tau(|G(0)|) + 3|A| + |A|`, and close with the explicit divisor bound.

Provenance: written from scratch by the contributor handle `ElixirTradingSystem`
as an independent elementary proof of the cubic case of the CDW two-dimensional
energy theorem. No third-party source is copied; the reduction and the closing
estimate are the contributor's own.

Relation to existing toolkit modules: the repository already proves the
degree-2 counterpart `PolynomialEnergyKit.vinogradov2DEnergy_three_le`
(two conditions, quadratic curve) and the one-condition energies
`PolynomialEnergyKit.polyEnergy_three_le` and
`WeylDifferencingHuaKit.hua_cubic_eighth_moment` (a single equation
`sum P(x) = sum P(y)`). None of them bounds the two-condition count for a
strictly cubic curve, which is what the theorem below provides.

公理审计：仅 [propext, Classical.choice, Quot.sound]；打印命令与逐条结果见
`docs/attribution.d/CubicCurveThreefoldEnergyKit.md`。
-/

import Mathlib
import GoldbachCircleToolkit.CubicLayerDivisorKit

open Finset Polynomial
open GoldbachCircleToolkit.CubicLayerDivisor
open GoldbachCircleToolkit.CubicLayerDivisor.J3CDW

namespace GoldbachCircleToolkit.CubicCurveThreefold

/- ============================================================
   第 5 部分：主定理
   ============================================================ -/


/-- CDW 三次情形：二维三重能量 J₃ ≤ C·M^ε·|A|³。 -/
theorem cubic_curve_threefold_energy_le (P : Polynomial ℤ) (hdeg : P.natDegree = 3)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (M : ℕ), 2 ≤ M → ∀ (A : Finset ℕ), A ⊆ Finset.Icc 1 M →
      ((((T A) ×ˢ (T A)).filter (fun xy : (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) =>
          sigma P xy.1 = sigma P xy.2)).card : ℝ)
        ≤ C * (M : ℝ) ^ ε * (A.card : ℝ) ^ 3 := by
  obtain ⟨Cτ, hCτpos, hCτ⟩ := divisor_card_rpow (ε / 3) (by linarith)
  refine ⟨8 * Cτ * (C_G P : ℝ) ^ (ε / 3) + 17 * (2 : ℝ) ^ (-ε), ?_, ?_⟩
  · have h1 : (0 : ℝ) < (2 : ℝ) ^ (-ε) := Real.rpow_pos_of_pos (by norm_num) _
    have h2 : (0 : ℝ) ≤ 8 * Cτ * (C_G P : ℝ) ^ (ε / 3) := by positivity
    nlinarith
  intro M hM A hA
  have hM1 : 1 ≤ M := by omega
  have hcardT : (T A).card = A.card ^ 3 := by
    unfold T
    rw [Finset.card_product, Finset.card_product]
    ring
  have hJsum : ((((T A) ×ˢ (T A)).filter (fun xy : (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) =>
          sigma P xy.1 = sigma P xy.2)).card : ℝ)
      = ∑ x ∈ T A, ((Fiber P A (sigma P x)).card : ℝ) := by
    calc ((((T A) ×ˢ (T A)).filter (fun xy : (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) =>
          sigma P xy.1 = sigma P xy.2)).card : ℝ)
        = (collisionCount (T A) (sigma P) : ℝ) := rfl
      _ = (∑ x ∈ T A, (Fiber P A (sigma P x)).card : ℝ) := by
          rw [collisionCount_eq_sum, Nat.cast_sum]
          rfl
  have hdecomp : (∑ x ∈ T A, ((Fiber P A (sigma P x)).card : ℝ))
      ≤ (∑ x ∈ T A, ((((Fiber P A (sigma P x)).filter (fun y => zval P y ≠ 0)).card
          + ((Fiber P A (sigma P x)).filter (fun y => zval P y = 0)).card : ℕ) : ℝ)) := by
    refine Finset.sum_le_sum ?_
    intro x hx
    have hsplit : (Fiber P A (sigma P x)).card
        ≤ ((Fiber P A (sigma P x)).filter (fun y => zval P y ≠ 0)).card
          + ((Fiber P A (sigma P x)).filter (fun y => zval P y = 0)).card := by
      have h : ((Fiber P A (sigma P x)).filter (fun y => zval P y = 0)).card
          + ((Fiber P A (sigma P x)).filter (fun y => zval P y ≠ 0)).card
          = (Fiber P A (sigma P x)).card := by
        simpa using (Finset.card_filter_add_card_filter_not (s := Fiber P A (sigma P x))
          (p := fun y => zval P y = 0))
      omega
    exact_mod_cast hsplit
  have hτpt : ∀ x ∈ T A, ((4 * (Nat.divisors (G0val P (sigma P x).1 (sigma P x).2).natAbs).card
        * (if G0val P (sigma P x).1 (sigma P x).2 = 0 then 0 else 1) : ℕ) : ℝ)
      ≤ 4 * Cτ * ((C_G P * M ^ 3 : ℕ) : ℝ) ^ (ε / 3) := by
    intro x hx
    exact tau_bound_pointwise P hdeg hM1 A hA ε hε Cτ hCτpos hCτ x hx
  have hind : ∀ x ∈ T A, ((4 * A.card
        * (if G0val P (sigma P x).1 (sigma P x).2 = 0 then 1 else 0) : ℕ) : ℝ)
      ≤ 4 * (A.card : ℝ) := by
    intro x hx
    by_cases hG0 : G0val P (sigma P x).1 (sigma P x).2 = 0
    · simp [hG0]
    · simp [hG0]
  have hG0count : ((T A).filter (fun x => G0val P (sigma P x).1 (sigma P x).2 = 0)).card
      ≤ 3 * (A.card * A.card) := by
    simpa [sigma, tripSum, tripPSum] using G0zero_tuples_le P hdeg A
  have hA1 : (∑ x ∈ T A, (((Fiber P A (sigma P x)).filter (fun y => zval P y ≠ 0)).card : ℝ))
      ≤ 4 * Cτ * ((C_G P * M ^ 3 : ℕ) : ℝ) ^ (ε / 3) * (A.card : ℝ) ^ 3
        + 12 * (A.card : ℝ) ^ 3 := by
    calc (∑ x ∈ T A, (((Fiber P A (sigma P x)).filter (fun y => zval P y ≠ 0)).card : ℝ))
        ≤ ∑ x ∈ T A, ((4 * (Nat.divisors (G0val P (sigma P x).1 (sigma P x).2).natAbs).card
              * (if G0val P (sigma P x).1 (sigma P x).2 = 0 then 0 else 1)
            + 4 * A.card * (if G0val P (sigma P x).1 (sigma P x).2 = 0 then 1 else 0) : ℕ) : ℝ) := by
            refine Finset.sum_le_sum ?_
            intro x hx
            exact_mod_cast (fiber_nonzero_bound_pointwise P hdeg A x)
        _ = (∑ x ∈ T A, ((4 * (Nat.divisors (G0val P (sigma P x).1 (sigma P x).2).natAbs).card
              * (if G0val P (sigma P x).1 (sigma P x).2 = 0 then 0 else 1) : ℕ) : ℝ))
            + ∑ x ∈ T A, ((4 * A.card
              * (if G0val P (sigma P x).1 (sigma P x).2 = 0 then 1 else 0) : ℕ) : ℝ) := by
            simp only [Nat.cast_add]
            rw [Finset.sum_add_distrib]
        _ ≤ (∑ _x ∈ T A, 4 * Cτ * ((C_G P * M ^ 3 : ℕ) : ℝ) ^ (ε / 3))
            + (4 * A.card : ℝ) * (3 * (A.card * A.card) : ℝ) := by
            refine add_le_add ?_ ?_
            · refine Finset.sum_le_sum ?_
              intro x hx
              exact hτpt x hx
            · calc (∑ x ∈ T A, ((4 * A.card
                    * (if G0val P (sigma P x).1 (sigma P x).2 = 0 then 1 else 0) : ℕ) : ℝ))
                  = (4 * A.card : ℝ) * ((T A).filter
                      (fun x => G0val P (sigma P x).1 (sigma P x).2 = 0)).card := by
                      simp only [Nat.cast_mul, Nat.cast_ite]
                      rw [← Finset.mul_sum]
                      congr 1
                      rw [← Finset.sum_boole (s := T A)
                        (p := fun x => G0val P (sigma P x).1 (sigma P x).2 = 0)]
                      simp
                _ ≤ (4 * A.card : ℝ) * (3 * (A.card * A.card) : ℝ) := by
                    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hG0count) (by positivity)
        _ = 4 * Cτ * ((C_G P * M ^ 3 : ℕ) : ℝ) ^ (ε / 3) * (A.card : ℝ) ^ 3
            + 12 * (A.card : ℝ) ^ 3 := by
            rw [Finset.sum_const, nsmul_eq_mul, hcardT, Nat.cast_pow]
            ring
  have hA2 : (∑ y ∈ E P A, ((Fiber P A (sigma P y)).card : ℝ))
      ≤ 4 * Cτ * ((C_G P * M ^ 3 : ℕ) : ℝ) ^ (ε / 3) * (A.card : ℝ) ^ 2
        + 5 * (A.card : ℝ) ^ 3 := by
    have hpt : ∀ y ∈ E P A, ((Fiber P A (sigma P y)).card : ℝ)
        ≤ 4 * Cτ * ((C_G P * M ^ 3 : ℕ) : ℝ) ^ (ε / 3) + 4 * (A.card : ℝ) + (A.card : ℝ) := by
      intro y hy
      have hyT : y ∈ T A := by
        have hyE : y ∈ E P A := hy
        have hyTf : y ∈ (T A).filter (fun z => zval P z = 0) := by simpa [E] using hyE
        exact (Finset.mem_filter.mp hyTf).1
      have hsplit : (Fiber P A (sigma P y)).card
          ≤ ((Fiber P A (sigma P y)).filter (fun z => zval P z ≠ 0)).card
            + ((Fiber P A (sigma P y)).filter (fun z => zval P z = 0)).card := by
        have h : ((Fiber P A (sigma P y)).filter (fun z => zval P z = 0)).card
            + ((Fiber P A (sigma P y)).filter (fun z => zval P z ≠ 0)).card
            = (Fiber P A (sigma P y)).card := by
          simpa using (Finset.card_filter_add_card_filter_not (s := Fiber P A (sigma P y))
            (p := fun z => zval P z = 0))
        omega
      have hnb : ((Fiber P A (sigma P y)).filter (fun z => zval P z ≠ 0)).card
          ≤ 4 * (Nat.divisors (G0val P (sigma P y).1 (sigma P y).2).natAbs).card
            * (if G0val P (sigma P y).1 (sigma P y).2 = 0 then 0 else 1)
            + 4 * A.card * (if G0val P (sigma P y).1 (sigma P y).2 = 0 then 1 else 0) :=
        fiber_nonzero_bound_pointwise P hdeg A y
      have heb : ((Fiber P A (sigma P y)).filter (fun z => zval P z = 0)).card ≤ A.card :=
        fiber_E_part_le_n P hdeg A
      have hτy := tau_bound_pointwise P hdeg hM1 A hA ε hε Cτ hCτpos hCτ y hyT
      have hτy' : 4 * ((Nat.divisors (G0val P (sigma P y).1 (sigma P y).2).natAbs).card : ℝ)
          * (if G0val P (sigma P y).1 (sigma P y).2 = 0 then (0 : ℝ) else 1)
          ≤ 4 * Cτ * ((C_G P * M ^ 3 : ℕ) : ℝ) ^ (ε / 3) := by
        simpa using hτy
      have hsplt : ((Fiber P A (sigma P y)).card : ℝ)
          ≤ (((Fiber P A (sigma P y)).filter (fun z => zval P z ≠ 0)).card : ℝ)
            + (((Fiber P A (sigma P y)).filter (fun z => zval P z = 0)).card : ℝ) := by
        exact_mod_cast hsplit
      have hnb'' : (((Fiber P A (sigma P y)).filter (fun z => zval P z ≠ 0)).card : ℝ)
          ≤ 4 * Cτ * ((C_G P * M ^ 3 : ℕ) : ℝ) ^ (ε / 3) + 4 * (A.card : ℝ) := by
        by_cases hG0y : G0val P (sigma P y).1 (sigma P y).2 = 0
        · have hle' : ((Fiber P A ((sigma P y).1, (sigma P y).2)).filter (fun z => zval P z ≠ 0)).card
              ≤ (Fiber P A ((sigma P y).1, (sigma P y).2)).card :=
            Finset.card_le_card (Finset.filter_subset _ _)
          have h3n' : (Fiber P A ((sigma P y).1, (sigma P y).2)).card ≤ 3 * A.card :=
            fiber_card_le_3n P hdeg A (S := (sigma P y).1) (t := (sigma P y).2)
          change ((((Fiber P A ((sigma P y).1, (sigma P y).2)).filter (fun z => zval P z ≠ 0)).card : ℝ)
            ≤ 4 * Cτ * ((C_G P * M ^ 3 : ℕ) : ℝ) ^ (ε / 3) + 4 * (A.card : ℝ))
          have h4n : ((Fiber P A ((sigma P y).1, (sigma P y).2)).filter (fun z => zval P z ≠ 0)).card
              ≤ 4 * A.card := by omega
          have h4n' : (((Fiber P A ((sigma P y).1, (sigma P y).2)).filter (fun z => zval P z ≠ 0)).card : ℝ)
              ≤ 4 * (A.card : ℝ) := by exact_mod_cast h4n
          have hXnn : (0 : ℝ) ≤ 4 * Cτ * ((C_G P * M ^ 3 : ℕ) : ℝ) ^ (ε / 3) := by positivity
          have hstep : (4 * (A.card : ℝ))
              ≤ 4 * Cτ * ((C_G P * M ^ 3 : ℕ) : ℝ) ^ (ε / 3) + 4 * (A.card : ℝ) := by
            exact le_add_of_nonneg_left hXnn
          exact h4n'.trans hstep
        · have h4t : ((Fiber P A (sigma P y)).filter (fun z => zval P z ≠ 0)).card
              ≤ 4 * (Nat.divisors (G0val P (sigma P y).1 (sigma P y).2).natAbs).card :=
            fiber_nonzero_part_le_4tau P hdeg A hG0y
          have h4t' : (((Fiber P A (sigma P y)).filter (fun z => zval P z ≠ 0)).card : ℝ)
              ≤ 4 * ((Nat.divisors (G0val P (sigma P y).1 (sigma P y).2).natAbs).card : ℝ) := by
            exact_mod_cast h4t
          have hτy'' : 4 * ((Nat.divisors (G0val P (sigma P y).1 (sigma P y).2).natAbs).card : ℝ)
              ≤ 4 * Cτ * ((C_G P * M ^ 3 : ℕ) : ℝ) ^ (ε / 3) := by
            have hred : 4 * ((Nat.divisors (G0val P (sigma P y).1 (sigma P y).2).natAbs).card : ℝ)
                * (if G0val P (sigma P y).1 (sigma P y).2 = 0 then (0 : ℝ) else 1)
                = 4 * ((Nat.divisors (G0val P (sigma P y).1 (sigma P y).2).natAbs).card : ℝ) := by
              rw [ite_eq_right hG0y, mul_one]
            rw [hred] at hτy'
            exact hτy'
          have hnn : (0 : ℝ) ≤ 4 * (A.card : ℝ) := by
            exact_mod_cast (Nat.zero_le (4 * A.card))
          have hstep : (4 * Cτ * ((C_G P * M ^ 3 : ℕ) : ℝ) ^ (ε / 3))
              ≤ 4 * Cτ * ((C_G P * M ^ 3 : ℕ) : ℝ) ^ (ε / 3) + 4 * (A.card : ℝ) := by
            exact le_add_of_nonneg_right hnn
          exact (h4t'.trans hτy'').trans hstep
      have heb' : (((Fiber P A (sigma P y)).filter (fun z => zval P z = 0)).card : ℝ)
          ≤ (A.card : ℝ) := by
        exact_mod_cast heb
      exact hsplt.trans (add_le_add hnb'' heb')
    calc (∑ y ∈ E P A, ((Fiber P A (sigma P y)).card : ℝ))
        ≤ ∑ _y ∈ E P A, (4 * Cτ * ((C_G P * M ^ 3 : ℕ) : ℝ) ^ (ε / 3)
            + 4 * (A.card : ℝ) + (A.card : ℝ)) := by
            exact Finset.sum_le_sum (s := E P A)
              (f := fun y : ℕ × ℕ × ℕ => ((Fiber P A (sigma P y)).card : ℝ))
              (g := fun _y : ℕ × ℕ × ℕ => 4 * Cτ * ((C_G P * M ^ 3 : ℕ) : ℝ) ^ (ε / 3)
                + 4 * (A.card : ℝ) + (A.card : ℝ))
              (fun y hy => hpt y hy)
        _ = (4 * Cτ * ((C_G P * M ^ 3 : ℕ) : ℝ) ^ (ε / 3) + 5 * (A.card : ℝ))
            * (E P A).card := by
            rw [Finset.sum_const, nsmul_eq_mul]
            ring
        _ ≤ (4 * Cτ * ((C_G P * M ^ 3 : ℕ) : ℝ) ^ (ε / 3) + 5 * (A.card : ℝ))
            * (A.card * A.card : ℕ) := by
            exact mul_le_mul_of_nonneg_left (by exact_mod_cast (E_card_le P hdeg A)) (by positivity)
        _ = 4 * Cτ * ((C_G P * M ^ 3 : ℕ) : ℝ) ^ (ε / 3) * (A.card : ℝ) ^ 2
            + 5 * (A.card : ℝ) ^ 3 := by
            push_cast
            ring
  have hEsum : (∑ x ∈ T A, (((Fiber P A (sigma P x)).filter (fun y => zval P y = 0)).card : ℝ))
      ≤ 4 * Cτ * ((C_G P * M ^ 3 : ℕ) : ℝ) ^ (ε / 3) * (A.card : ℝ) ^ 2
        + 5 * (A.card : ℝ) ^ 3 := by
    calc (∑ x ∈ T A, (((Fiber P A (sigma P x)).filter (fun y => zval P y = 0)).card : ℝ))
        = ∑ y ∈ E P A, ((Fiber P A (sigma P y)).card : ℝ) := by
            simpa only [Nat.cast_sum] using
              (congrArg (fun q : ℕ => (q : ℝ)) (sum_card_inter_E_eq P A))
      _ ≤ 4 * Cτ * ((C_G P * M ^ 3 : ℕ) : ℝ) ^ (ε / 3) * (A.card : ℝ) ^ 2
          + 5 * (A.card : ℝ) ^ 3 := hA2
  have htotal : ((((T A) ×ˢ (T A)).filter (fun xy : (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) =>
          sigma P xy.1 = sigma P xy.2)).card : ℝ)
      ≤ 8 * Cτ * ((C_G P * M ^ 3 : ℕ) : ℝ) ^ (ε / 3) * (A.card : ℝ) ^ 3
        + 17 * (A.card : ℝ) ^ 3 := by
    calc ((((T A) ×ˢ (T A)).filter (fun xy : (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) =>
            sigma P xy.1 = sigma P xy.2)).card : ℝ)
        = ∑ x ∈ T A, ((Fiber P A (sigma P x)).card : ℝ) := hJsum
      _ ≤ (∑ x ∈ T A, (((Fiber P A (sigma P x)).filter (fun y => zval P y ≠ 0)).card : ℝ))
          + ∑ x ∈ T A, (((Fiber P A (sigma P x)).filter (fun y => zval P y = 0)).card : ℝ) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_le_sum ?_
            intro x hx
            have hsplit : (Fiber P A (sigma P x)).card
                ≤ ((Fiber P A (sigma P x)).filter (fun y => zval P y ≠ 0)).card
                  + ((Fiber P A (sigma P x)).filter (fun y => zval P y = 0)).card := by
              have h : ((Fiber P A (sigma P x)).filter (fun y => zval P y = 0)).card
                  + ((Fiber P A (sigma P x)).filter (fun y => zval P y ≠ 0)).card
                  = (Fiber P A (sigma P x)).card := by
                simpa using (Finset.card_filter_add_card_filter_not (s := Fiber P A (sigma P x))
                  (p := fun y => zval P y = 0))
              omega
            exact_mod_cast hsplit
      _ ≤ (4 * Cτ * ((C_G P * M ^ 3 : ℕ) : ℝ) ^ (ε / 3) * (A.card : ℝ) ^ 3
            + 12 * (A.card : ℝ) ^ 3)
          + (4 * Cτ * ((C_G P * M ^ 3 : ℕ) : ℝ) ^ (ε / 3) * (A.card : ℝ) ^ 2
            + 5 * (A.card : ℝ) ^ 3) := by
            exact add_le_add hA1 hEsum
      _ ≤ 8 * Cτ * ((C_G P * M ^ 3 : ℕ) : ℝ) ^ (ε / 3) * (A.card : ℝ) ^ 3
          + 17 * (A.card : ℝ) ^ 3 := by
            have hn2 : (A.card : ℝ) ^ 2 ≤ (A.card : ℝ) ^ 3 := by
              by_cases h0 : A.card = 0
              · simp [h0]
              · have h1 : (1 : ℝ) ≤ (A.card : ℝ) := by
                  exact_mod_cast (Nat.succ_le_iff.mpr (Nat.pos_of_ne_zero h0))
                have h2 : (A.card : ℝ) ^ 3 = (A.card : ℝ) ^ 2 * (A.card : ℝ) := by ring
                rw [h2]
                nlinarith [sq_nonneg (A.card : ℝ), h1]
            have hXnn : (0 : ℝ) ≤ 4 * Cτ * ((C_G P * M ^ 3 : ℕ) : ℝ) ^ (ε / 3) := by positivity
            have hmm : 4 * Cτ * ((C_G P * M ^ 3 : ℕ) : ℝ) ^ (ε / 3) * (A.card : ℝ) ^ 2
                ≤ 4 * Cτ * ((C_G P * M ^ 3 : ℕ) : ℝ) ^ (ε / 3) * (A.card : ℝ) ^ 3 := by
              exact mul_le_mul_of_nonneg_left hn2 hXnn
            nlinarith [hmm]
  have hXpow : ((C_G P * M ^ 3 : ℕ) : ℝ) ^ (ε / 3) = (C_G P : ℝ) ^ (ε / 3) * (M : ℝ) ^ ε := by
    have h0₁ : (0 : ℝ) ≤ (C_G P : ℝ) := Nat.cast_nonneg _
    have h0₂ : (0 : ℝ) ≤ (M : ℝ) := by positivity
    calc ((C_G P * M ^ 3 : ℕ) : ℝ) ^ (ε / 3)
        = ((C_G P : ℝ) * ((M ^ 3 : ℕ) : ℝ)) ^ (ε / 3) := by rw [Nat.cast_mul]
      _ = ((C_G P : ℝ) * (M : ℝ) ^ 3) ^ (ε / 3) := by rw [Nat.cast_pow]
      _ = (C_G P : ℝ) ^ (ε / 3) * ((M : ℝ) ^ 3) ^ (ε / 3) := by
          exact Real.mul_rpow h0₁ (by positivity)
      _ = (C_G P : ℝ) ^ (ε / 3) * (M : ℝ) ^ (3 * (ε / 3)) := by
          congr 1
          have hbase : (M : ℝ) ^ 3 = (M : ℝ) ^ (3 : ℝ) := (Real.rpow_natCast (M : ℝ) 3).symm
          rw [hbase]
          rw [← Real.rpow_mul h0₂]
      _ = (C_G P : ℝ) ^ (ε / 3) * (M : ℝ) ^ ε := by
          rw [show (3 : ℝ) * (ε / 3) = ε by ring]
  have hMpow : (1 : ℝ) ≤ (M : ℝ) ^ ε * (2 : ℝ) ^ (-ε) := by
    have h2M : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    have hr : (2 : ℝ) ^ ε ≤ (M : ℝ) ^ ε := by
      exact Real.rpow_le_rpow (by norm_num) h2M hε.le
    have hnonneg : (0 : ℝ) ≤ (2 : ℝ) ^ (-ε) := Real.rpow_nonneg (by norm_num) (-ε)
    have h1 : (2 : ℝ) ^ ε * (2 : ℝ) ^ (-ε) = 1 := by
      rw [← Real.rpow_add (by norm_num : 0 < (2 : ℝ))]
      norm_num
    nlinarith [mul_le_mul_of_nonneg_right hr hnonneg, h1]
  have h17 : (17 : ℝ) * (A.card : ℝ) ^ 3 ≤ 17 * (2 : ℝ) ^ (-ε) * (M : ℝ) ^ ε * (A.card : ℝ) ^ 3 := by
    have hnn : (0 : ℝ) ≤ 17 * (A.card : ℝ) ^ 3 := by positivity
    nlinarith [hMpow, hnn]
  calc ((((T A) ×ˢ (T A)).filter (fun xy : (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) =>
          sigma P xy.1 = sigma P xy.2)).card : ℝ)
      ≤ 8 * Cτ * ((C_G P * M ^ 3 : ℕ) : ℝ) ^ (ε / 3) * (A.card : ℝ) ^ 3
        + 17 * (A.card : ℝ) ^ 3 := htotal
    _ ≤ (8 * Cτ * (C_G P : ℝ) ^ (ε / 3) + 17 * (2 : ℝ) ^ (-ε)) * (M : ℝ) ^ ε * (A.card : ℝ) ^ 3 := by
        rw [hXpow]
        rw [show (8 * Cτ * (C_G P : ℝ) ^ (ε / 3) + 17 * (2 : ℝ) ^ (-ε)) * (M : ℝ) ^ ε * (A.card : ℝ) ^ 3
            = 8 * Cτ * (C_G P : ℝ) ^ (ε / 3) * (M : ℝ) ^ ε * (A.card : ℝ) ^ 3
              + 17 * (2 : ℝ) ^ (-ε) * (M : ℝ) ^ ε * (A.card : ℝ) ^ 3 by ring]
        nlinarith [h17]

end GoldbachCircleToolkit.CubicCurveThreefold
