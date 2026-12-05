/-
Copyright (c) 2026 LiLiuSpectralResearch (LLSR). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Finite triangular Mobius cancellation, complementary subset reindexing with a
half-weight boundary, quadratic-kernel parity reduction, two-by-three response
telescoping obstruction, and squarefree divisor-logarithm transport.

Reuses `DepthConservationKit` for zeroth and first alternating moments.
Independently formalized pure Mathlib module (zero external axioms, no GRH or
prime-distribution estimates).
-/
import Mathlib
import GoldbachCircleToolkit.DepthConservationKit

open scoped BigOperators
open Finset

namespace GoldbachCircleToolkit.TriangularMobiusCancellation

noncomputable section

/-! ## Section 1: Half-weight boundary and elementary kernels -/

/-- Half weight on the boundary `t = 1` so complementary cutoffs sum to `1`. -/
def halfCut (t : ℝ) : ℝ := if t < 1 then 1 else if t = 1 then 1 / 2 else 0

theorem halfCut_add_reflect (t : ℝ) : halfCut t + halfCut (2 - t) = 1 := by
  rcases lt_trichotomy t 1 with h | h | h
  · have h₁ : ¬ 2 - t < 1 := by linarith
    have h₂ : 2 - t ≠ 1 := by linarith
    simp [halfCut, h, h₁, h₂]
  · subst t
    norm_num [halfCut]
  · have h₁ : ¬ t < 1 := by linarith
    have h₂ : t ≠ 1 := by linarith
    have h₃ : 2 - t < 1 := by linarith
    simp [halfCut, h₁, h₂, h₃]

theorem halfCut_of_lt_one {t : ℝ} (ht : t < 1) : halfCut t = 1 := by
  simp [halfCut, ht]

theorem halfCut_one : halfCut 1 = 1 / 2 := by
  norm_num [halfCut]

theorem halfCut_of_one_lt {t : ℝ} (ht : 1 < t) : halfCut t = 0 := by
  have h1 : ¬ t < 1 := by linarith
  have h2 : t ≠ 1 := by linarith
  simp [halfCut, h1, h2]

theorem halfCut_zero : halfCut 0 = 1 := halfCut_of_lt_one (by norm_num)

theorem halfCut_two : halfCut 2 = 0 := halfCut_of_one_lt (by norm_num)

def linearKernel (u v : ℝ) : ℝ := 1 - u - v

def quadraticKernel (u v : ℝ) : ℝ := 1 - u - v + 2 * u * v

def productKernel (u v : ℝ) : ℝ := u * v

theorem linearKernel_reflect (u v : ℝ) :
    linearKernel (1 - u) (1 - v) = -linearKernel u v := by
  unfold linearKernel
  ring

theorem quadraticKernel_reflect (u v : ℝ) :
    quadraticKernel (1 - u) (1 - v) = quadraticKernel u v := by
  unfold quadraticKernel
  ring

theorem quadraticKernel_eq_linear_add_two_mul_product (u v : ℝ) :
    quadraticKernel u v = linearKernel u v + 2 * productKernel u v := by
  unfold quadraticKernel linearKernel productKernel
  ring

/-! ## Section 2: Labelled factor profiles and complementary subset reindexing -/

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]

def profileSum (D : Finset ι) (a : ι → ℝ) : ℝ := ∑ i ∈ D, a i

def signedFull (S : Finset ι) (T : Finset κ) (a : ι → ℝ) (b : κ → ℝ)
    (K : ℝ → ℝ → ℝ) : ℝ :=
  ∑ D ∈ S.powerset, ∑ E ∈ T.powerset,
    (-1 : ℝ) ^ (D.card + E.card) * K (profileSum D a) (profileSum E b)

def signedTriangle (S : Finset ι) (T : Finset κ) (a : ι → ℝ) (b : κ → ℝ)
    (K : ℝ → ℝ → ℝ) : ℝ :=
  ∑ D ∈ S.powerset, ∑ E ∈ T.powerset,
    (-1 : ℝ) ^ (D.card + E.card) * K (profileSum D a) (profileSum E b) *
      halfCut (profileSum D a + profileSum E b)

private theorem neg_one_pow_sdiff {α : Type*} [DecidableEq α]
    {S D : Finset α} (hDS : D ⊆ S) :
    (-1 : ℝ) ^ (S \ D).card = (-1 : ℝ) ^ S.card * (-1 : ℝ) ^ D.card := by
  have hcard : (S \ D).card + D.card = S.card := by
    rw [← Finset.card_union_of_disjoint Finset.sdiff_disjoint, Finset.sdiff_union_of_subset hDS]
  have hmul : (-1 : ℝ) ^ (S \ D).card * (-1 : ℝ) ^ D.card = (-1 : ℝ) ^ S.card := by
    rw [← pow_add, hcard]
  have hsq : (-1 : ℝ) ^ D.card * (-1 : ℝ) ^ D.card = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]
    norm_num
  calc
    (-1 : ℝ) ^ (S \ D).card = (-1 : ℝ) ^ (S \ D).card * ((-1 : ℝ) ^ D.card * (-1 : ℝ) ^ D.card) := by
      rw [hsq, mul_one]
    _ = ((-1 : ℝ) ^ (S \ D).card * (-1 : ℝ) ^ D.card) * (-1 : ℝ) ^ D.card := by ring
    _ = (-1 : ℝ) ^ S.card * (-1 : ℝ) ^ D.card := by rw [hmul]

private theorem profileSum_sdiff {α : Type*} [DecidableEq α]
    {S D : Finset α} (hDS : D ⊆ S) (w : α → ℝ) (hnorm : profileSum S w = 1) :
    profileSum (S \ D) w = 1 - profileSum D w := by
  unfold profileSum at *
  have hsum : ∑ i ∈ S \ D, w i + ∑ i ∈ D, w i = ∑ i ∈ S, w i :=
    Finset.sum_sdiff hDS
  linarith

private theorem signedTriangle_reindexed (S : Finset ι) (T : Finset κ)
    (a : ι → ℝ) (b : κ → ℝ) (K : ℝ → ℝ → ℝ)
    (ha : profileSum S a = 1) (hb : profileSum T b = 1)
    {σ : ℝ} (hK : ∀ u v, K (1 - u) (1 - v) = σ * K u v)
    (hparity : (-1 : ℝ) ^ (S.card + T.card) * σ = 1) :
    signedTriangle S T a b K =
      ∑ D ∈ S.powerset, ∑ E ∈ T.powerset,
        (-1 : ℝ) ^ (D.card + E.card) * K (profileSum D a) (profileSum E b) *
          halfCut (2 - (profileSum D a + profileSum E b)) := by
  unfold signedTriangle
  refine Finset.sum_bij (fun D _ => S \ D)
    (fun D hD => Finset.mem_powerset.mpr Finset.sdiff_subset)
    (fun D₁ hD₁ D₂ hD₂ heq => by
      have h1 := Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hD₁)
      have h2 := Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hD₂)
      rw [← h1, ← h2, heq])
    (fun D' hD' => ⟨S \ D', Finset.mem_powerset.mpr Finset.sdiff_subset,
      Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hD')⟩)
    (fun D hD => ?_)
  have hDS : D ⊆ S := Finset.mem_powerset.mp hD
  refine Finset.sum_bij (fun E _ => T \ E)
    (fun E hE => Finset.mem_powerset.mpr Finset.sdiff_subset)
    (fun E₁ hE₁ E₂ hE₂ heq => by
      have h1 := Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hE₁)
      have h2 := Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hE₂)
      rw [← h1, ← h2, heq])
    (fun E' hE' => ⟨T \ E', Finset.mem_powerset.mpr Finset.sdiff_subset,
      Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hE')⟩)
    (fun E hE => ?_)
  have hET : E ⊆ T := Finset.mem_powerset.mp hE
  rw [profileSum_sdiff hDS a ha, profileSum_sdiff hET b hb, hK,
    pow_add (-1 : ℝ) (S \ D).card (T \ E).card, neg_one_pow_sdiff hDS, neg_one_pow_sdiff hET]
  have harg : 2 - ((1 - profileSum D a) + (1 - profileSum E b)) =
      profileSum D a + profileSum E b := by ring
  rw [harg]
  symm
  calc
    ((-1 : ℝ) ^ S.card * (-1 : ℝ) ^ D.card *
        ((-1 : ℝ) ^ T.card * (-1 : ℝ) ^ E.card)) *
        (σ * K (profileSum D a) (profileSum E b)) *
        halfCut (profileSum D a + profileSum E b)
        = (((-1 : ℝ) ^ (S.card + T.card) * σ) *
            ((-1 : ℝ) ^ (D.card + E.card) * K (profileSum D a) (profileSum E b))) *
            halfCut (profileSum D a + profileSum E b) := by
          rw [pow_add (-1 : ℝ) S.card T.card, pow_add (-1 : ℝ) D.card E.card]
          ring
    _ = (-1 : ℝ) ^ (D.card + E.card) * K (profileSum D a) (profileSum E b) *
          halfCut (profileSum D a + profileSum E b) := by
          rw [hparity, one_mul]

/-- Complement reduction: if `K(1 - u, 1 - v) = σ * K(u, v)` and `(-1)^(r + s) * σ = 1`,
then the half-boundary triangular sum equals half of the full alternating sum. -/
theorem signedTriangle_complement_eq (S : Finset ι) (T : Finset κ)
    (a : ι → ℝ) (b : κ → ℝ) (K : ℝ → ℝ → ℝ)
    (ha : profileSum S a = 1) (hb : profileSum T b = 1)
    {σ : ℝ} (hK : ∀ u v, K (1 - u) (1 - v) = σ * K u v)
    (hparity : (-1 : ℝ) ^ (S.card + T.card) * σ = 1) :
    signedTriangle S T a b K = signedFull S T a b K / 2 := by
  have h1 : signedTriangle S T a b K =
      ∑ D ∈ S.powerset, ∑ E ∈ T.powerset,
        (-1 : ℝ) ^ (D.card + E.card) * K (profileSum D a) (profileSum E b) *
          halfCut (profileSum D a + profileSum E b) := rfl
  have h2 := signedTriangle_reindexed S T a b K ha hb hK hparity
  have hadd : 2 * signedTriangle S T a b K = signedFull S T a b K := by
    calc
      2 * signedTriangle S T a b K = signedTriangle S T a b K + signedTriangle S T a b K := by ring
      _ = (∑ D ∈ S.powerset, ∑ E ∈ T.powerset,
            (-1 : ℝ) ^ (D.card + E.card) * K (profileSum D a) (profileSum E b) *
              halfCut (profileSum D a + profileSum E b)) +
          (∑ D ∈ S.powerset, ∑ E ∈ T.powerset,
            (-1 : ℝ) ^ (D.card + E.card) * K (profileSum D a) (profileSum E b) *
              halfCut (2 - (profileSum D a + profileSum E b))) := by
          conv_lhs => lhs; rw [h1]
          conv_lhs => rhs; rw [h2]
      _ = ∑ D ∈ S.powerset, ∑ E ∈ T.powerset,
            (-1 : ℝ) ^ (D.card + E.card) * K (profileSum D a) (profileSum E b) *
              (halfCut (profileSum D a + profileSum E b) +
                halfCut (2 - (profileSum D a + profileSum E b))) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun D _ => ?_
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun E _ => by ring
      _ = signedFull S T a b K := by
          unfold signedFull
          refine Finset.sum_congr rfl fun D _ => Finset.sum_congr rfl fun E _ => ?_
          rw [halfCut_add_reflect, mul_one]
  linarith

/-! ## Section 3: Full alternating moments (reusing DepthConservationKit) -/

theorem altLinear_singleton {α : Type*} [DecidableEq α] (x : α) (w : α → ℝ) :
    DepthConservation.altLinear {x} w = -w x := by
  classical
  have h := DepthConservation.altLinear_insert (x := x) (s := (∅ : Finset α)) (by simp) w
  simpa [DepthConservation.altConst] using h

omit [DecidableEq ι] [DecidableEq κ] in
theorem signedFull_eq_factorized (S : Finset ι) (T : Finset κ)
    (f : Finset ι → ℝ) (g : Finset κ → ℝ) :
    (∑ D ∈ S.powerset, ∑ E ∈ T.powerset, (-1 : ℝ) ^ (D.card + E.card) * (f D * g E)) =
      (∑ D ∈ S.powerset, (-1 : ℝ) ^ D.card * f D) *
        (∑ E ∈ T.powerset, (-1 : ℝ) ^ E.card * g E) := by
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun D _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun E _ => ?_
  rw [pow_add]
  ring

theorem signedFull_linear_eq_zero (S : Finset ι) (T : Finset κ)
    (a : ι → ℝ) (b : κ → ℝ) (hS : S.Nonempty) (hT : T.Nonempty) :
    signedFull S T a b linearKernel = 0 := by
  unfold signedFull linearKernel
  have h0S : DepthConservation.altConst S = 0 := DepthConservation.altConst_eq_zero hS
  have h0T : DepthConservation.altConst T = 0 := DepthConservation.altConst_eq_zero hT
  have hsplit :
      (∑ D ∈ S.powerset, ∑ E ∈ T.powerset,
        (-1 : ℝ) ^ (D.card + E.card) * (1 - profileSum D a - profileSum E b)) =
      (∑ D ∈ S.powerset, ∑ E ∈ T.powerset, (-1 : ℝ) ^ (D.card + E.card) * (1 * 1)) -
      (∑ D ∈ S.powerset, ∑ E ∈ T.powerset, (-1 : ℝ) ^ (D.card + E.card) * (profileSum D a * 1)) -
      (∑ D ∈ S.powerset, ∑ E ∈ T.powerset, (-1 : ℝ) ^ (D.card + E.card) * (1 * profileSum E b)) := by
    simp_rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun D _ => Finset.sum_congr rfl fun E _ => by ring
  rw [hsplit, signedFull_eq_factorized, signedFull_eq_factorized, signedFull_eq_factorized]
  have hcS : (∑ D ∈ S.powerset, (-1 : ℝ) ^ D.card * (1 : ℝ)) = 0 := by
    simpa [DepthConservation.altConst] using h0S
  have hcT : (∑ E ∈ T.powerset, (-1 : ℝ) ^ E.card * (1 : ℝ)) = 0 := by
    simpa [DepthConservation.altConst] using h0T
  rw [hcS, hcT]
  ring

theorem signedFull_product_eq_zero (S : Finset ι) (T : Finset κ)
    (a : ι → ℝ) (b : κ → ℝ) (hcard : 2 ≤ S.card ∨ 2 ≤ T.card) :
    signedFull S T a b productKernel = 0 := by
  unfold signedFull productKernel
  rw [signedFull_eq_factorized]
  rcases hcard with hS | hT
  · have hlin : DepthConservation.altLinear S a = 0 :=
      DepthConservation.altLinear_eq_zero_of_two_le_card hS a
    change DepthConservation.altLinear S a * DepthConservation.altLinear T b = 0
    rw [hlin, zero_mul]
  · have hlin : DepthConservation.altLinear T b = 0 :=
      DepthConservation.altLinear_eq_zero_of_two_le_card hT b
    change DepthConservation.altLinear S a * DepthConservation.altLinear T b = 0
    rw [hlin, mul_zero]

theorem signedFull_product_singleton (x : ι) (y : κ) (a : ι → ℝ) (b : κ → ℝ)
    (ha : a x = 1) (hb : b y = 1) :
    signedFull {x} {y} a b productKernel = 1 := by
  unfold signedFull productKernel
  rw [signedFull_eq_factorized]
  change DepthConservation.altLinear {x} a * DepthConservation.altLinear {y} b = 1
  rw [altLinear_singleton, altLinear_singleton, ha, hb]
  norm_num

/-! ## Section 4: Quadratic kernel cancellation (even, singleton-edge, and odd) -/

theorem signedTriangle_quadratic_even (S : Finset ι) (T : Finset κ)
    (a : ι → ℝ) (b : κ → ℝ) (hS : S.Nonempty) (hT : T.Nonempty)
    (ha : profileSum S a = 1) (hb : profileSum T b = 1)
    (heven : (-1 : ℝ) ^ (S.card + T.card) = 1) :
    signedTriangle S T a b quadraticKernel =
      if S.card = 1 ∧ T.card = 1 then 1 else 0 := by
  have hcomp := signedTriangle_complement_eq S T a b quadraticKernel ha hb
    (fun u v => by rw [quadraticKernel_reflect, one_mul]) (by rw [heven, mul_one])
  rw [hcomp]
  have hdecomp : signedFull S T a b quadraticKernel =
      signedFull S T a b linearKernel + 2 * signedFull S T a b productKernel := by
    unfold signedFull
    simp_rw [quadraticKernel_eq_linear_add_two_mul_product, mul_add, Finset.sum_add_distrib,
      Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun D _ => Finset.sum_congr rfl fun E _ => by ring
  rw [hdecomp, signedFull_linear_eq_zero S T a b hS hT, zero_add]
  by_cases h11 : S.card = 1 ∧ T.card = 1
  · simp [h11]
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp h11.1
    obtain ⟨y, hy⟩ := Finset.card_eq_one.mp h11.2
    subst hx hy
    have hax : a x = 1 := by simpa [profileSum] using ha
    have hby : b y = 1 := by simpa [profileSum] using hb
    rw [signedFull_product_singleton x y a b hax hby]
  · simp [h11]
    have hS1 : 1 ≤ S.card := Finset.card_pos.mpr hS
    have hT1 : 1 ≤ T.card := Finset.card_pos.mpr hT
    have h2 : 2 ≤ S.card ∨ 2 ≤ T.card := by omega
    rw [signedFull_product_eq_zero S T a b h2]

theorem signedTriangle_quadratic_singleton_left (x : ι) (T : Finset κ)
    (a : ι → ℝ) (b : κ → ℝ) (ha : a x = 1) (hT : T.Nonempty)
    (hbpos : ∀ j ∈ T, 0 < b j) (hbnorm : profileSum T b = 1) :
    signedTriangle {x} T a b quadraticKernel =
      if T.card = 1 then 1 else 0 := by
  unfold signedTriangle
  have hps : ({x} : Finset ι).powerset = {∅, {x}} := by
    ext D; simp [Finset.subset_singleton_iff]
  rw [hps, Finset.sum_pair (Finset.empty_ne_singleton x)]
  have h1 : (∑ E ∈ T.powerset,
      (-1 : ℝ) ^ (({x} : Finset ι).card + E.card) *
        quadraticKernel (profileSum {x} a) (profileSum E b) *
        halfCut (profileSum {x} a + profileSum E b)) = 0 := by
    refine Finset.sum_eq_zero fun E hE => ?_
    have hET : E ⊆ T := Finset.mem_powerset.mp hE
    by_cases hE0 : E = ∅
    · subst hE0
      have hax : profileSum {x} a = 1 := by simp [profileSum, ha]
      have hb0 : profileSum (∅ : Finset κ) b = 0 := by simp [profileSum]
      simp [hax, hb0, quadraticKernel]
    · have hEne : E.Nonempty := Finset.nonempty_iff_ne_empty.mpr hE0
      have hvpos : 0 < profileSum E b :=
        Finset.sum_pos (fun j hj => hbpos j (hET hj)) hEne
      have hax : profileSum {x} a = 1 := by simp [profileSum, ha]
      have hcut : halfCut (profileSum {x} a + profileSum E b) = 0 := by
        rw [hax]
        exact halfCut_of_one_lt (by linarith)
      rw [hcut, mul_zero]
  rw [h1, add_zero]
  have h0 : (∑ E ∈ T.powerset,
      (-1 : ℝ) ^ ((∅ : Finset ι).card + E.card) *
        quadraticKernel (profileSum (∅ : Finset ι) a) (profileSum E b) *
        halfCut (profileSum (∅ : Finset ι) a + profileSum E b)) =
      ∑ E ∈ T.powerset, (-1 : ℝ) ^ E.card * (1 - profileSum E b) := by
    refine Finset.sum_congr rfl fun E hE => ?_
    have hET : E ⊆ T := Finset.mem_powerset.mp hE
    have hvle : profileSum E b ≤ 1 := by
      rw [← hbnorm]
      unfold profileSum
      exact Finset.sum_le_sum_of_subset_of_nonneg hET (fun j hj _ => (hbpos j hj).le)
    have h0a : profileSum (∅ : Finset ι) a = 0 := by simp [profileSum]
    rw [Finset.card_empty, zero_add, h0a, zero_add]
    rcases eq_or_lt_of_le hvle with hveq | hvlt
    · rw [hveq]
      norm_num [quadraticKernel]
    · rw [halfCut_of_lt_one hvlt, mul_one]
      simp [quadraticKernel]
  rw [h0]
  have hsum : (∑ E ∈ T.powerset, (-1 : ℝ) ^ E.card * (1 - profileSum E b)) =
      DepthConservation.altConst T - DepthConservation.altLinear T b := by
    unfold DepthConservation.altConst DepthConservation.altLinear
    simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib]
    rfl
  rw [hsum, DepthConservation.altConst_eq_zero hT, zero_sub]
  by_cases hT1 : T.card = 1
  · simp [hT1]
    obtain ⟨y, hy⟩ := Finset.card_eq_one.mp hT1
    subst hy
    have hby : b y = 1 := by simpa [profileSum] using hbnorm
    rw [altLinear_singleton, hby, neg_neg]
  · simp [hT1]
    have hT2 : 2 ≤ T.card := by
      have hpos : 1 ≤ T.card := Finset.card_pos.mpr hT
      omega
    rw [DepthConservation.altLinear_eq_zero_of_two_le_card hT2]

theorem signedTriangle_quadratic_singleton_right (S : Finset ι) (y : κ)
    (a : ι → ℝ) (b : κ → ℝ) (hb : b y = 1) (hS : S.Nonempty)
    (hapos : ∀ i ∈ S, 0 < a i) (hanorm : profileSum S a = 1) :
    signedTriangle S {y} a b quadraticKernel =
      if S.card = 1 then 1 else 0 := by
  have hswap : signedTriangle S {y} a b quadraticKernel =
      signedTriangle {y} S b a quadraticKernel := by
    unfold signedTriangle
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun E _ => Finset.sum_congr rfl fun D _ => ?_
    have hq : quadraticKernel (profileSum D a) (profileSum E b) =
        quadraticKernel (profileSum E b) (profileSum D a) := by
      unfold quadraticKernel
      ring
    rw [hq, add_comm D.card E.card, add_comm (profileSum D a) (profileSum E b)]
  rw [hswap]
  exact signedTriangle_quadratic_singleton_left y S b a hb hS hapos hanorm

theorem signedTriangle_quadratic_odd (S : Finset ι) (T : Finset κ)
    (a : ι → ℝ) (b : κ → ℝ) (hS : S.Nonempty) (hT : T.Nonempty)
    (ha : profileSum S a = 1) (hb : profileSum T b = 1)
    (hodd : (-1 : ℝ) ^ (S.card + T.card) = -1) :
    signedTriangle S T a b quadraticKernel =
      2 * signedTriangle S T a b productKernel := by
  have hlin_comp : signedTriangle S T a b linearKernel =
      signedFull S T a b linearKernel / 2 :=
    signedTriangle_complement_eq S T a b linearKernel ha hb (σ := -1)
      (fun u v => by rw [linearKernel_reflect]; ring) (by rw [hodd]; norm_num)
  have hlin0 : signedTriangle S T a b linearKernel = 0 := by
    rw [hlin_comp, signedFull_linear_eq_zero S T a b hS hT, zero_div]
  have hdecomp : signedTriangle S T a b quadraticKernel =
      signedTriangle S T a b linearKernel + 2 * signedTriangle S T a b productKernel := by
    unfold signedTriangle
    simp_rw [quadraticKernel_eq_linear_add_two_mul_product, mul_add, add_mul, Finset.sum_add_distrib,
      Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun D _ => Finset.sum_congr rfl fun E _ => by ring
  rw [hdecomp, hlin0, zero_add]

/-! ## Section 5: Two-by-three response formula and telescoping grid barrier -/

def responseBase (G : ℝ → ℝ → ℝ) (a x : ℝ) : ℝ :=
  G a x * halfCut (a + x) + G (1 - a) x * halfCut (1 - a + x)

def profileResponse (G : ℝ → ℝ → ℝ) (a x : ℝ) : ℝ :=
  responseBase G a x - responseBase G a (1 - x)

theorem profileResponse_reflect (G : ℝ → ℝ → ℝ) (a x : ℝ) :
    profileResponse G a (1 - x) = -profileResponse G a x := by
  unfold profileResponse
  rw [show 1 - (1 - x) = x by ring]
  ring

theorem profileResponse_diag (G : ℝ → ℝ → ℝ) (a : ℝ)
    (ha : a < 1 / 2) (hsym : ∀ u v, G u v = G v u) :
    profileResponse G a a = G a a := by
  have h₁ : a + a < 1 := by linarith
  have h₂ : 1 - a + a = 1 := by ring
  have h₃ : a + (1 - a) = 1 := by ring
  have h₄ : 1 < 1 - a + (1 - a) := by linarith
  unfold profileResponse responseBase
  rw [halfCut_of_lt_one h₁, h₂, h₃, halfCut_one, halfCut_of_one_lt h₄, hsym (1 - a) a]
  ring

/-- Two-by-three response formula for any axis-vanishing kernel `G` on `[0, 1]`. -/
theorem twoThree_triangle_eq_response (G : ℝ → ℝ → ℝ)
    (hG0L : ∀ v ∈ Set.Icc (0 : ℝ) 1, G 0 v = 0)
    (hG0R : ∀ u ∈ Set.Icc (0 : ℝ) 1, G u 0 = 0)
    {a x y : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hx0 : 0 < x) (hy0 : 0 < y) (hxy1 : x + y < 1) :
    signedTriangle (Finset.univ : Finset (Fin 2)) (Finset.univ : Finset (Fin 3))
        ![a, 1 - a] ![x, y, 1 - x - y] G =
      profileResponse G a x + profileResponse G a y - profileResponse G a (x + y) := by
  let left : Fin 2 → ℝ := ![a, 1 - a]
  let right : Fin 3 → ℝ := ![x, y, 1 - x - y]
  have hz0 : profileSum (∅ : Finset (Fin 2)) left = 0 := by simp [profileSum]
  have hz1 : profileSum ({0} : Finset (Fin 2)) left = a := by simp [profileSum, left]
  have hz2 : profileSum ({1} : Finset (Fin 2)) left = 1 - a := by simp [profileSum, left]
  have hz3 : profileSum (Finset.univ : Finset (Fin 2)) left = 1 := by
    simp [profileSum, left, Fin.sum_univ_two]
  have hr_mem : ∀ E : Finset (Fin 3), profileSum E right ∈ Set.Icc (0 : ℝ) 1 := by
    intro E
    constructor
    · refine Finset.sum_nonneg fun j _ => ?_
      fin_cases j <;> dsimp [right] <;> linarith
    · have h1 : profileSum E right ≤ profileSum Finset.univ right :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ E) fun j _ _ => by
          fin_cases j <;> dsimp [right] <;> linarith
      have htot : profileSum (Finset.univ : Finset (Fin 3)) right = 1 := by
        simp [profileSum, right, Fin.sum_univ_three]
      linarith
  have inner_empty :
      (∑ E ∈ (Finset.univ : Finset (Fin 3)).powerset,
        (-1 : ℝ) ^ ((∅ : Finset (Fin 2)).card + E.card) *
          G (profileSum (∅ : Finset (Fin 2)) left) (profileSum E right) *
          halfCut (profileSum (∅ : Finset (Fin 2)) left + profileSum E right)) = 0 := by
    refine Finset.sum_eq_zero fun E _ => ?_
    rw [hz0, hG0L (profileSum E right) (hr_mem E)]
    ring
  have inner_univ :
      (∑ E ∈ (Finset.univ : Finset (Fin 3)).powerset,
        (-1 : ℝ) ^ ((Finset.univ : Finset (Fin 2)).card + E.card) *
          G (profileSum (Finset.univ : Finset (Fin 2)) left) (profileSum E right) *
          halfCut (profileSum (Finset.univ : Finset (Fin 2)) left + profileSum E right)) = 0 := by
    refine Finset.sum_eq_zero fun E _ => ?_
    rw [hz3]
    by_cases hE0 : E = ∅
    · subst hE0
      have h0 : profileSum (∅ : Finset (Fin 3)) right = 0 := by simp [profileSum]
      rw [h0, hG0R 1 ⟨by norm_num, by norm_num⟩]
      ring
    · have hEpos : 0 < profileSum E right := by
        refine Finset.sum_pos (fun j _ => ?_) (Finset.nonempty_iff_ne_empty.mpr hE0)
        fin_cases j <;> dsimp [right] <;> linarith
      rw [halfCut_of_one_lt (by linarith)]
      ring
  have p2 : (Finset.univ : Finset (Fin 2)).powerset =
      {∅, {0}, {1}, (Finset.univ : Finset (Fin 2))} := by decide
  unfold signedTriangle
  rw [p2]
  have hsum2 : ∀ f : Finset (Fin 2) → ℝ,
      (∑ D ∈ ({∅, {0}, {1}, (Finset.univ : Finset (Fin 2))} : Finset (Finset (Fin 2))), f D) =
        f ∅ + f {0} + f {1} + f Finset.univ := by
    intro f
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
    ring
  rw [hsum2, inner_empty, inner_univ, zero_add, add_zero]
  let φ : ℝ → ℝ := fun u =>
    ∑ E ∈ (Finset.univ : Finset (Fin 3)).powerset,
      (-1 : ℝ) ^ (1 + E.card) * G u (profileSum E right) * halfCut (u + profileSum E right)
  have h0_eq : (∑ E ∈ (Finset.univ : Finset (Fin 3)).powerset,
      (-1 : ℝ) ^ (({0} : Finset (Fin 2)).card + E.card) *
        G (profileSum {0} left) (profileSum E right) *
        halfCut (profileSum {0} left + profileSum E right)) = φ a := by
    simp only [φ, Finset.card_singleton, hz1]
  have h1_eq : (∑ E ∈ (Finset.univ : Finset (Fin 3)).powerset,
      (-1 : ℝ) ^ (({1} : Finset (Fin 2)).card + E.card) *
        G (profileSum {1} left) (profileSum E right) *
        halfCut (profileSum {1} left + profileSum E right)) = φ (1 - a) := by
    simp only [φ, Finset.card_singleton, hz2]
  rw [h0_eq, h1_eq]
  have p3 : (Finset.univ : Finset (Fin 3)).powerset =
      {∅, {0}, {1}, {2}, {0, 1}, {0, 2}, {1, 2}, (Finset.univ : Finset (Fin 3))} := by decide
  have hsum3 : ∀ f : Finset (Fin 3) → ℝ,
      (∑ E ∈ ({∅, {0}, {1}, {2}, {0, 1}, {0, 2}, {1, 2},
          (Finset.univ : Finset (Fin 3))} : Finset (Finset (Fin 3))), f E) =
        f ∅ + f {0} + f {1} + f {2} + f {0, 1} + f {0, 2} + f {1, 2} + f Finset.univ := by
    intro f
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_pair (by decide)]
    ring
  have hφ : ∀ u ∈ Set.Icc (0 : ℝ) 1, u < 1 →
      φ u = G u x * halfCut (u + x) + G u y * halfCut (u + y) -
              G u (x + y) * halfCut (u + (x + y)) -
              G u (1 - x) * halfCut (u + (1 - x)) -
              G u (1 - y) * halfCut (u + (1 - y)) +
              G u (1 - (x + y)) * halfCut (u + (1 - (x + y))) := by
    intro u hu hu1
    dsimp [φ]
    rw [p3, hsum3]
    have he0 : profileSum (∅ : Finset (Fin 3)) right = 0 := by simp [profileSum]
    have he1 : profileSum ({0} : Finset (Fin 3)) right = x := by simp [profileSum, right]
    have he2 : profileSum ({1} : Finset (Fin 3)) right = y := by simp [profileSum, right]
    have he3 : profileSum ({2} : Finset (Fin 3)) right = 1 - (x + y) := by
      simp [profileSum, right]; ring
    have he4 : profileSum ({0, 1} : Finset (Fin 3)) right = x + y := by
      simp [profileSum, right]
    have he5 : profileSum ({0, 2} : Finset (Fin 3)) right = 1 - y := by
      simp [profileSum, right, Finset.sum_pair (by decide : (0 : Fin 3) ≠ 2)]; ring
    have he6 : profileSum ({1, 2} : Finset (Fin 3)) right = 1 - x := by
      simp [profileSum, right]
    have he7 : profileSum (Finset.univ : Finset (Fin 3)) right = 1 := by
      simp [profileSum, right, Fin.sum_univ_three]
    have hc0 : (∅ : Finset (Fin 3)).card = 0 := rfl
    have hc1 : ({0} : Finset (Fin 3)).card = 1 := rfl
    have hc2 : ({1} : Finset (Fin 3)).card = 1 := rfl
    have hc3 : ({2} : Finset (Fin 3)).card = 1 := rfl
    have hc4 : ({0, 1} : Finset (Fin 3)).card = 2 := by decide
    have hc5 : ({0, 2} : Finset (Fin 3)).card = 2 := by decide
    have hc6 : ({1, 2} : Finset (Fin 3)).card = 2 := by decide
    have hc7 : (Finset.univ : Finset (Fin 3)).card = 3 := by decide
    have hterm7 : G u 1 * halfCut (u + 1) = 0 := by
      rcases eq_or_lt_of_le hu.1 with rfl | hu0
      · rw [hG0L 1 ⟨by norm_num, by norm_num⟩, zero_mul]
      · rw [halfCut_of_one_lt (by linarith), mul_zero]
    rw [he0, he1, he2, he3, he4, he5, he6, he7,
      hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hG0R u hu]
    norm_num
    rw [hterm7]
    ring
  rw [hφ a ⟨ha0.le, ha1.le⟩ ha1, hφ (1 - a) ⟨by linarith, by linarith⟩ (by linarith)]
  unfold profileResponse responseBase
  ring

theorem grid_telescope (A : ℕ → ℝ) (m : ℕ) :
    (∑ j ∈ Finset.range m, (A (j + 1) + A 1 - A (j + 2))) =
      (m : ℝ) * A 1 + A 1 - A (m + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, Nat.cast_succ]
    ring

theorem sum_twoThree_grid_eq (G : ℝ → ℝ → ℝ)
    (hsym : ∀ u v, G u v = G v u)
    (hG0L : ∀ v ∈ Set.Icc (0 : ℝ) 1, G 0 v = 0)
    (hG0R : ∀ u ∈ Set.Icc (0 : ℝ) 1, G u 0 = 0)
    {k : ℕ} (hk : 3 ≤ k) :
    (∑ j ∈ Finset.range (k - 2),
      signedTriangle (Finset.univ : Finset (Fin 2)) (Finset.univ : Finset (Fin 3))
        ![(1 : ℝ) / k, 1 - (1 : ℝ) / k]
        ![((j + 1 : ℕ) : ℝ) / k, (1 : ℝ) / k, 1 - ((j + 1 : ℕ) : ℝ) / k - (1 : ℝ) / k] G) =
      (k : ℝ) * G (1 / k) (1 / k) := by
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hk3 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  let a : ℝ := 1 / (k : ℝ)
  have ha0 : 0 < a := by positivity
  have ha1 : a < 1 := by
    dsimp [a]
    rw [div_lt_one hkR]
    linarith
  have ha_half : a < 1 / 2 := by
    dsimp [a]
    rw [div_lt_div_iff₀ hkR (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hterm : ∀ j ∈ Finset.range (k - 2),
      signedTriangle (Finset.univ : Finset (Fin 2)) (Finset.univ : Finset (Fin 3))
        ![a, 1 - a]
        ![((j + 1 : ℕ) : ℝ) / k, a, 1 - ((j + 1 : ℕ) : ℝ) / k - a] G =
      profileResponse G a (((j + 1 : ℕ) : ℝ) / k) + profileResponse G a a -
        profileResponse G a (((j + 2 : ℕ) : ℝ) / k) := by
    intro j hj
    have hj_lt : j < k - 2 := Finset.mem_range.mp hj
    have hj1 : ((j + 1 : ℕ) : ℝ) / k > 0 := by positivity
    have hsum_lt : ((j + 1 : ℕ) : ℝ) / k + a < 1 := by
      have hj_le : j + 2 ≤ k - 1 := by omega
      have hcast : ((j + 2 : ℕ) : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : j + 2 < k)
      dsimp [a]
      rw [show ((j + 1 : ℕ) : ℝ) / k + 1 / k = ((j + 2 : ℕ) : ℝ) / k by push_cast; ring]
      exact (div_lt_one hkR).mpr hcast
    have heq : ((j + 1 : ℕ) : ℝ) / k + a = ((j + 2 : ℕ) : ℝ) / k := by
      dsimp [a]; push_cast; ring
    rw [twoThree_triangle_eq_response G hG0L hG0R ha0 ha1 hj1 ha0 hsum_lt, heq]
  rw [Finset.sum_congr rfl hterm]
  let A : ℕ → ℝ := fun n => profileResponse G a ((n : ℝ) / k)
  have htele : (∑ j ∈ Finset.range (k - 2),
      (profileResponse G a (((j + 1 : ℕ) : ℝ) / k) + profileResponse G a a -
        profileResponse G a (((j + 2 : ℕ) : ℝ) / k))) =
      ∑ j ∈ Finset.range (k - 2), (A (j + 1) + A 1 - A (j + 2)) := by
    refine Finset.sum_congr rfl fun j _ => by simp [A, a]
  rw [htele, grid_telescope A (k - 2)]
  have hk2 : k - 2 + 1 = k - 1 := by omega
  have hAk1 : A (k - 1) = -A 1 := by
    dsimp [A]
    have hsub : ((k - 1 : ℕ) : ℝ) / k = 1 - (1 : ℝ) / k := by
      have h1k : 1 ≤ k := by omega
      rw [Nat.cast_sub h1k, Nat.cast_one]
      field_simp [hkR.ne']
    rw [hsub, profileResponse_reflect]
    simp
  rw [hk2, hAk1]
  have hcast_k2 : ((k - 2 : ℕ) : ℝ) = (k : ℝ) - 2 := by
    have h2k : 2 ≤ k := by omega
    rw [Nat.cast_sub h2k, Nat.cast_two]
  rw [hcast_k2]
  have hA1 : A 1 = G a a := by
    dsimp [A]
    rw [show ((1 : ℕ) : ℝ) / (k : ℝ) = a by simp [a]]
    exact profileResponse_diag G a ha_half hsym
  rw [hA1]
  ring

/-- Telescoping finite sign obstruction: if `G` is symmetric, vanishes on `[0, 1]` axes,
and `G (1/k) (1/k) > 0` for `k ≥ 3`, then some `(2, 3)` profile on the `1/k` grid
has strictly positive triangular alternating sum. -/
theorem exists_positive_twoThree_grid (G : ℝ → ℝ → ℝ)
    (hsym : ∀ u v, G u v = G v u)
    (hG0L : ∀ v ∈ Set.Icc (0 : ℝ) 1, G 0 v = 0)
    (hG0R : ∀ u ∈ Set.Icc (0 : ℝ) 1, G u 0 = 0)
    {k : ℕ} (hk : 3 ≤ k) (hGpos : 0 < G (1 / k) (1 / k)) :
    ∃ j ∈ Finset.range (k - 2),
      0 < signedTriangle (Finset.univ : Finset (Fin 2)) (Finset.univ : Finset (Fin 3))
        ![(1 : ℝ) / k, 1 - (1 : ℝ) / k]
        ![((j + 1 : ℕ) : ℝ) / k, (1 : ℝ) / k, 1 - ((j + 1 : ℕ) : ℝ) / k - (1 : ℝ) / k] G := by
  by_contra hnone
  push Not at hnone
  have hsum_le :
      (∑ j ∈ Finset.range (k - 2),
        signedTriangle (Finset.univ : Finset (Fin 2)) (Finset.univ : Finset (Fin 3))
          ![(1 : ℝ) / k, 1 - (1 : ℝ) / k]
          ![((j + 1 : ℕ) : ℝ) / k, (1 : ℝ) / k, 1 - ((j + 1 : ℕ) : ℝ) / k - (1 : ℝ) / k] G) ≤ 0 :=
    Finset.sum_nonpos hnone
  rw [sum_twoThree_grid_eq G hsym hG0L hG0R hk] at hsum_le
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hpos : 0 < (k : ℝ) * G (1 / k) (1 / k) := mul_pos hkR hGpos
  linarith

/-- Linear-edge transfer: for a symmetric kernel `F` with `F 0 v = 1 - v` and
`F u 0 = 1 - u` on `[0, 1]`, the `(2, 3)` linear baseline vanishes identically,
so positivity of `(F - linearKernel) (1/k) (1/k)` yields a positive witness for `F`. -/
theorem exists_positive_twoThree_grid_linear_edge (F : ℝ → ℝ → ℝ)
    (hsym : ∀ u v, F u v = F v u)
    (hF0L : ∀ v ∈ Set.Icc (0 : ℝ) 1, F 0 v = 1 - v)
    (hF0R : ∀ u ∈ Set.Icc (0 : ℝ) 1, F u 0 = 1 - u)
    {k : ℕ} (hk : 3 ≤ k)
    (hpos : 0 < F (1 / k) (1 / k) - linearKernel (1 / k) (1 / k)) :
    ∃ j ∈ Finset.range (k - 2),
      0 < signedTriangle (Finset.univ : Finset (Fin 2)) (Finset.univ : Finset (Fin 3))
        ![(1 : ℝ) / k, 1 - (1 : ℝ) / k]
        ![((j + 1 : ℕ) : ℝ) / k, (1 : ℝ) / k, 1 - ((j + 1 : ℕ) : ℝ) / k - (1 : ℝ) / k] F := by
  let G : ℝ → ℝ → ℝ := fun u v => F u v - linearKernel u v
  have hGsym : ∀ u v, G u v = G v u := fun u v => by
    dsimp [G, linearKernel]
    rw [hsym u v]
    ring
  have hG0L : ∀ v ∈ Set.Icc (0 : ℝ) 1, G 0 v = 0 := fun v hv => by
    dsimp [G, linearKernel]
    rw [hF0L v hv]
    ring
  have hG0R : ∀ u ∈ Set.Icc (0 : ℝ) 1, G u 0 = 0 := fun u hu => by
    dsimp [G, linearKernel]
    rw [hF0R u hu]
    ring
  obtain ⟨j, hj, hGwitness⟩ := exists_positive_twoThree_grid G hGsym hG0L hG0R hk hpos
  refine ⟨j, hj, ?_⟩
  let left : Fin 2 → ℝ := ![(1 : ℝ) / k, 1 - (1 : ℝ) / k]
  let right : Fin 3 → ℝ := ![((j + 1 : ℕ) : ℝ) / k, (1 : ℝ) / k, 1 - ((j + 1 : ℕ) : ℝ) / k - (1 : ℝ) / k]
  have hleft : profileSum (Finset.univ : Finset (Fin 2)) left = 1 := by
    simp [profileSum, left, Fin.sum_univ_two]
  have hright : profileSum (Finset.univ : Finset (Fin 3)) right = 1 := by
    simp [profileSum, right, Fin.sum_univ_three]
  have hlin0 : signedTriangle (Finset.univ : Finset (Fin 2)) (Finset.univ : Finset (Fin 3))
      left right linearKernel = 0 := by
    have hcomp := signedTriangle_complement_eq (Finset.univ : Finset (Fin 2))
      (Finset.univ : Finset (Fin 3)) left right linearKernel hleft hright (σ := -1)
      (fun u v => by rw [linearKernel_reflect]; ring) (by norm_num)
    rw [hcomp, signedFull_linear_eq_zero _ _ left right Finset.univ_nonempty Finset.univ_nonempty,
      zero_div]
  have hsplit : signedTriangle (Finset.univ : Finset (Fin 2)) (Finset.univ : Finset (Fin 3))
      left right G =
      signedTriangle (Finset.univ : Finset (Fin 2)) (Finset.univ : Finset (Fin 3))
        left right F -
      signedTriangle (Finset.univ : Finset (Fin 2)) (Finset.univ : Finset (Fin 3))
        left right linearKernel := by
    unfold signedTriangle
    simp_rw [G, mul_sub, sub_mul, Finset.sum_sub_distrib]
  rw [hsplit, hlin0, sub_zero] at hGwitness
  exact hGwitness

/-! ## Section 6: Squarefree integer divisor-logarithm transport -/

theorem profileSum_log_div_eq_one {n : ℕ} (hn : Squarefree n) (hn1 : 1 < n) :
    profileSum n.primeFactors (fun p => Real.log (p : ℝ) / Real.log (n : ℝ)) = 1 := by
  have hn0 : n ≠ 0 := by omega
  have hlogn : Real.log (n : ℝ) ≠ 0 := by
    have : (1 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    exact (Real.log_pos this).ne'
  unfold profileSum
  rw [← Finset.sum_div]
  have hprod : ∏ p ∈ n.primeFactors, (p : ℝ) = (n : ℝ) := by
    rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hn]
  have hlogprod : (∑ p ∈ n.primeFactors, Real.log (p : ℝ)) = Real.log (n : ℝ) := by
    rw [← Real.log_prod (fun p hp => by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero),
      hprod]
  rw [hlogprod, div_self hlogn]

theorem squarefree_mobius_triangle_eq {m q : ℕ} (hm : Squarefree m) (hq : Squarefree q)
    (K : ℝ → ℝ → ℝ) :
    (∑ d ∈ m.divisors, ∑ e ∈ q.divisors,
      (ArithmeticFunction.moebius d : ℝ) * (ArithmeticFunction.moebius e : ℝ) *
        K (Real.log (d : ℝ) / Real.log (m : ℝ)) (Real.log (e : ℝ) / Real.log (q : ℝ)) *
        halfCut (Real.log (d : ℝ) / Real.log (m : ℝ) +
          Real.log (e : ℝ) / Real.log (q : ℝ))) =
      signedTriangle m.primeFactors q.primeFactors
        (fun p => Real.log (p : ℝ) / Real.log (m : ℝ))
        (fun p => Real.log (p : ℝ) / Real.log (q : ℝ)) K := by
  classical
  rw [← Nat.divisors_filter_squarefree_of_squarefree hm,
    ← Nat.divisors_filter_squarefree_of_squarefree hq,
    Nat.sum_divisors_filter_squarefree hm.ne_zero]
  simp_rw [Nat.sum_divisors_filter_squarefree hq.ne_zero]
  rw [Nat.factors_eq, Nat.factors_eq]
  unfold signedTriangle
  refine Finset.sum_congr rfl fun D hD => Finset.sum_congr rfl fun E hE => ?_
  have hDsub : D ⊆ m.primeFactors := Finset.mem_powerset.mp hD
  have hEsub : E ⊆ q.primeFactors := Finset.mem_powerset.mp hE
  have hprimeD : ∀ p ∈ D, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors (hDsub hp)
  have hprimeE : ∀ p ∈ E, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors (hEsub hp)
  have hmu : ∀ {s : Finset ℕ}, (∀ p ∈ s, p.Prime) →
      (ArithmeticFunction.moebius s.val.prod : ℝ) = (-1 : ℝ) ^ s.card := by
    intro s hs
    rw [s.prod_val]
    let f : ArithmeticFunction ℝ := ArithmeticFunction.moebius
    change f (∏ p ∈ s, p) = (-1 : ℝ) ^ s.card
    have hf : f.IsMultiplicative := ArithmeticFunction.isMultiplicative_moebius.intCast
    rw [hf.map_prod_of_prime s hs]
    calc
      (∏ p ∈ s, f p) = ∏ _p ∈ s, (-1 : ℝ) :=
        Finset.prod_congr rfl fun p hp => by
          simp [f, ArithmeticFunction.intCoe_apply, ArithmeticFunction.moebius_apply_prime (hs p hp)]
      _ = (-1 : ℝ) ^ s.card := by simp
  have hlogD : Real.log (D.val.prod : ℝ) / Real.log (m : ℝ) =
      profileSum D (fun p => Real.log (p : ℝ) / Real.log (m : ℝ)) := by
    unfold profileSum
    rw [D.prod_val, Nat.cast_prod,
      Real.log_prod (fun p hp => by exact_mod_cast (hprimeD p hp).ne_zero),
      Finset.sum_div]
    rfl
  have hlogE : Real.log (E.val.prod : ℝ) / Real.log (q : ℝ) =
      profileSum E (fun p => Real.log (p : ℝ) / Real.log (q : ℝ)) := by
    unfold profileSum
    rw [E.prod_val, Nat.cast_prod,
      Real.log_prod (fun p hp => by exact_mod_cast (hprimeE p hp).ne_zero),
      Finset.sum_div]
    rfl
  rw [hmu hprimeD, hmu hprimeE, hlogD, hlogE, ← pow_add]

end
end GoldbachCircleToolkit.TriangularMobiusCancellation
