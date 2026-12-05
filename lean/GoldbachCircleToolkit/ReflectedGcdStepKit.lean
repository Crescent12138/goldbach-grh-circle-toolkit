/-
Copyright (c) 2026 waw129420-tech. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Pure-Mathlib finite arithmetic interfaces for reflected exact-gcd slices and
shared-cofactor effective-step uniqueness, implementing items (1) and (2) of
`docs/ReflectedParityLiterature.md` ("Suggested extraction order"):
1. Exact reflected gcd slice reindexing of `1 ≤ a < g * Q` with
   `Nat.gcd a (g * Q) = g` by `a = g * U`, `1 ≤ U < Q`, `Nat.Coprime U Q`
   (without assuming `Nat.Coprime g Q`), plus the squarefree-`g` paired Möbius
   factorization `moebius (g * U) * moebius (g * (Q - U)) = moebius U * moebius (Q - U)`
   on the coprime support and exact vanishing off it;
2. Shared-cofactor effective-step divisibility (`r_eff = r₀ / gcd(r₀, q₀)`),
   strict window/support uniqueness (`min (3 * Y) (H / q₀) < r_eff`), and an
   explicit counterexample showing the raw step `r₀` alone is insufficient
   when `gcd(r₀, q₀) > 1`.
-/
import Mathlib

open scoped BigOperators
open ArithmeticFunction

namespace GoldbachCircleToolkit.ReflectedGcdStep

/-! ## Part 1: Exact Reflected GCD Slice and Paired Möbius Support -/

/-- Exact gcd slice `{a ∈ (0, g * Q) | gcd(a, g * Q) = g}`. -/
def exactGcdSlice (g Q : ℕ) : Finset ℕ :=
  (Finset.Ioo 0 (g * Q)).filter (fun a => Nat.gcd a (g * Q) = g)

/-- Coprime index set `{U ∈ (0, Q) | Coprime U Q}`. -/
def coprimeSlice (Q : ℕ) : Finset ℕ :=
  (Finset.Ioo 0 Q).filter (fun U => Nat.Coprime U Q)

/-- Coprime index set further restricted to `Coprime g U ∧ Coprime g (Q - U)`. -/
def coprimeSliceSquarefreeSupport (g Q : ℕ) : Finset ℕ :=
  (coprimeSlice Q).filter (fun U => Nat.Coprime g U ∧ Nat.Coprime g (Q - U))

lemma gcd_mul_left_eq_self_iff {g U Q : ℕ} (hg : 0 < g) :
    Nat.gcd (g * U) (g * Q) = g ↔ Nat.Coprime U Q := by
  rw [Nat.gcd_mul_left, Nat.Coprime]
  constructor
  · intro h
    have hmul : g * Nat.gcd U Q = g * 1 := by simpa using h
    exact Nat.eq_of_mul_eq_mul_left hg hmul
  · intro h
    simp [h]

lemma gcd_sub_self_eq {a M : ℕ} (ha : a ≤ M) :
    Nat.gcd (M - a) M = Nat.gcd a M := by
  have h1 : Nat.gcd (M - a) M = Nat.gcd (M - a) a := by
    calc
      Nat.gcd (M - a) M = Nat.gcd (M - a) (a + (M - a)) := by rw [Nat.add_sub_cancel' ha]
      _ = Nat.gcd (M - a) a := by rw [Nat.gcd_add_self_right]
  have h2 : Nat.gcd a M = Nat.gcd a (M - a) := by
    calc
      Nat.gcd a M = Nat.gcd a ((M - a) + a) := by rw [Nat.sub_add_cancel ha]
      _ = Nat.gcd a (M - a) := by rw [Nat.gcd_add_self_right]
  rw [h1, h2, Nat.gcd_comm]

/-- Reflection preserves the exact gcd slice: `gcd(g * Q - a, g * Q) = g ↔ gcd(a, g * Q) = g`. -/
theorem gcd_reflected_eq_iff {a g Q : ℕ} (ha : a < g * Q) :
    Nat.gcd (g * Q - a) (g * Q) = g ↔ Nat.gcd a (g * Q) = g := by
  rw [gcd_sub_self_eq (le_of_lt ha)]

/-- Exact finite reindexing of a weighted sum over `1 ≤ a < g * Q` with `gcd(a, g * Q) = g`
    by `a = g * U`, `1 ≤ U < Q`, `Coprime U Q`. Does **not** assume `Coprime g Q`. -/
theorem sum_exactGcdSlice_eq {α : Type*} [AddCommMonoid α]
    {g Q : ℕ} (hg : 0 < g) (F : ℕ → α) :
    (∑ a ∈ exactGcdSlice g Q, F a) = ∑ U ∈ coprimeSlice Q, F (g * U) := by
  symm
  refine Finset.sum_bij (fun U _ => g * U) ?_ ?_ ?_ ?_
  · intro U hU
    simp only [coprimeSlice, Finset.mem_filter, Finset.mem_Ioo] at hU
    simp only [exactGcdSlice, Finset.mem_filter, Finset.mem_Ioo]
    refine ⟨⟨Nat.mul_pos hg hU.1.1, Nat.mul_lt_mul_of_pos_left hU.1.2 hg⟩, ?_⟩
    exact (gcd_mul_left_eq_self_iff hg).mpr hU.2
  · intro U₁ _ U₂ _ heq
    exact Nat.eq_of_mul_eq_mul_left hg heq
  · intro a ha
    simp only [exactGcdSlice, Finset.mem_filter, Finset.mem_Ioo] at ha
    have hdvd : g ∣ a := by
      rw [← ha.2]
      exact Nat.gcd_dvd_left a (g * Q)
    rcases hdvd with ⟨U, rfl⟩
    refine ⟨U, ?_, rfl⟩
    simp only [coprimeSlice, Finset.mem_filter, Finset.mem_Ioo]
    refine ⟨⟨?_, ?_⟩, (gcd_mul_left_eq_self_iff hg).mp ha.2⟩
    · by_contra hU0
      have hUeq : U = 0 := Nat.eq_zero_of_not_pos hU0
      subst hUeq
      simp at ha
    · exact Nat.lt_of_mul_lt_mul_left ha.1.2
  · intro U _
    rfl

/-- Reflected-pair version of `sum_exactGcdSlice_eq`: rewrites `g * Q - g * U = g * (Q - U)`. -/
theorem sum_exactGcdSlice_reflected_eq {α : Type*} [AddCommMonoid α]
    {g Q : ℕ} (hg : 0 < g) (F : ℕ → ℕ → α) :
    (∑ a ∈ exactGcdSlice g Q, F a (g * Q - a)) =
      ∑ U ∈ coprimeSlice Q, F (g * U) (g * (Q - U)) := by
  rw [sum_exactGcdSlice_eq hg (fun a => F a (g * Q - a))]
  refine Finset.sum_congr rfl fun U _ => ?_
  rw [← Nat.mul_sub_left_distrib]

/-- If `¬ Coprime g U`, then `g * U` has a nontrivial square factor, so `moebius (g * U) = 0`. -/
theorem moebius_mul_eq_zero_of_not_coprime {g U : ℕ} (hnc : ¬ Nat.Coprime g U) :
    (moebius (g * U) : ℤ) = 0 := by
  by_cases h0 : g * U = 0
  · simp [h0]
  · have hnsq : ¬ Squarefree (g * U) := by
      intro hsq
      have hd : 1 < Nat.gcd g U := by
        have hne1 : Nat.gcd g U ≠ 1 := hnc
        have hne0 : Nat.gcd g U ≠ 0 := by
          intro h0g
          have hg0 : g = 0 := (Nat.gcd_eq_zero_iff.mp h0g).1
          exact h0 (by simp [hg0])
        omega
      have hdvd_sq : Nat.gcd g U * Nat.gcd g U ∣ g * U :=
        Nat.mul_dvd_mul (Nat.gcd_dvd_left g U) (Nat.gcd_dvd_right g U)
      have hunit := hsq (Nat.gcd g U) hdvd_sq
      have heq1 : Nat.gcd g U = 1 := Nat.isUnit_iff.mp hunit
      omega
    exact moebius_eq_zero_of_not_squarefree hnsq

/-- For squarefree `g` and `Coprime g U`, `Coprime g V`, the paired Möbius product satisfies
    `moebius (g * U) * moebius (g * V) = moebius U * moebius V`. -/
theorem moebius_mul_pair_of_squarefree {g U V : ℕ}
    (hsq : Squarefree g) (hU : Nat.Coprime g U) (hV : Nat.Coprime g V) :
    (moebius (g * U) : ℤ) * moebius (g * V) = moebius U * moebius V := by
  rw [isMultiplicative_moebius.map_mul_of_coprime hU,
      isMultiplicative_moebius.map_mul_of_coprime hV]
  have hsq_mu : (moebius g : ℤ) * moebius g = 1 := by
    rw [moebius_apply_of_squarefree hsq]
    have hpow : ((-1 : ℤ) ^ cardFactors g) * ((-1 : ℤ) ^ cardFactors g) = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]
      norm_num
    exact hpow
  calc
    (moebius g : ℤ) * moebius U * (moebius g * moebius V)
        = (moebius g * moebius g) * (moebius U * moebius V) := by ring
    _ = 1 * (moebius U * moebius V) := by rw [hsq_mu]
    _ = moebius U * moebius V := one_mul _

/-- Weighted reflected Möbius sum over `exactGcdSlice g Q` for squarefree `g > 0`:
    factors `moebius (g * U) * moebius (g * (Q - U))` onto `coprimeSliceSquarefreeSupport g Q`
    without requiring `Coprime g Q`. -/
theorem sum_exactGcdSlice_reflected_moebius {R : Type*} [CommRing R]
    {g Q : ℕ} (hg : 0 < g) (hsq : Squarefree g) (w : ℕ → R) :
    (∑ a ∈ exactGcdSlice g Q, w a * ((moebius a : ℤ) * moebius (g * Q - a) : ℤ)) =
      ∑ U ∈ coprimeSliceSquarefreeSupport g Q,
        w (g * U) * ((moebius U : ℤ) * moebius (Q - U) : ℤ) := by
  rw [sum_exactGcdSlice_reflected_eq hg (fun a b => w a * ((moebius a : ℤ) * moebius b : ℤ))]
  rw [coprimeSliceSquarefreeSupport, Finset.sum_filter]
  refine Finset.sum_congr rfl fun U _ => ?_
  by_cases hcop : Nat.Coprime g U ∧ Nat.Coprime g (Q - U)
  · simp [hcop, moebius_mul_pair_of_squarefree hsq hcop.1 hcop.2]
  · simp only [hcop, ↓reduceIte]
    have hzero : (moebius (g * U) : ℤ) * moebius (g * (Q - U)) = 0 := by
      by_cases h1 : Nat.Coprime g U
      · have h2 : ¬ Nat.Coprime g (Q - U) := fun h => hcop ⟨h1, h⟩
        rw [moebius_mul_eq_zero_of_not_coprime h2, mul_zero]
      · rw [moebius_mul_eq_zero_of_not_coprime h1, zero_mul]
    simp [hzero]

/-! ## Part 2: Shared-Cofactor Effective-Step Uniqueness Criterion -/

/-- Effective progression step `r_eff = r₀ / gcd(r₀, q₀)` for a shared cofactor `q₀`
    modulo `r₀`. -/
def effectiveStep (r₀ q₀ : ℕ) : ℕ :=
  r₀ / Nat.gcd r₀ q₀

/-- Core divisibility step: for `r₀ > 0`, if `r₀ ∣ q₀ * d` in `ℕ`, then
    `effectiveStep r₀ q₀ ∣ d`. -/
theorem effectiveStep_dvd_of_mul_dvd {r₀ q₀ d : ℕ} (hr₀ : 0 < r₀) (hdvd : r₀ ∣ q₀ * d) :
    effectiveStep r₀ q₀ ∣ d := by
  have hpos : 0 < Nat.gcd r₀ q₀ := Nat.gcd_pos_of_pos_left q₀ hr₀
  have hr_eq : Nat.gcd r₀ q₀ * effectiveStep r₀ q₀ = r₀ :=
    Nat.mul_div_cancel' (Nat.gcd_dvd_left r₀ q₀)
  have hq_eq : Nat.gcd r₀ q₀ * (q₀ / Nat.gcd r₀ q₀) = q₀ :=
    Nat.mul_div_cancel' (Nat.gcd_dvd_right r₀ q₀)
  have hcop : Nat.Coprime (effectiveStep r₀ q₀) (q₀ / Nat.gcd r₀ q₀) :=
    Nat.coprime_div_gcd_div_gcd hpos
  have hdvd' : effectiveStep r₀ q₀ ∣ (q₀ / Nat.gcd r₀ q₀) * d := by
    rcases hdvd with ⟨k, hk⟩
    refine ⟨k, ?_⟩
    apply Nat.eq_of_mul_eq_mul_left hpos
    calc
      Nat.gcd r₀ q₀ * ((q₀ / Nat.gcd r₀ q₀) * d)
          = (Nat.gcd r₀ q₀ * (q₀ / Nat.gcd r₀ q₀)) * d := by ring
      _ = q₀ * d := by rw [hq_eq]
      _ = r₀ * k := hk
      _ = (Nat.gcd r₀ q₀ * effectiveStep r₀ q₀) * k := by rw [hr_eq]
      _ = Nat.gcd r₀ q₀ * (effectiveStep r₀ q₀ * k) := by ring
  exact hcop.dvd_of_dvd_mul_left hdvd'

/-- Integer congruence version: for `r₀ > 0`, `q₀ * a ≡ q₀ * b [ZMOD r₀]` implies
    `effectiveStep r₀ q₀ ∣ (a - b)`. -/
theorem effectiveStep_int_dvd_sub_of_modeq {r₀ q₀ : ℕ} {a b : ℤ}
    (hr₀ : 0 < r₀)
    (hmod : (q₀ : ℤ) * a ≡ (q₀ : ℤ) * b [ZMOD (r₀ : ℤ)]) :
    (effectiveStep r₀ q₀ : ℤ) ∣ (a - b) := by
  have hdvd_z : (r₀ : ℤ) ∣ (q₀ : ℤ) * (a - b) := by
    have h := Int.modEq_iff_dvd.mp hmod.symm
    simpa [mul_sub] using h
  have hdvd_nat : r₀ ∣ q₀ * (a - b).natAbs := by
    have h1 : (r₀ : ℤ) ∣ ((q₀ * (a - b).natAbs : ℕ) : ℤ) := by
      rw [Int.natCast_mul]
      have habs : ((a - b).natAbs : ℤ) = |a - b| := Int.natCast_natAbs (a - b)
      rcases le_or_gt 0 (a - b) with hge | hlt
      · rw [habs, abs_of_nonneg hge]; exact hdvd_z
      · rw [habs, abs_of_neg hlt, mul_neg]; exact dvd_neg.mpr hdvd_z
    exact Int.ofNat_dvd.mp h1
  have heff_nat : effectiveStep r₀ q₀ ∣ (a - b).natAbs :=
    effectiveStep_dvd_of_mul_dvd hr₀ hdvd_nat
  exact Int.natCast_dvd.mpr heff_nat

/-- Strict effective-step uniqueness: if `q₀ * a ≡ q₀ * b [ZMOD r₀]` and
    `|a - b| < effectiveStep r₀ q₀`, then `a = b`. -/
theorem shared_cofactor_eq_of_abs_sub_lt_effectiveStep {r₀ q₀ : ℕ} {a b : ℤ}
    (hmod : (q₀ : ℤ) * a ≡ (q₀ : ℤ) * b [ZMOD (r₀ : ℤ)])
    (hlt : |a - b| < (effectiveStep r₀ q₀ : ℤ)) :
    a = b := by
  have heff_pos : 0 < effectiveStep r₀ q₀ := by
    have h0 : (0 : ℤ) < (effectiveStep r₀ q₀ : ℤ) := lt_of_le_of_lt (abs_nonneg _) hlt
    exact Int.ofNat_lt.mp h0
  have hr₀ : 0 < r₀ := by
    by_contra h0
    have hr0 : r₀ = 0 := Nat.eq_zero_of_not_pos h0
    subst hr0
    simp [effectiveStep] at heff_pos
  have hdvd : (effectiveStep r₀ q₀ : ℤ) ∣ (a - b) :=
    effectiveStep_int_dvd_sub_of_modeq hr₀ hmod
  have hzero : a - b = 0 := by
    by_contra hne
    have hpos : 0 < |a - b| := abs_pos.mpr hne
    have hdvd_abs : (effectiveStep r₀ q₀ : ℤ) ∣ |a - b| := by
      rcases le_or_gt 0 (a - b) with hge | hlt0
      · simpa [abs_of_nonneg hge] using hdvd
      · simpa [abs_of_neg hlt0] using dvd_neg.mpr hdvd
    have hle : (effectiveStep r₀ q₀ : ℤ) ≤ |a - b| := Int.le_of_dvd hpos hdvd_abs
    linarith
  exact sub_eq_zero.mp hzero

/-- Window/support criterion (Paper 2, Theorem 5): if `q₀ > 0`, `q₀ * a ≡ q₀ * b [ZMOD r₀]`,
    `|a - b| ≤ 3 * Y`, `|q₀ * a - q₀ * b| ≤ H`, and `min (3 * Y) (H / q₀) < effectiveStep r₀ q₀`,
    then `a = b` and `q₀ * a = q₀ * b`. -/
theorem shared_cofactor_eq_of_min_window_lt_effectiveStep {r₀ q₀ Y H : ℕ} {a b : ℤ}
    (hq₀ : 0 < q₀)
    (hmod : (q₀ : ℤ) * a ≡ (q₀ : ℤ) * b [ZMOD (r₀ : ℤ)])
    (hY : |a - b| ≤ (3 * Y : ℕ))
    (hH : |(q₀ : ℤ) * a - (q₀ : ℤ) * b| ≤ (H : ℕ))
    (hlt : min (3 * Y) (H / q₀) < effectiveStep r₀ q₀) :
    a = b ∧ (q₀ : ℤ) * a = (q₀ : ℤ) * b := by
  have hdiv : |a - b| ≤ (H / q₀ : ℕ) := by
    have hmul : (q₀ : ℤ) * |a - b| ≤ (H : ℤ) := by
      have hq_nonneg : (0 : ℤ) ≤ (q₀ : ℤ) := Nat.cast_nonneg q₀
      calc
        (q₀ : ℤ) * |a - b| = |(q₀ : ℤ)| * |a - b| := by rw [abs_of_nonneg hq_nonneg]
        _ = |(q₀ : ℤ) * (a - b)| := by rw [abs_mul]
        _ = |(q₀ : ℤ) * a - (q₀ : ℤ) * b| := by rw [mul_sub]
        _ ≤ (H : ℤ) := hH
    have hnat : q₀ * (a - b).natAbs ≤ H := by
      have hcast : ((q₀ * (a - b).natAbs : ℕ) : ℤ) ≤ (H : ℤ) := by
        rw [Int.natCast_mul, Int.natCast_natAbs]
        exact hmul
      exact Int.ofNat_le.mp hcast
    have hle_div : (a - b).natAbs ≤ H / q₀ :=
      (Nat.le_div_iff_mul_le hq₀).mpr (by simpa [Nat.mul_comm] using hnat)
    rw [← Int.natCast_natAbs]
    exact Int.ofNat_le.mpr hle_div
  have hmin : |a - b| ≤ (min (3 * Y) (H / q₀) : ℕ) := by
    rw [Nat.cast_min]
    exact le_min hY hdiv
  have hlt_z : |a - b| < (effectiveStep r₀ q₀ : ℤ) :=
    lt_of_le_of_lt hmin (Int.ofNat_lt.mpr hlt)
  have hab : a = b := shared_cofactor_eq_of_abs_sub_lt_effectiveStep hmod hlt_z
  exact ⟨hab, by rw [hab]⟩

/-- Explicit counterexample showing the raw step `r₀` alone is insufficient when `gcd(r₀, q₀) > 1`:
    with `r₀ = 6`, `q₀ = 2`, `a = 0`, `b = 3`, we have `q₀ * a ≡ q₀ * b [ZMOD r₀]` and
    `|a - b| < r₀`, yet `a ≠ b` because `effectiveStep 6 2 = 3`. -/
theorem raw_step_insufficient_counterexample :
    let r₀ : ℕ := 6
    let q₀ : ℕ := 2
    let a : ℤ := 0
    let b : ℤ := 3
    effectiveStep r₀ q₀ = 3 ∧
      (q₀ : ℤ) * a ≡ (q₀ : ℤ) * b [ZMOD (r₀ : ℤ)] ∧
      |a - b| < (r₀ : ℤ) ∧
      a ≠ b := by
  refine ⟨by decide, ?_, by norm_num, by norm_num⟩
  change (2 : ℤ) * 0 ≡ (2 : ℤ) * 3 [ZMOD (6 : ℤ)]
  decide

end GoldbachCircleToolkit.ReflectedGcdStep
