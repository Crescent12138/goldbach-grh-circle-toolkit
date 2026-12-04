/-
Copyright (c) 2026 ElixirTradingSystem. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

`z ^ 4` and `z ^ 2` are congruent modulo twelve for every integer `z`.  Consequently a
difference of two three-term sums of squares is divisible by twelve whenever the
corresponding sums of fourth powers agree.  The practical use is a *non-emptiness
criterion*: a quantity that is known to be a non-zero difference of this shape is
automatically larger than `M ^ (1 / 8)` as soon as `M < 12 ^ 8`, so a hypothesis of the
form `M ^ (1 / 8) < h` never rules out such a difference (it is equivalent to `h ≠ 0`).

Main results:
* `pow_four_eq_pow_two_mod_twelve` : `z ^ 4 ≡ z ^ 2 [ZMOD 12]`;
* `twelve_dvd_pow_four_sub_pow_two` : the divisibility form `12 ∣ z ^ 4 - z ^ 2`;
* `sum_pow_four_modEq_sum_pow_two` : the same congruence for arbitrary finite sums;
* `sum_pow_two_sub_sum_pow_two_dvd_twelve` : the three-term corollary for `Fin 3`;
* `rpow_eighth_lt_iff_ne_zero` : the large-gap criterion `M ^ (1 / 8) < h ↔ h ≠ 0`.

The reduction is `ZMod 12`: after casting to `ZMod 12` the claim is a finite check over the
twelve residue classes, and `ZMod.intCast_eq_intCast_iff` transports it back to `ℤ`.
Depends ONLY on Mathlib; the kernel footprint is strictly
`[propext, Classical.choice, Quot.sound]`.
-/
import Mathlib

namespace GoldbachCircleToolkit.QuarticSquareMod12

/-- **Every fourth power agrees with the corresponding square modulo twelve.**
`z ^ 4 ≡ z ^ 2 [ZMOD 12]` for every integer `z`; equivalently `12 ∣ z ^ 4 - z ^ 2`.
The twelve residue classes modulo twelve are checked after casting to `ZMod 12`. -/
theorem pow_four_eq_pow_two_mod_twelve (z : ℤ) : z ^ 4 ≡ z ^ 2 [ZMOD 12] := by
  have h : ∀ x : ZMod 12, x ^ 4 = x ^ 2 := by decide
  have hz := h (z : ZMod 12)
  rw [← Int.cast_pow, ← Int.cast_pow] at hz
  exact (ZMod.intCast_eq_intCast_iff _ _ 12).mp hz

/-- Divisibility form of `pow_four_eq_pow_two_mod_twelve`: `12 ∣ z ^ 4 - z ^ 2`. -/
theorem twelve_dvd_pow_four_sub_pow_two (z : ℤ) : (12 : ℤ) ∣ z ^ 4 - z ^ 2 :=
  Int.modEq_iff_dvd.mp (pow_four_eq_pow_two_mod_twelve z).symm

/-- The congruence passes to arbitrary finite sums: `∑ z_i ^ 4 ≡ ∑ z_i ^ 2 [ZMOD 12]`. -/
theorem sum_pow_four_modEq_sum_pow_two {ι : Type*} (s : Finset ι) (z : ι → ℤ) :
    (∑ i ∈ s, (z i) ^ 4) ≡ (∑ i ∈ s, (z i) ^ 2) [ZMOD 12] :=
  Int.ModEq.sum (fun i _ => pow_four_eq_pow_two_mod_twelve (z i))

/-- **Three-term corollary.** If two triples of integers have equal sums of fourth powers,
then the difference of their sums of squares is divisible by twelve:
`Σ z_i ^ 2 - Σ z'_i ^ 2 ≡ 0 [ZMOD 12]`.

Use case: it turns an *equality* of fourth-power sums (an additive-energy / collision
constraint) into a fixed residue class for the difference of square sums, which is what
makes the large-gap criterion below applicable. -/
theorem sum_pow_two_sub_sum_pow_two_dvd_twelve (z z' : Fin 3 → ℤ)
    (hpow : ∑ i, (z i) ^ 4 = ∑ i, (z' i) ^ 4) :
    (12 : ℤ) ∣ (∑ i, (z i) ^ 2) - ∑ i, (z' i) ^ 2 := by
  have h1 : (∑ i, (z i) ^ 4) ≡ (∑ i, (z i) ^ 2) [ZMOD 12] := by
    simpa using sum_pow_four_modEq_sum_pow_two Finset.univ z
  have h2 : (∑ i, (z' i) ^ 4) ≡ (∑ i, (z' i) ^ 2) [ZMOD 12] := by
    simpa using sum_pow_four_modEq_sum_pow_two Finset.univ z'
  have h4 : (∑ i, (z i) ^ 4) ≡ (∑ i, (z' i) ^ 4) [ZMOD 12] := by rw [hpow]
  exact Int.modEq_iff_dvd.mp ((h2.symm.trans h4.symm).trans h1)

/-- **Large-gap criterion.** For a non-zero multiple `h` of twelve and a bound `M < 12 ^ 8`,
the condition `M ^ (1 / 8) < h` is *equivalent* to `h ≠ 0`.

In other words: below `12 ^ 8` the hypothesis that a difference of this shape is a large
gap never excludes a genuinely non-zero difference — the class of admissible differences
is non-empty exactly when the difference is non-zero.  Above `12 ^ 8` the criterion
becomes a real restriction, because multiples of twelve can then be smaller than
`M ^ (1 / 8)`. -/
theorem rpow_eighth_lt_iff_ne_zero {M h : ℕ} (hM : M < 12 ^ 8) (hdvd : (12 : ℕ) ∣ h) :
    (M : ℝ) ^ ((1 : ℝ) / 8) < (h : ℝ) ↔ h ≠ 0 := by
  constructor
  · rintro hlt rfl
    have hnonneg : (0 : ℝ) ≤ (M : ℝ) ^ ((1 : ℝ) / 8) := Real.rpow_nonneg (by positivity) _
    simp only [Nat.cast_zero] at hlt
    linarith
  · intro hne
    have h0 : 0 < h := Nat.pos_of_ne_zero hne
    have hge : 12 ≤ h := Nat.le_of_dvd h0 hdvd
    have hgeR : (12 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hge
    have hM8 : (M : ℝ) < (12 : ℝ) ^ 8 := by
      have h' : (M : ℝ) < ((12 ^ 8 : ℕ) : ℝ) := by exact_mod_cast hM
      have hcast : ((12 ^ 8 : ℕ) : ℝ) = (12 : ℝ) ^ 8 := by
        push_cast
        ring
      rwa [hcast] at h'
    have hroot : ((12 : ℝ) ^ 8) ^ ((1 : ℝ) / 8) = 12 := by
      have h := Real.pow_rpow_inv_natCast (x := (12 : ℝ)) (by positivity) (by norm_num : (8 : ℕ) ≠ 0)
      simpa [one_div] using h
    have hlt : (M : ℝ) ^ ((1 : ℝ) / 8) < ((12 : ℝ) ^ 8) ^ ((1 : ℝ) / 8) :=
      (Real.rpow_lt_rpow_iff (by positivity) (by positivity) (by norm_num)).mpr hM8
    linarith

end GoldbachCircleToolkit.QuarticSquareMod12
