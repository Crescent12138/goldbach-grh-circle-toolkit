/-
Copyright (c) 2026 sceneriiii. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Paired quartic differences: a resultant factorization, its zero branch,
and reconstruction from a nonzero linear difference, the quadratic difference,
and two cross differences. The proofs use ring identities and cancellation over integers.
Main interfaces: quartic_factorization, resonant_divisor_product,
quadruple_eq_of_invariants. Independently authored with Codex assistance.
The factorization agrees, after multiplication by -2, with Lemma 3.1,
equation (3.3), in Brandes and Wooley, Structure and paucity in affine
diagonal systems, I (2026), https://arxiv.org/abs/2602.02911.
-/
import Mathlib

namespace GoldbachCircleToolkit.QuarticFiber

def linearGap (a b c d : ℤ) : ℤ := a + b - c - d

def quadraticGap (a b c d : ℤ) : ℤ := a ^ 2 + b ^ 2 - c ^ 2 - d ^ 2

def quarticGap (a b c d : ℤ) : ℤ := a ^ 4 + b ^ 4 - c ^ 4 - d ^ 4

def mixedFactor (a b c d : ℤ) : ℤ :=
  a ^ 2 + a * b + b ^ 2 - c ^ 2 - c * d - d ^ 2

def totalSum (a b c d : ℤ) : ℤ := a + b + c + d

def resultant (a b c d : ℤ) : ℤ :=
  4 * quarticGap a b c d * linearGap a b c d ^ 2 -
    2 * quadraticGap a b c d *
      (quadraticGap a b c d ^ 2 + linearGap a b c d ^ 4)

theorem quartic_factorization (a b c d : ℤ) :
    resultant a b c d =
      -16 * ((a - c) * (a - d) * (b - c) * (b - d)) * mixedFactor a b c d := by
  unfold resultant quarticGap linearGap quadraticGap mixedFactor
  ring

theorem mixed_factor_relation (a b c d : ℤ) :
    2 * mixedFactor a b c d =
      quadraticGap a b c d + linearGap a b c d * totalSum a b c d := by
  unfold mixedFactor quadraticGap linearGap totalSum
  ring

theorem difference_squares_identity (a b c d : ℤ) :
    (a - b) ^ 2 - (c - d) ^ 2 =
      2 * quadraticGap a b c d - linearGap a b c d * totalSum a b c d := by
  unfold quadraticGap linearGap totalSum
  ring

theorem quartic_second_difference (x H k : ℤ) :
    (x + H + k) ^ 4 - (x + k) ^ 4 - (x + H) ^ 4 + x ^ 4 =
      H * k * (3 * (2 * x + H + k) ^ 2 + H ^ 2 + k ^ 2) := by
  ring

theorem shifted_second_difference (P : ℤ → ℤ) (x H k h V : ℤ)
    (hV : P (x + H) - P x - P (x + k + H - h) + P (x + k) = V) :
    P (x + k + H) - P (x + k) - P (x + H) + P x =
      P ((x + k + H - h) + h) - P (x + k + H - h) - V := by
  rw [show (x + k + H - h) + h = x + k + H by ring]
  linarith

theorem quartic_shifted_second_difference (x H k h V : ℤ)
    (hV : (x + H) ^ 4 - x ^ 4 - (x + k + H - h) ^ 4 + (x + k) ^ 4 = V) :
    H * k * (3 * (2 * x + H + k) ^ 2 + H ^ 2 + k ^ 2) =
      h * (4 * (x + k + H - h) ^ 3 + 6 * h * (x + k + H - h) ^ 2 +
        4 * h ^ 2 * (x + k + H - h) + h ^ 3) - V := by
  rw [← hV]
  ring

theorem mixed_factor_eq_zero_of_resultant_eq_zero (a b c d : ℤ)
    (hR : resultant a b c d = 0)
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) :
    mixedFactor a b c d = 0 := by
  have hcross : (a - c) * (a - d) * (b - c) * (b - d) ≠ 0 :=
    mul_ne_zero
      (mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hac) (sub_ne_zero.mpr had))
        (sub_ne_zero.mpr hbc))
      (sub_ne_zero.mpr hbd)
  have hcoefficient : -16 * ((a - c) * (a - d) * (b - c) * (b - d)) ≠ 0 :=
    mul_ne_zero (by norm_num) hcross
  have hproduct :
      (-16 * ((a - c) * (a - d) * (b - c) * (b - d))) * mixedFactor a b c d = 0 :=
    (quartic_factorization a b c d).symm.trans hR
  exact (mul_eq_zero.mp hproduct).resolve_left hcoefficient

theorem resonant_linear_relation (a b c d : ℤ)
    (hR : resultant a b c d = 0)
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) :
    linearGap a b c d * totalSum a b c d = -quadraticGap a b c d := by
  have hF := mixed_factor_eq_zero_of_resultant_eq_zero a b c d hR hac had hbc hbd
  have h := mixed_factor_relation a b c d
  rw [hF] at h
  linarith

theorem resonant_difference_squares (a b c d : ℤ)
    (hR : resultant a b c d = 0)
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) :
    (a - b) ^ 2 - (c - d) ^ 2 = 3 * quadraticGap a b c d := by
  rw [difference_squares_identity,
    resonant_linear_relation a b c d hR hac had hbc hbd]
  ring

theorem resonant_divisor_product (a b c d : ℤ)
    (hR : resultant a b c d = 0)
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) :
    ((a - b) - (c - d)) * ((a - b) + (c - d)) = 3 * quadraticGap a b c d := by
  calc
    _ = (a - b) ^ 2 - (c - d) ^ 2 := by ring
    _ = _ := resonant_difference_squares a b c d hR hac had hbc hbd

theorem resonant_divisor_factors_ne_zero (a b c d : ℤ)
    (hR : resultant a b c d = 0)
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d)
    (hD : quadraticGap a b c d ≠ 0) :
    (a - b) - (c - d) ≠ 0 ∧ (a - b) + (c - d) ≠ 0 := by
  have hproduct : ((a - b) - (c - d)) * ((a - b) + (c - d)) ≠ 0 := by
    rw [resonant_divisor_product a b c d hR hac had hbc hbd]
    exact mul_ne_zero (by norm_num) hD
  exact mul_ne_zero_iff.mp hproduct

theorem anchor_reconstruction (a b c d : ℤ) :
    (2 * linearGap a b c d) * a =
      quadraticGap a b c d - (linearGap a b c d - (a - d)) ^ 2 +
        2 * (a - c) * (linearGap a b c d - (a - d)) + (a - d) ^ 2 := by
  unfold linearGap quadraticGap
  ring

/-- A nonzero linear difference makes the four invariants determine the quadruple.
The nonzero hypothesis is necessary: `(1, 4, 2, 3)` and `(2, 5, 3, 4)` both have
`(linearGap, quadraticGap, a - c, a - d) = (0, 4, -1, -2)`.
-/
theorem quadruple_eq_of_invariants (a b c d a' b' c' d' : ℤ)
    (hh : linearGap a b c d = linearGap a' b' c' d')
    (hD : quadraticGap a b c d = quadraticGap a' b' c' d')
    (he : a - c = a' - c') (hf : a - d = a' - d')
    (hne : linearGap a b c d ≠ 0) :
    a = a' ∧ b = b' ∧ c = c' ∧ d = d' := by
  have h1 := anchor_reconstruction a b c d
  have h2 := anchor_reconstruction a' b' c' d'
  rw [← hh, ← hD, ← he, ← hf] at h2
  have hmul : (2 * linearGap a b c d) * a = (2 * linearGap a b c d) * a' :=
    h1.trans h2.symm
  have ha : a = a' :=
    mul_left_cancel₀ (mul_ne_zero (by norm_num : (2 : ℤ) ≠ 0) hne) hmul
  unfold linearGap at hh
  exact ⟨ha, by omega, by omega, by omega⟩

end GoldbachCircleToolkit.QuarticFiber
