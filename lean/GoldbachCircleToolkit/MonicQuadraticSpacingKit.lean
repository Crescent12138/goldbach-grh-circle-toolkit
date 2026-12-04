/- Copyright (c) 2026 Hao Wu (@thehowiewu). Released under Apache-2.0.

For a related Vandermonde argument for square congruences, see Theorem 10
in Cilleruelo and Granville, Lattice points on circles, squares in arithmetic
progressions and sumsets of squares (arXiv:math/0608109). -/
import Mathlib

namespace GoldbachCircleToolkit.MonicQuadraticSpacing

/-- Three natural numbers with the same value under a monic quadratic modulo
    any modulus have a span whose cube is at least four times the modulus.
    The coefficients range over the whole residue ring. Equality occurs for
    the polynomial t² + t at 0, 1, 2 modulo 2. -/
theorem four_mul_modulus_le_span_cube {q x y z : ℕ} (b c : ZMod q)
    (hxy : x < y) (hyz : y < z)
    (h₁ : (x : ZMod q) ^ 2 + b * x + c = (y : ZMod q) ^ 2 + b * y + c)
    (h₂ : (y : ZMod q) ^ 2 + b * y + c = (z : ZMod q) ^ 2 + b * z + c) :
    4 * q ≤ (z - x) ^ 3 := by
  have hdvd : q ∣ (y - x) * (z - y) * (z - x) := by
    apply (ZMod.natCast_eq_zero_iff _ _).1
    push_cast [Nat.cast_sub hxy.le, Nat.cast_sub hyz.le, Nat.cast_sub (hxy.trans hyz).le]
    linear_combination (z - y : ZMod q) * h₁ + (x - y : ZMod q) * h₂
  let d := y - x
  let e := z - y
  have span : z - x = d + e := by dsimp [d, e]; omega
  have hd : 0 < d := Nat.sub_pos_of_lt hxy
  have he : 0 < e := Nat.sub_pos_of_lt hyz
  have hq : q ≤ d * e * (d + e) := by
    rw [← span]
    exact Nat.le_of_dvd (Nat.mul_pos (Nat.mul_pos hd he) (Nat.sub_pos_of_lt (hxy.trans hyz))) hdvd
  have hamgm : 4 * d * e ≤ (d + e) ^ 2 := by
    have h : (4 : ℤ) * d * e ≤ (d + e : ℤ) ^ 2 := by
      nlinarith [sq_nonneg ((d : ℤ) - e)]
    exact_mod_cast h
  calc
    4 * q ≤ 4 * (d * e * (d + e)) := Nat.mul_le_mul_left 4 hq
    _ = (4 * d * e) * (d + e) := by ring
    _ ≤ (d + e) ^ 2 * (d + e) := Nat.mul_le_mul_right _ hamgm
    _ = (z - x) ^ 3 := by rw [span, pow_succ (d + e) 2]

end GoldbachCircleToolkit.MonicQuadraticSpacing
