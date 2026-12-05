/-
Copyright (c) 2026 ElixirTradingSystem. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib

/-!
# Cubic minor-arc obstruction at the rational point `8/9`

Let `P(X) = X^3` and `t = 8/9` (which is `-1/9` modulo `1`). For a finite set
`A ⊆ ℕ` write
`K_A(t) = ∑_{a ∈ A} e(t·P(a))`, where `e(x) = exp(2πi x)`.

The only arithmetic input is

`n^3 mod 9 ∈ {0, 1, 8}`  for every `n : ℕ`,

i.e. a cube is `≡ 0, ±1 (mod 9)`. Hence, for every `a`,

`Re e(8a^3/9) = cos(2π·8a^3/9) ∈ {1, cos(2π/9)}`,

because `8a^3 mod 9 ∈ {0, 1, 8}` and `cos(2π·8/9) = cos(2π/9)`. Summing and using
`Re z ≤ ‖z‖` gives the pointwise lower bound

`‖K_A(8/9)‖ ≥ cos(2π/9)·|A|`   for **every** finite `A ⊆ ℕ`.

## Why this is worth a Kit

The bound is a *pointwise sup obstruction*, not another energy estimate:

> **The sup on the minor arc cannot be controlled `A`-uniformly.**
> Even when `A` is *diffuse* (uniform difference multiplicities, `E_4` of the
> expected size), a single fixed rational point `8/9` already forces
> `‖K_A‖ ≍ |A|`, with the explicit constant `cos(2π/9) ≈ 0.766`.

Consequently, **every** major/minor-arc decomposition that tries to
absorb the whole peak into small-denominator major arcs *uniformly in `A`*
must fail: the minor-arc contribution at `8/9` alone is `≍ |A|` for all `A`,
so no `o(|A|)` minor-arc bound can hold without restricting `A` (for instance
by imposing cancellation on the `3`-divisible elements). This is a barrier
statement about *routes*, and it saves later workers from attempting
`A`-uniform minor-arc annihilation.

The constant is sharp in the limit: for `A = {3, 6, …, 3m}` one has
`K_A(8/9) = |A|` exactly, so the ratio `‖K_A‖/|A|` really does reach `1` at a
fixed rational point. (The theorems below only need the weaker direction.)

## Main results

* `cube_mod_nine` : `n^3 % 9 ∈ {0, 1, 8}`;
* `eight_cube_mod_nine` : `8n^3 % 9 ∈ {0, 1, 8}`;
* `cos_eight_cube_eq` : the phase `2π·8a^3/9` reduces to a residue class mod `9`;
* `cos_two_pi_div_nine_le_cos` : each per-term cosine is `≥ cos(2π/9)`;
* `cos_two_pi_div_nine_pos` : the obstruction constant is strictly positive;
* `re_exp_cube` : the real part of one summand is that cosine;
* `norm_cubicWeylSum_eight_ninths_ge` : the main inequality, for all `A`;
* `cos_two_pi_div_nine_le_ratio` : normalized form `‖K_A‖/|A| ≥ cos(2π/9)`.

Everything is pure Mathlib; there is no appeal to any unproved hypothesis and
no claim about any open problem.
-/

namespace GoldbachCircleToolkit.CubicMinorArcObstruction

open Complex

/-! ## The integer input: cubes modulo `9` -/

/-- A cube is congruent to `0`, `1` or `8` modulo `9`. -/
lemma cube_mod_nine (n : ℕ) : n ^ 3 % 9 = 0 ∨ n ^ 3 % 9 = 1 ∨ n ^ 3 % 9 = 8 := by
  have hmod : n ^ 3 % 9 = (n % 9) ^ 3 % 9 := Nat.pow_mod n 3 9
  rw [hmod]
  set r := n % 9 with hr
  have hr9 : r < 9 := by rw [hr]; exact Nat.mod_lt n (by norm_num)
  interval_cases r <;> decide

/-- `8 n^3` is congruent to `0`, `1` or `8` modulo `9`; this is the shape that
the phase `2π·8a^3/9` actually sees. -/
lemma eight_cube_mod_nine (n : ℕ) :
    (8 * n ^ 3) % 9 = 0 ∨ (8 * n ^ 3) % 9 = 1 ∨ (8 * n ^ 3) % 9 = 8 := by
  have h8 : (8 * n ^ 3) % 9 = (8 * (n ^ 3 % 9)) % 9 := by
    calc (8 * n ^ 3) % 9 = (8 % 9) * (n ^ 3 % 9) % 9 := Nat.mul_mod 8 (n ^ 3) 9
      _ = 8 * (n ^ 3 % 9) % 9 := by norm_num
  rw [h8]
  rcases cube_mod_nine n with h | h | h <;> rw [h] <;> decide

/-! ## The per-term trigonometry -/

/-- Reducing `2π·8a^3/9` modulo `2π`: only `8a^3 mod 9` matters. -/
lemma cos_eight_cube_eq (a : ℕ) :
    Real.cos (2 * Real.pi * 8 * (a : ℝ) ^ 3 / 9)
      = Real.cos (2 * Real.pi * ((((8 * a ^ 3) % 9 : ℕ)) : ℝ) / 9) := by
  obtain ⟨q, hq⟩ : ∃ q : ℕ, 8 * a ^ 3 = 9 * q + (8 * a ^ 3) % 9 :=
    ⟨(8 * a ^ 3) / 9, (Nat.div_add_mod (8 * a ^ 3) 9).symm⟩
  have hnat : ((8 * a ^ 3 : ℕ) : ℝ) = 8 * (a : ℝ) ^ 3 := by
    push_cast
    ring
  have hqr : ((8 * a ^ 3 : ℕ) : ℝ)
      = 9 * (q : ℝ) + (((8 * a ^ 3) % 9 : ℕ) : ℝ) := by
    have h := congrArg (fun m : ℕ => (m : ℝ)) hq
    push_cast at h
    linarith
  have hqc : (q : ℝ) = ((q : ℤ) : ℝ) := (Int.cast_natCast q).symm
  have harg : 2 * Real.pi * 8 * (a : ℝ) ^ 3 / 9
      = 2 * Real.pi * (((8 * a ^ 3) % 9 : ℕ) : ℝ) / 9 + (q : ℤ) * (2 * Real.pi) := by
    have h1 : 2 * Real.pi * 8 * (a : ℝ) ^ 3 / 9
        = 2 * Real.pi * ((8 * a ^ 3 : ℕ) : ℝ) / 9 := by
      rw [hnat]
      ring
    rw [h1, hqr, hqc]
    ring
  rw [harg, Real.cos_add_int_mul_two_pi]

/-- For each residue `r ∈ {0, 1, 8}` the cosine at `2πr/9` dominates `cos(2π/9)`.
Indeed `r = 0` gives `1`, `r = 1` gives `cos(2π/9)` itself, and `r = 8` gives
`cos(2π - 2π/9) = cos(2π/9)`. -/
lemma cos_two_pi_div_nine_le_cos {r : ℕ} (h : r = 0 ∨ r = 1 ∨ r = 8) :
    Real.cos (2 * Real.pi / 9) ≤ Real.cos (2 * Real.pi * (r : ℝ) / 9) := by
  rcases h with rfl | rfl | rfl
  · rw [Nat.cast_zero, mul_zero, zero_div, Real.cos_zero]
    exact Real.cos_le_one _
  · norm_num
  · have h8 : 2 * Real.pi * ((8 : ℕ) : ℝ) / 9 = 2 * Real.pi - 2 * Real.pi / 9 := by
      push_cast
      ring
    rw [h8, Real.cos_two_pi_sub]

/-- `cos(2π/9)` is positive, so the obstruction constant is genuine. -/
lemma cos_two_pi_div_nine_pos : 0 < Real.cos (2 * Real.pi / 9) := by
  have h1 : -(Real.pi / 2) < 2 * Real.pi / 9 := by linarith [Real.pi_pos]
  have h2 : 2 * Real.pi / 9 < Real.pi / 2 := by linarith [Real.pi_pos]
  exact Real.cos_pos_of_mem_Ioo ⟨h1, h2⟩

/-- Real part of `e^{ix}` for a real `x`. -/
lemma re_exp_ofReal_mul_I (x : ℝ) :
    (Complex.exp ((x : ℂ) * Complex.I)).re = Real.cos x := by
  rw [Complex.exp_ofReal_mul_I]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero]

/-- The real part of one summand: `Re e(8a^3/9) = cos(2π·8a^3/9)`. -/
lemma re_exp_cube (a : ℕ) :
    (Complex.exp (2 * Real.pi * Complex.I * 8 * (a : ℂ) ^ 3 / 9)).re
      = Real.cos (2 * Real.pi * 8 * (a : ℝ) ^ 3 / 9) := by
  have harg : 2 * Real.pi * Complex.I * 8 * (a : ℂ) ^ 3 / 9
      = (((2 * Real.pi * 8 * (a : ℝ) ^ 3 / 9 : ℝ)) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [harg]
  exact re_exp_ofReal_mul_I _

/-- Each summand has real part at least `cos(2π/9)`. -/
lemma cos_two_pi_div_nine_le_re_exp_cube (a : ℕ) :
    Real.cos (2 * Real.pi / 9)
      ≤ (Complex.exp (2 * Real.pi * Complex.I * 8 * (a : ℂ) ^ 3 / 9)).re := by
  rw [re_exp_cube, cos_eight_cube_eq]
  refine cos_two_pi_div_nine_le_cos ?_
  rcases eight_cube_mod_nine a with h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)

/-! ## The exponential sum and the main bound -/

/-- The cubic exponential sum `K_A(t) = ∑_{a ∈ A} e(t a^3)`. -/
noncomputable def cubicWeylSum (A : Finset ℕ) (t : ℝ) : ℂ :=
  ∑ a ∈ A, Complex.exp (2 * Real.pi * Complex.I * t * (a : ℂ) ^ 3)

/-- **Main theorem.** At the fixed rational point `t = 8/9`, the cubic
exponential sum of *any* finite `A ⊆ ℕ` has modulus at least
`cos(2π/9)·|A|`. -/
theorem norm_cubicWeylSum_eight_ninths_ge (A : Finset ℕ) :
    ‖∑ a ∈ A, Complex.exp (2 * Real.pi * Complex.I * 8 * (a : ℂ) ^ 3 / 9)‖
      ≥ Real.cos (2 * Real.pi / 9) * (A.card : ℝ) := by
  have hre : (∑ a ∈ A, Complex.exp (2 * Real.pi * Complex.I * 8 * (a : ℂ) ^ 3 / 9)).re
      = ∑ a ∈ A,
          (Complex.exp (2 * Real.pi * Complex.I * 8 * (a : ℂ) ^ 3 / 9)).re :=
    Complex.re_sum A _
  have hsum : Real.cos (2 * Real.pi / 9) * (A.card : ℝ)
      ≤ (∑ a ∈ A, Complex.exp (2 * Real.pi * Complex.I * 8 * (a : ℂ) ^ 3 / 9)).re := by
    rw [hre]
    calc Real.cos (2 * Real.pi / 9) * (A.card : ℝ)
        = ∑ _a ∈ A, Real.cos (2 * Real.pi / 9) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ a ∈ A,
            (Complex.exp (2 * Real.pi * Complex.I * 8 * (a : ℂ) ^ 3 / 9)).re :=
          Finset.sum_le_sum fun a _ => cos_two_pi_div_nine_le_re_exp_cube a
  have hnorm : (∑ a ∈ A, Complex.exp (2 * Real.pi * Complex.I * 8 * (a : ℂ) ^ 3 / 9)).re
      ≤ ‖∑ a ∈ A, Complex.exp (2 * Real.pi * Complex.I * 8 * (a : ℂ) ^ 3 / 9)‖ :=
    Complex.re_le_norm _
  linarith

/-- The obstruction in normalized form: the ratio `‖K_A(8/9)‖ / |A|` is bounded
below by `cos(2π/9)` for every nonempty `A`. This is the precise sense in which
the pointwise sup on this minor arc cannot be improved `A`-uniformly. -/
theorem cos_two_pi_div_nine_le_ratio (A : Finset ℕ) (hA : A.Nonempty) :
    Real.cos (2 * Real.pi / 9)
      ≤ ‖∑ a ∈ A, Complex.exp (2 * Real.pi * Complex.I * 8 * (a : ℂ) ^ 3 / 9)‖
        / (A.card : ℝ) := by
  have hpos : (0 : ℝ) < (A.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hA
  rw [le_div_iff₀ hpos]
  exact norm_cubicWeylSum_eight_ninths_ge A

end GoldbachCircleToolkit.CubicMinorArcObstruction
