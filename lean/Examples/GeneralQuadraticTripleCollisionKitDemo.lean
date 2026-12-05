/-
Copyright (c) 2026 ElixirTradingSystem. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GoldbachCircleToolkit.GeneralQuadraticTripleCollisionKit

/-!
# Demo: quadratic triple collisions with an arbitrary linear term

End-to-end uses of `GoldbachCircleToolkit.QuadTripleCollision`:

* the general bound on a concrete interval, with the divisor cap `T` supplied
  explicitly;
* the `M^(1 + ε)` corollary instantiated at `ε = 1`;
* a genuinely non-square case: the polynomial `P(X) = 2X^2 + 3X`, whose linear
  term is **not** an integer multiple of `1/(2a) = 1/4`, so it cannot be reduced
  to the square case by an integer shift;
* the slice inequality, i.e. the counting statement that the `3M + 1` factor
  comes from.
-/

open GoldbachCircleToolkit.QuadTripleCollision

/-- The divisor cap used in the interval demo: `T = 9 * 10 ^ 2 = 900` works
because `τ(m) ≤ m ≤ 900` on the relevant range. -/
theorem divisorCapDemo (m : ℕ) (hm1 : 1 ≤ m) (hm : m ≤ 9 * 10 ^ 2) :
    m.divisors.card ≤ 900 := by
  have h1 : m.divisors.card ≤ m := Nat.card_divisors_le_self m
  omega

/-- The general bound on `A = {1, …, 10}`, specialized:
`E_3(2X^2 + 3X, A) ≤ 31 * 5400 * 10^3`. -/
theorem intervalBoundDemo :
    quadTripleCollisions 2 3 (Finset.Icc (1 : ℤ) 10) ≤ 31 * 5400 * 10 ^ 3 := by
  have h0 : ∀ x ∈ Finset.Icc (1 : ℤ) 10, 0 ≤ x := by
    intro x hx
    have := (Finset.mem_Icc.mp hx).1
    omega
  have hM : ∀ x ∈ Finset.Icc (1 : ℤ) 10, x ≤ ((10 : ℕ) : ℤ) := by
    intro x hx
    have := (Finset.mem_Icc.mp hx).2
    omega
  have h := quadTripleCollisions_le 2 3 (by norm_num) 10 (Finset.Icc (1 : ℤ) 10)
    h0 hM 900 divisorCapDemo
  have hcard : (Finset.Icc (1 : ℤ) 10).card = 10 := by
    rw [Int.card_Icc]
    norm_num
  rw [hcard] at h
  simpa using h

/-- The `M^(1 + ε)` corollary at `ε = 1`: for every `a ≠ 0` and every linear
coefficient `b` there is `C` with `E_3(aX^2 + bX, A) ≤ C * M^2 * |A|^3`
whenever `A ⊆ [0, M]`. -/
theorem powDemo :
    ∃ C : ℝ, 0 < C ∧ ∀ (M : ℕ) (A : Finset ℤ), 1 ≤ M →
      (∀ x ∈ A, 0 ≤ x) → (∀ x ∈ A, x ≤ ((M : ℕ) : ℤ)) →
      (quadTripleCollisions 2 3 A : ℝ) ≤ C * (M : ℝ) ^ ((1 : ℝ) + 1) * (A.card : ℝ) ^ 3 :=
  quadTripleCollisions_le_pow 2 3 (by norm_num) 1 (by norm_num)

/-- The *linear* shift really is not an integer shift of a square: for
`P(X) = 2X^2 + 3X` the vertex sits at `X = -3/4`, and no integer shift centres
it at the origin.  This is exactly the range the `b = 0` kits leave open. -/
theorem linearShiftNotCentredDemo :
    ¬ ∃ k : ℤ, ∀ x : ℤ, (2 : ℤ) * x ^ 2 + 3 * x = 2 * (x + k) ^ 2 - 2 * k ^ 2 := by
  rintro ⟨k, hk⟩
  have h4 := hk 1
  ring_nf at h4
  omega

/-- The slice inequality on a concrete slice: the `3M + 1` slicing factor and
the `6T` fibre factor multiply. -/
theorem sliceDemo :
    ∀ k : ℤ, (quadSlice 2 3 (Finset.Icc (1 : ℤ) 10) k).card ≤ 31 * 5400 := by
  intro k
  have h0 : ∀ x ∈ Finset.Icc (1 : ℤ) 10, 0 ≤ x := by
    intro x hx
    have := (Finset.mem_Icc.mp hx).1
    omega
  have hM : ∀ x ∈ Finset.Icc (1 : ℤ) 10, x ≤ ((10 : ℕ) : ℤ) := by
    intro x hx
    have := (Finset.mem_Icc.mp hx).2
    omega
  exact quadSlice_card_le 2 3 (by norm_num) 10 (Finset.Icc (1 : ℤ) 10) h0 hM 900
    divisorCapDemo k

/-- Sanity check tying the definition back to the square case already available
in `PolynomialEnergyKit`: for `b = 0` and `a = 1` the collision set is exactly
the one cut out by equality of `sum_j x_j ^ 2`. -/
theorem squareCaseDemo (A : Finset ℤ) :
    quadTripleCollisions 1 0 A
      = {uv ∈ tripleCube A ×ˢ tripleCube A | ∑ j, uv.1 j ^ 2 = ∑ j, uv.2 j ^ 2}.card :=
  quadTripleCollisions_one_zero A
