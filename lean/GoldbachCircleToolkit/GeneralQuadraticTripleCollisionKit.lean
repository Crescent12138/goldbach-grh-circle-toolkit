/-
Copyright (c) 2026 Crescent12138. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Quadratic triple collisions with an arbitrary linear term, and a sharp `3M + 1` constant.

`quadTripleCollisions a b A` counts the pairs of triples `(x, y) ∈ A^3 × A^3` with
`a * sum_j x_j^2 + b * sum_j x_j = a * sum_j y_j^2 + b * sum_j y_j`, i.e. the
`E_3`-energy of the quadratic polynomial `P(X) = a X^2 + b X + c` (the constant
`c` drops out).  Equivalently

  `quadTripleCollisions a b A = E_3(P, A) = int_0^1 |sum_{a in A} e(t P(a))|^6 dt`.

Main results:

* `quadTripleCollisions_le` : if `A ⊆ ℤ` lies in `[0, M]`, `a ≠ 0` and `T` caps
  the divisor function on `[1, 9 M^2]`, then
  `quadTripleCollisions a b A ≤ (3 M + 1) * max 1 (6 T) * |A|^3`.
* `quadTripleCollisions_le_pow` : the same with `T` eliminated, giving
  `O(M^(1 + ε) |A|^3)` uniformly in the quadratic `P`.

Two features distinguish this from the `b = 0` results already available
(`PolynomialEnergyKit.shiftedInterval_quadEnergy_three_le`):

1. the linear coefficient `b` is allowed to be arbitrary (an arbitrary shift of the
   polynomial, not only shifts landing on integers), and
2. the ambient-range factor is `3 M + 1` rather than `3 M^2 + 1`: we slice by the
   *linear* sum `sum_j x_j ∈ [0, 3M]` first and only then use the fibre bound for
   the pair `(sum_j x_j, sum_j x_j^2)`, which keeps the slicing factor linear in `M`.

The bound is sharp: for `A = {1, ..., M}`, `P = X^2` one has `E_3 = Θ(M^4)`,
matching `M * |A|^3` with `|A| = M`.
-/

import Mathlib
import GoldbachCircleToolkit.PolynomialMomentBarrierKit
import GoldbachCircleToolkit.PolynomialEnergyKit
import GoldbachCircleToolkit.ArithmeticDivisorConstantsKit

namespace GoldbachCircleToolkit.QuadTripleCollision

open Finset

/-- The cube `A^3` of triples, as a `Finset`. -/
def tripleCube (A : Finset ℤ) : Finset (Fin 3 → ℤ) := Fintype.piFinset (fun _ : Fin 3 => A)

theorem mem_tripleCube {A : Finset ℤ} {v : Fin 3 → ℤ} :
    v ∈ tripleCube A ↔ ∀ j : Fin 3, v j ∈ A := by
  simp [tripleCube, Fintype.mem_piFinset]

theorem tripleCube_card (A : Finset ℤ) : (tripleCube A).card = A.card ^ 3 := by
  simp [tripleCube, Fintype.card_piFinset]

/-- The quadratic form `a * sum_j v_j^2 + b * sum_j v_j` attached to `P(X) = a X^2 + b X`. -/
def quadForm (a b : ℤ) (v : Fin 3 → ℤ) : ℤ :=
  a * (∑ j : Fin 3, (v j) ^ 2) + b * (∑ j : Fin 3, v j)

/-- Pairs of triples on which `quadForm` collides. -/
def quadTriplePairs (a b : ℤ) (A : Finset ℤ) :
    Finset ((Fin 3 → ℤ) × (Fin 3 → ℤ)) :=
  (tripleCube A ×ˢ tripleCube A).filter (fun uv => quadForm a b uv.1 = quadForm a b uv.2)

/-- Number of colliding pairs of triples for `sum_j (a * x_j^2 + b * x_j)`. -/
def quadTripleCollisions (a b : ℤ) (A : Finset ℤ) : ℕ := (quadTriplePairs a b A).card

/-- The level set of `quadForm` at height `k` inside `A^3`. -/
def quadSlice (a b : ℤ) (A : Finset ℤ) (k : ℤ) : Finset (Fin 3 → ℤ) :=
  (tripleCube A).filter (fun v => quadForm a b v = k)

/-- The `b = 0`, `a = 1` case is the classical quadratic energy `quadEnergy 3`. -/
theorem quadTripleCollisions_one_zero (A : Finset ℤ) :
    quadTripleCollisions 1 0 A =
      (((tripleCube A) ×ˢ (tripleCube A)).filter
        (fun uv : (Fin 3 → ℤ) × (Fin 3 → ℤ) =>
          ∑ j : Fin 3, (uv.1 j) ^ 2 = ∑ j : Fin 3, (uv.2 j) ^ 2)).card := by
  simp [quadTripleCollisions, quadTriplePairs, quadForm]

/-- **A single level set, sliced by the linear sum.**

If `A ⊆ [0, M]` and `T` caps the divisor function on `[1, 9 M^2]`, then every level
set `{v ∈ A^3 : a * sum v^2 + b * sum v = k}` (`a ≠ 0`) has at most
`(3 M + 1) * max 1 (6 T)` elements.  The factor `3 M + 1` counts the possible values
of `sum_j v_j ∈ [0, 3M]`; on each slice the quadratic sum is pinned down, and the
Eisenstein fibre bound `triple_fixed_lin_sq_card_le` applies. -/
theorem quadSlice_card_le (a b : ℤ) (ha : a ≠ 0) (M : ℕ) (A : Finset ℤ)
    (h0 : ∀ x ∈ A, 0 ≤ x) (hM : ∀ x ∈ A, x ≤ (M : ℤ)) (T : ℕ)
    (hT : ∀ m : ℕ, 1 ≤ m → m ≤ 9 * M ^ 2 → m.divisors.card ≤ T) (k : ℤ) :
    (quadSlice a b A k).card ≤ (3 * M + 1) * max 1 (6 * T) := by
  have hrange : ∀ v ∈ quadSlice a b A k,
      (∑ j : Fin 3, v j) ∈ Finset.Icc (0 : ℤ) (3 * (M : ℤ)) := by
    intro v hv
    have hv' : v ∈ (tripleCube A).filter (fun v => quadForm a b v = k) := hv
    have hvS : v ∈ tripleCube A := (Finset.mem_filter.mp hv').1
    have hA : ∀ j : Fin 3, v j ∈ A := mem_tripleCube.mp hvS
    refine Finset.mem_Icc.mpr ⟨?_, ?_⟩
    · exact Finset.sum_nonneg (fun j _ => h0 _ (hA j))
    · calc ∑ j : Fin 3, v j ≤ ∑ _j : Fin 3, (M : ℤ) := Finset.sum_le_sum (fun j _ => hM _ (hA j))
        _ = 3 * (M : ℤ) := by simp
  rw [Finset.card_eq_sum_card_fiberwise (s := quadSlice a b A k)
    (t := Finset.Icc (0 : ℤ) (3 * (M : ℤ))) (f := fun v => ∑ j : Fin 3, v j) hrange]
  have hterm : ∀ S₀ ∈ Finset.Icc (0 : ℤ) (3 * (M : ℤ)),
      ((quadSlice a b A k).filter (fun v => (∑ j : Fin 3, v j) = S₀)).card
        ≤ max 1 (6 * T) := by
    intro S₀ _
    by_cases hne : ((quadSlice a b A k).filter (fun v => (∑ j : Fin 3, v j) = S₀)).Nonempty
    · obtain ⟨v₀, hv₀⟩ := hne
      have hv₀sum : (∑ j : Fin 3, v₀ j) = S₀ := (Finset.mem_filter.mp hv₀).2
      have hv₀S : v₀ ∈ tripleCube A := (Finset.mem_filter.mp (Finset.mem_filter.mp hv₀).1).1
      have hv₀k : quadForm a b v₀ = k := (Finset.mem_filter.mp (Finset.mem_filter.mp hv₀).1).2
      have hA₀ : ∀ j : Fin 3, v₀ j ∈ A := mem_tripleCube.mp hv₀S
      refine Finset.card_le_card ?_ |>.trans
        (triple_fixed_lin_sq_card_le A (∑ j : Fin 3, v₀ j) (∑ j : Fin 3, (v₀ j) ^ 2) T ?_)
      · intro v hv
        have hvsum : (∑ j : Fin 3, v j) = S₀ := (Finset.mem_filter.mp hv).2
        have hvS : v ∈ tripleCube A := (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).1
        have hvk : quadForm a b v = k := (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).2
        refine Finset.mem_filter.mpr ⟨hvS, ?_, ?_⟩
        · rw [hvsum, hv₀sum]
        · have h₁ : a * (∑ j : Fin 3, (v j) ^ 2) + b * (∑ j : Fin 3, v j) = k := hvk
          have h₀ : a * (∑ j : Fin 3, (v₀ j) ^ 2) + b * (∑ j : Fin 3, v₀ j) = k := hv₀k
          rw [hvsum] at h₁
          rw [hv₀sum] at h₀
          have h₂ : a * (∑ j : Fin 3, (v j) ^ 2) = a * (∑ j : Fin 3, (v₀ j) ^ 2) := by linarith
          exact mul_left_cancel₀ ha h₂
      · intro m hm h2
        refine hT m hm ?_
        have hbound : (∑ j : Fin 3, (v₀ j) ^ 2) ≤ 3 * (M : ℤ) ^ 2 := by
          have hj : ∀ j : Fin 3, (v₀ j) ^ 2 ≤ (M : ℤ) ^ 2 := by
            intro j
            have h1 := h0 _ (hA₀ j)
            have h2' := hM _ (hA₀ j)
            nlinarith [sq_nonneg ((M : ℤ) - v₀ j), sq_nonneg (v₀ j)]
          calc ∑ j : Fin 3, (v₀ j) ^ 2 ≤ ∑ _j : Fin 3, (M : ℤ) ^ 2 :=
                Finset.sum_le_sum (fun j _ => hj j)
            _ = 3 * (M : ℤ) ^ 2 := by simp
        have hle : 2 * (m : ℤ) ≤ 3 * (∑ j : Fin 3, (v₀ j) ^ 2) := by
          nlinarith [h2, sq_nonneg S₀]
        have hm9 : (m : ℤ) ≤ 9 * (M : ℤ) ^ 2 := by nlinarith
        exact_mod_cast hm9
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
      exact Nat.zero_le _
  calc ∑ S₀ ∈ Finset.Icc (0 : ℤ) (3 * (M : ℤ)),
          ((quadSlice a b A k).filter (fun v => (∑ j : Fin 3, v j) = S₀)).card
      ≤ ∑ _S₀ ∈ Finset.Icc (0 : ℤ) (3 * (M : ℤ)), max 1 (6 * T) := Finset.sum_le_sum hterm
    _ = (Finset.Icc (0 : ℤ) (3 * (M : ℤ))).card * max 1 (6 * T) := by
          rw [Finset.sum_const, smul_eq_mul]
    _ ≤ (3 * M + 1) * max 1 (6 * T) := by
          have hc : (Finset.Icc (0 : ℤ) (3 * (M : ℤ))).card ≤ 3 * M + 1 := by
            rw [Int.card_Icc]
            omega
          exact Nat.mul_le_mul_right _ hc

/-- **Sharp quadratic triple-collision bound with an arbitrary linear term.**

For `A ⊆ [0, M]`, `a ≠ 0` and any `T` bounding `m.divisors.card` for `1 ≤ m ≤ 9 M^2`,
the number of colliding triples is at most `(3 M + 1) * max 1 (6 T) * |A|^3`. -/
theorem quadTripleCollisions_le (a b : ℤ) (ha : a ≠ 0) (M : ℕ) (A : Finset ℤ)
    (h0 : ∀ x ∈ A, 0 ≤ x) (hM : ∀ x ∈ A, x ≤ (M : ℤ)) (T : ℕ)
    (hT : ∀ m : ℕ, 1 ≤ m → m ≤ 9 * M ^ 2 → m.divisors.card ≤ T) :
    quadTripleCollisions a b A ≤ (3 * M + 1) * max 1 (6 * T) * A.card ^ 3 := by
  have hmaps : ∀ uv ∈ quadTriplePairs a b A, uv.1 ∈ tripleCube A :=
    fun uv huv => (Finset.mem_product.mp (Finset.mem_filter.mp huv).1).1
  rw [quadTripleCollisions, Finset.card_eq_sum_card_fiberwise (s := quadTriplePairs a b A)
    (t := tripleCube A) (f := fun uv : (Fin 3 → ℤ) × (Fin 3 → ℤ) => uv.1) hmaps]
  have hper : ∀ u ∈ tripleCube A,
      ((quadTriplePairs a b A).filter (fun uv => uv.1 = u)).card
        ≤ (3 * M + 1) * max 1 (6 * T) := by
    intro u _
    refine (Finset.card_le_card_of_injOn (fun uv : (Fin 3 → ℤ) × (Fin 3 → ℤ) => uv.2) ?_ ?_).trans
      (quadSlice_card_le a b ha M A h0 hM T hT (quadForm a b u))
    · intro uv huv
      obtain ⟨huvP, huvu⟩ := Finset.mem_filter.mp huv
      have huv' : uv ∈ (tripleCube A ×ˢ tripleCube A).filter
          (fun uv => quadForm a b uv.1 = quadForm a b uv.2) := huvP
      obtain ⟨huvmem, huvEq⟩ := Finset.mem_filter.mp huv'
      have huv1 : uv.1 ∈ tripleCube A := (Finset.mem_product.mp huvmem).1
      have huv2 : uv.2 ∈ tripleCube A := (Finset.mem_product.mp huvmem).2
      have hq : quadForm a b uv.2 = quadForm a b u := by rw [← huvEq, huvu]
      refine Finset.mem_filter.mpr ⟨huv2, ?_⟩
      exact hq
    · intro uv₁ h₁ uv₂ h₂ h
      have h₁c : uv₁ ∈ quadTriplePairs a b A ∧ uv₁.1 = u := by simpa using h₁
      have h₂c : uv₂ ∈ quadTriplePairs a b A ∧ uv₂.1 = u := by simpa using h₂
      exact Prod.ext (h₁c.2.trans h₂c.2.symm) h
  calc ∑ u ∈ tripleCube A, ((quadTriplePairs a b A).filter (fun uv => uv.1 = u)).card
      ≤ ∑ _u ∈ tripleCube A, ((3 * M + 1) * max 1 (6 * T)) := Finset.sum_le_sum hper
    _ = (tripleCube A).card * ((3 * M + 1) * max 1 (6 * T)) := by
          rw [Finset.sum_const, smul_eq_mul]
    _ = (3 * M + 1) * max 1 (6 * T) * A.card ^ 3 := by
          rw [tripleCube_card]; ring

/-- **Divisor cap eliminated.**  For every ε > 0 there is C = C(ε, a, b) with

  quadTripleCollisions a b A ≤ C * M^(1 + ε) * |A|^3

for every A ⊆ [0, M].  Since E_3(P, A) = quadTripleCollisions a b A this is the
O(M^(1+ε) |A|^3) sixth-moment bound for a general quadratic P(X) = a X^2 + b X + c
with  ≠ 0; the exponent 1 cannot be improved (see the sharpness remark in the
module docstring). -/
theorem quadTripleCollisions_le_pow (a b : ℤ) (ha : a ≠ 0) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (M : ℕ) (A : Finset ℤ), 1 ≤ M → (∀ x ∈ A, 0 ≤ x) →
      (∀ x ∈ A, x ≤ (M : ℤ)) →
      (quadTripleCollisions a b A : ℝ) ≤ C * (M : ℝ) ^ (1 + ε) * (A.card : ℝ) ^ 3 := by
  obtain ⟨C₀, hC₀pos, hC₀⟩ := divisor_card_le_rpow (show (0 : ℝ) < ε / 2 by linarith)
  refine ⟨4 * (6 * (C₀ * 9 ^ (ε / 2)) + 7), by positivity, ?_⟩
  intro M A hM1 h0 hM
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM1
  have hpow1 : (1 : ℝ) ≤ (M : ℝ) ^ ε := Real.one_le_rpow (by exact_mod_cast hM1) (le_of_lt hε)
  have hMeps_nonneg : (0 : ℝ) ≤ (M : ℝ) ^ ε := Real.rpow_nonneg (le_of_lt hMpos) _
  -- the divisor cap
  set N : ℕ := 9 * M ^ 2 with hN
  set T : ℕ := ⌈C₀ * (N : ℝ) ^ (ε / 2)⌉₊ with hTdef
  have hT : ∀ m : ℕ, 1 ≤ m → m ≤ 9 * M ^ 2 → m.divisors.card ≤ T := by
    intro m hm hmN
    have h1 : (m.divisors.card : ℝ) ≤ C₀ * (m : ℝ) ^ (ε / 2) := hC₀ m hm
    have h2 : (m : ℝ) ≤ (N : ℝ) := by
      have hmN' : m ≤ N := by rw [hN]; exact hmN
      exact_mod_cast hmN'
    have h3 : (m : ℝ) ^ (ε / 2) ≤ (N : ℝ) ^ (ε / 2) :=
      Real.rpow_le_rpow (by positivity) h2 (by linarith)
    have h4 : C₀ * (m : ℝ) ^ (ε / 2) ≤ C₀ * (N : ℝ) ^ (ε / 2) :=
      mul_le_mul_of_nonneg_left h3 (le_of_lt hC₀pos)
    have h5 : (m.divisors.card : ℝ) ≤ (T : ℝ) :=
      le_trans h1 (le_trans h4 (Nat.le_ceil (C₀ * (N : ℝ) ^ (ε / 2))))
    exact_mod_cast h5
  have hmain : (quadTripleCollisions a b A : ℝ)
      ≤ (((3 * M + 1) * max 1 (6 * T) * A.card ^ 3 : ℕ) : ℝ) := by
    exact_mod_cast quadTripleCollisions_le a b ha M A h0 hM T hT
  refine hmain.trans ?_
  -- cast the natural-number bound into ℝ
  have hstep1 : (((3 * M + 1) * max 1 (6 * T) * A.card ^ 3 : ℕ) : ℝ)
      ≤ (4 * (M : ℝ)) * (6 * (T : ℝ) + 1) * ((A.card : ℝ) ^ 3) := by
    have h3M : ((3 * M + 1 : ℕ) : ℝ) ≤ 4 * (M : ℝ) := by
      have h3Mnat : (3 * M + 1 : ℕ) ≤ 4 * M := by
        have h := Nat.add_le_add_left hM1 (3 * M)
        calc (3 * M + 1 : ℕ) ≤ 3 * M + M := h
          _ = 4 * M := by ring
      have this := h3Mnat
      have hc : ((3 * M + 1 : ℕ) : ℝ) ≤ ((4 * M : ℕ) : ℝ) := by exact_mod_cast this
      calc ((3 * M + 1 : ℕ) : ℝ) ≤ ((4 * M : ℕ) : ℝ) := hc
        _ = 4 * (M : ℝ) := by push_cast; ring
    have hm1 : ((max 1 (6 * T) : ℕ) : ℝ) ≤ 6 * (T : ℝ) + 1 := by
      have hmn : max 1 (6 * T) ≤ 6 * T + 1 :=
        max_le (Nat.succ_le_succ (Nat.zero_le _)) (Nat.le_succ _)
      have this := hmn
      have hc : ((max 1 (6 * T) : ℕ) : ℝ) ≤ ((6 * T + 1 : ℕ) : ℝ) := by exact_mod_cast this
      calc ((max 1 (6 * T) : ℕ) : ℝ) ≤ ((6 * T + 1 : ℕ) : ℝ) := hc
        _ = 6 * (T : ℝ) + 1 := by push_cast; ring
    calc (((3 * M + 1) * max 1 (6 * T) * A.card ^ 3 : ℕ) : ℝ)
        = ((3 * M + 1 : ℕ) : ℝ) * ((max 1 (6 * T) : ℕ) : ℝ) * ((A.card : ℝ) ^ 3) := by
          push_cast; ring
      _ ≤ (4 * (M : ℝ)) * (6 * (T : ℝ) + 1) * ((A.card : ℝ) ^ 3) := by
          gcongr
  have hTle : (T : ℝ) ≤ C₀ * (N : ℝ) ^ (ε / 2) + 1 := by
    have := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ C₀ * (N : ℝ) ^ (ε / 2) by positivity)
    have : (T : ℝ) < C₀ * (N : ℝ) ^ (ε / 2) + 1 := by
      calc (T : ℝ) ≤ ((⌈C₀ * (N : ℝ) ^ (ε / 2)⌉₊ : ℕ) : ℝ) := le_refl _
        _ < C₀ * (N : ℝ) ^ (ε / 2) + 1 := this
    linarith
  have hNval : (N : ℝ) = 9 * (M : ℝ) ^ 2 := by
    rw [hN]; push_cast; ring
  have hsplit : (N : ℝ) ^ (ε / 2) = 9 ^ (ε / 2) * (M : ℝ) ^ ε := by
    rw [hNval]
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 9) (by positivity : (0 : ℝ) ≤ (M : ℝ) ^ 2)]
    congr 1
    rw [← Real.rpow_natCast (M : ℝ) 2, ← Real.rpow_mul (le_of_lt hMpos)]
    congr 1
    ring
  have hFinal : (6 * (T : ℝ) + 1) ≤ (6 * (C₀ * 9 ^ (ε / 2)) + 7) * (M : ℝ) ^ ε := by
    have e1 : 6 * (T : ℝ) + 1 ≤ 6 * (C₀ * (N : ℝ) ^ (ε / 2) + 1) + 1 := by linarith
    have e2 : 6 * (C₀ * (N : ℝ) ^ (ε / 2) + 1) + 1
        = 6 * (C₀ * 9 ^ (ε / 2)) * (M : ℝ) ^ ε + 7 := by rw [hsplit]; ring
    have e3 : 6 * (C₀ * 9 ^ (ε / 2)) * (M : ℝ) ^ ε + 7
        ≤ (6 * (C₀ * 9 ^ (ε / 2)) + 7) * (M : ℝ) ^ ε := by
      have h2 : (7 : ℝ) ≤ 7 * (M : ℝ) ^ ε := by linarith
      nlinarith [h2]
    linarith
  have hMpow : (M : ℝ) ^ (1 + ε) = (M : ℝ) * (M : ℝ) ^ ε := by
    rw [Real.rpow_add hMpos, Real.rpow_one]
  calc (((3 * M + 1) * max 1 (6 * T) * A.card ^ 3 : ℕ) : ℝ)
      ≤ (4 * (M : ℝ)) * (6 * (T : ℝ) + 1) * ((A.card : ℝ) ^ 3) := hstep1
    _ ≤ (4 * (M : ℝ)) * ((6 * (C₀ * 9 ^ (ε / 2)) + 7) * (M : ℝ) ^ ε) * ((A.card : ℝ) ^ 3) := by
        have h4 : (0 : ℝ) ≤ 4 * (M : ℝ) := by positivity
        have hc : (0 : ℝ) ≤ (A.card : ℝ) ^ 3 := by positivity
        exact mul_le_mul (mul_le_mul (le_refl _) hFinal (by positivity) h4) (le_refl _) hc
          (by positivity)
    _ = (4 * (6 * (C₀ * 9 ^ (ε / 2)) + 7)) * (M : ℝ) ^ (1 + ε) * ((A.card : ℝ) ^ 3) := by
        rw [hMpow]; ring

end GoldbachCircleToolkit.QuadTripleCollision
