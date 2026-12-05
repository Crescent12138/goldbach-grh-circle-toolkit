/-
Copyright (c) 2026 yanyufeng2157. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Pure-Mathlib Lean 4.36.0 positive supplement to the "origin obstruction" toolkit
card linnik-p2-origin-obstruction (goldbach-proofs discussion #7134, relay hub #7226).

Background. That card proves three NEGATIVE theorems: if P is continuous with
P 0 != 0 while every basis function F_k is continuous with F_k 0 = 0, then no
nonnegative combination of the quartic quantities norm(F_k z)^2 can dominate
norm(P z) in any neighbourhood of the origin. Hence a pointwise majorant of the
shape used by the minor-arc bridge cannot exist with a purely vanishing basis.

This module supplies a POSITIVE supplement to the card, not a closure of its
open step ("把低次项用低次基控住的正向版本 / two different-degree blocks"):

  1. nonvanishing_basis_majorant: adding ONE continuous basis function G with
     G 0 != 0 (a low-degree basis, e.g. the constant 1 or a linear form)
     restores a pointwise majorant for any P continuous at the origin. This is
     one sufficient repair obtained by admitting a nonvanishing basis; no
     necessity/converse direction is claimed here. The module does NOT show
     that such a G is available in the card's route, so the card's open step
     remains open unless the surrounding route can actually add one.

  2. two_block_direct_sum: if P = L + H where L is dominated by bound aL and
     H by bound aH, then P is dominated by aL + aH. It works for any normed
     additive group, so both real- and complex-valued callers can use it.

  3. poly_finset_tail_bound: a finite sum of monomials p.coeff i * z^i with
     all i >= k is bounded on norm z <= 1 by its explicit coefficient sum
     times norm z^k. The vanishing-order and low/high split lemmas use the
     same explicit constants on that disc.

  4. poly_degree_split_majorant (main): if p vanishes to order a, then for
     every norm z <= 1 the low block [a,b) and the high block [b,infinity)
     are controlled by their explicit coefficient sums times norm z^a and
     norm z^b. No relation between a and b is required. With a = 2, b = 4
     this is the quadratic/cubic vs quartic-and-higher repair block that
     motivated the card, once a low-degree basis is admitted by the route.

All statements are independent of any conjecture and hold over plain Mathlib.
Zero external axioms: only [propext, Classical.choice, Quot.sound].
-/
import Mathlib

namespace GoldbachCircleToolkit.LowDegreeMajorant

open Filter Topology
open scoped BigOperators

/-! ## Section 1: A nonvanishing basis restores a pointwise majorant -/

/-- If P is continuous at the origin and G is continuous with a nonzero value
at the origin, then some c >= 0 satisfies norm(P z) <= c * norm(G z)^2 in a
neighbourhood of 0. This is the positive counterpart of the origin-obstruction
theorem: the obstruction requires G 0 = 0, and allowing G 0 != 0 removes it. -/
theorem nonvanishing_basis_majorant
    (P G : ℝ → ℂ) (hP : ContinuousAt P 0) (hG : ContinuousAt G 0)
    (hG0 : G 0 ≠ 0) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ᶠ z in 𝓝 0, ‖P z‖ ≤ c * ‖G z‖ ^ 2 := by
  have hg0pos : 0 < ‖G 0‖ := norm_pos_iff.mpr hG0
  have hcont : ContinuousAt (fun z => ‖G z‖ * ‖G z‖) 0 := hG.norm.mul hG.norm
  have ht0 : Tendsto (fun z => ‖G z‖ * ‖G z‖) (𝓝 0) (𝓝 (‖G 0‖ * ‖G 0‖)) := hcont
  have ht : Tendsto (fun z => ‖G z‖ ^ 2) (𝓝 0) (𝓝 (‖G 0‖ ^ 2)) := by
    simpa only [pow_two] using ht0
  have hGbound : ∀ᶠ z in 𝓝 0, ‖G 0‖ ^ 2 / 2 < ‖G z‖ ^ 2 :=
    (tendsto_order.mp ht).1 (‖G 0‖ ^ 2 / 2) (by nlinarith [sq_pos_of_pos hg0pos])
  have htP : Tendsto (fun z => ‖P z‖) (𝓝 0) (𝓝 ‖P 0‖) := hP.norm.tendsto
  have hPbound : ∀ᶠ z in 𝓝 0, ‖P z‖ < ‖P 0‖ + 1 :=
    (tendsto_order.mp htP).2 (‖P 0‖ + 1) (by linarith [norm_nonneg (P 0)])
  let c : ℝ := 2 * (‖P 0‖ + 1) / (‖G 0‖ ^ 2)
  refine ⟨c, ?_, ?_⟩
  · dsimp [c]
    positivity
  · filter_upwards [hGbound, hPbound] with z hgz hpz
    have hcle : 0 ≤ c := by
      dsimp [c]
      positivity
    have hmul : c * (‖G 0‖ ^ 2 / 2) = ‖P 0‖ + 1 := by
      dsimp [c]
      field_simp [ne_of_gt (sq_pos_of_pos hg0pos)]
    calc
      ‖P z‖ ≤ ‖P 0‖ + 1 := le_of_lt hpz
      _ = c * (‖G 0‖ ^ 2 / 2) := hmul.symm
      _ ≤ c * ‖G z‖ ^ 2 := mul_le_mul_of_nonneg_left (le_of_lt hgz) hcle

/-- Constant-basis corollary: the constant function 1 never vanishes, so any
P continuous at the origin admits a majorant by a constant (locally bounded).
This is the low-degree block controlled by the degree-zero basis. -/
theorem continuous_bounded_at_origin (P : ℝ → ℂ) (hP : ContinuousAt P 0) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ᶠ z in 𝓝 0, ‖P z‖ ≤ c := by
  obtain ⟨c, hc, h⟩ := nonvanishing_basis_majorant P (fun _ => (1 : ℂ)) hP
    continuousAt_const (by norm_num)
  refine ⟨c, hc, ?_⟩
  filter_upwards [h] with z hz
  simpa using hz

/-! ## Section 2: Direct-sum of two block bounds -/

/-- Two-block direct sum over any normed additive group. If P = L + H, L is
dominated by bound aL and H by bound aH eventually, then P is dominated by
aL + aH. The two bounds may have different decay degrees (e.g. aL =
cL*norm z^a, aH = cH*norm z^b). -/
theorem two_block_direct_sum {E : Type*} [NormedAddCommGroup E]
    (P L H : ℝ → E) (aL aH : ℝ → ℝ)
    (hdecomp : ∀ z, P z = L z + H z)
    (hL : ∀ᶠ z in 𝓝 0, ‖L z‖ ≤ aL z)
    (hH : ∀ᶠ z in 𝓝 0, ‖H z‖ ≤ aH z) :
    ∀ᶠ z in 𝓝 0, ‖P z‖ ≤ aL z + aH z := by
  filter_upwards [hL, hH] with z hzL hzH
  rw [hdecomp z]
  exact (norm_add_le (L z) (H z)).trans (add_le_add hzL hzH)

/-! ## Section 3: Finite monomial tails and polynomial degree split -/

/-- Any finite sum of monomials p.coeff i * z^i whose exponents all satisfy
k <= i is bounded on norm z <= 1 by the explicit constant sum of absolute
coefficients. This is the engine behind the high-degree block. -/
theorem poly_finset_tail_bound (p : Polynomial ℝ) (k : ℕ) (s : Finset ℕ)
    (hs : ∀ i ∈ s, k ≤ i) :
    ∀ z : ℝ, ‖z‖ ≤ 1 →
      ‖∑ i ∈ s, p.coeff i * z ^ i‖ ≤ (∑ i ∈ s, ‖p.coeff i‖) * ‖z‖ ^ k := by
  intro z hz
  have hznonneg : 0 ≤ ‖z‖ := norm_nonneg z
  calc
    ‖∑ i ∈ s, p.coeff i * z ^ i‖ ≤ ∑ i ∈ s, ‖p.coeff i * z ^ i‖ := norm_sum_le _ _
    _ = ∑ i ∈ s, ‖p.coeff i‖ * ‖z‖ ^ i := by
          apply Finset.sum_congr rfl
          intro i hi
          rw [norm_mul, norm_pow]
    _ ≤ ∑ i ∈ s, ‖p.coeff i‖ * ‖z‖ ^ k := by
          apply Finset.sum_le_sum
          intro i hi
          have hki : k ≤ i := hs i hi
          have hp : ‖z‖ ^ i ≤ ‖z‖ ^ k := pow_le_pow_of_le_one hznonneg hz hki
          exact mul_le_mul_of_nonneg_left hp (norm_nonneg _)
    _ = (∑ i ∈ s, ‖p.coeff i‖) * ‖z‖ ^ k := by rw [Finset.sum_mul]

/-- A polynomial whose coefficients of degree < k vanish satisfies an explicit
vanishing-order bound on norm z <= 1, with constant the sum of the absolute
coefficients of degrees >= k. -/
theorem poly_vanishing_order_bound (p : Polynomial ℝ) (k : ℕ)
    (hv : ∀ i, i < k → p.coeff i = 0) :
    ∀ z : ℝ, ‖z‖ ≤ 1 →
      ‖p.eval z‖ ≤
        (∑ i ∈ (Finset.range (p.natDegree + 1)).filter (fun i => k ≤ i), ‖p.coeff i‖) * ‖z‖ ^ k := by
  let s : Finset ℕ := (Finset.range (p.natDegree + 1)).filter (fun i => k ≤ i)
  let c : ℝ := ∑ i ∈ s, ‖p.coeff i‖
  have heval : ∀ z : ℝ,
      p.eval z = ∑ i ∈ s, p.coeff i * z ^ i := by
    intro z
    rw [Polynomial.eval_eq_sum_range]
    dsimp [s]
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i hi
    by_cases hik : i < k
    · rw [hv i hik]
      simp
    · simp [hik]
  intro z hz
  have htail := poly_finset_tail_bound p k s (by
    intro i hi
    exact (Finset.mem_filter.mp hi).2) z hz
  simpa [c, s, heval z] using htail

/-- Split a polynomial evaluation into a low-degree block (degrees < k) and a
high-degree block (degrees >= k): p.eval z = low(z) + high(z). -/
theorem poly_low_high_split (p : Polynomial ℝ) (k : ℕ) (z : ℝ) :
    p.eval z =
      (∑ i ∈ (Finset.range (p.natDegree + 1)).filter (fun i => i < k), p.coeff i * z ^ i) +
      (∑ i ∈ (Finset.range (p.natDegree + 1)).filter (fun i => k ≤ i), p.coeff i * z ^ i) := by
  rw [Polynomial.eval_eq_sum_range]
  rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.range (p.natDegree + 1))
    (p := fun i => i < k)]
  simp only [not_lt]

/-! ## Section 4: Main theorem — two different-degree blocks -/

/-- MAIN. If p vanishes to order a (all coefficients of degree < a are zero),
then on the closed unit disc norm z <= 1 the low block [a,b) and the high
block [b,infinity) are controlled by their explicit coefficient sums:

    norm(p.eval z) <= (sum_{a <= i < b} norm(p.coeff i)) * norm z ^ a
                    + (sum_{b <= i} norm(p.coeff i)) * norm z ^ b

No relation between a and b is required; when b <= a the low block is empty
and the high block alone controls the evaluation. The case a = 0 is vacuous
(no vanishing required) and reads norm(p.eval z) <= cL + cH * norm z^b, i.e.
the low-degree part is carried by the constant (nonvanishing) basis.

With a = 2, b = 4 this gives the quadratic/cubic vs quartic-and-higher repair
block that motivated the card, once a low-degree basis is admitted by the
surrounding route. This module does not provide that basis. -/
theorem poly_degree_split_majorant (p : Polynomial ℝ) (a b : ℕ)
    (hv : ∀ i, i < a → p.coeff i = 0) :
    ∀ z : ℝ, ‖z‖ ≤ 1 →
      ‖p.eval z‖ ≤
        (∑ i ∈ (Finset.range (p.natDegree + 1)).filter (fun i => a ≤ i ∧ i < b), ‖p.coeff i‖) * ‖z‖ ^ a +
        (∑ i ∈ (Finset.range (p.natDegree + 1)).filter (fun i => b ≤ i), ‖p.coeff i‖) * ‖z‖ ^ b := by
  let sBelowB : Finset ℕ := (Finset.range (p.natDegree + 1)).filter (fun i => i < b)
  let sLow : Finset ℕ := (Finset.range (p.natDegree + 1)).filter
    (fun i => a ≤ i ∧ i < b)
  let sHigh : Finset ℕ := (Finset.range (p.natDegree + 1)).filter (fun i => b ≤ i)
  let lowB : ℝ → ℝ := fun z => ∑ i ∈ sBelowB, p.coeff i * z ^ i
  let L : ℝ → ℝ := fun z => ∑ i ∈ sLow, p.coeff i * z ^ i
  let H : ℝ → ℝ := fun z => ∑ i ∈ sHigh, p.coeff i * z ^ i
  let cL : ℝ := ∑ i ∈ sLow, ‖p.coeff i‖
  let cH : ℝ := ∑ i ∈ sHigh, ‖p.coeff i‖
  -- the sub-a part of lowB vanishes by hv, so lowB = L
  have hlowB_eq_L : ∀ z, lowB z = L z := by
    intro z
    dsimp [lowB, L, sBelowB, sLow]
    rw [← Finset.sum_filter_add_sum_filter_not (s := (Finset.range (p.natDegree + 1)).filter (fun i => i < b))
      (p := fun i => i < a)]
    · have hzero :
          (∑ i ∈ ((Finset.range (p.natDegree + 1)).filter (fun i => i < b)).filter (fun i => i < a),
            p.coeff i * z ^ i) = 0 := by
        apply Finset.sum_eq_zero
        intro i hi
        rw [hv i (Finset.mem_filter.mp hi).2]
        simp
      rw [hzero, zero_add]
      congr 1
      ext i
      simp [not_lt, and_assoc, and_comm]
  have hdecomp : ∀ z, p.eval z = L z + H z := by
    intro z
    have hs := poly_low_high_split p b z
    calc
      p.eval z =
          (∑ i ∈ (Finset.range (p.natDegree + 1)).filter (fun i => i < b), p.coeff i * z ^ i) +
          (∑ i ∈ (Finset.range (p.natDegree + 1)).filter (fun i => b ≤ i), p.coeff i * z ^ i) := hs
      _ = lowB z + H z := by rfl
      _ = L z + H z := by rw [hlowB_eq_L z]
  have hLbound : ∀ z, ‖z‖ ≤ 1 → ‖L z‖ ≤ cL * ‖z‖ ^ a := by
    intro z hz
    dsimp [L, cL]
    exact poly_finset_tail_bound p a sLow (by
      intro i hi
      exact (Finset.mem_filter.mp hi).2.1) z hz
  have hHbound : ∀ z, ‖z‖ ≤ 1 → ‖H z‖ ≤ cH * ‖z‖ ^ b := by
    intro z hz
    dsimp [H, cH]
    exact poly_finset_tail_bound p b sHigh (by
      intro i hi
      exact (Finset.mem_filter.mp hi).2) z hz
  intro z hz
  have hsum : ‖p.eval z‖ ≤ cL * ‖z‖ ^ a + cH * ‖z‖ ^ b := by
    calc
      ‖p.eval z‖ = ‖L z + H z‖ := by rw [hdecomp z]
      _ ≤ ‖L z‖ + ‖H z‖ := norm_add_le _ _
      _ ≤ cL * ‖z‖ ^ a + cH * ‖z‖ ^ b := add_le_add (hLbound z hz) (hHbound z hz)
  simpa [cL, cH, sLow, sHigh] using hsum

end GoldbachCircleToolkit.LowDegreeMajorant
