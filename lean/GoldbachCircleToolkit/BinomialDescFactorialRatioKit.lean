/-
Copyright (c) 2026 ElixirTradingSystem. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

# Binomial ratio via descending factorials

For `0 ≤ j ≤ n ≤ M`,

  `Nat.choose (M - j) (n - j) = Nat.choose M n * (n.descFactorial j / M.descFactorial j)`,

that is, `C(M - j, n - j) = C(M, n) * ρ_j` with `ρ_j = (n)_j / (M)_j` the ratio of
the two descending factorials. Written without division this is the pure
multiplication identity

  `C(M - j, n - j) * M.descFactorial j = C(M, n) * n.descFactorial j`,

and the proof below is an induction on `j` in which every step is a
multiplication: the Pascal step is the multiplicative form
`a * C(a - 1) (b - 1) = b * C(a, b)` of `Nat.add_one_mul_choose_eq`. No
`Nat.factorial`, no division, no `0 !` boundary case.

Two uses.

1. **Ratio form.** Since `(n - i) / (M - i) ≤ n / M` for `i ≤ n ≤ M`, every
   factor of `ρ_j` is at most `n / M`, hence `ρ_j ≤ (n / M) ^ j` and therefore
   `C(M - j, n - j) ≤ C(M, n) * (n / M) ^ j`
   (`choose_sub_le_choose_mul_div_pow`, with the division-free version
   `choose_sub_mul_pow_le` over `ℕ` and the exact ratio version
   `choose_sub_eq_choose_mul_div_ratio` over `ℚ`).

2. **Subset averages and weighted sums.** For a finite set `t` with `#t = M`,
   the number of `n`-element subsets of `t` that contain a fixed `j`-element
   subset `s` is `C(M - j, n - j)` (`Finset.card_filter_powersetCard_subset`),
   so that fraction is exactly `ρ_j`. An average over `n`-element subsets that
   is written as a weighted sum over the number `j` of prescribed points it
   uses therefore compares termwise with the independent model in which each
   point is kept with probability `n / M`: use 1 to replace `ρ_j` by
   `(n / M) ^ j`. The packaged form is `card_filter_powersetCard_mul_pow_le`.

Mathlib already contains the ingredients `Nat.choose_mul` and
`Nat.descFactorial_eq_factorial_mul_choose` (the identity also follows from them
after cancelling `j !`), the count `Finset.card_filter_powersetCard_subset`, and
the stand-alone bounds `Nat.choose_le_pow` and `Nat.descFactorial_le_pow`. It
packages neither the division-free ratio identity nor the bound
`ρ_j ≤ (n / M) ^ j`.

Independently authored; Apache-2.0; Mathlib only.
-/
import Mathlib

namespace GoldbachCircleToolkit.BinomialDescFactorialRatio

open Finset

/-- **Multiplicative Pascal step.** For `a, b > 0`,
`a * C(a - 1, b - 1) = b * C(a, b)`; this is the form of
`Nat.add_one_mul_choose_eq` used in the induction below. -/
theorem mul_choose_pred_pred (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    a * Nat.choose (a - 1) (b - 1) = b * Nat.choose a b := by
  obtain ⟨a', rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
  obtain ⟨b', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb.ne'
  simpa [Nat.mul_comm] using Nat.add_one_mul_choose_eq a' b'

/-- **Product form of `ρ_j ≤ (n / M) ^ j`.** For `j ≤ n ≤ M`,
`(n)_j * M ^ j ≤ (M)_j * n ^ j`, factor by factor. -/
theorem descFactorial_mul_pow_le {M n j : ℕ} (h : n ≤ M) (hj : j ≤ n) :
    n.descFactorial j * M ^ j ≤ M.descFactorial j * n ^ j := by
  have hfac : ∀ i ∈ Finset.range j, (n - i) * M ≤ (M - i) * n := by
    intro i hi
    have hij : i < j := Finset.mem_range.mp hi
    have hin : i ≤ n := le_trans hij.le hj
    rw [Nat.sub_mul, Nat.sub_mul]
    rw [Nat.mul_comm M n]
    exact Nat.sub_le_sub_left (Nat.mul_le_mul_left i h) (n * M)
  calc n.descFactorial j * M ^ j
      = (∏ i ∈ Finset.range j, (n - i)) * ∏ _i ∈ Finset.range j, M := by
        rw [Nat.descFactorial_eq_prod_range, Finset.prod_const, Finset.card_range]
    _ = ∏ i ∈ Finset.range j, (n - i) * M := by rw [Finset.prod_mul_distrib]
    _ ≤ ∏ i ∈ Finset.range j, (M - i) * n := Finset.prod_le_prod hfac
    _ = (∏ i ∈ Finset.range j, (M - i)) * ∏ _i ∈ Finset.range j, n := by
        rw [Finset.prod_mul_distrib]
    _ = M.descFactorial j * n ^ j := by
        rw [Nat.descFactorial_eq_prod_range, Finset.prod_const, Finset.card_range]

/-- **Main identity, division-free form.** For `j ≤ n ≤ M`,
`C(M - j, n - j) * (M)_j = C(M, n) * (n)_j`, i.e.
`C(M - j, n - j) = C(M, n) * ρ_j` with `ρ_j = (n)_j / (M)_j`.

The proof is an induction on `j`; the only arithmetic input is the
multiplicative Pascal step `mul_choose_pred_pred`, and every step is a
multiplication (no factorial, no division). -/
theorem choose_sub_eq_choose_mul_ratio {M n j : ℕ} (h : n ≤ M) (hj : j ≤ n) :
    Nat.choose (M - j) (n - j) * M.descFactorial j = Nat.choose M n * n.descFactorial j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hj' : j ≤ n := le_trans (Nat.le_succ j) hj
    have hjn : j < n := Nat.lt_of_succ_le hj
    have hjM : j < M := lt_of_lt_of_le hjn h
    have ih' := ih hj'
    have hpascal : (M - j) * Nat.choose (M - j - 1) (n - j - 1)
        = (n - j) * Nat.choose (M - j) (n - j) :=
      mul_choose_pred_pred (M - j) (n - j) (by omega) (by omega)
    calc Nat.choose (M - (j + 1)) (n - (j + 1)) * M.descFactorial (j + 1)
        = Nat.choose (M - j - 1) (n - j - 1) * ((M - j) * M.descFactorial j) := by
          rw [Nat.descFactorial_succ]
          congr 2
      _ = (Nat.choose (M - j - 1) (n - j - 1) * (M - j)) * M.descFactorial j := by
          rw [Nat.mul_assoc]
      _ = ((n - j) * Nat.choose (M - j) (n - j)) * M.descFactorial j := by
          rw [Nat.mul_comm (Nat.choose (M - j - 1) (n - j - 1)) (M - j), hpascal]
      _ = (n - j) * (Nat.choose (M - j) (n - j) * M.descFactorial j) := by
          rw [Nat.mul_assoc]
      _ = (n - j) * (Nat.choose M n * n.descFactorial j) := by rw [ih']
      _ = Nat.choose M n * ((n - j) * n.descFactorial j) := by
          rw [Nat.mul_left_comm, Nat.mul_comm]
      _ = Nat.choose M n * n.descFactorial (j + 1) := by rw [Nat.descFactorial_succ]

/-- **Ratio bound over `ℕ`, cleared denominators.** For `j ≤ n ≤ M`,
`C(M - j, n - j) * M ^ j ≤ C(M, n) * n ^ j`; dividing by `M ^ j` gives use 1. -/
theorem choose_sub_mul_pow_le {M n j : ℕ} (h : n ≤ M) (hj : j ≤ n) :
    Nat.choose (M - j) (n - j) * M ^ j ≤ Nat.choose M n * n ^ j := by
  have hB : 0 < M.descFactorial j := Nat.descFactorial_pos.mpr (le_trans hj h)
  have key := choose_sub_eq_choose_mul_ratio h hj
  have hprod := descFactorial_mul_pow_le h hj
  refine Nat.le_of_mul_le_mul_right ?_ hB
  calc Nat.choose (M - j) (n - j) * M ^ j * M.descFactorial j
      = (Nat.choose (M - j) (n - j) * M.descFactorial j) * M ^ j := by
        rw [Nat.mul_right_comm]
    _ = (Nat.choose M n * n.descFactorial j) * M ^ j := by rw [key]
    _ = Nat.choose M n * (n.descFactorial j * M ^ j) := by rw [Nat.mul_assoc]
    _ ≤ Nat.choose M n * (M.descFactorial j * n ^ j) := Nat.mul_le_mul_left _ hprod
    _ = Nat.choose M n * n ^ j * M.descFactorial j := by
        rw [Nat.mul_comm (M.descFactorial j) (n ^ j), Nat.mul_assoc]

/-- **Main identity over `ℚ`, ratio form.** For `j ≤ n ≤ M`,
`C(M - j, n - j) = C(M, n) * ((n)_j / (M)_j)`. -/
theorem choose_sub_eq_choose_mul_div_ratio {M n j : ℕ} (h : n ≤ M) (hj : j ≤ n) :
    (Nat.choose (M - j) (n - j) : ℚ)
      = (Nat.choose M n : ℚ) * ((n.descFactorial j : ℚ) / (M.descFactorial j : ℚ)) := by
  have hB : (M.descFactorial j : ℚ) ≠ 0 := by
    have hpos : 0 < M.descFactorial j := Nat.descFactorial_pos.mpr (le_trans hj h)
    exact_mod_cast hpos.ne'
  have key : (Nat.choose (M - j) (n - j) : ℚ) * (M.descFactorial j : ℚ)
      = (Nat.choose M n : ℚ) * (n.descFactorial j : ℚ) := by
    rw [← Nat.cast_mul, ← Nat.cast_mul, choose_sub_eq_choose_mul_ratio h hj]
  rw [← mul_div_assoc, eq_div_iff hB]
  exact key

/-- **Ratio form `ρ_j ≤ (n / M) ^ j`** over `ℝ`. -/
theorem descFactorial_ratio_le_pow {M n j : ℕ} (h : n ≤ M) (hj : j ≤ n) :
    (n.descFactorial j : ℝ) / (M.descFactorial j : ℝ) ≤ ((n : ℝ) / M) ^ j := by
  rcases Nat.eq_zero_or_pos M with hM0 | hM
  · subst hM0
    have hn : n = 0 := Nat.le_zero.mp h
    have hj0 : j = 0 := Nat.le_zero.mp (hj.trans_eq hn)
    subst hn
    subst hj0
    simp
  · have hprod := descFactorial_mul_pow_le h hj
    have hcast : (n.descFactorial j : ℝ) * (M : ℝ) ^ j
        ≤ (M.descFactorial j : ℝ) * (n : ℝ) ^ j := by exact_mod_cast hprod
    have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
    have hBpos : (0 : ℝ) < (M.descFactorial j : ℝ) := by
      exact_mod_cast Nat.descFactorial_pos.mpr (le_trans hj h)
    have hMj : (0 : ℝ) < (M : ℝ) ^ j := pow_pos hMpos j
    rw [div_pow, div_le_div_iff₀ hBpos hMj]
    simpa [mul_comm] using hcast

/-- **Binomial bound (use 1) over `ℝ`.** For `j ≤ n ≤ M`,
`C(M - j, n - j) ≤ C(M, n) * (n / M) ^ j`. -/
theorem choose_sub_le_choose_mul_div_pow {M n j : ℕ} (h : n ≤ M) (hj : j ≤ n) :
    (Nat.choose (M - j) (n - j) : ℝ) ≤ (Nat.choose M n : ℝ) * ((n : ℝ) / M) ^ j := by
  rcases Nat.eq_zero_or_pos M with hM0 | hM
  · subst hM0
    have hn : n = 0 := Nat.le_zero.mp h
    have hj0 : j = 0 := Nat.le_zero.mp (hj.trans_eq hn)
    subst hn
    subst hj0
    simp
  · have hnat := choose_sub_mul_pow_le h hj
    have hcast : (Nat.choose (M - j) (n - j) : ℝ) * (M : ℝ) ^ j
        ≤ (Nat.choose M n : ℝ) * (n : ℝ) ^ j := by exact_mod_cast hnat
    have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
    have hMj : (0 : ℝ) < (M : ℝ) ^ j := pow_pos hMpos j
    calc (Nat.choose (M - j) (n - j) : ℝ)
        ≤ ((Nat.choose M n : ℝ) * (n : ℝ) ^ j) / (M : ℝ) ^ j := by
          rw [le_div_iff₀ hMj]
          exact hcast
      _ = (Nat.choose M n : ℝ) * ((n : ℝ) / M) ^ j := by rw [div_pow, mul_div_assoc]

/-- **Subset-count interface (use 2).** Among the `n`-element subsets of a set
`t` of size `M`, the ones containing a fixed `j`-element subset `s` number
`C(M - j, n - j)`; cleared of denominators this is at most `C(M, n) * n ^ j`,
i.e. the fraction is at most `(n / M) ^ j`. -/
theorem card_filter_powersetCard_mul_pow_le {α : Type*} [DecidableEq α] (s t : Finset α) (n : ℕ)
    (hst : s ⊆ t) (hsn : s.card ≤ n) (hnt : n ≤ t.card) :
    ((t.powersetCard n).filter (fun u => s ⊆ u)).card * t.card ^ s.card
      ≤ Nat.choose t.card n * n ^ s.card := by
  rw [Finset.card_filter_powersetCard_subset s t n hst hsn]
  exact choose_sub_mul_pow_le hnt hsn

end GoldbachCircleToolkit.BinomialDescFactorialRatio
