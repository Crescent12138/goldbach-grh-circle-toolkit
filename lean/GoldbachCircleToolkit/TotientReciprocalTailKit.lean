/-
Copyright (c) 2026 kehangzhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Pure-Mathlib Lean 4.36.0 toolkit for reciprocal totient tails and for prime counts in
reflected residue classes N - p = 0 (mod q).

Contents:
  - Section 1: totient inequalities. `d / φ d ≤ ∑_{j ∣ d} 1 / φ j` (from `∑_{k ∣ d} φ k = d`
    and super-multiplicativity), `φ (d ^ 2) = d * φ d`, and `φ (g * m) ≤ g * φ m`.
  - Section 2: reciprocal sums. `∑_{d ≤ Y} 1 / (d φ d) ≤ 4` and the tail bound
    `∑_{y < d ≤ Y} 1 / (d φ d) ≤ 8 / y`, hence `∑_{y < d ≤ Y} 1 / φ (d ^ 2) ≤ 8 / y`.
    The proof swaps the divisor sum and uses `∑_{m > t} 1 / m ^ 2 ≤ 2 / (t + 1)`.
  - Section 3: reflected classes. For primes `p < N` with `q ∣ N - p` the count is at most
    `N / q`, and at most one when `gcd(N, q) > 1`. The Moebius layer sums
    `∑ μ((N - p) / d ^ 2)` over such primes are bounded by the same counts.

These are the elementary inputs for square-layer tails of reflected Moebius sums:
summing a progression bound with main term `N / φ (d ^ 2)` over `d > y` costs `8 N / y`.

Depends ONLY on Mathlib (zero external axioms; strictly [propext, Classical.choice, Quot.sound]).
Static-guard clean: no double quotes, no guillemets, no percent operator.
-/
import Mathlib

open Finset

namespace GoldbachCircleToolkit.TotientReciprocalTail

/-! ## Section 1: totient inequalities -/

/-- `d / φ d ≤ ∑_{j ∣ d} 1 / φ j`, from `∑_{k ∣ d} φ k = d` and `φ k * φ (d / k) ≤ φ d`. -/
theorem div_totient_le_sum_inv_totient (d : ℕ) (hd : 0 < d) :
    (d : ℝ) / (Nat.totient d : ℝ) ≤ ∑ j ∈ d.divisors, (1 : ℝ) / (Nat.totient j : ℝ) := by
  have hφ : (0 : ℝ) < Nat.totient d := by exact_mod_cast Nat.totient_pos.mpr hd
  have hsum : (d : ℝ) = ∑ k ∈ d.divisors, (Nat.totient k : ℝ) := by
    exact_mod_cast (Nat.sum_totient d).symm
  rw [hsum, Finset.sum_div, ← Nat.sum_div_divisors d (fun j => (1:ℝ) / (Nat.totient j : ℝ))]
  apply Finset.sum_le_sum
  intro k hk
  have hkd : k ∣ d := Nat.dvd_of_mem_divisors hk
  have hk0 : 0 < k := Nat.pos_of_mem_divisors hk
  have hq0 : 0 < d / k := Nat.div_pos (Nat.le_of_dvd hd hkd) hk0
  have hφq : (0:ℝ) < Nat.totient (d / k) := by exact_mod_cast Nat.totient_pos.mpr hq0
  have hsup : Nat.totient k * Nat.totient (d / k) ≤ Nat.totient d := by
    have := Nat.totient_super_multiplicative k (d / k)
    rwa [Nat.mul_div_cancel' hkd] at this
  have hsupR : (Nat.totient k : ℝ) * (Nat.totient (d / k) : ℝ) ≤ (Nat.totient d : ℝ) := by
    exact_mod_cast hsup
  rw [div_le_div_iff₀ hφ hφq]
  linarith

/-- `φ (d ^ 2) = d * φ d`. -/
theorem totient_sq (d : ℕ) : Nat.totient (d ^ 2) = d * Nat.totient d := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  have h := Nat.totient_gcd_mul_totient_mul d d
  rw [Nat.gcd_self] at h
  have hpos : 0 < Nat.totient d := Nat.totient_pos.mpr hd
  rw [sq]
  have h2 : Nat.totient d * Nat.totient (d * d) = Nat.totient d * (d * Nat.totient d) := by
    rw [h]; ring
  exact Nat.eq_of_mul_eq_mul_left hpos h2

/-- `φ (g * m) ≤ g * φ m` for all `g m`. -/
theorem totient_mul_le_mul_totient (g m : ℕ) : Nat.totient (g * m) ≤ g * Nat.totient m := by
  induction g using induction_on_primes generalizing m with
  | zero => simp
  | one => simp
  | prime_mul p a hp ih =>
    rw [mul_assoc]
    by_cases hpd : p ∣ a * m
    · rw [Nat.totient_mul_of_dvd hpd, mul_assoc]
      exact Nat.mul_le_mul_left p (ih m)
    · rw [Nat.totient_mul_of_prime_of_not_dvd hp hpd, mul_assoc]
      exact Nat.mul_le_mul (Nat.sub_le p 1) (ih m)

/-! ## Section 2: reciprocal totient sums -/

/-- The multiples of `j` in `(y, Y]` carry reciprocal-square mass at most
`(1 / j ^ 2) * (2 / (y / j + 1))`. -/
theorem sum_inv_sq_filter_dvd_le (j y Y : ℕ) (hj : 0 < j) :
    (∑ d ∈ (Ioc y Y).filter (fun d => j ∣ d), (1:ℝ) / (d:ℝ)^2) ≤
      (1 / (j:ℝ)^2) * (2 / ((y / j : ℕ) + 1 : ℝ)) := by
  classical
  have hsub : (Ioc y Y).filter (fun d => j ∣ d) ⊆ (Ioo (y / j) (Y + 1)).image (fun m => j * m) := by
    intro d hd
    obtain ⟨hdI, hjd⟩ := mem_filter.mp hd
    obtain ⟨hyd, hdY⟩ := mem_Ioc.mp hdI
    obtain ⟨m, rfl⟩ := hjd
    refine mem_image.mpr ⟨m, mem_Ioo.mpr ⟨?_, ?_⟩, rfl⟩
    · rw [Nat.div_lt_iff_lt_mul hj]
      linarith [mul_comm j m]
    · have : m ≤ j * m := Nat.le_mul_of_pos_left m hj
      omega
  have hinj : Set.InjOn (fun m => j * m) ((Ioo (y / j) (Y + 1)) : Set ℕ) := by
    intro a _ b _ hab
    exact Nat.eq_of_mul_eq_mul_left hj hab
  calc
    _ ≤ ∑ d ∈ (Ioo (y / j) (Y + 1)).image (fun m => j * m), (1:ℝ) / (d:ℝ)^2 :=
        sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ = ∑ m ∈ Ioo (y / j) (Y + 1), (1:ℝ) / ((j * m : ℕ):ℝ)^2 := sum_image hinj
    _ = (1 / (j:ℝ)^2) * ∑ m ∈ Ioo (y / j) (Y + 1), ((m:ℝ)^2)⁻¹ := by
        rw [mul_sum]
        refine sum_congr rfl (fun m _ => ?_)
        push_cast
        rw [mul_pow]
        field_simp
    _ ≤ (1 / (j:ℝ)^2) * (2 / ((y / j : ℕ) + 1 : ℝ)) :=
        mul_le_mul_of_nonneg_left (sum_Ioo_inv_sq_le _ _) (by positivity)

/-- The divisor-sum swap: `∑_{y < d ≤ Y} 1 / (d φ d)` is bounded by a weighted sum over the
divisors `j ≤ Y`. -/
theorem sum_inv_mul_totient_le_weighted (y Y : ℕ) :
    (∑ d ∈ Ioc y Y, (1:ℝ) / ((d:ℝ) * (Nat.totient d : ℝ))) ≤
      ∑ j ∈ Icc 1 Y, (1 / (Nat.totient j : ℝ)) *
        ((1 / (j:ℝ)^2) * (2 / ((y / j : ℕ) + 1 : ℝ))) := by
  classical
  calc
    _ ≤ ∑ d ∈ Ioc y Y, ∑ j ∈ d.divisors, (1 / (Nat.totient j : ℝ)) * (1 / (d:ℝ)^2) := by
        apply sum_le_sum
        intro d hd
        have hd0 : 0 < d := by have := (mem_Ioc.mp hd).1; omega
        have hdR : (0:ℝ) < d := by exact_mod_cast hd0
        have hφ : (0:ℝ) < Nat.totient d := by exact_mod_cast Nat.totient_pos.mpr hd0
        rw [← sum_mul]
        calc
          (1:ℝ) / ((d:ℝ) * (Nat.totient d : ℝ)) =
              ((d:ℝ) / (Nat.totient d : ℝ)) * (1 / (d:ℝ)^2) := by
            field_simp
          _ ≤ _ := mul_le_mul_of_nonneg_right (div_totient_le_sum_inv_totient d hd0) (by positivity)
    _ = ∑ j ∈ Icc 1 Y, ∑ d ∈ (Ioc y Y).filter (fun d => j ∣ d),
          (1 / (Nat.totient j : ℝ)) * (1 / (d:ℝ)^2) := by
        apply sum_comm'
        intro d j
        constructor
        · rintro ⟨hd, hj⟩
          obtain ⟨hyd, hdY⟩ := mem_Ioc.mp hd
          have hjd : j ∣ d := Nat.dvd_of_mem_divisors hj
          have hj0 : 0 < j := Nat.pos_of_mem_divisors hj
          have hjle : j ≤ d := Nat.le_of_dvd (by omega) hjd
          exact ⟨mem_filter.mpr ⟨hd, hjd⟩, mem_Icc.mpr ⟨hj0, hjle.trans hdY⟩⟩
        · rintro ⟨hd, _⟩
          obtain ⟨hdI, hjd⟩ := mem_filter.mp hd
          have hd0 : d ≠ 0 := by have := (mem_Ioc.mp hdI).1; omega
          exact ⟨hdI, Nat.mem_divisors.mpr ⟨hjd, hd0⟩⟩
    _ ≤ _ := by
        apply sum_le_sum
        intro j hj
        have hj0 : 0 < j := by have := (mem_Icc.mp hj).1; omega
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (sum_inv_sq_filter_dvd_le j y Y hj0) (by positivity)

/-- `∑_{d ≤ Y} 1 / (d φ d) ≤ 4`. -/
theorem sum_inv_mul_totient_le_four (Y : ℕ) :
    (∑ d ∈ Ioc 0 Y, (1:ℝ) / ((d:ℝ) * (Nat.totient d : ℝ))) ≤ 4 := by
  refine (sum_inv_mul_totient_le_weighted 0 Y).trans ?_
  have hIcc : Icc 1 Y = Ioo 0 (Y + 1) := by
    ext j; simp only [mem_Icc, mem_Ioo]; omega
  calc
    _ ≤ ∑ j ∈ Icc 1 Y, 2 * ((j:ℝ)^2)⁻¹ := by
        apply sum_le_sum
        intro j hj
        have hj0 : 0 < j := by have := (mem_Icc.mp hj).1; omega
        have hφ : (1:ℝ) ≤ Nat.totient j := by exact_mod_cast Nat.totient_pos.mpr hj0
        simp only [Nat.zero_div, Nat.cast_zero, zero_add, div_one]
        have h1 : 1 / (Nat.totient j : ℝ) ≤ 1 := by
          rw [div_le_one (by linarith)]; exact hφ
        have h2 : 0 ≤ 1 / (j:ℝ)^2 * 2 := by positivity
        calc
          1 / (Nat.totient j : ℝ) * (1 / (j:ℝ)^2 * 2) ≤ 1 * (1 / (j:ℝ)^2 * 2) :=
            mul_le_mul_of_nonneg_right h1 h2
          _ = 2 * ((j:ℝ)^2)⁻¹ := by ring
    _ = 2 * ∑ j ∈ Ioo 0 (Y + 1), ((j:ℝ)^2)⁻¹ := by rw [mul_sum, hIcc]
    _ ≤ 2 * (2 / ((0:ℕ) + 1 : ℝ)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact_mod_cast sum_Ioo_inv_sq_le (α := ℝ) 0 (Y + 1)
    _ = 4 := by norm_num

/-- The tail bound `∑_{y < d ≤ Y} 1 / (d φ d) ≤ 8 / y`. -/
theorem sum_inv_mul_totient_tail (y Y : ℕ) (hy : 0 < y) :
    (∑ d ∈ Ioc y Y, (1:ℝ) / ((d:ℝ) * (Nat.totient d : ℝ))) ≤ 8 / (y:ℝ) := by
  have hyR : (0:ℝ) < y := by exact_mod_cast hy
  refine (sum_inv_mul_totient_le_weighted y Y).trans ?_
  have hIcc : Icc 1 Y = Ioc 0 Y := by
    ext j; simp only [mem_Icc, mem_Ioc]; omega
  calc
    _ ≤ ∑ j ∈ Icc 1 Y, (2 / (y:ℝ)) * ((1:ℝ) / ((j:ℝ) * (Nat.totient j : ℝ))) := by
        apply sum_le_sum
        intro j hj
        have hj0 : 0 < j := by have := (mem_Icc.mp hj).1; omega
        have hjR : (0:ℝ) < j := by exact_mod_cast hj0
        have hφ : (0:ℝ) < Nat.totient j := by exact_mod_cast Nat.totient_pos.mpr hj0
        have hq : (y:ℝ) ≤ (j:ℝ) * ((y / j : ℕ) + 1 : ℝ) := by
          have h := Nat.lt_div_mul_add (a := y) hj0
          have h' : y ≤ j * (y / j) + j := by rw [mul_comm]; omega
          exact_mod_cast (show y ≤ j * (y / j + 1) by rw [mul_add, mul_one]; exact h')
        have hpos : (0:ℝ) < ((y / j : ℕ) + 1 : ℝ) := by positivity
        have hkey : 2 / ((y / j : ℕ) + 1 : ℝ) ≤ 2 * j / y := by
          rw [div_le_div_iff₀ hpos hyR]
          nlinarith
        calc
          1 / (Nat.totient j : ℝ) * (1 / (j:ℝ)^2 * (2 / ((y / j : ℕ) + 1 : ℝ))) ≤
              1 / (Nat.totient j : ℝ) * (1 / (j:ℝ)^2 * (2 * j / y)) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact mul_le_mul_of_nonneg_left hkey (by positivity)
          _ = (2 / (y:ℝ)) * ((1:ℝ) / ((j:ℝ) * (Nat.totient j : ℝ))) := by
            field_simp
    _ = (2 / (y:ℝ)) * ∑ d ∈ Ioc 0 Y, (1:ℝ) / ((d:ℝ) * (Nat.totient d : ℝ)) := by
        rw [mul_sum, hIcc]
    _ ≤ (2 / (y:ℝ)) * 4 :=
        mul_le_mul_of_nonneg_left (sum_inv_mul_totient_le_four Y) (by positivity)
    _ = 8 / (y:ℝ) := by ring

/-- The square-modulus form: `∑_{y < d ≤ Y} 1 / φ (d ^ 2) ≤ 8 / y`. -/
theorem sum_inv_totient_sq_tail (y Y : ℕ) (hy : 0 < y) :
    (∑ d ∈ Ioc y Y, (1:ℝ) / (Nat.totient (d ^ 2) : ℝ)) ≤ 8 / (y:ℝ) := by
  refine le_of_eq_of_le (sum_congr rfl (fun d _ => ?_)) (sum_inv_mul_totient_tail y Y hy)
  rw [totient_sq]
  push_cast
  rfl

/-! ## Section 3: primes in reflected classes `q ∣ N - p` -/

/-- At most `N / q` primes `p < N` satisfy `q ∣ N - p`. -/
theorem card_primes_dvd_sub_le_div (N q : ℕ) :
    (((Finset.range N).filter Nat.Prime).filter (fun p => q ∣ N - p)).card ≤ N / q := by
  classical
  rw [← Nat.Ioc_filter_dvd_card_eq_div N q]
  apply Finset.card_le_card_of_injOn (fun p => N - p)
  · intro p hp
    simp only [coe_filter, mem_filter, mem_range, Set.mem_ofPred_eq, mem_Ioc] at hp ⊢
    obtain ⟨⟨hpN, _⟩, hdiv⟩ := hp
    exact ⟨⟨by omega, by omega⟩, hdiv⟩
  · intro a ha b hb hab
    simp only [coe_filter, mem_filter, mem_range, Set.mem_ofPred_eq] at ha hb
    simp only at hab
    omega

/-- If `gcd(N, q) > 1`, at most one prime `p < N` satisfies `q ∣ N - p`: it must be the
common prime factor. -/
theorem card_primes_dvd_sub_le_one {N q : ℕ} (h : ¬ Nat.Coprime N q) :
    (((Finset.range N).filter Nat.Prime).filter (fun p => q ∣ N - p)).card ≤ 1 := by
  classical
  obtain ⟨l, hl, hlN, hlq⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
  have key : ∀ p ∈ ((Finset.range N).filter Nat.Prime).filter (fun p => q ∣ N - p), p = l := by
    intro p hp
    simp only [mem_filter, mem_range] at hp
    obtain ⟨⟨hpN, hpp⟩, hdiv⟩ := hp
    have hl1 : l ∣ N - p := hlq.trans hdiv
    have hlp : l ∣ p := by
      have := Nat.dvd_sub hlN hl1
      rwa [Nat.sub_sub_self hpN.le] at this
    exact ((Nat.prime_dvd_prime_iff_eq hl hpp).mp hlp).symm
  apply Finset.card_le_one.mpr
  intro a ha b hb
  rw [key a ha, key b hb]

/-- Square moduli: at most one prime when `gcd(N, d) > 1`. -/
theorem card_primes_sq_dvd_sub_le_one {N d : ℕ} (h : ¬ Nat.Coprime N d) :
    (((Finset.range N).filter Nat.Prime).filter (fun p => d ^ 2 ∣ N - p)).card ≤ 1 := by
  apply card_primes_dvd_sub_le_one
  intro hc
  exact h (Nat.Coprime.coprime_dvd_right (dvd_pow_self d two_ne_zero) hc)

/-- A Moebius layer sum over an initial segment of the primes is bounded by the number of
primes in the reflected square class. -/
theorem abs_sum_moebius_sq_layer_le_card (N u d : ℕ) :
    |∑ p ∈ ((Finset.range N).filter Nat.Prime).filter (fun p => p ≤ u ∧ d ^ 2 ∣ N - p),
        (ArithmeticFunction.moebius ((N - p) / d ^ 2) : ℝ)| ≤
      ((((Finset.range N).filter Nat.Prime).filter (fun p => d ^ 2 ∣ N - p)).card : ℝ) := by
  classical
  calc
    _ ≤ ∑ p ∈ ((Finset.range N).filter Nat.Prime).filter (fun p => p ≤ u ∧ d ^ 2 ∣ N - p),
          |(ArithmeticFunction.moebius ((N - p) / d ^ 2) : ℝ)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _p ∈ ((Finset.range N).filter Nat.Prime).filter (fun p => p ≤ u ∧ d ^ 2 ∣ N - p),
          (1:ℝ) := sum_le_sum (fun _ _ => by exact_mod_cast ArithmeticFunction.abs_moebius_le_one)
    _ = ((((Finset.range N).filter Nat.Prime).filter
          (fun p => p ≤ u ∧ d ^ 2 ∣ N - p)).card : ℝ) := by
          simp
    _ ≤ _ := by
          exact_mod_cast card_le_card (fun p hp => by
            simp only [mem_filter] at hp ⊢
            exact ⟨hp.1, hp.2.2⟩)

end GoldbachCircleToolkit.TotientReciprocalTail
