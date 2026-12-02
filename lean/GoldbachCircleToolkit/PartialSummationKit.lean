/-
Partial summation for windows of pairwise coprime sets.

This module formalizes the finite identity behind Lemma 6.1 of Li,
An Average-Order Theorem for a Shifted Pairwise-Coprime Extremal Problem
(arXiv:2606.17955v1), for any finite set of naturals in [1, n).

The identity is pure finite algebra and Mathlib; it does not depend on any
unproved window-packing hypothesis and is intended as a reusable tool for
submissions that compare a shifted reciprocal sum with the prime reciprocal sum.
-/
import Mathlib

open Finset

namespace GoldbachCircleToolkit

/-- Number of elements of `A` in the window `[n-m, n)`. -/
def windowCount (A : Finset ℕ) (n m : ℕ) : ℕ :=
  (A ∩ Finset.Ico (n - m) n).card

/-- Number of primes `≤ m`. -/
def primeCount (m : ℕ) : ℕ :=
  ((Finset.range (m + 1)).filter Nat.Prime).card

lemma inv_sub_inv_succ (m : ℕ) (hm : 1 ≤ m) :
    (1 : ℝ) / (m : ℝ) - 1 / ((m + 1 : ℕ) : ℝ) =
      1 / ((m : ℝ) * ((m : ℝ) + 1)) := by
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hm)
  have hm1 : ((m : ℝ) + 1) ≠ 0 := by positivity
  have hcast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by norm_num
  rw [hcast]
  field_simp
  ring

lemma sum_Ico_inv_mul_succ (d N : ℕ) (hd : 1 ≤ d) (hdN : d ≤ N) :
    ∑ m ∈ Finset.Ico d N, (1 : ℝ) / ((m : ℝ) * ((m : ℝ) + 1)) =
      1 / (d : ℝ) - 1 / (N : ℝ) := by
  have htel :
      ∑ m ∈ Finset.Ico d N, ((1 : ℝ) / (m : ℝ) - 1 / ((m + 1 : ℕ) : ℝ)) =
        1 / (d : ℝ) - 1 / (N : ℝ) := by
    rw [Finset.sum_Ico_eq_sub _ hdN]
    rw [Finset.sum_range_sub' (fun m : ℕ => (1 : ℝ) / (m : ℝ)) N,
      Finset.sum_range_sub' (fun m : ℕ => (1 : ℝ) / (m : ℝ)) d]
    ring
  rw [← htel]
  apply Finset.sum_congr rfl
  intro m hm
  have hdm : d ≤ m := (Finset.mem_Ico.mp hm).1
  have hm1 : 1 ≤ m := by omega
  exact (inv_sub_inv_succ m hm1).symm

lemma inv_eq_boundary_add_window (n a : ℕ) (ha1 : 1 ≤ a) (han : a < n) :
    (1 : ℝ) / (n - a) = 1 / ((n - 1 : ℕ) : ℝ) +
      ∑ m ∈ Finset.Ico (n - a) (n - 1),
        (1 : ℝ) / ((m : ℝ) * ((m : ℝ) + 1)) := by
  have hd1 : 1 ≤ n - a := by omega
  have hdN : n - a ≤ n - 1 := by omega
  have h := sum_Ico_inv_mul_succ (n - a) (n - 1) hd1 hdN
  have hcast : ((n - a : ℕ) : ℝ) = (n : ℝ) - (a : ℝ) := by
    exact Nat.cast_sub (by omega : a ≤ n)
  rw [hcast] at h
  linarith

lemma sum_inv_eq_window (A : Finset ℕ) (n : ℕ) (hn : 2 ≤ n)
    (hA : ∀ a ∈ A, 1 ≤ a ∧ a < n) :
    ∑ a ∈ A, (1 : ℝ) / (n - a) =
      (A.card : ℝ) / ((n - 1 : ℕ) : ℝ) +
        ∑ m ∈ Finset.Ico 1 (n - 1),
          (windowCount A n m : ℝ) * (1 / ((m : ℝ) * ((m : ℝ) + 1))) := by
  have hterm :
      ∑ a ∈ A, (1 : ℝ) / (n - a) =
        ∑ a ∈ A, (1 / ((n - 1 : ℕ) : ℝ) +
          ∑ m ∈ Finset.Ico (n - a) (n - 1),
            (1 : ℝ) / ((m : ℝ) * ((m : ℝ) + 1))) := by
    apply Finset.sum_congr rfl
    intro a ha
    exact inv_eq_boundary_add_window n a (hA a ha).1 (hA a ha).2
  rw [hterm, Finset.sum_add_distrib]
  congr 1
  · simp [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
  · calc
      ∑ a ∈ A, ∑ m ∈ Finset.Ico (n - a) (n - 1),
          (1 : ℝ) / ((m : ℝ) * ((m : ℝ) + 1))
          = ∑ a ∈ A, ∑ m ∈ Finset.Ico 1 (n - 1),
              (if n - a ≤ m then (1 : ℝ) / ((m : ℝ) * ((m : ℝ) + 1)) else 0) := by
            apply Finset.sum_congr rfl
            intro a ha
            have ha1 : 1 ≤ a := (hA a ha).1
            have han : a < n := (hA a ha).2
            have hfilter :
                Finset.Ico (n - a) (n - 1) =
                  (Finset.Ico 1 (n - 1)).filter (fun m => n - a ≤ m) := by
              ext m
              simp only [Finset.mem_Ico, Finset.mem_filter]
              omega
            rw [hfilter, Finset.sum_filter]
      _ = ∑ m ∈ Finset.Ico 1 (n - 1),
              ∑ a ∈ A,
                (if n - a ≤ m then (1 : ℝ) / ((m : ℝ) * ((m : ℝ) + 1)) else 0) := by
            rw [Finset.sum_comm]
      _ = ∑ m ∈ Finset.Ico 1 (n - 1),
              (windowCount A n m : ℝ) * (1 / ((m : ℝ) * ((m : ℝ) + 1))) := by
            apply Finset.sum_congr rfl
            intro m hm
            have hcard :
                (A.filter (fun a => n - a ≤ m)).card = windowCount A n m := by
              rw [windowCount]
              congr 1
              ext a
              simp only [Finset.mem_filter, Finset.mem_inter, Finset.mem_Ico]
              constructor
              · intro h
                have han : a < n := (hA a h.1).2
                exact ⟨h.1, by omega⟩
              · intro h
                exact ⟨h.1, by omega⟩
            calc
              ∑ a ∈ A, (if n - a ≤ m then (1 : ℝ) / ((m : ℝ) * ((m : ℝ) + 1)) else 0)
                  = ∑ a ∈ A.filter (fun a => n - a ≤ m),
                      (1 : ℝ) / ((m : ℝ) * ((m : ℝ) + 1)) := by
                      rw [Finset.sum_filter]
              _ = (A.filter (fun a => n - a ≤ m)).card *
                    (1 / ((m : ℝ) * ((m : ℝ) + 1))) := by
                      rw [Finset.sum_const, nsmul_eq_mul]
              _ = (windowCount A n m : ℝ) *
                    (1 / ((m : ℝ) * ((m : ℝ) + 1))) := by
                      rw [hcard]

lemma prime_inv_eq_boundary_add_window (n p : ℕ) (hp : Nat.Prime p) (hpn : p < n) :
    (1 : ℝ) / (p : ℝ) = 1 / ((n - 1 : ℕ) : ℝ) +
      ∑ m ∈ Finset.Ico p (n - 1),
        (1 : ℝ) / ((m : ℝ) * ((m : ℝ) + 1)) := by
  have hp2 : 2 ≤ p := hp.two_le
  have hd1 : 1 ≤ p := by omega
  have hdN : p ≤ n - 1 := by omega
  have h := sum_Ico_inv_mul_succ p (n - 1) hd1 hdN
  linarith

lemma sum_prime_inv_eq_window (n : ℕ) (hn : 2 ≤ n) :
    ∑ p ∈ (Finset.range n).filter Nat.Prime, (1 : ℝ) / (p : ℝ) =
      (primeCount (n - 1) : ℝ) / ((n - 1 : ℕ) : ℝ) +
        ∑ m ∈ Finset.Ico 1 (n - 1),
          (primeCount m : ℝ) * (1 / ((m : ℝ) * ((m : ℝ) + 1))) := by
  have hterm :
      ∑ p ∈ (Finset.range n).filter Nat.Prime, (1 : ℝ) / (p : ℝ) =
        ∑ p ∈ (Finset.range n).filter Nat.Prime,
          (1 / ((n - 1 : ℕ) : ℝ) +
            ∑ m ∈ Finset.Ico p (n - 1),
              (1 : ℝ) / ((m : ℝ) * ((m : ℝ) + 1))) := by
    apply Finset.sum_congr rfl
    intro p hp
    have hpprime : Nat.Prime p := (Finset.mem_filter.mp hp).2
    have hpn : p < n := (Finset.mem_range.mp (Finset.mem_filter.mp hp).1)
    exact prime_inv_eq_boundary_add_window n p hpprime hpn
  rw [hterm, Finset.sum_add_distrib]
  congr 1
  · have hcard : ((Finset.range n).filter Nat.Prime).card = primeCount (n - 1) := by
      rw [primeCount]
      congr 1
      ext p
      simp only [Finset.mem_filter, Finset.mem_range]
      constructor
      · intro h
        exact ⟨by omega, h.2⟩
      · intro h
        exact ⟨by omega, h.2⟩
    simp [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv, hcard]
  · calc
      ∑ p ∈ (Finset.range n).filter Nat.Prime,
          ∑ m ∈ Finset.Ico p (n - 1),
            (1 : ℝ) / ((m : ℝ) * ((m : ℝ) + 1))
          = ∑ p ∈ (Finset.range n).filter Nat.Prime,
              ∑ m ∈ Finset.Ico 1 (n - 1),
                (if p ≤ m then (1 : ℝ) / ((m : ℝ) * ((m : ℝ) + 1)) else 0) := by
            apply Finset.sum_congr rfl
            intro p hp
            have hp2 : 2 ≤ p := (Finset.mem_filter.mp hp).2.two_le
            have hfilter :
                Finset.Ico p (n - 1) =
                  (Finset.Ico 1 (n - 1)).filter (fun m => p ≤ m) := by
              ext m
              simp only [Finset.mem_Ico, Finset.mem_filter]
              omega
            rw [hfilter, Finset.sum_filter]
      _ = ∑ m ∈ Finset.Ico 1 (n - 1),
              ∑ p ∈ (Finset.range n).filter Nat.Prime,
                (if p ≤ m then (1 : ℝ) / ((m : ℝ) * ((m : ℝ) + 1)) else 0) := by
            rw [Finset.sum_comm]
      _ = ∑ m ∈ Finset.Ico 1 (n - 1),
              (primeCount m : ℝ) * (1 / ((m : ℝ) * ((m : ℝ) + 1))) := by
            apply Finset.sum_congr rfl
            intro m hm
            have hmle : m ≤ n - 1 := le_of_lt (Finset.mem_Ico.mp hm).2
            have hcard :
                (((Finset.range n).filter Nat.Prime).filter (fun p => p ≤ m)).card =
                  primeCount m := by
              rw [primeCount]
              congr 1
              ext p
              simp only [Finset.mem_filter, Finset.mem_range]
              constructor
              · intro h
                exact ⟨by omega, h.1.2⟩
              · intro h
                exact ⟨⟨by omega, h.2⟩, by omega⟩
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hcard]


/-- Partial summation for a finite set of naturals in `[1, n)`: the difference
between the shifted reciprocal sum and the prime reciprocal sum is the boundary
term at `n - 1` plus the weighted sum of the window excesses. -/
theorem partial_summation_identity
    (A : Finset ℕ) (n : ℕ) (hn : 2 ≤ n)
    (hA : ∀ a ∈ A, 1 ≤ a ∧ a < n) :
    (∑ a ∈ A, (1 : ℝ) / (n - a)) -
        (∑ p ∈ (Finset.range n).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) =
      ((windowCount A n (n - 1) : ℝ) - (primeCount (n - 1) : ℝ)) /
          ((n - 1 : ℕ) : ℝ) +
        ∑ m ∈ Finset.Ico 1 (n - 1),
          ((windowCount A n m : ℝ) - (primeCount m : ℝ)) *
            (1 / ((m : ℝ) * ((m : ℝ) + 1))) := by
  have hAeq := sum_inv_eq_window A n hn hA
  have hPeq := sum_prime_inv_eq_window n hn
  have hAcard : (A.card : ℝ) = (windowCount A n (n - 1) : ℝ) := by
    rw [windowCount]
    have hn1 : n - (n - 1) = 1 := by omega
    have hset : A ∩ Finset.Ico (n - (n - 1)) n = A := by
      ext a
      rw [hn1]
      simp only [Finset.mem_inter, Finset.mem_Ico]
      constructor
      · intro h
        exact h.1
      · intro ha
        exact ⟨ha, (hA a ha).1, (hA a ha).2⟩
    rw [hset]
  rw [hAeq, hPeq, hAcard]
  have hsum :
      ∑ m ∈ Finset.Ico 1 (n - 1),
          ((windowCount A n m : ℝ) - (primeCount m : ℝ)) *
            (1 / ((m : ℝ) * ((m : ℝ) + 1))) =
        (∑ m ∈ Finset.Ico 1 (n - 1),
            (windowCount A n m : ℝ) * (1 / ((m : ℝ) * ((m : ℝ) + 1)))) -
          ∑ m ∈ Finset.Ico 1 (n - 1),
            (primeCount m : ℝ) * (1 / ((m : ℝ) * ((m : ℝ) + 1))) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro m hm
    ring
  rw [hsum]
  ring

end GoldbachCircleToolkit
