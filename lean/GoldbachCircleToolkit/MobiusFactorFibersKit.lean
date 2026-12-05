import Mathlib.NumberTheory.ArithmeticFunction.Liouville
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Totient
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
/-! 固定乘积纤维的符号、互素加权双线性和与局部筛计数。 ZanyDReam 工作区的 Lean 实现；来源见归属卡。 -/

namespace GoldbachCircleToolkit.MobiusFactorFibersKit
section
namespace MobiusParityFiber

open ArithmeticFunction

theorem factor_sign (d k : ℕ) (hk : k ≠ 0) :
    moebius d = liouville (d * k) * (moebius d ^ 2 * liouville k) := by
  by_cases hs : Squarefree d
  · have hd : d ≠ 0 := hs.ne_zero
    have hk_sq : liouville k ^ 2 = 1 := by
      rw [liouville_apply hk, ← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
    rw [liouville_apply_mul, moebius_sq_eq_one_of_squarefree hs, one_mul,
      mul_assoc (liouville d), ← sq, hk_sq, mul_one,
      moebius_apply_of_squarefree hs, liouville_apply hd]
  · simp [moebius_eq_zero_of_not_squarefree hs]

/-- Arbitrary finite weights allow a sharp box and repeated prime factors. -/
theorem complex_fiber (m : ℕ) (box : Finset (ℕ × ℕ)) (w : ℕ × ℕ → ℂ)
    (hbox : ∀ z ∈ box, z.1 * z.2 = m ∧ z.2 ≠ 0) :
    ∑ z ∈ box, (moebius z.1 : ℂ) * w z =
      (liouville m : ℂ) *
        ∑ z ∈ box, ((moebius z.1 : ℂ)^2 * (liouville z.2 : ℂ)) * w z := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro z hz
  obtain ⟨hm, hk⟩ := hbox z hz
  have h := congrArg (fun a : ℤ => (a : ℂ)) (factor_sign z.1 z.2 hk)
  push_cast at h
  rw [hm] at h
  calc
    (moebius z.1 : ℂ) * w z =
        ((liouville m : ℂ) * ((moebius z.1 : ℂ)^2 * (liouville z.2 : ℂ))) * w z :=
      congrArg (fun c : ℂ => c * w z) h
    _ = _ := by ring

end MobiusParityFiber
end

section
namespace FourFactorWindow

/-- A large pair is a divisor in the prescribed window. When even the top
pair is small, the ratio of the two extreme factors is bounded. -/
theorem divisor_or_compression (a b c d P U : ℕ) (hbc : b ≤ c)
    (hu : c * d ≤ U) :
    (∃ h : ℕ, h ∣ a * b * c * d ∧ P < h ∧ h ≤ U) ∨
      (a * b * c * d) * d ≤ a * P ^ 2 := by
  by_cases hp : P < c * d
  · left
    refine ⟨c * d, ⟨a * b, by ring⟩, hp, hu⟩
  · right
    have hpair : c * d ≤ P := Nat.le_of_not_gt hp
    calc
      (a * b * c * d) * d = a * ((b * d) * (c * d)) := by ring
      _ ≤ a * (P * P) := Nat.mul_le_mul_left _ (Nat.mul_le_mul
        ((Nat.mul_le_mul_right d hbc).trans hpair) hpair)
      _ = _ := by ring

/-- An integer cofactor bounded by P cannot contain three factors at least
l once h*l crosses U and U cubed reaches P to the fourth. -/
theorem cube_exceeds_cutoff (h l P U : ℕ) (hh : h ≤ P)
    (hlarge : U < h * l) (hcut : P ^ 4 ≤ U ^ 3) : P < l ^ 3 := by
  by_contra! hsmall
  have hc : (h * l) ^ 3 ≤ U ^ 3 := calc
    (h * l) ^ 3 = h ^ 3 * l ^ 3 := by ring
    _ ≤ P ^ 3 * P := Nat.mul_le_mul (Nat.pow_le_pow_left hh 3) hsmall
    _ = P ^ 4 := by ring
    _ ≤ U ^ 3 := hcut
  exact (Nat.not_le_of_gt (Nat.pow_lt_pow_left hlarge (by decide : 3 ≠ 0))) hc

/-- Among three factors the product of the smallest two never exceeds the
two-thirds power of their product, including at equality. -/
theorem bottom_pair_cube (a b c : ℕ) (ha : a ≤ c) (hb : b ≤ c) :
    (a * b) ^ 3 ≤ (a * b * c) ^ 2 := by
  calc
    (a * b) ^ 3 = (a * b) ^ 2 * (a * b) := by ring
    _ ≤ (a * b) ^ 2 * (c * c) := Nat.mul_le_mul_left _ (Nat.mul_le_mul ha hb)
    _ = (a * b * c) ^ 2 := by ring

/-- If the smallest two factors have a common lower bound, a cutoff on a
triple also bounds its third factor, without rounding a radical. -/
theorem triple_window (r a b c P : ℕ) (ha : r ≤ a) (hb : r ≤ b)
    (ht : a * b * c ≤ P) : r ^ 2 * c ≤ P := by
  simpa [pow_two] using (Nat.mul_le_mul_right c (Nat.mul_le_mul ha hb)).trans ht

end FourFactorWindow
end

section
namespace ModularProductSieve

/-- Count unit pairs avoiding one specified product, row by row. -/
theorem unit_pairs_avoid {G : Type*} [Group G] [Fintype G] [DecidableEq G] (z : G) :
    (∑ x : G, (Finset.univ.filter (fun y : G => x * y ≠ z)).card) =
      Fintype.card G * (Fintype.card G - 1) := by
  have row (x : G) : Finset.univ.filter (fun y : G => x * y ≠ z) =
      Finset.univ.erase (x⁻¹ * z) := by
    ext y
    simp [eq_inv_mul_iff_mul_eq]
  simp_rw [row, Finset.card_erase_of_mem (Finset.mem_univ _)]
  simp

/-- The numerator of the good local density when the forbidden product is
nonzero modulo a prime. -/
theorem prime_unit_pairs_avoid (p : ℕ) [NeZero p] (hp : p.Prime) (z : (ZMod p)ˣ) :
    (∑ x : (ZMod p)ˣ, (Finset.univ.filter (fun y : (ZMod p)ˣ => x * y ≠ z)).card) =
      (p - 1) * (p - 2) := by
  rw [unit_pairs_avoid, ZMod.card_units_eq_totient, Nat.totient_prime hp]
  rfl

end ModularProductSieve
end

section
namespace CoprimePairEnergy

open ArithmeticFunction

private theorem common_divisor_sum (N m k : ℕ) (hm : 0 < m) (hN : m ≤ N) :
    (∑ h ∈ Finset.range (N + 1), if h ∣ m ∧ h ∣ k then (moebius h : ℂ) else 0) =
      if m.Coprime k then 1 else 0 := by
  have hf : (Finset.range (N + 1)).filter (fun h => h ∣ m ∧ h ∣ k) =
      (m.gcd k).divisors := by
    ext h
    simp only [Finset.mem_filter, Finset.mem_range, Nat.mem_divisors, Nat.dvd_gcd_iff]
    exact ⟨fun hh => ⟨hh.2, (Nat.gcd_pos_of_pos_left k hm).ne'⟩,
      fun hh => ⟨Nat.lt_succ_of_le ((Nat.le_of_dvd hm hh.1.1).trans hN), hh.1⟩⟩
  rw [← Finset.sum_filter, hf]
  have hs : (∑ h ∈ (m.gcd k).divisors, moebius h) =
      if m.Coprime k then (1 : ℤ) else 0 := by
    rw [← coe_mul_zeta_apply, moebius_mul_coe_zeta, ArithmeticFunction.one_apply]
  by_cases hc : m.Coprime k
  · simp only [ite_eq_left hc] at hs ⊢
    exact_mod_cast hs
  · simp only [ite_eq_right hc] at hs ⊢
    exact_mod_cast hs

/-- Independent complex weights on both sides. Taking the second weight to
be the conjugate of the first yields the coprime part of a squared modulus. -/
theorem coprime_bilinear (N : ℕ) (s : Finset ℕ) (a b : ℕ → ℂ)
    (hs : ∀ m ∈ s, 0 < m ∧ m ≤ N) :
    (∑ h ∈ Finset.range (N + 1), (moebius h : ℂ) *
        (∑ m ∈ s, if h ∣ m then a m else 0) *
        (∑ k ∈ s, if h ∣ k then b k else 0)) =
      ∑ m ∈ s, ∑ k ∈ s, if m.Coprime k then a m * b k else 0 := by
  classical
  have expand (h : ℕ) : (moebius h : ℂ) *
      (∑ m ∈ s, if h ∣ m then a m else 0) * (∑ k ∈ s, if h ∣ k then b k else 0) =
      ∑ m ∈ s, ∑ k ∈ s, (moebius h : ℂ) *
        (if h ∣ m then a m else 0) * (if h ∣ k then b k else 0) := by
    rw [Finset.mul_sum s (fun m => if h ∣ m then a m else 0) (moebius h : ℂ),
      Finset.sum_mul]
    simp only [Finset.mul_sum]
  simp_rw [expand]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro m hm
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  have row (h : ℕ) :
      (moebius h : ℂ) * (if h ∣ m then a m else 0) * (if h ∣ k then b k else 0) =
      (if h ∣ m ∧ h ∣ k then (moebius h : ℂ) else 0) * (a m * b k) := by
    by_cases h₁ : h ∣ m <;> by_cases h₂ : h ∣ k <;> simp [h₁, h₂, mul_assoc]
  simp_rw [row]
  rw [← Finset.sum_mul, common_divisor_sum N m k (hs _ hm).1 (hs _ hm).2]
  by_cases hc : m.Coprime k <;> simp [hc]

end CoprimePairEnergy
end
end GoldbachCircleToolkit.MobiusFactorFibersKit
