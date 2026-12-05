/-
Copyright (c) 2026 kehangzhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Pure-Mathlib Lean 4.36.0 toolkit: the von Sterneck size bound for Ramanujan sums in the
non-coprime case and its summed form over moduli.

Contents:
  - `ramanujanSum_norm_le_gcd`: `‖c_q(a)‖ ≤ gcd(|a|, q)` for every `q ≥ 1` and `a : ℤ`.
    It follows from Hoelder's closed form `c_q(a) = φ(q) / φ(m) * μ(m)` with
    `m = q / gcd(|a|, q)` (`CoprimeRamanujanExponentialKit.ramanujanSum_holder`) and
    `φ(g * m) ≤ g * φ(m)` (`TotientReciprocalTailKit.totient_mul_le_mul_totient`).
    The triangle inequality applied to Kluyver's divisor formula only gives the divisor
    sum of `gcd(|a|, q)`, which is weaker.
  - `toolkit_ramanujanSum_norm_le_gcd`: the same bound for the unit-group sum
    `GoldbachCircleToolkit.ramanujanSum` of `CongruenceVarianceCircleKit`.
  - `sum_gcd_le_mul_card_divisors`: `∑_{q ≤ Q} gcd(h, q) ≤ Q * τ(h)` for `h ≥ 1`.
  - `sum_norm_ramanujanSum_le`: `∑_{q ≤ Q} ‖c_q(a)‖ ≤ Q * τ(|a|)` for `a ≠ 0`.

The summed form is the arithmetic input for L1 bounds on Fourier coefficients of
unions of major arcs: the coefficient at frequency `h` is a sum of `c_q(h)` times a
smooth factor, and the sum over `q ≤ Q` of `‖c_q(h)‖` costs `Q τ(h)`.

Depends ONLY on Mathlib and GoldbachCircleToolkit modules
(zero external axioms; strictly [propext, Classical.choice, Quot.sound]).
Static-guard clean: no double quotes, no guillemets, no percent operator.
-/
import Mathlib
import GoldbachCircleToolkit.CoprimeRamanujanExponentialKit
import GoldbachCircleToolkit.TotientReciprocalTailKit

open Finset

namespace GoldbachCircleToolkit.RamanujanGcdBound

/-- von Sterneck size bound: `‖c_q(a)‖ ≤ gcd(|a|, q)`. -/
theorem ramanujanSum_norm_le_gcd (q : ℕ) (hq : 1 ≤ q) (a : ℤ) :
    ‖GoldbachCircleToolkit.CoprimeRamanujan.ramanujanSum q a‖ ≤ (Nat.gcd a.natAbs q : ℝ) := by
  rw [GoldbachCircleToolkit.CoprimeRamanujan.ramanujanSum_holder q hq a]
  have hg : 0 < Nat.gcd a.natAbs q := Nat.gcd_pos_of_pos_right _ (by omega)
  have hgm : Nat.gcd a.natAbs q * (q / Nat.gcd a.natAbs q) = q :=
    Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have hm : 0 < q / Nat.gcd a.natAbs q :=
    Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right _ _)) hg
  have hφm : (0:ℝ) < Nat.totient (q / Nat.gcd a.natAbs q) := by
    exact_mod_cast Nat.totient_pos.mpr hm
  have hφq : (Nat.totient q : ℝ) ≤
      (Nat.gcd a.natAbs q : ℝ) * Nat.totient (q / Nat.gcd a.natAbs q) := by
    have h := GoldbachCircleToolkit.TotientReciprocalTail.totient_mul_le_mul_totient
      (Nat.gcd a.natAbs q) (q / Nat.gcd a.natAbs q)
    rw [hgm] at h
    exact_mod_cast h
  have hμ : |((ArithmeticFunction.moebius (q / Nat.gcd a.natAbs q) : ℤ) : ℝ)| ≤ 1 := by
    exact_mod_cast ArithmeticFunction.abs_moebius_le_one
  rw [norm_mul, norm_div, Complex.norm_natCast, Complex.norm_natCast, Complex.norm_intCast]
  calc
    (Nat.totient q : ℝ) / (Nat.totient (q / Nat.gcd a.natAbs q) : ℝ) *
        |((ArithmeticFunction.moebius (q / Nat.gcd a.natAbs q) : ℤ) : ℝ)| ≤
        (Nat.totient q : ℝ) / (Nat.totient (q / Nat.gcd a.natAbs q) : ℝ) * 1 :=
      mul_le_mul_of_nonneg_left hμ (by positivity)
    _ ≤ (Nat.gcd a.natAbs q : ℝ) := by
      rw [mul_one, div_le_iff₀ hφm]
      exact hφq

/-- The same bound for the unit-group Ramanujan sum of `CongruenceVarianceCircleKit`. -/
theorem toolkit_ramanujanSum_norm_le_gcd (D : ℕ) [NeZero D] (k : ℤ) :
    ‖GoldbachCircleToolkit.ramanujanSum D k‖ ≤ (Nat.gcd k.natAbs D : ℝ) := by
  rw [← GoldbachCircleToolkit.CoprimeRamanujan.ramanujanSum_eq_toolkit]
  exact ramanujanSum_norm_le_gcd D (Nat.pos_of_ne_zero (NeZero.ne D)) k

/-- `∑_{q ≤ Q} gcd(h, q) ≤ Q * τ(h)` for `h ≥ 1`. -/
theorem sum_gcd_le_mul_card_divisors (h Q : ℕ) (hh : 0 < h) :
    ∑ q ∈ Icc 1 Q, Nat.gcd h q ≤ Q * h.divisors.card := by
  classical
  calc
    ∑ q ∈ Icc 1 Q, Nat.gcd h q = ∑ q ∈ Icc 1 Q, ∑ g ∈ (Nat.gcd h q).divisors, Nat.totient g :=
        sum_congr rfl (fun q _ => (Nat.sum_totient _).symm)
    _ = ∑ q ∈ Icc 1 Q, ∑ g ∈ h.divisors.filter (fun g => g ∣ q), Nat.totient g := by
        refine sum_congr rfl (fun q hq => ?_)
        have hq0 : 0 < q := by have := (mem_Icc.mp hq).1; omega
        congr 1
        ext g
        simp only [Nat.mem_divisors, mem_filter, Nat.dvd_gcd_iff]
        constructor
        · rintro ⟨⟨hgh, hgq⟩, _⟩
          exact ⟨⟨hgh, by omega⟩, hgq⟩
        · rintro ⟨⟨hgh, _⟩, hgq⟩
          exact ⟨⟨hgh, hgq⟩, (Nat.gcd_pos_of_pos_left q hh).ne'⟩
    _ = ∑ g ∈ h.divisors, ∑ q ∈ (Icc 1 Q).filter (fun q => g ∣ q), Nat.totient g := by
        apply sum_comm'
        intro q g
        simp only [mem_filter, mem_Icc, Nat.mem_divisors]
        tauto
    _ = ∑ g ∈ h.divisors, Nat.totient g * (Q / g) := by
        refine sum_congr rfl (fun g _ => ?_)
        rw [sum_const, smul_eq_mul, mul_comm]
        congr 1
        have hI : Icc 1 Q = Ioc 0 Q := by ext x; simp only [mem_Icc, mem_Ioc]; omega
        rw [hI]
        exact Nat.Ioc_filter_dvd_card_eq_div Q g
    _ ≤ ∑ _g ∈ h.divisors, Q := by
        apply sum_le_sum
        intro g _
        calc Nat.totient g * (Q / g) ≤ g * (Q / g) :=
              Nat.mul_le_mul_right _ (Nat.totient_le g)
          _ ≤ Q := Nat.mul_div_le Q g
    _ = Q * h.divisors.card := by rw [sum_const, smul_eq_mul, mul_comm]

/-- Summed von Sterneck bound: `∑_{q ≤ Q} ‖c_q(a)‖ ≤ Q * τ(|a|)` for `a ≠ 0`. -/
theorem sum_norm_ramanujanSum_le (a : ℤ) (ha : a ≠ 0) (Q : ℕ) :
    ∑ q ∈ Icc 1 Q, ‖GoldbachCircleToolkit.CoprimeRamanujan.ramanujanSum q a‖ ≤
      (Q : ℝ) * (a.natAbs.divisors.card : ℝ) := by
  calc
    ∑ q ∈ Icc 1 Q, ‖GoldbachCircleToolkit.CoprimeRamanujan.ramanujanSum q a‖ ≤
        ∑ q ∈ Icc 1 Q, (Nat.gcd a.natAbs q : ℝ) :=
      sum_le_sum (fun q hq => ramanujanSum_norm_le_gcd q (mem_Icc.mp hq).1 a)
    _ ≤ (Q : ℝ) * (a.natAbs.divisors.card : ℝ) := by
      exact_mod_cast sum_gcd_le_mul_card_divisors a.natAbs Q (Int.natAbs_pos.mpr ha)

end GoldbachCircleToolkit.RamanujanGcdBound
