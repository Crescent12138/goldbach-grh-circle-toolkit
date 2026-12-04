/-
Copyright (c) 2026 ll3me. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Pure-Mathlib Lean 4.36.0 abstract algebraic and elementary toolkit supporting
Kuznetsov-Hecke fourth-moment calculations:
- `kloosterman`, `fricke_phase`: Fricke involution Kloosterman phase identity
- `Ramanujan.cR`, `cR_eq_ramanujanSum`, `zero_frequency_eq_ramanujanSum`:
  Ramanujan sum divisor-sum expansion, multiplicativity, prime-power evaluation,
  gcd bound, and explicit bridge to `CongruenceVarianceCircleKit.ramanujanSum`
  (adapted in structure from the Apache-2.0 Goldbach project modules
  `RamanujanSumBasics` and `RamanujanSumBounds`, rewritten independently)
- `gamma0_relIndex_exact`: exact relative index `[Gamma0 q : Gamma0 z]` for `q | z`
- `hecke_coefficient_reindex`, `hecke_square_by_index`, `watt_weighted_cauchy`:
  algebraic Hecke square convolution identity and harmonic-weighted Cauchy-Schwarz
- `FourthMomentData`, `kuznetsov_hecke_fourth_moment_assembly`,
  `NormalizedOldMoment`, `oldform_fourth_moment_assembly`:
  abstract Cauchy-Schwarz + pointwise-bound assembly on arbitrary finite weighted
  families (no link to the Kuznetsov trace formula or automorphic forms is
  formalized in this module)
- `weil_divisor_head`, `weil_divisor_tail`: elementary bounds on the gcd-divisor sums
  `∑_{c ≤ L} √gcd(A, c)` and `∑_{L < c ≤ R} √gcd(A, c) / c^(3/2)` that remain after
  applying Weil's Kloosterman bound (Weil's bound itself is not used or proved here)

Depends ONLY on Mathlib and `GoldbachCircleToolkit.CongruenceVarianceCircleKit`
(zero external assumptions; standard kernel foundations).
-/
import Mathlib.Algebra.Field.ZMod
import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.NatDivisors
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.ZMod.Units
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import GoldbachCircleToolkit.CongruenceVarianceCircleKit

namespace GoldbachCircleToolkit.Kuznetsov

noncomputable section

/- Adapted from the Goldbach project RamanujanSumBasics and RamanujanSumBounds,
Apache License 2.0. Residues here range from zero through the modulus minus one. -/
namespace Ramanujan
noncomputable def E (x : ℝ) : ℂ :=
  Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I)

noncomputable def cR (q k : ℕ) : ℂ :=
  Finset.sum ((Finset.range q).filter (fun a => Nat.Coprime a q))
    (fun a => E ((a : ℝ) * (k : ℝ) / (q : ℝ)))

lemma E_eq (x : ℝ) : E x = Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (x : ℂ)) := by
  unfold E
  congr 1
  push_cast
  ring

lemma E_add (x y : ℝ) : E (x + y) = E x * E y := by
  have h : ((2 * Real.pi * (x + y) : ℝ) : ℂ) * Complex.I
      = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I + ((2 * Real.pi * y : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  unfold E
  rw [h, Complex.exp_add]

lemma E_zero : E 0 = 1 := by
  simp [E]

lemma E_nat (m : ℕ) : E (m : ℝ) = 1 := by
  have h : ((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * Complex.I
      = (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    push_cast
    ring
  unfold E
  rw [h, Complex.exp_nat_mul_two_pi_mul_I]

lemma E_add_nat (x : ℝ) (m : ℕ) : E (x + (m : ℝ)) = E x := by
  rw [E_add, E_nat, mul_one]

lemma E_div_eq_one_iff (k n : ℕ) (hn : n ≠ 0) :
    E ((k : ℝ) / (n : ℝ)) = 1 ↔ n ∣ k := by
  have hcast : (((k : ℝ) / (n : ℝ) : ℝ) : ℂ) = (k : ℂ) / (n : ℂ) := by
    push_cast
    ring
  rw [E_eq, hcast, ← mul_div_assoc]
  exact Complex.exp_two_pi_mul_I_mul_div_eq_one_iff hn

lemma sum_E_range_mul (n k : ℕ) (hn : 1 ≤ n) :
    ∑ j ∈ Finset.range n, E ((j : ℝ) * (k : ℝ) / (n : ℝ)) =
      if n ∣ k then (n : ℂ) else 0 := by
  have hn0 : n ≠ 0 := by omega
  have hr : ∀ j : ℕ, E ((j : ℝ) * (k : ℝ) / (n : ℝ)) = (E ((k : ℝ) / (n : ℝ))) ^ j := by
    intro j
    induction j with
    | zero => simp [E_zero]
    | succ j ih =>
      have h1 : ((j + 1 : ℕ) : ℝ) * (k : ℝ) / (n : ℝ)
          = ((j : ℝ) * (k : ℝ) / (n : ℝ)) + ((k : ℝ) / (n : ℝ)) := by
        push_cast
        ring
      rw [h1, E_add, ih, pow_succ]
  simp_rw [hr]
  by_cases hdiv : n ∣ k
  · rw [ite_eq_left hdiv]
    have h1 : E ((k : ℝ) / (n : ℝ)) = 1 := (E_div_eq_one_iff k n hn0).mpr hdiv
    simp_rw [h1, one_pow]
    simp
  · rw [ite_eq_right hdiv]
    have hne : E ((k : ℝ) / (n : ℝ)) ≠ 1 := fun h => hdiv ((E_div_eq_one_iff k n hn0).mp h)
    have hpow : (E ((k : ℝ) / (n : ℝ))) ^ n = 1 := by
      have h2 : E ((k : ℝ) / (n : ℝ))
          = Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((k : ℂ) / (n : ℂ))) := by
        rw [E_eq]
        push_cast
        ring
      rw [h2, ← Complex.exp_nat_mul]
      have h3 : (n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I * ((k : ℂ) / (n : ℂ)))
          = (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
        have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hn0
        calc (n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I * ((k : ℂ) / (n : ℂ)))
            = (2 * (Real.pi : ℂ) * Complex.I) * ((n : ℂ) * ((k : ℂ) / (n : ℂ))) := by ring
          _ = (2 * (Real.pi : ℂ) * Complex.I) * (k : ℂ) := by rw [mul_div_cancel₀ _ hnC]
          _ = (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by ring
      rw [h3, Complex.exp_nat_mul_two_pi_mul_I]
    have hgeom := geom_sum_mul_neg (E ((k : ℝ) / (n : ℝ))) n
    rw [hpow, sub_self] at hgeom
    exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr (Ne.symm hne))

lemma sum_moebius_divisors (m : ℕ) (hm : 1 ≤ m) :
    ∑ d ∈ m.divisors, ((ArithmeticFunction.moebius d : ℤ) : ℂ) = if m = 1 then 1 else 0 := by
  have hm0 : m ≠ 0 := by omega
  have hconv : ∑ d ∈ m.divisors, ((ArithmeticFunction.moebius d : ℤ) : ℂ)
      = ∑ x ∈ m.divisorsAntidiagonal,
          ((ArithmeticFunction.moebius : ArithmeticFunction ℂ) x.fst) *
            ((ArithmeticFunction.zeta : ArithmeticFunction ℂ) x.snd) := by
    refine Finset.sum_nbij (fun d => (d, Nat.div m d)) ?_ ?_ ?_ ?_
    · intro d hd
      have hdvd : d ∣ m := (Nat.mem_divisors.mp hd).1
      rw [Nat.mem_divisorsAntidiagonal]
      exact ⟨Nat.mul_div_cancel' hdvd, hm0⟩
    · intro d1 _ d2 _ h
      exact congrArg Prod.fst h
    · intro x hx
      rcases x with ⟨a, b⟩
      have hx' : (a, b) ∈ m.divisorsAntidiagonal := Finset.mem_coe.mp hx
      rw [Nat.mem_divisorsAntidiagonal] at hx'
      have ha : 0 < a := by
        by_contra h0
        have ha0 : a = 0 := by omega
        subst ha0
        rw [zero_mul] at hx'
        omega
      refine ⟨a, Finset.mem_coe.mpr (Nat.mem_divisors.mpr ⟨⟨b, hx'.1.symm⟩, hm0⟩), ?_⟩
      have hx'' : a * b = m := by simpa using hx'.1
      have hb' : Nat.div (a * b) a = b := Nat.mul_div_cancel_left b ha
      change (a,Nat.div m a)=(a,b)
      rw [← hx'', hb']
    · intro d hd
      have hdvd : d ∣ m := (Nat.mem_divisors.mp hd).1
      have hdpos : 0 < d := Nat.pos_of_mem_divisors hd
      have h1 : 0 < Nat.div m d := Nat.div_pos (Nat.le_of_dvd hm hdvd) hdpos
      dsimp only [Prod.fst, Prod.snd]
      have hz : ((ArithmeticFunction.zeta : ArithmeticFunction ℂ) (Nat.div m d)) = 1 := by
        rw [ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply_ne (by omega)]
        simp
      rw [hz, mul_one, ArithmeticFunction.intCoe_apply]
  rw [hconv, ← ArithmeticFunction.mul_apply, ArithmeticFunction.coe_moebius_mul_coe_zeta,
    ArithmeticFunction.one_apply]

lemma sum_moebius_indicator (a q : ℕ) (hq : 1 ≤ q) :
    ∑ d ∈ (q.divisors).filter (fun d => d ∣ a), ((ArithmeticFunction.moebius d : ℤ) : ℂ)
      = if Nat.Coprime a q then 1 else 0 := by
  have hq0 : q ≠ 0 := by omega
  have hqpos : 0 < q := by omega
  have hpos : 0 < Nat.gcd a q := Nat.pos_of_dvd_of_pos (Nat.gcd_dvd_right a q) hqpos
  have hdiv : (Nat.gcd a q).divisors = (q.divisors).filter (fun d => d ∣ a) := by
    ext d
    simp only [Nat.mem_divisors, Finset.mem_filter]
    constructor
    · rintro ⟨hd, -⟩
      have hd' := Nat.dvd_gcd_iff.mp hd
      exact ⟨⟨hd'.2, hq0⟩, hd'.1⟩
    · rintro ⟨⟨hdq, -⟩, hda⟩
      exact ⟨Nat.dvd_gcd_iff.mpr ⟨hda, hdq⟩, hpos.ne'⟩
  rw [← hdiv, sum_moebius_divisors (Nat.gcd a q) (by omega)]

lemma sum_indicator_mul (q k : ℕ) (hq : 1 ≤ q) (a : ℕ) :
    (if Nat.Coprime a q then E ((a : ℝ) * (k : ℝ) / (q : ℝ)) else 0)
      = ∑ d ∈ q.divisors, if d ∣ a then
          ((ArithmeticFunction.moebius d : ℤ) : ℂ) * E ((a : ℝ) * (k : ℝ) / (q : ℝ)) else 0 := by
  by_cases hcop : Nat.Coprime a q
  · rw [ite_eq_left hcop]
    have h2 : ∑ d ∈ (q.divisors).filter (fun d => d ∣ a),
        ((ArithmeticFunction.moebius d : ℤ) : ℂ) = 1 := by
      have h3 := sum_moebius_indicator a q hq
      rwa [ite_eq_left hcop] at h3
    have h4 : ∑ d ∈ q.divisors,
        (if d ∣ a then ((ArithmeticFunction.moebius d : ℤ) : ℂ) else 0) = 1 := by
      rw [← Finset.sum_filter]
      exact h2
    calc E ((a : ℝ) * (k : ℝ) / (q : ℝ))
        = (∑ d ∈ q.divisors,
            if d ∣ a then ((ArithmeticFunction.moebius d : ℤ) : ℂ) else 0) *
            E ((a : ℝ) * (k : ℝ) / (q : ℝ)) := by rw [h4, one_mul]
      _ = ∑ d ∈ q.divisors, if d ∣ a then
            ((ArithmeticFunction.moebius d : ℤ) : ℂ) * E ((a : ℝ) * (k : ℝ) / (q : ℝ)) else 0 := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl ?_
          intro d _
          split_ifs <;> ring
  · rw [ite_eq_right hcop]
    have h2 : ∑ d ∈ (q.divisors).filter (fun d => d ∣ a),
        ((ArithmeticFunction.moebius d : ℤ) : ℂ) = 0 := by
      have h3 := sum_moebius_indicator a q hq
      rwa [ite_eq_right hcop] at h3
    have h4 : ∑ d ∈ q.divisors,
        (if d ∣ a then ((ArithmeticFunction.moebius d : ℤ) : ℂ) else 0) = 0 := by
      rw [← Finset.sum_filter]
      exact h2
    calc (0 : ℂ)
        = (∑ d ∈ q.divisors,
            if d ∣ a then ((ArithmeticFunction.moebius d : ℤ) : ℂ) else 0) *
            E ((a : ℝ) * (k : ℝ) / (q : ℝ)) := by rw [h4, zero_mul]
      _ = ∑ d ∈ q.divisors, if d ∣ a then
            ((ArithmeticFunction.moebius d : ℤ) : ℂ) * E ((a : ℝ) * (k : ℝ) / (q : ℝ)) else 0 := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl ?_
          intro d _
          split_ifs <;> ring

lemma cR_eq_sum_divisors (q k : ℕ) (hq : 2 ≤ q) :
    cR q k = ∑ d ∈ q.divisors, ((ArithmeticFunction.moebius d : ℤ) : ℂ) *
      (if Nat.div q d ∣ k then ((Nat.div q d : ℕ) : ℂ) else 0) := by
  have hq1 : 1 ≤ q := by omega
  unfold cR
  rw [Finset.sum_filter]
  have h1 : ∀ a ∈ Finset.range q,
      (if Nat.Coprime a q then E ((a : ℝ) * (k : ℝ) / (q : ℝ)) else 0)
        = ∑ d ∈ q.divisors, if d ∣ a then
            ((ArithmeticFunction.moebius d : ℤ) : ℂ) * E ((a : ℝ) * (k : ℝ) / (q : ℝ)) else 0 := by
    intro a _
    exact sum_indicator_mul q k hq1 a
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro d hd
  rw [← Finset.sum_filter, ← Finset.mul_sum]
  have hdq : d ∣ q := (Nat.mem_divisors.mp hd).1
  have hdpos : 0 < d := Nat.pos_of_mem_divisors hd
  have hmul : q = d * Nat.div q d := (Nat.mul_div_cancel' hdq).symm
  have hn : 1 ≤ Nat.div q d := Nat.div_pos (Nat.le_of_dvd hq1 hdq) hdpos
  have hinner : ∑ a ∈ (Finset.range q).filter (fun a => d ∣ a),
      E ((a : ℝ) * (k : ℝ) / (q : ℝ)) =
      ∑ j ∈ Finset.range (Nat.div q d),
        E ((j : ℝ) * (k : ℝ) / ((Nat.div q d : ℕ) : ℝ)) := by
    refine Finset.sum_nbij (fun a => Nat.div a d) ?_ ?_ ?_ ?_
    · intro a ha
      rw [Finset.mem_filter, Finset.mem_range] at ha
      rw [Finset.mem_range]
      have e1 : d * Nat.div a d = a := Nat.mul_div_cancel' ha.2
      have e2 : d * Nat.div q d = q := Nat.mul_div_cancel' hdq
      have hlt : d * Nat.div a d < d * Nat.div q d := by
        rw [e1, e2]
        exact ha.1
      exact (Nat.mul_lt_mul_left hdpos).mp hlt
    · intro a1 ha1 a2 ha2 h
      have h1 : d ∣ a1 := (Finset.mem_filter.mp (Finset.mem_coe.mp ha1)).2
      have h2 : d ∣ a2 := (Finset.mem_filter.mp (Finset.mem_coe.mp ha2)).2
      have e1 : d * Nat.div a1 d = a1 := Nat.mul_div_cancel' h1
      have e2 : d * Nat.div a2 d = a2 := Nat.mul_div_cancel' h2
      have h' : Nat.div a1 d = Nat.div a2 d := h
      rw [← e1, ← e2, h']
    · intro b hb
      have hb' : b ∈ Finset.range (Nat.div q d) := Finset.mem_coe.mp hb
      rw [Finset.mem_range] at hb'
      refine ⟨d * b, Finset.mem_coe.mpr ?_, ?_⟩
      · rw [Finset.mem_filter, Finset.mem_range]
        refine ⟨?_, dvd_mul_right d b⟩
        rw [hmul]
        exact (Nat.mul_lt_mul_left hdpos).mpr hb'
      · exact Nat.mul_div_cancel_left b hdpos
    · intro a ha
      have hda : d ∣ a := (Finset.mem_filter.mp ha).2
      have h1 : d * Nat.div a d = a := Nat.mul_div_cancel' hda
      have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast hdpos.ne'
      have hnR : ((Nat.div q d : ℕ) : ℝ) ≠ 0 := by
        exact_mod_cast (by omega : Nat.div q d ≠ 0)
      have hmulR : (q : ℝ) = (d : ℝ) * ((Nat.div q d : ℕ) : ℝ) := by exact_mod_cast hmul
      have h1R : (a : ℝ) = (d : ℝ) * ((Nat.div a d : ℕ) : ℝ) := by exact_mod_cast h1.symm
      congr 1
      rw [hmulR, h1R]
      field_simp
  rw [hinner, sum_E_range_mul (Nat.div q d) k hn]

lemma cR_mul_of_coprime {a b k : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) (hab : Nat.Coprime a b) :
    cR (a * b) k = cR a k * cR b k := by
  have hab2 : 2 ≤ a * b := by nlinarith
  rw [cR_eq_sum_divisors (a * b) k hab2, cR_eq_sum_divisors a k ha, cR_eq_sum_divisors b k hb,
    Finset.sum_mul_sum]
  have hsplit : ∀ G : ℕ → ℂ, ∑ d ∈ (a * b).divisors, G d =
      ∑ p ∈ a.divisors ×ˢ b.divisors, G (p.1 * p.2) := by
    intro G
    have h1 : ∑ d ∈ (a * b).divisors, G d =
        ∑ p ∈ (a.divisors ×ˢ b.divisors).attach, G (p.val.1 * p.val.2) := by
      rw [Nat.Coprime.divisors_mul hab]
      exact Finset.sum_map _ _ _
    exact h1.trans (Finset.sum_attach (a.divisors ×ˢ b.divisors) (fun p => G (p.1 * p.2)))
  rw [hsplit, Finset.sum_product]
  refine Finset.sum_congr rfl ?_
  intro x hx
  refine Finset.sum_congr rfl ?_
  intro y hy
  have hx' : x ∣ a ∧ a ≠ 0 := Nat.mem_divisors.mp hx
  have hy' : y ∣ b ∧ b ≠ 0 := Nat.mem_divisors.mp hy
  have hxycop : Nat.Coprime x y := hab.coprime_dvd_left hx'.1 |>.coprime_dvd_right hy'.1
  have hμZ : (ArithmeticFunction.moebius (x * y) : ℤ) =
      (ArithmeticFunction.moebius x : ℤ) * (ArithmeticFunction.moebius y : ℤ) :=
    ArithmeticFunction.IsMultiplicative.map_mul_of_coprime
      ArithmeticFunction.isMultiplicative_moebius hxycop.gcd_eq_one
  have hdiv : Nat.div (a * b) (x * y) = Nat.div a x * Nat.div b y := by
    have hxa : x * Nat.div a x = a := Nat.mul_div_cancel' hx'.1
    have hyb : y * Nat.div b y = b := Nat.mul_div_cancel' hy'.1
    have hmul : a * b = (x * y) * (Nat.div a x * Nat.div b y) := by
      calc a * b = (x * Nat.div a x) * (y * Nat.div b y) :=
            (congrArg₂ (fun u v => u * v) hxa hyb).symm
        _ = (x * y) * (Nat.div a x * Nat.div b y) := by ring
    rw [hmul]
    exact Nat.mul_div_cancel_left _ (Nat.mul_pos (Nat.pos_of_dvd_of_pos hx'.1 (by omega))
      (Nat.pos_of_dvd_of_pos hy'.1 (by omega)))
  have hdvd : Nat.div a x * Nat.div b y ∣ k ↔ Nat.div a x ∣ k ∧ Nat.div b y ∣ k := by
    have hcop : Nat.Coprime (Nat.div a x) (Nat.div b y) :=
      hab.coprime_dvd_left (Nat.div_dvd_of_dvd hx'.1) |>.coprime_dvd_right
        (Nat.div_dvd_of_dvd hy'.1)
    constructor
    · intro h
      exact ⟨dvd_trans (dvd_mul_right _ _) h, dvd_trans (dvd_mul_left _ _) h⟩
    · rintro ⟨h1, h2⟩
      exact Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop h1 h2
  rw [hμZ, Int.cast_mul, hdiv]
  by_cases h1 : Nat.div a x ∣ k
  · by_cases h2 : Nat.div b y ∣ k
    · rw [ite_eq_left (hdvd.mpr ⟨h1, h2⟩), ite_eq_left h1, ite_eq_left h2]
      push_cast
      ring
    · rw [ite_eq_right (fun h => h2 (hdvd.mp h).2), ite_eq_left h1, ite_eq_right h2]
      ring
  · by_cases h2 : Nat.div b y ∣ k
    · rw [ite_eq_right (fun h => h1 (hdvd.mp h).1), ite_eq_right h1, ite_eq_left h2]
      ring
    · rw [ite_eq_right (fun h => h1 (hdvd.mp h).1), ite_eq_right h1, ite_eq_right h2]
      ring

lemma cR_prime_pow {p n k : ℕ} (hp : p.Prime) (hn : 0 < n) :
    cR (p ^ n) k =
      (if p ^ n ∣ k then ((p ^ n : ℕ) : ℂ) else 0) -
        (if p ^ (n - 1) ∣ k then ((p ^ (n - 1) : ℕ) : ℂ) else 0) := by
  have hnpow : p ^ n = p ^ (n - 1) * p := by
    conv_lhs => rw [← Nat.sub_add_cancel hn]
    exact (pow_succ p (n - 1)).symm
  have hq : 2 ≤ p ^ n := by
    rw [hnpow]
    calc 2 ≤ p := hp.two_le
      _ = 1 * p := (one_mul p).symm
      _ ≤ p ^ (n - 1) * p := Nat.mul_le_mul_right p (Nat.one_le_pow (n - 1) p hp.pos)
  rw [cR_eq_sum_divisors (p ^ n) k hq, Nat.sum_divisors_prime_pow hp]
  have hterm : ∀ x ∈ Finset.range (n + 1),
      ((ArithmeticFunction.moebius (p ^ x) : ℤ) : ℂ) *
        (if Nat.div (p ^ n) (p ^ x) ∣ k then ((Nat.div (p ^ n) (p ^ x) : ℕ) : ℂ) else 0) =
      if x = 0 then (if p ^ n ∣ k then ((p ^ n : ℕ) : ℂ) else 0)
      else if x = 1 then -(if p ^ (n - 1) ∣ k then ((p ^ (n - 1) : ℕ) : ℂ) else 0)
      else 0 := by
    intro x hx
    rw [Finset.mem_range] at hx
    rcases Nat.eq_zero_or_pos x with rfl | hxpos
    · have h1 : Nat.div (p ^ n) 1 = p ^ n := Nat.div_one (p ^ n)
      rw [pow_zero, ArithmeticFunction.moebius_apply_one, h1, ite_eq_left rfl]
      simp
    · rcases eq_or_ne x 1 with rfl | hx1
      · have hdiv : Nat.div (p ^ n) p = p ^ (n - 1) := by
          calc Nat.div (p ^ n) p = Nat.div (p ^ (n - 1) * p) p := by rw [hnpow]
            _ = Nat.div (p * p ^ (n - 1)) p := by rw [Nat.mul_comm]
            _ = p ^ (n - 1) := Nat.mul_div_cancel_left (p ^ (n - 1)) hp.pos
        rw [pow_one, ArithmeticFunction.moebius_apply_prime hp, hdiv,
          ite_eq_right (by decide : ¬ ((1 : ℕ) = 0)), ite_eq_left rfl]
        push_cast
        ring
      · have hne : x ≠ 0 := by omega
        have hμ : ((ArithmeticFunction.moebius (p ^ x) : ℤ) : ℂ) = 0 := by
          rw [ArithmeticFunction.moebius_apply_prime_pow hp hne, ite_eq_right hx1]
          simp
        rw [hμ, zero_mul, ite_eq_right hne, ite_eq_right hx1]
  rw [Finset.sum_congr rfl hterm]
  have hsplit : ∀ x : ℕ,
      (if x = 0 then (if p ^ n ∣ k then ((p ^ n : ℕ) : ℂ) else 0)
        else if x = 1 then -(if p ^ (n - 1) ∣ k then ((p ^ (n - 1) : ℕ) : ℂ) else 0) else 0) =
      (if x = 0 then (if p ^ n ∣ k then ((p ^ n : ℕ) : ℂ) else 0) else 0) +
        (if x = 1 then -(if p ^ (n - 1) ∣ k then ((p ^ (n - 1) : ℕ) : ℂ) else 0) else 0) := by
    intro x
    by_cases h0 : x = 0 <;> by_cases h1 : x = 1 <;> simp [h0, h1]
  rw [Finset.sum_congr rfl (fun x _ => hsplit x), Finset.sum_add_distrib,
    Finset.sum_ite_eq', Finset.sum_ite_eq']
  have hm0 : (0 : ℕ) ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
  have hm1 : (1 : ℕ) ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
  rw [ite_eq_left hm0, ite_eq_left hm1]
  ring

lemma norm_cR_prime_pow_le {p n k : ℕ} (hp : p.Prime) (hn : 0 < n) :
    ‖cR (p ^ n) k‖ ≤ (Nat.gcd (p ^ n) k : ℝ) := by
  rw [cR_prime_pow hp hn]
  by_cases hdiv : p ^ n ∣ k
  · have hprev : p ^ (n - 1) ∣ k := dvd_trans (pow_dvd_pow p (by omega)) hdiv
    rw [ite_eq_left hdiv, ite_eq_left hprev]
    have hle : p ^ (n - 1) ≤ p ^ n := Nat.pow_le_pow_right hp.pos (by omega)
    rw [← Nat.cast_sub hle, Complex.norm_natCast, Nat.gcd_eq_left hdiv]
    exact_mod_cast Nat.sub_le _ _
  · by_cases hprev : p ^ (n - 1) ∣ k
    · rw [ite_eq_right hdiv, ite_eq_left hprev, zero_sub, norm_neg, Complex.norm_natCast]
      have hg : Nat.gcd (p ^ n) k ∣ p ^ n := Nat.gcd_dvd_left _ _
      obtain ⟨j, hj, hgj⟩ := (Nat.dvd_prime_pow hp).mp hg
      have hle : n - 1 ≤ j := by
        have hd : p ^ (n - 1) ∣ p ^ j := by
          rw [← hgj]
          exact Nat.dvd_gcd (pow_dvd_pow p (by omega)) hprev
        exact (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp hd
      have hjn : j ≠ n := by
        intro hjn
        apply hdiv
        have h1 : Nat.gcd (p ^ n) k ∣ k := Nat.gcd_dvd_right _ _
        rw [hgj, hjn] at h1
        exact h1
      have hj1 : j = n - 1 := by omega
      rw [hgj, hj1]
    · rw [ite_eq_right hdiv, ite_eq_right hprev, sub_self]
      simp

lemma norm_cR_le_gcd (q k : ℕ) (hq : 2 ≤ q) : ‖cR q k‖ ≤ (Nat.gcd q k : ℝ) := by
  revert hq
  induction q using Nat.recOnPosPrimePosCoprime with
  | prime_pow p n hp hn =>
    intro _
    exact norm_cR_prime_pow_le hp hn
  | zero => intro h; omega
  | one => intro h; omega
  | coprime a b ha hb hab iha ihb =>
    intro _
    have ha2 : 2 ≤ a := by omega
    have hb2 : 2 ≤ b := by omega
    rw [cR_mul_of_coprime ha2 hb2 hab, norm_mul]
    have h1 := iha ha2
    have h2 := ihb hb2
    have hga : Nat.gcd a k ∣ a := Nat.gcd_dvd_left _ _
    have hgb : Nat.gcd b k ∣ b := Nat.gcd_dvd_left _ _
    have hgk1 : Nat.gcd a k ∣ k := Nat.gcd_dvd_right _ _
    have hgk2 : Nat.gcd b k ∣ k := Nat.gcd_dvd_right _ _
    have hcop : Nat.Coprime (Nat.gcd a k) (Nat.gcd b k) :=
      hab.coprime_dvd_left hga |>.coprime_dvd_right hgb
    have hprod : Nat.gcd a k * Nat.gcd b k ∣ Nat.gcd (a * b) k :=
      Nat.dvd_gcd (Nat.mul_dvd_mul hga hgb)
        (Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop hgk1 hgk2)
    have hpos : 0 < Nat.gcd (a * b) k :=
      Nat.gcd_pos_of_pos_left k (Nat.mul_pos (by omega) (by omega))
    calc ‖cR a k‖ * ‖cR b k‖ ≤ (Nat.gcd a k : ℝ) * (Nat.gcd b k : ℝ) :=
        mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
      _ = ((Nat.gcd a k * Nat.gcd b k : ℕ) : ℝ) := by push_cast; ring
      _ ≤ (Nat.gcd (a * b) k : ℝ) := by exact_mod_cast Nat.le_of_dvd hpos hprod

end Ramanujan

def kloosterman {c : ℕ} [NeZero c] (ψ : ZMod c → ℂ) (m n : ZMod c) :=
  ∑ x : (ZMod c)ˣ, ψ (m*(x : ZMod c)+n*(↑(x⁻¹) : ZMod c))

theorem fricke_phase_unit {c : ℕ} [NeZero c] (ψ : ZMod c → ℂ) (m n : ZMod c)
    (v : (ZMod c)ˣ) :
    kloosterman ψ m (n*(v : ZMod c)) = kloosterman ψ (m*(v : ZMod c)) n := by
  classical
  unfold kloosterman
  apply Fintype.sum_equiv (Equiv.mulLeft v⁻¹)
  intro x
  simp [mul_assoc,mul_comm,mul_left_comm]

theorem fricke_phase {c : ℕ} [NeZero c] (z : ℕ) (hz : Nat.Coprime c z)
    (ψ : ZMod c → ℂ) (m n : ZMod c) :
    kloosterman ψ m (n*(z : ZMod c)⁻¹) = kloosterman ψ (m*(z : ZMod c)⁻¹) n := by
  let u := ZMod.unitOfCoprime z hz.symm
  have h : (↑(u⁻¹) : ZMod c) = (z : ZMod c)⁻¹ := by rw [← ZMod.inv_coe_unit]; rfl
  rw [← h]
  exact fricke_phase_unit ψ m n u⁻¹

def residuePhase {c : ℕ} (x : ZMod c) : ℂ := Ramanujan.E ((x.val : ℝ)/c)

theorem residuePhase_mul_nat {c : ℕ} [NeZero c] (a k : ℕ) :
    residuePhase ((k*a : ℕ) : ZMod c) = Ramanujan.E ((a : ℝ)*k/c) := by
  have hc : (c : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne c
  have h := Nat.mod_add_div (k*a) c
  have h' : ((Nat.mod (k*a) c : ℕ) : ℝ) + c * (Nat.div (k*a) c : ℕ) = (k : ℝ)*a := by
    exact_mod_cast h
  have hh : (a : ℝ)*k/c = ((Nat.mod (k*a) c : ℕ) : ℝ)/c + (Nat.div (k*a) c : ℕ) := by
    field_simp; nlinarith
  rw [hh,Ramanujan.E_add_nat]
  unfold residuePhase
  rw [ZMod.val_natCast]
  rfl

theorem zero_frequency_eq {c : ℕ} [NeZero c] (k : ℕ) :
    kloosterman (residuePhase (c := c)) k 0 = Ramanujan.cR c k := by
  classical
  unfold kloosterman Ramanujan.cR
  rw [← Finset.sum_attach ((Finset.range c).filter (fun a ↦ a.Coprime c)) (fun a ↦ Ramanujan.E ((a:ℝ)*k/c))]
  change (∑ x : (ZMod c)ˣ, _) = ∑ y : ↥((Finset.range c).filter (fun a ↦ a.Coprime c)), _
  let e : (ZMod c)ˣ ≃ ↥((Finset.range c).filter (fun a ↦ a.Coprime c)) :=
    { toFun := fun x ↦ ⟨(x : ZMod c).val, Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (ZMod.val_lt _), ZMod.val_coe_unit_coprime x⟩⟩
      invFun := fun y ↦ ZMod.unitOfCoprime y.val (Finset.mem_filter.mp y.property).2
      left_inv := fun x ↦ Units.ext (by simp)
      right_inv := fun y ↦ Subtype.ext (by simp [ZMod.val_natCast_of_lt (Finset.mem_range.mp
        (Finset.mem_filter.mp y.property).1)]) }
  apply Fintype.sum_equiv e
  intro x
  change residuePhase (_ + _) = Ramanujan.E (((x : ZMod c).val : ℝ)*k/c)
  simpa using residuePhase_mul_nat (c := c) (x : ZMod c).val k

/-- Bridges `Ramanujan.cR c k` (coprime sum over `[0, c - 1]`) to
`GoldbachCircleToolkit.ramanujanSum c (k : ℤ)` (sum over `(ZMod c)ˣ` in
`CongruenceVarianceCircleKit`). -/
theorem cR_eq_ramanujanSum (c : ℕ) [NeZero c] (k : ℕ) :
    Ramanujan.cR c k = GoldbachCircleToolkit.ramanujanSum c (k : ℤ) := by
  rw [← zero_frequency_eq]
  unfold kloosterman GoldbachCircleToolkit.ramanujanSum GoldbachCircleToolkit.modPhase
  refine Finset.sum_congr rfl fun x _ => ?_
  have h0 : residuePhase ((k : ZMod c) * (x : ZMod c) + 0 * (↑(x⁻¹) : ZMod c)) =
      Ramanujan.E (((x : ZMod c).val : ℝ) * (k : ℝ) / (c : ℝ)) := by
    simpa using residuePhase_mul_nat (c := c) (x : ZMod c).val k
  rw [h0, fourier_coe_apply]
  unfold Ramanujan.E
  congr 1
  push_cast
  ring

/-- The zero-frequency Kloosterman sum agrees with `GoldbachCircleToolkit.ramanujanSum`. -/
theorem zero_frequency_eq_ramanujanSum {c : ℕ} [NeZero c] (k : ℕ) :
    kloosterman (residuePhase (c := c)) k 0 = GoldbachCircleToolkit.ramanujanSum c (k : ℤ) :=
  (zero_frequency_eq k).trans (cR_eq_ramanujanSum c k)

theorem ramanujan_zero_frequency_bound {c : ℕ} [NeZero c] (k : ℕ) :
    ‖kloosterman (residuePhase (c := c)) k 0‖ ≤ (Nat.gcd c k : ℝ) := by
  rw [zero_frequency_eq]
  by_cases h : 2 ≤ c
  · exact Ramanujan.norm_cR_le_gcd _ _ h
  · have hn := NeZero.ne c
    have hc : c=1 := by omega
    subst c
    simp [Ramanujan.cR,Finset.range_one,Ramanujan.E]

open Matrix CongruenceSubgroup
open scoped MatrixGroups

def levelSlope {q : ℕ} (x : Gamma0 q) : ℤ := x.val 1 0 / (q : ℤ)
theorem levelSlope_spec {q : ℕ} (x : Gamma0 q) : (q:ℤ)*levelSlope x = x.val 1 0 := by
  rw [mul_comm]
  exact Int.ediv_mul_cancel ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp x.property)
/-- The finite coordinate is the scaled lower-left entry divided by the upper-left entry. The other chart value represents infinity. -/
def levelChart {q : ℕ} (p : ℕ) [Fact p.Prime] (x : Gamma0 q) : Option (ZMod p) :=
  if (x.val 0 0 : ZMod p) = 0 then none else some ((levelSlope x : ZMod p)/(x.val 0 0 : ZMod p))
theorem level_left_nonzero {p q : ℕ} [Fact p.Prime] (x : Gamma0 q)
    (h : (x.val 0 0 : ZMod p) = 0) : (q : ZMod p)*(levelSlope x : ZMod p) ≠ 0 := by
  have H : (x.val.val.det : ZMod p) = 1 := by simp [x.val.property]
  rw [Matrix.det_fin_two] at H
  simp only [Int.cast_sub,Int.cast_mul,h,zero_mul,← levelSlope_spec x,Int.cast_mul] at H
  push_cast at H
  intro bad
  rw [bad,mul_zero,sub_zero] at H
  exact zero_ne_one H
theorem level_chart_eq {p q : ℕ} [Fact p.Prime] (x y : Gamma0 q) :
    levelChart p x = levelChart p y ↔
    (x.val 0 0 : ZMod p)*(levelSlope y : ZMod p) - (levelSlope x : ZMod p)*(y.val 0 0 : ZMod p) = 0 := by
  unfold levelChart
  by_cases hx : (x.val 0 0 : ZMod p) = 0 <;> by_cases hy : (y.val 0 0 : ZMod p) = 0
  · simp [hx,hy]
  · have hn : (levelSlope x : ZMod p) ≠ 0 := right_ne_zero_of_mul (level_left_nonzero x hx)
    simp [hx,hy,hn]
  · have hn : (levelSlope y : ZMod p) ≠ 0 := right_ne_zero_of_mul (level_left_nonzero y hy)
    simp [hx,hy,hn]
  · simp only [hx,hy,ite_false,Option.some.injEq,div_eq_div_iff hx hy,sub_eq_zero]
    constructor <;> intro h <;> linear_combination -h
theorem level_lower_difference {q : ℕ} (x y : Gamma0 q) :
    (x.val⁻¹*y.val) 1 0 = (q:ℤ)*(x.val 0 0 * levelSlope y-levelSlope x * y.val 0 0) := by
  rw [Matrix.SpecialLinearGroup.coe_mul, (Matrix.two_mul_expl _ _).2.2.1,
      Matrix.SpecialLinearGroup.SL2_inv_expl]
  change -x.val 1 0 * y.val 0 0 + x.val 0 0 * y.val 1 0 = _
  rw [← levelSlope_spec x,← levelSlope_spec y]
  ring
theorem level_coset_chart {p q : ℕ} [Fact p.Prime] (hq : 0 < q) (x y : Gamma0 q) :
    x⁻¹*y ∈ (Gamma0 (q*p)).subgroupOf (Gamma0 q) ↔ levelChart p x = levelChart p y := by
  change ((↑((x.val⁻¹*y.val) 1 0) : ZMod (q*p)) = 0) ↔ _
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd,level_lower_difference,Nat.cast_mul,
    mul_dvd_mul_iff_left (by exact_mod_cast hq.ne' : (q:ℤ) ≠ 0),level_chart_eq]
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  simp
def chartFiniteLift (q : ℕ) (j : ℤ) : Gamma0 q :=
  ⟨⟨!![1,0;(q:ℤ)*j,1],by rw [Matrix.det_fin_two]; change (1:ℤ)*1-0*((q:ℤ)*j)=1; ring⟩,by change (↑((q:ℤ)*j):ZMod q)=0; simp⟩
theorem chart_finite_map {p q : ℕ} [Fact p.Prime] (hq : 0 < q) (j : ZMod p) :
    levelChart p (chartFiniteLift q j.val) = some j := by
  have hq' : (q:ℤ) ≠ 0 := by exact_mod_cast hq.ne'
  simp [levelChart,chartFiniteLift,levelSlope,Int.mul_ediv_cancel_left _ hq']
def chartQuot {p q : ℕ} [Fact p.Prime] (hq : 0 < q) :
    (Gamma0 q ⧸ (Gamma0 (q*p)).subgroupOf (Gamma0 q)) → Option (ZMod p) :=
  Quotient.lift (levelChart p) (fun x y h ↦ (level_coset_chart hq x y).mp ((QuotientGroup.leftRel_apply).mp h))
theorem chartQuot_injective {p q : ℕ} [Fact p.Prime] (hq : 0 < q) :
    Function.Injective (chartQuot (p:=p) hq) := by
  intro a b
  induction a using Quotient.inductionOn with | _ x =>
  induction b using Quotient.inductionOn with | _ y =>
  intro h
  exact (QuotientGroup.eq).mpr ((level_coset_chart hq x y).mpr h)
theorem chart_infinite_lift {p q : ℕ} [Fact p.Prime] (hn : ¬p ∣ q) :
    ∃ x : Gamma0 q, levelChart p x = none := by
  have hp := (Fact.out : Nat.Prime p)
  obtain ⟨a,b,h⟩ := Nat.isCoprime_iff_coprime.mpr (hp.coprime_iff_not_dvd.mpr hn)
  let mat : SL(2,ℤ) := ⟨!![(p:ℤ),-b;(q:ℤ),a], by
    rw [Matrix.det_fin_two]
    change (p:ℤ)*a - -b*(q:ℤ) = 1
    linarith only [h, mul_comm a (p:ℤ)]⟩
  let x : Gamma0 q := ⟨mat,by change (↑(q:ℤ) : ZMod q) = 0; simp⟩
  refine ⟨x,?_⟩
  have hzero : (x.val 0 0 : ZMod p) = 0 := by change (↑(p:ℤ) : ZMod p) = 0; simp
  simp [levelChart,hzero]

/-- The extra coset occurs precisely when the prime is new to the level. -/
theorem level_prime_step {p q : ℕ} [Fact p.Prime] (hq : 0 < q) :
    (Gamma0 (q*p)).relIndex (Gamma0 q) = if p ∣ q then p else p+1 := by
  classical
  let Q := Gamma0 q ⧸ (Gamma0 (q*p)).subgroupOf (Gamma0 q)
  change Nat.card Q = _
  let f : Q → Option (ZMod p) := chartQuot hq
  let g : ZMod p → Q := fun j ↦ QuotientGroup.mk (chartFiniteLift q j.val)
  have hfg (j : ZMod p) : f (g j) = some j := chart_finite_map hq j
  have hf : Function.Injective f := chartQuot_injective hq
  by_cases hd : p ∣ q
  · rw [ite_eq_left hd]
    have hg : Function.Bijective g := by
      constructor
      · intro i j hij
        exact Option.some.inj ((hfg i).symm.trans ((congrArg f hij).trans (hfg j)))
      · intro a
        induction a using Quotient.inductionOn with | _ x =>
        have hz : (x.val 0 0 : ZMod p) ≠ 0 := by
          intro bad
          have hqz : (q : ZMod p)=0 := (ZMod.natCast_eq_zero_iff ..).mpr hd
          exact level_left_nonzero x bad (by rw [hqz,zero_mul])
        refine ⟨(levelSlope x : ZMod p)/(x.val 0 0 : ZMod p),hf ?_⟩
        rw [hfg]
        change _ = levelChart p x
        simp [levelChart,hz]
    simpa [Nat.card_eq_fintype_card] using (Nat.card_congr (Equiv.ofBijective g hg)).symm
  · rw [ite_eq_right hd]
    have hsur : Function.Surjective f := by
      intro j
      cases j with
      | none =>
        obtain ⟨x,hx⟩ := chart_infinite_lift hd
        exact ⟨QuotientGroup.mk x,hx⟩
      | some j => exact ⟨g j,hfg j⟩
    simpa [Nat.card_eq_fintype_card] using Nat.card_congr (Equiv.ofBijective f ⟨hf,hsur⟩)

theorem level_antitone {q z : ℕ} (h : q ∣ z) : Gamma0 z ≤ Gamma0 q := by
  intro x hx
  rw [Gamma0_mem,ZMod.intCast_zmod_eq_zero_iff_dvd] at hx ⊢
  exact dvd_trans (by exact_mod_cast h) hx

def gamma0Index (q z : ℕ) : ℝ :=
  ((z : ℝ)/q) * ∏ p ∈ z.primeFactors.filter (fun p ↦ ¬p ∣ q), (1+(p : ℝ)⁻¹)

theorem gamma0Index_self {q : ℕ} (hq : 0 < q) : gamma0Index q q = 1 := by
  have hs : q.primeFactors.filter (fun p ↦ ¬p ∣ q) = ∅ := by
    ext p; simp only [Finset.mem_filter,Finset.notMem_empty,iff_false]
    exact fun ⟨h,h'⟩ ↦ h' (Nat.dvd_of_mem_primeFactors h)
  simp [gamma0Index,hs,show (q:ℝ) ≠ 0 by exact_mod_cast hq.ne']

theorem gamma0Index_prime_step {p q z : ℕ} (hp : Nat.Prime p) (hz : 0 < z)
    (h : q ∣ z) : gamma0Index q (z*p) = gamma0Index q z * (if p ∣ z then (p:ℝ) else p+1) := by
  classical
  unfold gamma0Index
  rw [Nat.primeFactors_mul hz.ne' hp.ne_zero,hp.primeFactors,Finset.union_singleton,Nat.cast_mul]
  by_cases hz' : p ∣ z
  · have hm := Nat.mem_primeFactors.mpr ⟨hp,hz',hz.ne'⟩
    rw [Finset.insert_eq_of_mem hm,ite_eq_left hz']; ring
  · have hq' : ¬p ∣ q := fun hh ↦ hz' (dvd_trans hh h)
    have hm : p ∉ z.primeFactors := fun hh ↦ hz' (Nat.dvd_of_mem_primeFactors hh)
    rw [Finset.filter_insert,ite_eq_left hq',Finset.prod_insert (by simp [hm]),ite_eq_right hz']
    have hp' : (p:ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
    field_simp

/-- Index of the smaller congruence subgroup inside the larger one, for arbitrary positive divisible levels. -/
theorem gamma0_relIndex_exact {q z : ℕ} (hq : 0 < q) (hz : 0 < z) (h : q ∣ z) :
    ((Gamma0 z).relIndex (Gamma0 q) : ℝ) = gamma0Index q z := by
  obtain ⟨k,rfl⟩ := h
  have goal (k : ℕ) : 0 < q*k →
      ((Gamma0 (q*k)).relIndex (Gamma0 q) : ℝ) = gamma0Index q (q*k) := by
    induction k using induction_on_primes with
    | zero => simp
    | one => simp [Subgroup.relIndex_self,gamma0Index_self hq]
    | prime_mul p k hp ih =>
      intro hpos
      have hk : 0 < q*k := by
        apply Nat.mul_pos hq
        by_contra! bad
        have hzero : k = 0 := by omega
        simp [hzero] at hpos
      have hd : q ∣ q*k := dvd_mul_right .. 
      let _ : Fact p.Prime := ⟨hp⟩
      rw [show q*(p*k)=(q*k)*p by ring]
      rw [← Subgroup.relIndex_mul_relIndex _ (Gamma0 (q*k)) _ (level_antitone (dvd_mul_right ..)) (level_antitone hd),
        Nat.cast_mul,level_prime_step hk,ih hk,gamma0Index_prime_step hp hk hd]
      split_ifs <;> push_cast <;> ring
  exact goal k hz


theorem gamma0Index_ge (q z : ℕ) : (z : ℝ)/q ≤ gamma0Index q z := by
  unfold gamma0Index
  apply le_mul_of_one_le_right (by positivity)
  apply Finset.one_le_prod₀
  intro p _; exact le_add_of_nonneg_right (by positivity)

theorem oldform_index_weight {q z : ℕ} (hq : 0 < q) (hz : 0 < z) (g : ℕ) :
    (gamma0Index q z)⁻¹ * g ≤ (q : ℝ)*g/z := by
  have hpos : (0:ℝ) < (z:ℝ)/q := by positivity
  have hh := inv_anti₀ hpos (gamma0Index_ge q z)
  calc _ ≤ ((z:ℝ)/q)⁻¹*g := mul_le_mul_of_nonneg_right hh (by positivity)
       _ = _ := by rw [inv_div]; ring

theorem oldform_length_cancel {g : ℕ} (hg : 0 < g) (M I : ℝ) :
    (I⁻¹*g)*(M/g) = I⁻¹*M := by
  have h : (g:ℝ) ≠ 0 := by positivity
  field_simp

theorem gamma0_oldform_normalization {q z g : ℕ} (hq : 0 < q) (hz : 0 < z)
    (hlevel : q ∣ z) (hg : 0 < g) {M : ℝ} (hM : 0 ≤ M) :
    (((Gamma0 z).relIndex (Gamma0 q) : ℝ)⁻¹*g)*(M/g) ≤ (q:ℝ)*M/z := by
  rw [gamma0_relIndex_exact hq hz hlevel]
  have hi := oldform_index_weight hq hz 1
  simp only [Nat.cast_one,mul_one] at hi
  rw [oldform_length_cancel hg]
  exact (mul_le_mul_of_nonneg_right hi hM).trans_eq (by ring)


def spectralTest (K t : ℝ) := (t^2+1/4)*Real.exp (-((t/K)^2))/K^2

theorem spectralTest_nonneg (K t : ℝ) : 0 ≤ spectralTest K t := by unfold spectralTest; positivity

theorem spectralTest_lower {K t : ℝ} (hK : 0 < K) (ht : |t| ≤ K) :
    Real.exp (-1)/(4*K^2) ≤ spectralTest K t := by
  have hab := abs_le.mp ht
  have hs : t^2 ≤ K^2 := by nlinarith [mul_nonneg (by linarith : 0 ≤ K-t) (by linarith : 0 ≤ K+t)]
  have hq : (t/K)^2 ≤ 1 := by rw [div_pow,div_le_one (by positivity)]; exact hs
  have he := Real.exp_le_exp.mpr (neg_le_neg hq)
  unfold spectralTest
  have hpos := Real.exp_pos (-((t/K)^2))
  rw [div_pow] at he hpos
  field_simp
  nlinarith [mul_nonneg (sq_nonneg t) hpos.le]

theorem exceptional_test_lower {ν : ℝ} (hl : -(1/4) ≤ ν) (hr : ν ≤ 1/4) :
    (1/4-ν^2)*Real.exp (ν^2) ≥ 3/16 := by
  have hs : ν^2 ≤ 1/16 := by nlinarith [mul_nonneg (by linarith : 0 ≤ 1/4-ν) (by linarith : 0 ≤ 1/4+ν)]
  have he : 1 ≤ Real.exp (ν^2) := Real.one_le_exp (by positivity)
  nlinarith [mul_nonneg (by linarith : 0 ≤ 1/4-ν^2) (sub_nonneg.mpr he)]

theorem exceptional_cos_lower {ν : ℝ} (hl : -(1/4) ≤ ν) (hr : ν ≤ 1/4) :
    Real.sqrt 2 / 2 ≤ Real.cos (Real.pi*ν) ∧ 0 < Real.sqrt 2 / 2 := by
  refine ⟨?_,by positivity⟩
  rw [← Real.cos_pi_div_four, ← Real.cos_abs (Real.pi*ν), abs_mul, abs_of_pos Real.pi_pos]
  apply Real.cos_le_cos_of_nonneg_of_le_pi
  · positivity
  · linarith [Real.pi_pos]
  · have h := abs_le.mpr (show -(1/4) ≤ ν ∧ ν ≤ 1/4 from ⟨hl,hr⟩)
    nlinarith [mul_le_mul_of_nonneg_left h Real.pi_pos.le]

theorem spectralTest_band {K t : ℝ} (hK : 0 < K) (hl : K/2 ≤ |t|) (hu : |t| ≤ K) :
    Real.exp (-1)/4 ≤ spectralTest K t := by
  have hs := abs_le.mp hu
  have h₁ : t^2 ≤ K^2 := by nlinarith [mul_nonneg (by linarith : 0 ≤ K-t) (by linarith : 0 ≤ K+t)]
  have h₂ : K^2/4 ≤ t^2 := by
    rcases le_total 0 t with h|h
    · rw [abs_of_nonneg h] at hl
      nlinarith [mul_nonneg (by linarith : 0 ≤ t-K/2) (by linarith : 0 ≤ t+K/2)]
    · rw [abs_of_nonpos h] at hl
      nlinarith [mul_nonneg (by linarith : 0 ≤ -t-K/2) (by linarith : 0 ≤ -t+K/2)]
  have hq : (t/K)^2 ≤ 1 := by rw [div_pow,div_le_one (by positivity)]; exact h₁
  have he := Real.exp_le_exp.mpr (neg_le_neg hq)
  unfold spectralTest
  apply (le_div_iff₀ (by positivity)).mpr
  nlinarith [mul_le_mul h₂ he (Real.exp_pos _).le (sq_nonneg t),Real.exp_pos (-((t/K)^2))]

theorem spectralTest_at_zero (K : ℝ) : spectralTest K 0 = 1/(4*K^2) := by
  simp [spectralTest]; ring

theorem spectralTest_unit_lower {t : ℝ} (ht : |t| ≤ 1) :
    Real.exp (-1)/4 ≤ spectralTest 1 t := by
  simpa using spectralTest_lower (by norm_num : (0:ℝ)<1) ht

theorem spectralTest_no_absolute_lower {c : ℝ} (hc : 0 < c) :
    ∃ K : ℝ, 1 ≤ K ∧ spectralTest K 0 < c := by
  let K : ℝ := 1+1/c
  have hx : 0 < 1/c := by positivity
  have hK : 1 ≤ K := by dsimp [K]; linarith
  have hprod : c*K= c+1 := by dsimp [K]; field_simp
  refine ⟨K,hK,?_⟩
  rw [spectralTest_at_zero,div_lt_iff₀ (by positivity : (0:ℝ) < 4*K^2)]
  have hh := mul_le_mul_of_nonneg_left hK (mul_nonneg hc.le (show 0 ≤ K by linarith))
  nlinarith only [hh,hprod,hc]

def firstFactors (L : ℕ) : Finset ℕ := Finset.Ioc 0 L

theorem sum_multiples {V : Type*} [AddCommMonoid V] {d : ℕ} (hd : 0 < d)
    (L : ℕ) (f : ℕ → V) :
    ∑ n ∈ firstFactors (L/d), f (d*n) =
      ∑ m ∈ (firstFactors L).filter (d ∣ ·), f m := by
  classical
  apply Finset.sum_bij (fun n _ ↦ d*n)
  · intro n hn; obtain ⟨hn₁,hn₂⟩ := Finset.mem_Ioc.mp hn
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨Nat.mul_pos hd hn₁,
      by simpa [mul_comm] using (Nat.le_div_iff_mul_le hd).mp hn₂⟩,dvd_mul_right _ _⟩
  · intro n _ m _ he; exact Nat.eq_of_mul_eq_mul_left hd he
  · intro m hm; obtain ⟨hm,hdiv⟩ := Finset.mem_filter.mp hm
    obtain ⟨hm₁,hm₂⟩ := Finset.mem_Ioc.mp hm
    refine ⟨m/d,Finset.mem_Ioc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hm₁ hdiv) hd,
      Nat.div_le_div_right hm₂⟩,Nat.mul_div_cancel' hdiv⟩
  · intros; rfl

theorem sum_gcd_switch {V : Type*} [AddCommMonoid V] (L q : ℕ) (F : ℕ → ℕ → ℕ → V) :
    (∑ i ∈ firstFactors L, ∑ j ∈ firstFactors L,
      ∑ d ∈ (i.gcd j).divisors.filter (fun d ↦ d.Coprime q), F d i j) =
    ∑ d ∈ (firstFactors L).filter (fun d ↦ d.Coprime q),
      ∑ i ∈ firstFactors (L/d), ∑ j ∈ firstFactors (L/d), F d (d*i) (d*j) := by
  classical
  have hset (i j : ℕ) (hi : i ∈ firstFactors L) (hj : j ∈ firstFactors L) :
      (i.gcd j).divisors.filter (fun d ↦ d.Coprime q) =
      ((firstFactors L).filter (fun d ↦ d.Coprime q)).filter (fun d ↦ d ∣ i ∧ d ∣ j) := by
    obtain ⟨hi₁,hi₂⟩ := Finset.mem_Ioc.mp hi
    ext d
    simp only [Finset.mem_filter,Nat.mem_divisors,firstFactors,Finset.mem_Ioc,Nat.dvd_gcd_iff]
    have hg := Nat.gcd_pos_of_pos_left j hi₁
    constructor
    · rintro ⟨⟨⟨h₁,h₂⟩,_⟩,h₃⟩
      exact ⟨⟨⟨Nat.pos_of_dvd_of_pos h₁ hi₁,(Nat.le_of_dvd hi₁ h₁).trans hi₂⟩,h₃⟩,h₁,h₂⟩
    · rintro ⟨⟨_,h₃⟩,h₁,h₂⟩; exact ⟨⟨⟨h₁,h₂⟩,hg.ne'⟩,h₃⟩
  calc
    _ = ∑ i ∈ firstFactors L, ∑ j ∈ firstFactors L,
        ∑ d ∈ (firstFactors L).filter (fun d ↦ d.Coprime q),
          if d∣i ∧ d∣j then F d i j else 0 := by
      apply Finset.sum_congr rfl; intro i hi; apply Finset.sum_congr rfl; intro j hj
      rw [hset i j hi hj,Finset.sum_filter]
    _ = ∑ d ∈ (firstFactors L).filter (fun d ↦ d.Coprime q),
        ∑ i ∈ firstFactors L, ∑ j ∈ firstFactors L,
          if d∣i ∧ d∣j then F d i j else 0 := by
      simp_rw [Finset.sum_comm (s := firstFactors L) (t := (firstFactors L).filter (fun d ↦ d.Coprime q))]
    _ = _ := by
      apply Finset.sum_congr rfl; intro d hd
      have hd₁ : 0 < d := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hd).1).1
      have hinner (i : ℕ) := sum_multiples hd₁ L (fun j ↦ F d i j)
      simp_rw [hinner]
      rw [sum_multiples hd₁ L (fun i ↦ ∑ j ∈ (firstFactors L).filter (d ∣ ·), F d i j)]
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl; intro i _
      by_cases hh : d ∣ i <;> simp [hh,Finset.sum_filter]

theorem hecke_square_convolution (q L : ℕ) (lam w : ℕ → ℂ)
    (hecke : ∀ m n : ℕ, 0 < m → 0 < n → lam m * lam n =
      ∑ d ∈ (m.gcd n).divisors.filter (fun d ↦ d.Coprime q), lam (m*n/d^2)) :
    (∑ m ∈ firstFactors L, w m*lam m)^2 =
      ∑ d ∈ (firstFactors L).filter (fun d ↦ d.Coprime q),
        ∑ i ∈ firstFactors (L/d), ∑ j ∈ firstFactors (L/d),
          w (d*i)*w (d*j)*lam (i*j) := by
  classical
  rw [pow_two,Finset.sum_mul_sum]
  calc
    _ = ∑ i ∈ firstFactors L, ∑ j ∈ firstFactors L,
        ∑ d ∈ (i.gcd j).divisors.filter (fun d ↦ d.Coprime q),
          w i*w j*lam (i*j/d^2) := by
      apply Finset.sum_congr rfl; intro i hi; apply Finset.sum_congr rfl; intro j hj
      rw [← Finset.mul_sum, ← hecke i j (Finset.mem_Ioc.mp hi).1 (Finset.mem_Ioc.mp hj).1]
      ring
    _ = _ := by
      rw [sum_gcd_switch L q (fun d i j ↦ w i*w j*lam (i*j/d^2))]
      apply Finset.sum_congr rfl; intro d hd
      have hh : 0 < d := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hd).1).1
      have hp (i j : ℕ) : d*i*(d*j)/d^2 = i*j := by
        rw [show d*i*(d*j) = d^2*(i*j) by ring,Nat.mul_div_cancel_left _ (pow_pos hh 2)]
      simp_rw [hp]

def divisorConvolution (a b : ℕ → ℂ) (n : ℕ) : ℂ :=
  ∑ i ∈ n.divisors, a i * b (n/i)

theorem divisor_convolution_l2 (a b : ℕ → ℂ) (band : Finset ℕ)
    (ha : ∀ i, ‖a i‖ ≤ 1) (hb : ∀ j, ‖b j‖ ≤ 1) :
    ∑ n ∈ band, ‖divisorConvolution a b n‖^2 ≤ ∑ n ∈ band, (n.divisors.card:ℝ)^2 := by
  apply Finset.sum_le_sum; intro n _
  apply pow_le_pow_left₀ (norm_nonneg _) _ 2
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _i ∈ n.divisors, (1:ℝ) := by
      apply Finset.sum_le_sum; intro i _
      rw [norm_mul]
      simpa using mul_le_mul (ha i) (hb (n/i)) (norm_nonneg _) zero_le_one
    _ = _ := by simp


/-- Coefficient at the product index after summing over all allowed common divisors. -/
def heckeCoefficient (q L n : ℕ) (w : ℕ → ℂ) : ℂ :=
  ∑ i ∈ n.divisors, ∑ d ∈ (firstFactors (L / max i (n/i))).filter (fun d ↦ d.Coprime q),
    w (d*i)*w (d*(n/i))
theorem hecke_coefficient_bound (q L n : ℕ) (hn : 0 < n) (w : ℕ → ℂ)
    (hw : ∀ m, ‖w m‖ ≤ 1) :
    ‖heckeCoefficient q L n w‖ ≤ n.divisors.card * ((L:ℝ)/Real.sqrt n) := by
  unfold heckeCoefficient
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ i ∈ n.divisors, (L:ℝ)/Real.sqrt n := by
      apply Finset.sum_le_sum; intro i hi
      let k := max i (n/i)
      have hid := (Nat.mem_divisors.mp hi).1
      have hprod : i*(n/i) = n := Nat.mul_div_cancel' hid
      have hk : n ≤ k^2 := by
        rw [← hprod,pow_two]
        exact mul_le_mul' (le_max_left ..) (le_max_right ..)
      have hroot : Real.sqrt n ≤ (k:ℝ) := by
        apply (Real.sqrt_le_iff).mpr
        exact ⟨by positivity,by exact_mod_cast hk⟩
      have hcard : ((firstFactors (L/k)).filter (fun d ↦ d.Coprime q)).card ≤ L/k := by
        apply (Finset.card_le_card (Finset.filter_subset ..)).trans
        simp [firstFactors]
      apply (norm_sum_le _ _).trans
      calc
        _ ≤ ∑ _d ∈ (firstFactors (L/k)).filter (fun d ↦ d.Coprime q), (1:ℝ) := by
          apply Finset.sum_le_sum; intro d hd
          rw [norm_mul]
          simpa using mul_le_mul (hw (d*i)) (hw (d*(n/i))) (norm_nonneg _) zero_le_one
        _ ≤ (L/k : ℕ) := by simpa using (show (((firstFactors (L/k)).filter (fun d ↦ d.Coprime q)).card : ℝ) ≤ (L/k : ℕ) by exact_mod_cast hcard)
        _ ≤ _ := by
          apply (le_div_iff₀ (Real.sqrt_pos.mpr (by exact_mod_cast hn))).mpr
          apply (mul_le_mul_of_nonneg_left hroot (Nat.cast_nonneg _)).trans
          exact_mod_cast Nat.div_mul_le_self L k
    _ = _ := by simp
theorem hecke_coefficient_l2 (q L : ℕ) (band : Finset ℕ) (hband : ∀ n ∈ band, 0 < n)
    (w : ℕ → ℂ) (hw : ∀ m, ‖w m‖ ≤ 1) :
    ∑ n ∈ band, ‖heckeCoefficient q L n w‖^2 ≤
      (L:ℝ)^2 * ∑ n ∈ band, (n.divisors.card:ℝ)^2/n := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum; intro n hn
  apply (pow_le_pow_left₀ (norm_nonneg _) (hecke_coefficient_bound q L n (hband n hn) w hw) 2).trans
  rw [mul_pow,div_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
  apply le_of_eq; ring
theorem hecke_coefficient_reindex (q L : ℕ) (w lam : ℕ → ℂ) :
    (∑ d ∈ (firstFactors L).filter (fun d ↦ d.Coprime q),
      ∑ i ∈ firstFactors (L/d), ∑ j ∈ firstFactors (L/d), w (d*i)*w (d*j)*lam (i*j)) =
    ∑ n ∈ firstFactors (L^2), heckeCoefficient q L n w * lam n := by
  classical
  unfold heckeCoefficient
  simp_rw [Finset.sum_mul]
  simp_rw [Finset.sum_sigma' (firstFactors (L/_))]
  simp_rw [Finset.sum_sigma' (Nat.divisors _)]
  rw [Finset.sum_sigma',Finset.sum_sigma']
  refine Finset.sum_bij' (fun x _ ↦ ⟨x.2.1*x.2.2,⟨x.2.1,x.1⟩⟩)
    (fun y _ ↦ ⟨y.2.2,⟨y.2.1,y.1/y.2.1⟩⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨d,i,j⟩ hx
    simp only [Finset.mem_sigma,Finset.mem_filter,firstFactors,Finset.mem_Ioc] at hx ⊢
    obtain ⟨⟨⟨hd,hdL⟩,hcop⟩,⟨hi,hiL⟩,hj,hjL⟩ := hx
    have hmax : 0 < max i j := hi.trans_le (le_max_left ..)
    have hdiv := Nat.mul_div_cancel_left j hi
    have hij : i*j ≤ L^2 := by
      rw [pow_two]; exact Nat.mul_le_mul (hiL.trans (Nat.div_le_self ..)) (hjL.trans (Nat.div_le_self ..))
    refine ⟨⟨Nat.mul_pos hi hj,hij⟩,Nat.mem_divisors.mpr ⟨dvd_mul_right ..,(Nat.mul_pos hi hj).ne'⟩,⟨hd,?_⟩,hcop⟩
    rw [hdiv,Nat.le_div_iff_mul_le hmax,mul_comm]
    exact (Nat.le_div_iff_mul_le hd).mp (max_le hiL hjL)
  · rintro ⟨n,i,d⟩ hy
    simp only [Finset.mem_sigma,Finset.mem_filter,firstFactors,Finset.mem_Ioc] at hy ⊢
    obtain ⟨⟨hn,hnL⟩,hi,⟨hd,hdL⟩,hc⟩ := hy
    have hdiv := (Nat.mem_divisors.mp hi).1
    have hip := Nat.pos_of_mem_divisors hi
    have hj := Nat.div_pos (Nat.le_of_dvd hn hdiv) hip
    have hmax : 0 < max i (n/i) := hip.trans_le (le_max_left ..)
    have hm : max i (n/i) ≤ L/d := by
      rw [Nat.le_div_iff_mul_le hd,mul_comm]; exact (Nat.le_div_iff_mul_le hmax).mp hdL
    exact ⟨⟨⟨hd,hdL.trans (Nat.div_le_self ..)⟩,hc⟩,⟨hip,(le_max_left ..).trans hm⟩,hj,(le_max_right ..).trans hm⟩
  · rintro ⟨d,i,j⟩ hx
    have hi : 0 < i := (Finset.mem_Ioc.mp (Finset.mem_sigma.mp (Finset.mem_sigma.mp hx).2).1).1
    simp [Nat.mul_div_cancel_left j hi]
  · rintro ⟨n,i,d⟩ hy
    have hi := (Nat.mem_divisors.mp (Finset.mem_sigma.mp (Finset.mem_sigma.mp hy).2).1).1
    simp [Nat.mul_div_cancel' hi]
  · rintro ⟨d,i,j⟩ hx
    have hi : 0 < i := (Finset.mem_Ioc.mp (Finset.mem_sigma.mp (Finset.mem_sigma.mp hx).2).1).1
    simp [Nat.mul_div_cancel_left j hi]


theorem hecke_square_by_index (q L : ℕ) (lam w : ℕ → ℂ)
    (hecke : ∀ m n : ℕ, 0 < m → 0 < n → lam m * lam n =
      ∑ d ∈ (m.gcd n).divisors.filter (fun d ↦ d.Coprime q), lam (m*n/d^2)) :
    (∑ m ∈ firstFactors L, w m*lam m)^2 =
      ∑ n ∈ firstFactors (L^2), heckeCoefficient q L n w * lam n :=
  (hecke_square_convolution q L lam w hecke).trans (hecke_coefficient_reindex q L w lam)


theorem watt_weighted_cauchy (L : ℕ) (S : ℕ → ℂ) :
    ‖∑ k ∈ firstFactors L, S k‖^2 ≤
      (∑ k ∈ firstFactors L, (k:ℝ)⁻¹) * ∑ k ∈ firstFactors L, (k:ℝ)*‖S k‖^2 := by
  let T := firstFactors L
  let a := fun k : ℕ ↦ (Real.sqrt k)⁻¹
  let b := fun k : ℕ ↦ Real.sqrt k*‖S k‖
  have he : (∑ k ∈ T, ‖S k‖) = ∑ k ∈ T, a k*b k := by
    apply Finset.sum_congr rfl; intro k hk
    have hp : 0 < k := (Finset.mem_Ioc.mp hk).1
    simp [a,b,show Real.sqrt k ≠ 0 by positivity]
  calc
    _ ≤ (∑ k ∈ T, ‖S k‖)^2 := by
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) _
    _ = _ := congrArg (·^2) he
    _ ≤ _ := Finset.sum_mul_sq_le_sq_mul_sq T a b
    _ = _ := by simp [a,b,T,mul_pow,inv_pow,Real.sq_sqrt]

/-- Abstract data for an arbitrary finite weighted family `(family, weight, eigen, amplitude)`
equipped with assumed second-moment bound `A₁` and fourth-moment bound `A₂`.
Nothing in this structure ties `eigen` or `amplitude` to the Kuznetsov trace formula,
Maass forms, or Hecke eigenvalues; those analytic inputs are supplied by the caller. -/
structure FourthMomentData (ι : Type*) where
  family : Finset ι
  weight : ι → ℝ
  eigen : ι → ℂ
  amplitude : ι → ℂ
  A₁ : ℝ
  A₂ : ℝ
  weight_nonneg : ∀ i ∈ family, 0 ≤ weight i
  second : ∑ i ∈ family, weight i * ‖eigen i‖^2 ≤ A₁
  fourth : ∑ i ∈ family, weight i * ‖amplitude i‖^4 ≤ A₂

/-- Abstract weighted Cauchy-Schwarz plus pointwise bound on an arbitrary `FourthMomentData`
family. This theorem formalizes only the finite-sum Cauchy-Schwarz assembly step and does
not prove or invoke the Kuznetsov trace formula or any automorphic moment estimate. -/
theorem kuznetsov_hecke_fourth_moment_assembly {ι : Type*} (F : FourthMomentData ι)
    {A f : ℝ} (hA : 0 ≤ A) (bound : ∀ i ∈ F.family, ‖F.eigen i‖ ≤ A^(f/2)) :
    ∑ i ∈ F.family, F.weight i * ‖F.eigen i‖^2 * ‖F.amplitude i‖^2 ≤
      A^(f/2)*Real.sqrt F.A₁*Real.sqrt F.A₂ := by
  let a := fun i ↦ Real.sqrt (F.weight i)*‖F.eigen i‖
  let b := fun i ↦ Real.sqrt (F.weight i)*‖F.amplitude i‖^2
  have h (i) (hi : i ∈ F.family) := Real.sq_sqrt (F.weight_nonneg i hi)
  have ha : (∑ i ∈ F.family, a i ^ 2) ≤ F.A₁ := by
    apply le_trans _ F.second; apply le_of_eq; apply Finset.sum_congr rfl; intro i hi
    simp [a,mul_pow,h i hi]
  have hb : (∑ i ∈ F.family, b i ^ 2) ≤ F.A₂ := by
    apply le_trans _ F.fourth; apply le_of_eq; apply Finset.sum_congr rfl; intro i hi
    simp only [b,mul_pow,h i hi]; ring
  by_cases hem : F.family.Nonempty
  · obtain ⟨j,hj⟩ := hem
    have hp := (norm_nonneg _).trans (bound j hj)
    calc
      _ ≤ ∑ i ∈ F.family, A^(f/2)*(a i*b i) := by
        apply Finset.sum_le_sum; intro i hi
        have hh := mul_le_mul_of_nonneg_right (bound i hi)
          (mul_nonneg (mul_nonneg (F.weight_nonneg i hi) (norm_nonneg (F.eigen i))) (sq_nonneg ‖F.amplitude i‖))
        have heq : a i*b i = F.weight i*‖F.eigen i‖*‖F.amplitude i‖^2 := by
          calc _ = (Real.sqrt (F.weight i))^2 * ‖F.eigen i‖ * ‖F.amplitude i‖^2 := by dsimp [a,b]; ring
               _ = _ := by rw [h i hi]
        rw [heq]; nlinarith
      _ = _ := (Finset.mul_sum ..).symm
      _ ≤ A^(f/2)*(Real.sqrt F.A₁*Real.sqrt F.A₂) := by
        apply mul_le_mul_of_nonneg_left _ hp
        exact (Real.sum_mul_le_sqrt_mul_sqrt _ a b).trans
          (mul_le_mul (Real.sqrt_le_sqrt ha) (Real.sqrt_le_sqrt hb) (by positivity) (by positivity))
      _ = _ := by ring
  · rw [Finset.not_nonempty_iff_eq_empty.mp hem,Finset.sum_empty]
    positivity

/-- Extends `FourthMomentData` with level parameters `q | z`, dilation `g | z / q`, and
assumed index value `gamma0Index q z`. Still purely abstract (no automorphic forms). -/
structure NormalizedOldMoment (ι : Type*) extends FourthMomentData ι where
  q : ℕ
  z : ℕ
  g : ℕ
  qpos : 0 < q
  zpos : 0 < z
  gpos : 0 < g
  level_dvd : q ∣ z
  dilate_dvd : g ∣ z/q
  indexValue : ℝ
  index_exact : indexValue = gamma0Index q z
  shift : ℝ
  exponent : ℝ
  shift_nonneg : 0 ≤ shift
  hecke_bound : ∀ i ∈ family, ‖eigen i‖ ≤ shift^(exponent/2)

/-- Combines the abstract Cauchy-Schwarz assembly `kuznetsov_hecke_fourth_moment_assembly`
with the index-weight inequality `(gamma0Index q z)⁻¹ ≤ q / z` and cancellation of `g`.
No automorphic oldform basis theory is formalized here. -/
theorem oldform_fourth_moment_assembly {ι : Type*} (F : NormalizedOldMoment ι)
    (M : ℝ) (hM : 0 ≤ M) :
    (F.indexValue⁻¹*F.g)*(M/F.g)*
      (∑ i ∈ F.family, F.weight i*‖F.eigen i‖^2*‖F.amplitude i‖^2) ≤
    ((F.q : ℝ)/F.z)*M*(F.shift^(F.exponent/2)*Real.sqrt F.A₁*Real.sqrt F.A₂) := by
  rw [oldform_length_cancel F.gpos, F.index_exact]
  have hi : (gamma0Index F.q F.z)⁻¹ ≤ (F.q : ℝ)/F.z := by
    simpa using oldform_index_weight F.qpos F.zpos 1
  have hh := kuznetsov_hecke_fourth_moment_assembly F.toFourthMomentData F.shift_nonneg F.hecke_bound
  apply mul_le_mul (mul_le_mul_of_nonneg_right hi hM) hh
  · exact Finset.sum_nonneg (fun i hi ↦ mul_nonneg
      (mul_nonneg (F.weight_nonneg i hi) (sq_nonneg _)) (sq_nonneg _))
  · positivity

/-- Elementary gcd square-root factor `√gcd(A, c)` appearing in divisor sums that remain
after applying Weil's Kloosterman bound (Weil's bound itself is not proved or used here). -/
def gcdRoot (A c : ℕ) : ℝ := Real.sqrt (A.gcd c)

/-- Elementary weighted gcd factor `√gcd(A, c) / c^(3/2)`. -/
def gcdDecay (A c : ℕ) : ℝ := gcdRoot A c / (c : ℝ)^(3/2 : ℝ)

/-- Elementary divisor-sum upper bound on `∑_{1 ≤ c ≤ K} √gcd(A, c)`, i.e. the gcd head sum
left over after applying Weil's bound to Kloosterman sums (Weil's bound itself is not used). -/
theorem weil_divisor_head_nat {A : ℕ} (hA : 0 < A) (K : ℕ) :
    ∑ c ∈ firstFactors K, gcdRoot A c ≤
      (K : ℝ) * ∑ d ∈ A.divisors, (Real.sqrt d)⁻¹ := by
  classical
  calc
    _ ≤ ∑ c ∈ firstFactors K, ∑ d ∈ A.divisors, if d ∣ c then Real.sqrt d else 0 := by
      apply Finset.sum_le_sum; intro c _
      have hh : A.gcd c ∈ A.divisors := Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left _ _,hA.ne'⟩
      have ht := Finset.single_le_sum (f := fun d : ℕ ↦ if d∣c then Real.sqrt d else 0)
        (fun d _ ↦ by split_ifs <;> positivity) hh
      simpa [gcdRoot,Nat.gcd_dvd_right] using ht
    _ = ∑ d ∈ A.divisors, ((K/d : ℕ):ℝ) * Real.sqrt d := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro d hd
      have dp := Nat.pos_of_mem_divisors hd
      rw [← Finset.sum_filter, ← sum_multiples dp K (fun _ ↦ Real.sqrt d)]
      simp [firstFactors,nsmul_eq_mul]
    _ ≤ _ := by
      rw [Finset.mul_sum]; apply Finset.sum_le_sum; intro d hd
      have dp := Nat.pos_of_mem_divisors hd
      have dr : (0:ℝ) < d := by exact_mod_cast dp
      have dd : ((K/d : ℕ):ℝ)*(d : ℝ) ≤ K := by exact_mod_cast Nat.div_mul_le_self K d
      have ds := Real.sq_sqrt dr.le
      have dspos := Real.sqrt_pos.mpr dr
      rw [← div_eq_mul_inv, le_div_iff₀ dspos]
      calc ((K/d : ℕ):ℝ)*Real.sqrt d*Real.sqrt d = ((K/d : ℕ):ℝ)*d := by rw [mul_assoc,← sq,ds]
           _ ≤ _ := dd

/-- Real-cutoff form of the elementary gcd head sum `∑_{1 ≤ c ≤ L} √gcd(A, c)`
(the divisor sum remaining after Weil's Kloosterman bound; Weil's bound is not invoked). -/
theorem weil_divisor_head {A : ℕ} (hA : 0 < A) {L : ℝ} (hL : 1 ≤ L) :
    ∑ c ∈ firstFactors ⌊L⌋₊, gcdRoot A c ≤ L * ∑ d ∈ A.divisors, (d : ℝ)^(-(1/2 : ℝ)) := by
  have h := weil_divisor_head_nat hA ⌊L⌋₊
  simp_rw [Real.rpow_neg (Nat.cast_nonneg _),← Real.sqrt_eq_rpow]
  exact h.trans (mul_le_mul_of_nonneg_right (Nat.floor_le (by linarith)) (by positivity))

/-- Coarse divisor-count bound `∑_{1 ≤ c ≤ L} √gcd(A, c) ≤ L * τ(A)` (elementary gcd sum). -/
theorem weil_head_card {A : ℕ} (hA : 0 < A) {L : ℝ} (hL : 1 ≤ L) :
    ∑ c ∈ firstFactors ⌊L⌋₊, gcdRoot A c ≤ L * A.divisors.card := by
  apply (weil_divisor_head_nat hA ⌊L⌋₊).trans
  apply mul_le_mul (Nat.floor_le (by linarith)) _ (by positivity) (by linarith)
  calc
    _ ≤ ∑ _d ∈ A.divisors, (1:ℝ) := by
      apply Finset.sum_le_sum; intro d hd
      have hh : (1:ℝ) ≤ d := by exact_mod_cast Nat.pos_of_mem_divisors hd
      exact inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr hh)
    _ = _ := by simp

/-- Dyadic-shell bound on the elementary gcd tail sum `∑_{L < c ≤ 2L} √gcd(A, c) / c^(3/2)`. -/
theorem weil_shell {A : ℕ} (hA : 0 < A) {L : ℝ} (hL : 1 ≤ L) :
    ∑ c ∈ Finset.Ioc ⌊L⌋₊ ⌊2*L⌋₊, gcdDecay A c ≤ 2*A.divisors.card / Real.sqrt L := by
  have hl : 0 < L := by linarith
  let s := Finset.Ioc ⌊L⌋₊ ⌊2*L⌋₊
  have ht : s ⊆ firstFactors ⌊2*L⌋₊ := fun _ hc ↦
    Finset.mem_Ioc.mpr ⟨(Nat.zero_le _).trans_lt (Finset.mem_Ioc.mp hc).1,(Finset.mem_Ioc.mp hc).2⟩
  calc
    _ ≤ ∑ c ∈ s, gcdRoot A c / L^(3/2:ℝ) := by
      apply Finset.sum_le_sum; intro c hc
      have hh : L < (c : ℝ) := Nat.lt_of_floor_lt (Finset.mem_Ioc.mp hc).1
      exact div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (by positivity)
        (Real.rpow_le_rpow hl.le hh.le (by norm_num))
    _ = (∑ c ∈ s, gcdRoot A c) / L^(3/2:ℝ) := by simp only [div_eq_mul_inv,Finset.sum_mul]
    _ ≤ (2*L*A.divisors.card)/L^(3/2:ℝ) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      apply (Finset.sum_le_sum_of_subset_of_nonneg ht (fun c _ _ ↦ Real.sqrt_nonneg _)).trans
      exact weil_head_card hA (by linarith)
    _ = _ := by
      rw [show (3/2:ℝ) = 1/2+1 by norm_num,Real.rpow_add_one hl.ne',← Real.sqrt_eq_rpow]
      field_simp

/-- Geometric sum over `n` dyadic shells for the elementary gcd tail sum `gcdDecay`. -/
theorem weil_tail_powers {A : ℕ} (hA : 0 < A) (n : ℕ) (L : ℝ) (hL : 1 ≤ L) :
    ∑ c ∈ Finset.Ioc ⌊L⌋₊ ⌊2^n*L⌋₊, gcdDecay A c ≤ 7*A.divisors.card/Real.sqrt L := by
  induction n generalizing L with
  | zero => simp; positivity
  | succ n ih =>
    have h₂ : 1 ≤ 2*L := by linarith
    have h₁ : ⌊L⌋₊ ≤ ⌊2*L⌋₊ := Nat.floor_le_floor (by linarith)
    have hpow : (1:ℝ) ≤ 2^n := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)
    have h₃ : ⌊2*L⌋₊ ≤ ⌊2^n*(2*L)⌋₊ :=
      Nat.floor_le_floor (le_mul_of_one_le_left (by linarith) hpow)
    rw [show (2:ℝ)^(n+1)*L = 2^n*(2*L) by ring,← Finset.sum_Ioc_consecutive _ h₁ h₃]
    apply (add_le_add (weil_shell hA hL) (ih (2*L) h₂)).trans
    rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
    have hrat : (7:ℝ) ≤ 5*Real.sqrt 2 := by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),Real.sqrt_nonneg 2]
    have hsp : 0 < Real.sqrt L := Real.sqrt_pos.mpr (by linarith)
    have ht : 0 < Real.sqrt 2 := by positivity
    field_simp
    nlinarith [mul_le_mul_of_nonneg_right hrat (Nat.cast_nonneg A.divisors.card)]

/-- Elementary tail bound `∑_{L < c ≤ R} √gcd(A, c) / c^(3/2) ≤ 7 * L^(-1/2) * τ(A)`
(the divisor tail sum remaining after applying Weil's Kloosterman bound; Weil's bound
itself is not proved or used here). A real cutoff is rounded down on both ends of the
half-open summation interval. -/
theorem weil_divisor_tail {A : ℕ} (hA : 0 < A) (L R : ℝ) (hL : 1 ≤ L) :
    ∑ c ∈ Finset.Ioc ⌊L⌋₊ ⌊R⌋₊, gcdDecay A c ≤ 7*L^(-(1/2:ℝ))*A.divisors.card := by
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt R (by norm_num : (1:ℝ)<2)
  have hh : R ≤ 2^n*L := hn.le.trans (le_mul_of_one_le_right (by positivity) hL)
  apply (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.Ioc_subset_Ioc_right (Nat.floor_le_floor hh)) (fun c _ _ ↦ by unfold gcdDecay gcdRoot; positivity)).trans
  apply (weil_tail_powers hA n L hL).trans_eq
  rw [Real.rpow_neg (by linarith : 0 ≤ L), ← Real.sqrt_eq_rpow]; ring

end
end GoldbachCircleToolkit.Kuznetsov
