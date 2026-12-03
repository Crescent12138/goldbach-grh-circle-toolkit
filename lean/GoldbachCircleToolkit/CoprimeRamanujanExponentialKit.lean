/-
Copyright (c) 2026 waw129420-tech. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

L2 General Pure-Mathlib Exponential & Character Sum Toolkit:
Ramanujan Exponential Sums `c_q(a) = ∑_{b mod q, (b,q)=1} e(ab/q)`,
Möbius Inversion Formula `c_q(a) = ∑_{d ∣ gcd(a,q)} d · μ(q/d)`,
Coprime Identity `c_q(a) = μ(q)`, Multiplicativity in `q`, Exact Prime-Power Evaluation,
Hölder's Closed-Form Formula `c_q(a) = φ(q) / φ(q/d) · μ(q/d)`, and Squarefree Singular-Series
Single-Term Squared Product Decomposition.

Distilled and generalized from the community high-frequency cluster (`29` independent
occurrences across `CGandGameEngineLearner/goldbach-proofs`, Apache-2.0, including
`Conjectures/Goldbach/Cert100.lean`), placed in
`GoldbachCircleToolkit.CoprimeRamanujan` with zero external axioms.
-/
import Mathlib
import GoldbachCircleToolkit.CongruenceVarianceCircleKit

open Complex ArithmeticFunction
open scoped BigOperators

namespace GoldbachCircleToolkit.CoprimeRamanujan

/-! ### Section 1: Definition and Complete Orthogonality -/

/-- The Ramanujan exponential sum `c_q(a) = ∑_{0 ≤ b < q, (b, q) = 1} exp(2πi a b / q)`. -/
noncomputable def ramanujanSum (q : ℕ) (a : ℤ) : ℂ :=
  ∑ b ∈ (Finset.range q).filter (fun b => Nat.Coprime b q),
    Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((a : ℂ) * (b : ℂ) / (q : ℂ)))

/-- **Bridge to `GoldbachCircleToolkit.ramanujanSum` (`CongruenceVarianceCircleKit`)**:
for every `q ≥ 1` (`[NeZero q]`) and `a : ℤ`, the coprime-range sum `ramanujanSum q a`
agrees with `GoldbachCircleToolkit.ramanujanSum q a` over `(ZMod q)ˣ`. -/
theorem ramanujanSum_eq_toolkit (q : ℕ) [NeZero q] (a : ℤ) :
    ramanujanSum q a = GoldbachCircleToolkit.ramanujanSum q a := by
  unfold ramanujanSum GoldbachCircleToolkit.ramanujanSum
  refine Finset.sum_bij
    (fun b hb => ZMod.unitOfCoprime b (Finset.mem_filter.mp hb).2)
    (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
  · intro b₁ hb₁ b₂ hb₂ hEq
    have hval : (b₁ : ZMod q) = (b₂ : ZMod q) := congrArg Units.val hEq
    have hb1_lt : b₁ < q := Finset.mem_range.mp (Finset.mem_filter.mp hb₁).1
    have hb2_lt : b₂ < q := Finset.mem_range.mp (Finset.mem_filter.mp hb₂).1
    rw [ZMod.natCast_eq_natCast_iff] at hval
    have := hval
    change b₁ % q = b₂ % q at this
    rwa [Nat.mod_eq_of_lt hb1_lt, Nat.mod_eq_of_lt hb2_lt] at this
  · intro u _
    refine ⟨u.val.val, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (ZMod.val_lt u.val), ?_⟩, ?_⟩
    · have hcop : Nat.Coprime u.val.val q := (ZMod.isUnit_iff_coprime u.val.val q).mp (by
        simp)
      exact hcop
    · apply Units.ext
      simp [ZMod.coe_unitOfCoprime]
  · intro b hb
    have hb_lt : b < q := Finset.mem_range.mp (Finset.mem_filter.mp hb).1
    unfold GoldbachCircleToolkit.modPhase
    rw [fourier_coe_apply]
    have hval : ((ZMod.unitOfCoprime b (Finset.mem_filter.mp hb).2 : ZMod q).val : ℝ) = (b : ℝ) := by
      simp [ZMod.coe_unitOfCoprime, ZMod.val_natCast, Nat.mod_eq_of_lt hb_lt]
    rw [hval]
    congr 1
    simp [mul_assoc, mul_div_assoc]

/-- Complete additive character orthogonality modulo `q` (`1 ≤ q`):
`∑_{0 ≤ b < q} exp(2πi a b / q) = if (q : ℤ) ∣ a then (q : ℂ) else 0`. -/
theorem sum_exp_mod_eq (q : ℕ) (hq : 1 ≤ q) (a : ℤ) :
    (∑ b ∈ Finset.range q,
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((a : ℂ) * (b : ℂ) / (q : ℂ)))) =
    if (q : ℤ) ∣ a then (q : ℂ) else 0 := by
  set ζ : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((a : ℂ) / (q : ℂ)))
  have hpow : ∀ b : ℕ,
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((a : ℂ) * (b : ℂ) / (q : ℂ))) = ζ ^ b := by
    intro b
    rw [← Complex.exp_nat_mul]
    congr 1
    ring
  simp_rw [hpow]
  have hζq : ζ ^ q = 1 := by
    rw [← Complex.exp_nat_mul]
    have hq_ne : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have harg : (q : ℂ) * (2 * (Real.pi : ℂ) * Complex.I * ((a : ℂ) / (q : ℂ))) =
        (a : ℂ) * (2 * Real.pi * Complex.I) := by
      field_simp [hq_ne]
    rw [harg]
    exact Complex.exp_int_mul_two_pi_mul_I a
  by_cases hdvd : (q : ℤ) ∣ a
  · simp only [hdvd, ↓reduceIte]
    rcases hdvd with ⟨k, rfl⟩
    have hζ1 : ζ = 1 := by
      have hq_ne : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have harg : 2 * (Real.pi : ℂ) * Complex.I * ((((q : ℤ) * k : ℤ) : ℂ) / (q : ℂ)) =
          (k : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast
        field_simp [hq_ne]
      simp only [ζ, harg]
      exact Complex.exp_int_mul_two_pi_mul_I k
    simp [hζ1]
  · simp only [hdvd, ↓reduceIte]
    have hζ_ne1 : ζ ≠ 1 := by
      intro h1
      rw [Complex.exp_eq_one_iff] at h1
      rcases h1 with ⟨k, hk⟩
      have hpi_ne : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
        mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
          Complex.I_ne_zero
      have hq_ne : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hdiv : (a : ℂ) / (q : ℂ) = (k : ℂ) := by
        apply mul_left_cancel₀ hpi_ne
        calc (2 * (Real.pi : ℂ) * Complex.I) * ((a : ℂ) / (q : ℂ))
            = (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := hk
          _ = (2 * (Real.pi : ℂ) * Complex.I) * (k : ℂ) := mul_comm _ _
      have haC : (a : ℂ) = (q : ℂ) * (k : ℂ) := by
        have := congrArg (fun z : ℂ => z * (q : ℂ)) hdiv
        simp only [div_mul_cancel₀ _ hq_ne] at this
        rw [this, mul_comm]
      have haZ : a = (q : ℤ) * k := by
        exact_mod_cast haC
      exact hdvd ⟨k, haZ⟩
    have hgeom : (∑ b ∈ Finset.range q, ζ ^ b) * (ζ - 1) = ζ ^ q - 1 :=
      geom_sum_mul ζ q
    rw [hζq, sub_self] at hgeom
    exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hζ_ne1)

/-- Partitioning `∑_{0 ≤ b < q} e(ab/q)` by `d = gcd(b, q)` gives
`∑_{d ∣ q} ramanujanSum d a = if (q : ℤ) ∣ a then (q : ℂ) else 0`. -/
theorem sum_divisors_ramanujanSum (q : ℕ) (hq : 1 ≤ q) (a : ℤ) :
    (∑ d ∈ q.divisors, ramanujanSum d a) = if (q : ℤ) ∣ a then (q : ℂ) else 0 := by
  classical
  have hq0 : q ≠ 0 := by omega
  rw [← sum_exp_mod_eq q hq a]
  -- Partition Finset.range q by g = Nat.gcd b q (equivalently d = q / g ∈ q.divisors)
  let T : Finset (ℕ × ℕ) :=
    q.divisors.biUnion (fun d =>
      ((Finset.range d).filter (fun r => Nat.Coprime r d)).image (fun r => (d, r)))
  have hT_sum : (∑ dr ∈ T,
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((a : ℂ) * (dr.2 : ℂ) / (dr.1 : ℂ)))) =
      ∑ d ∈ q.divisors, ramanujanSum d a := by
    rw [Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun d _ => ?_
      rw [Finset.sum_image (fun _ _ _ _ h => (Prod.mk.inj h).2)]
      rfl
    · intro d₁ _ d₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_image] at hx1 hx2
      rcases hx1 with ⟨_, _, rfl⟩
      rcases hx2 with ⟨_, _, hEq⟩
      exact hne (Prod.mk.inj hEq).1.symm
  rw [← hT_sum]
  symm
  refine Finset.sum_bij'
    (fun b _ => (q / Nat.gcd b q, b / Nat.gcd b q))
    (fun dr _ => dr.2 * (q / dr.1))
    ?_ ?_ ?_ ?_ ?_
  · intro b hb
    rw [Finset.mem_range] at hb
    set g := Nat.gcd b q
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right b (by omega)
    have hg_dvd_q : g ∣ q := Nat.gcd_dvd_right b q
    have hg_dvd_b : g ∣ b := Nat.gcd_dvd_left b q
    have hd_dvd : q / g ∣ q := Nat.div_dvd_of_dvd hg_dvd_q
    have hd_mem : q / g ∈ q.divisors := Nat.mem_divisors.mpr ⟨hd_dvd, hq0⟩
    have hr_lt : b / g < q / g := Nat.div_lt_div_of_lt_of_dvd hg_dvd_q hb
    have hcop : Nat.Coprime (b / g) (q / g) := Nat.coprime_div_gcd_div_gcd hg_pos
    simp only [T, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter, Finset.mem_range]
    exact ⟨q / g, hd_mem, b / g, ⟨hr_lt, hcop⟩, rfl⟩
  · intro dr hdr
    simp only [T, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter, Finset.mem_range] at hdr
    rcases hdr with ⟨d, hd_mem, r, ⟨hr_lt, _⟩, rfl⟩
    rw [Nat.mem_divisors] at hd_mem
    have hqd_pos : 0 < q / d := Nat.div_pos (Nat.le_of_dvd (by omega) hd_mem.1)
      (Nat.pos_of_dvd_of_pos hd_mem.1 (by omega))
    rw [Finset.mem_range]
    calc r * (q / d) < d * (q / d) := Nat.mul_lt_mul_of_pos_right hr_lt hqd_pos
      _ = q := Nat.mul_div_cancel' hd_mem.1
  · intro b _
    set g := Nat.gcd b q
    have hg_dvd_q : g ∣ q := Nat.gcd_dvd_right b q
    have hg_dvd_b : g ∣ b := Nat.gcd_dvd_left b q
    have hqdiv : q / (q / g) = g := Nat.div_div_self hg_dvd_q hq0
    rw [hqdiv, Nat.div_mul_cancel hg_dvd_b]
  · intro dr hdr
    simp only [T, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter, Finset.mem_range] at hdr
    rcases hdr with ⟨d, hd_mem, r, ⟨_, hcop⟩, rfl⟩
    rw [Nat.mem_divisors] at hd_mem
    set g := q / d
    have hg_pos : 0 < g := Nat.div_pos (Nat.le_of_dvd (by omega) hd_mem.1)
      (Nat.pos_of_dvd_of_pos hd_mem.1 (by omega))
    have hdg : d * g = q := Nat.mul_div_cancel' hd_mem.1
    have hgcd : Nat.gcd (r * g) q = g := by
      rw [← hdg, Nat.gcd_mul_right, hcop.gcd_eq_one, one_mul]
    ext
    · dsimp only
      rw [hgcd, ← hdg, Nat.mul_div_cancel d hg_pos]
    · dsimp only
      rw [hgcd, Nat.mul_div_cancel r hg_pos]
  · intro b _
    set g := Nat.gcd b q
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right b (by omega)
    have hg_dvd_q : g ∣ q := Nat.gcd_dvd_right b q
    have hg_dvd_b : g ∣ b := Nat.gcd_dvd_left b q
    have hgC : (g : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hqC : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq0
    have hdiv_eq : (b : ℂ) / (q : ℂ) = ((b / g : ℕ) : ℂ) / ((q / g : ℕ) : ℂ) := by
      have hb_eq : (b : ℂ) = ((b / g : ℕ) : ℂ) * (g : ℂ) := by
        exact_mod_cast (Nat.div_mul_cancel hg_dvd_b).symm
      have hq_eq : (q : ℂ) = ((q / g : ℕ) : ℂ) * (g : ℂ) := by
        exact_mod_cast (Nat.div_mul_cancel hg_dvd_q).symm
      have hqgC : ((q / g : ℕ) : ℂ) ≠ 0 := by
        intro h0
        rw [h0, zero_mul] at hq_eq
        exact hqC hq_eq
      rw [hb_eq, hq_eq]
      field_simp [hgC, hqgC]
    congr 1
    rw [mul_div_assoc, mul_div_assoc, hdiv_eq]

/-! ### Section 2: Möbius Inversion and Coprime / Zero Evaluations -/

/-- **Möbius Inversion Formula for Ramanujan Sums**:
For every `q ≥ 1` and `a : ℤ`,
`ramanujanSum q a = ∑ d ∈ q.divisors, if (d : ℤ) ∣ a then (d : ℂ) * (μ(q / d) : ℂ) else 0`. -/
theorem ramanujanSum_eq_sum_divisors_moebius (q : ℕ) (hq : 1 ≤ q) (a : ℤ) :
    ramanujanSum q a =
      ∑ d ∈ q.divisors, if (d : ℤ) ∣ a then (d : ℂ) * (ArithmeticFunction.moebius (q / d) : ℂ) else 0 := by
  let f : ArithmeticFunction ℂ :=
    ⟨fun n => if n = 0 then 0 else ramanujanSum n a, by simp⟩
  let g : ArithmeticFunction ℂ :=
    ⟨fun n => if n = 0 then 0 else if (n : ℤ) ∣ a then (n : ℂ) else 0, by simp⟩
  have hzeta : (ArithmeticFunction.zeta : ArithmeticFunction ℂ) * f = g := by
    ext n
    by_cases hn : n = 0
    · subst hn; simp [f, g]
    · rw [ArithmeticFunction.coe_zeta_mul_apply]
      change (∑ d ∈ n.divisors, if d = 0 then (0 : ℂ) else ramanujanSum d a) =
        if n = 0 then 0 else if (n : ℤ) ∣ a then (n : ℂ) else 0
      simp only [hn, ↓reduceIte]
      have hsum : (∑ d ∈ n.divisors, if d = 0 then (0 : ℂ) else ramanujanSum d a) =
          ∑ d ∈ n.divisors, ramanujanSum d a := by
        refine Finset.sum_congr rfl fun d hd => ?_
        have hd0 : d ≠ 0 := (Nat.pos_of_mem_divisors hd).ne'
        simp [hd0]
      rw [hsum, sum_divisors_ramanujanSum n (by omega) a]
  have hmz : (ArithmeticFunction.moebius : ArithmeticFunction ℂ) *
      (ArithmeticFunction.zeta : ArithmeticFunction ℂ) = 1 := by
    simp
  have hmob : (ArithmeticFunction.moebius : ArithmeticFunction ℂ) * g = f := by
    rw [← hzeta, ← mul_assoc, hmz, one_mul]
  have hval := congrArg (fun h : ArithmeticFunction ℂ => h q) hmob
  have hq0 : q ≠ 0 := by omega
  have hfq : f q = ramanujanSum q a := by
    change (if q = 0 then 0 else ramanujanSum q a) = ramanujanSum q a
    simp [hq0]
  rw [hfq, ArithmeticFunction.mul_apply] at hval
  rw [← hval, Nat.sum_divisorsAntidiagonal' (f := fun x y => (ArithmeticFunction.moebius : ArithmeticFunction ℂ) x * g y)]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hd0 : d ≠ 0 := (Nat.pos_of_mem_divisors hd).ne'
  have hgd : g d = if (d : ℤ) ∣ a then (d : ℂ) else 0 := by
    change (if d = 0 then 0 else if (d : ℤ) ∣ a then (d : ℂ) else 0) = _
    simp [hd0]
  rw [hgd]
  split_ifs <;> simp [mul_comm]

/-- **Coprime Ramanujan Sum Identity**:
When `Nat.Coprime a.natAbs q` and `1 ≤ q`, `ramanujanSum q a = (μ(q) : ℂ)`. -/
theorem ramanujanSum_coprime_eq_moebius (q : ℕ) (hq : 1 ≤ q) (a : ℤ)
    (hcop : Nat.Coprime a.natAbs q) :
    ramanujanSum q a = (ArithmeticFunction.moebius q : ℂ) := by
  rw [ramanujanSum_eq_sum_divisors_moebius q hq a]
  have h1mem : (1 : ℕ) ∈ q.divisors := Nat.mem_divisors.mpr ⟨one_dvd q, by omega⟩
  rw [Finset.sum_eq_single 1]
  · simp
  · intro d hd hd1
    have hd_dvd_q : d ∣ q := Nat.dvd_of_mem_divisors hd
    have hndvd : ¬ ((d : ℤ) ∣ a) := by
      intro hdvd
      have hd_dvd_abs : d ∣ a.natAbs := Int.natCast_dvd.mp hdvd
      have hd_gcd : d ∣ Nat.gcd a.natAbs q := Nat.dvd_gcd hd_dvd_abs hd_dvd_q
      rw [hcop.gcd_eq_one] at hd_gcd
      exact hd1 (Nat.eq_one_of_dvd_one hd_gcd)
    simp [hndvd]
  · intro h; exact absurd h1mem h

/-- **Ramanujan Sum at `a = 0` Equals Euler's Totient `φ(q)`**:
For every `q : ℕ`, `ramanujanSum q 0 = (Nat.totient q : ℂ)`. -/
theorem ramanujanSum_zero_eq_totient (q : ℕ) :
    ramanujanSum q 0 = (Nat.totient q : ℂ) := by
  unfold ramanujanSum
  simp only [Int.cast_zero, zero_mul, zero_div, mul_zero, Complex.exp_zero, Finset.sum_const,
    nsmul_eq_mul, mul_one]
  rw [Nat.totient_eq_card_coprime]
  congr 1
  congr 1
  ext b
  simp [Nat.coprime_comm]

/-! ### Section 3: Multiplicativity, Prime-Power Evaluation, and Hölder's Formula -/

/-- **Prime-Power Evaluation of Ramanujan Sums**:
For any prime `p`, exponent `k ≥ 1`, and integer `a : ℤ`:
- if `(p ^ k : ℤ) ∣ a`, then `ramanujanSum (p ^ k) a = p ^ k - p ^ (k - 1)`;
- if `(p ^ (k - 1) : ℤ) ∣ a` and `¬ ((p ^ k : ℤ) ∣ a)`, then `ramanujanSum (p ^ k) a = -p ^ (k - 1)`;
- otherwise `ramanujanSum (p ^ k) a = 0`. -/
theorem ramanujanSum_prime_pow {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) (a : ℤ) :
    ramanujanSum (p ^ k) a =
      if (p ^ k : ℤ) ∣ a then ((p ^ k : ℂ) - (p ^ (k - 1) : ℂ))
      else if (p ^ (k - 1) : ℤ) ∣ a then -((p ^ (k - 1) : ℂ))
      else 0 := by
  have hpk_pos : 1 ≤ p ^ k := Nat.one_le_pow k p hp.pos
  rw [ramanujanSum_eq_sum_divisors_moebius (p ^ k) hpk_pos a, Nat.divisors_prime_pow hp]
  rw [Finset.sum_map]
  have hrange : ∀ j ∈ Finset.range (k + 1),
      (if ((p ^ j : ℕ) : ℤ) ∣ a then
        ((p ^ j : ℕ) : ℂ) * (ArithmeticFunction.moebius (p ^ k / p ^ j) : ℂ) else 0) =
      if j = k then (if (p ^ k : ℤ) ∣ a then (p ^ k : ℂ) else 0)
      else if j = k - 1 then (if (p ^ (k - 1) : ℤ) ∣ a then -((p ^ (k - 1) : ℂ)) else 0)
      else 0 := by
    intro j hj
    rw [Finset.mem_range] at hj
    have hj_le : j ≤ k := by omega
    have hdiv : p ^ k / p ^ j = p ^ (k - j) := Nat.pow_div hj_le hp.pos
    rw [hdiv]
    by_cases hjk : j = k
    · subst hjk
      simp
    · by_cases hjk1 : j = k - 1
      · subst hjk1
        have hsub : k - (k - 1) = 1 := by omega
        have hne : k - 1 ≠ k := by omega
        simp only [hne, ↓reduceIte, hsub, pow_one, ArithmeticFunction.moebius_apply_prime hp,
          Int.cast_neg, Int.cast_one, Nat.cast_pow]
        split_ifs <;> ring
      · have hge2 : 2 ≤ k - j := by omega
        have hsq : ¬ Squarefree (p ^ (k - j)) := by
          intro hsf
          have h2 : p * p ∣ p ^ (k - j) := by
            rw [← sq]; exact pow_dvd_pow p hge2
          exact hp.prime.not_isUnit (hsf p h2)
        have hmob0 : ArithmeticFunction.moebius (p ^ (k - j)) = 0 :=
          ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq
        simp [hjk, hjk1, hmob0]
  have hsum_eq : (∑ j ∈ Finset.range (k + 1),
      if ((p ^ j : ℕ) : ℤ) ∣ a then
        ((p ^ j : ℕ) : ℂ) * (ArithmeticFunction.moebius (p ^ k / p ^ j) : ℂ) else 0) =
      (if (p ^ k : ℤ) ∣ a then (p ^ k : ℂ) else 0) +
      (if (p ^ (k - 1) : ℤ) ∣ a then -((p ^ (k - 1) : ℂ)) else 0) := by
    rw [Finset.sum_congr rfl hrange]
    have hk_mem : k ∈ Finset.range (k + 1) := Finset.mem_range.mpr (by omega)
    have hk1_mem : k - 1 ∈ Finset.range (k + 1) := Finset.mem_range.mpr (by omega)
    have hne : k ≠ k - 1 := by omega
    rw [← Finset.add_sum_erase _ _ hk_mem]
    have h1 : (if k = k then (if (p ^ k : ℤ) ∣ a then (p ^ k : ℂ) else 0)
        else if k = k - 1 then (if (p ^ (k - 1) : ℤ) ∣ a then -((p ^ (k - 1) : ℂ)) else 0)
        else 0) = if (p ^ k : ℤ) ∣ a then (p ^ k : ℂ) else 0 := by simp
    rw [h1]
    congr 1
    rw [Finset.sum_eq_single (k - 1)]
    · simp [hne.symm]
    · intro j hj hjk1
      have hjk : j ≠ k := (Finset.mem_erase.mp hj).1
      simp [hjk, hjk1]
    · intro hnot
      exact absurd (Finset.mem_erase.mpr ⟨hne.symm, hk1_mem⟩) hnot
  simpa only [Function.Embedding.coeFn_mk] using hsum_eq.trans (by
    by_cases h1 : (p ^ k : ℤ) ∣ a
    · have h2 : (p ^ (k - 1) : ℤ) ∣ a :=
        dvd_trans (pow_dvd_pow (p : ℤ) (Nat.sub_le k 1)) h1
      simp [h1, h2, sub_eq_add_neg]
    · by_cases h2 : (p ^ (k - 1) : ℤ) ∣ a
      · simp [h1, h2]
      · simp [h1, h2])

/-- **Multiplicativity of Ramanujan Sums in the Modulus `q`**:
For coprime moduli `q₁, q₂ ≥ 1` and any `a : ℤ`,
`ramanujanSum (q₁ * q₂) a = ramanujanSum q₁ a * ramanujanSum q₂ a`. -/
theorem ramanujanSum_mul_coprime {q₁ q₂ : ℕ} (hq₁ : 1 ≤ q₁) (hq₂ : 1 ≤ q₂)
    (hcop : Nat.Coprime q₁ q₂) (a : ℤ) :
    ramanujanSum (q₁ * q₂) a = ramanujanSum q₁ a * ramanujanSum q₂ a := by
  have h12 : 1 ≤ q₁ * q₂ := Nat.one_le_iff_ne_zero.mpr (mul_ne_zero (by omega) (by omega))
  rw [ramanujanSum_eq_sum_divisors_moebius (q₁ * q₂) h12 a,
    ramanujanSum_eq_sum_divisors_moebius q₁ hq₁ a,
    ramanujanSum_eq_sum_divisors_moebius q₂ hq₂ a,
    Finset.sum_mul_sum, ← Finset.sum_product']
  symm
  refine Finset.sum_bij'
    (fun xy _ => xy.1 * xy.2)
    (fun d _ => (Nat.gcd d q₁, Nat.gcd d q₂))
    ?_ ?_ ?_ ?_ ?_
  · intro xy hxy
    rcases Finset.mem_product.mp hxy with ⟨hx, hy⟩
    exact Nat.mem_divisors.mpr ⟨mul_dvd_mul (Nat.dvd_of_mem_divisors hx) (Nat.dvd_of_mem_divisors hy),
      mul_ne_zero (by omega) (by omega)⟩
  · intro d hd
    exact Finset.mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right d q₁, by omega⟩,
      Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right d q₂, by omega⟩⟩
  · intro xy hxy
    rcases Finset.mem_product.mp hxy with ⟨hx, hy⟩
    have hx_dvd : xy.1 ∣ q₁ := Nat.dvd_of_mem_divisors hx
    have hy_dvd : xy.2 ∣ q₂ := Nat.dvd_of_mem_divisors hy
    have hc1 : Nat.Coprime xy.2 q₁ := hcop.symm.coprime_dvd_left hy_dvd
    have hc2 : Nat.Coprime xy.1 q₂ := hcop.coprime_dvd_left hx_dvd
    ext
    · dsimp only
      rw [hc1.gcd_mul_right_cancel xy.1, Nat.gcd_eq_left hx_dvd]
    · dsimp only
      rw [hc2.gcd_mul_left_cancel xy.2, Nat.gcd_eq_left hy_dvd]
  · intro d hd
    have hd_dvd : d ∣ q₁ * q₂ := Nat.dvd_of_mem_divisors hd
    dsimp only
    rw [← hcop.gcd_mul d, Nat.gcd_eq_left hd_dvd]
  · intro xy hxy
    rcases Finset.mem_product.mp hxy with ⟨hx, hy⟩
    have hx_dvd : xy.1 ∣ q₁ := Nat.dvd_of_mem_divisors hx
    have hy_dvd : xy.2 ∣ q₂ := Nat.dvd_of_mem_divisors hy
    have hxy_cop : Nat.Coprime xy.1 xy.2 := hcop.coprime_dvd_left hx_dvd |>.coprime_dvd_right hy_dvd
    have hquot_cop : Nat.Coprime (q₁ / xy.1) (q₂ / xy.2) :=
      hcop.coprime_dvd_left (Nat.div_dvd_of_dvd hx_dvd) |>.coprime_dvd_right (Nat.div_dvd_of_dvd hy_dvd)
    have hdiv_mul : q₁ * q₂ / (xy.1 * xy.2) = (q₁ / xy.1) * (q₂ / xy.2) :=
      Nat.mul_div_mul_comm hx_dvd hy_dvd
    have hdvd_iff : ((xy.1 * xy.2 : ℕ) : ℤ) ∣ a ↔ ((xy.1 : ℤ) ∣ a ∧ (xy.2 : ℤ) ∣ a) := by
      rw [Nat.cast_mul]
      exact ⟨fun h => ⟨dvd_trans (dvd_mul_right _ _) h, dvd_trans (dvd_mul_left _ _) h⟩,
        fun ⟨h1, h2⟩ => (Int.isCoprime_iff_nat_coprime.mpr (by simpa using hxy_cop)).mul_dvd h1 h2⟩
    simp only [hdiv_mul, hdvd_iff]
    by_cases h1 : (xy.1 : ℤ) ∣ a
    · by_cases h2 : (xy.2 : ℤ) ∣ a
      · simp only [h1, h2, and_self, ↓reduceIte, Nat.cast_mul]
        rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hquot_cop, Int.cast_mul]
        ring
      · simp [h1, h2]
    · simp [h1]

/-- **Hölder's Closed-Form Formula for Ramanujan Sums**:
For every `q ≥ 1` and `a : ℤ`, letting `m = q / Nat.gcd a.natAbs q`,
`ramanujanSum q a * (Nat.totient m : ℂ) = (Nat.totient q : ℂ) * (μ(m) : ℂ)`
(and hence `ramanujanSum q a = (φ(q) / φ(m)) * μ(m)` since `φ(m) ≠ 0`). -/
theorem ramanujanSum_holder_mul (q : ℕ) (hq : 1 ≤ q) (a : ℤ) :
    ramanujanSum q a * (Nat.totient (q / Nat.gcd a.natAbs q) : ℂ) =
      (Nat.totient q : ℂ) * (ArithmeticFunction.moebius (q / Nat.gcd a.natAbs q) : ℂ) := by
  -- Induction on q by splitting off prime power factors using multiplicativity
  induction q using Nat.recOnPosPrimePosCoprime with
  | prime_pow p k hp hk =>
    have hpk_pos : 1 ≤ p ^ k := Nat.one_le_pow k p hp.pos
    rw [ramanujanSum_prime_pow hp hk a]
    set g := Nat.gcd a.natAbs (p ^ k)
    have hg_dvd : g ∣ p ^ k := Nat.gcd_dvd_right _ _
    rcases (Nat.dvd_prime_pow hp).mp hg_dvd with ⟨j, hj_le, hg_eq⟩
    have hm_eq : p ^ k / g = p ^ (k - j) := by
      rw [hg_eq, Nat.pow_div hj_le hp.pos]
    rw [hm_eq]
    have htot_pk : (Nat.totient (p ^ k) : ℂ) = (p ^ k : ℂ) - (p ^ (k - 1) : ℂ) := by
      rw [Nat.totient_prime_pow hp hk]
      have hsub : p ^ (k - 1) * (p - 1) = p ^ k - p ^ (k - 1) := by
        rw [Nat.mul_sub_left_distrib, mul_one, ← pow_succ, Nat.sub_add_cancel hk]
      rw [hsub, Nat.cast_sub (Nat.pow_le_pow_right hp.pos (Nat.sub_le k 1))]
      push_cast; rfl
    by_cases hjk : j = k
    · subst hjk
      have hdvd : (p ^ j : ℤ) ∣ a := by
        have h1 : p ^ j ∣ a.natAbs := hg_eq ▸ Nat.gcd_dvd_left _ _
        exact Int.natCast_dvd.mpr h1
      simp only [hdvd, ↓reduceIte, Nat.sub_self, pow_zero, Nat.totient_one, Nat.cast_one,
        ArithmeticFunction.moebius_apply_one, Int.cast_one, mul_one, htot_pk]
    · by_cases hjk1 : j = k - 1
      · have hndvd : ¬ ((p ^ k : ℤ) ∣ a) := by
          intro h
          have h1 : p ^ k ∣ a.natAbs := Int.natCast_dvd.mp h
          have h2 : p ^ k ∣ g := Nat.dvd_gcd h1 (dvd_refl _)
          rw [hg_eq, hjk1] at h2
          have hle : p ^ k ≤ p ^ (k - 1) := Nat.le_of_dvd (pow_pos hp.pos _) h2
          have hlt : p ^ (k - 1) < p ^ k := Nat.pow_lt_pow_right hp.one_lt (by omega)
          omega
        have hdvd1 : (p ^ (k - 1) : ℤ) ∣ a := by
          have h1 : p ^ (k - 1) ∣ a.natAbs := (hjk1 ▸ hg_eq) ▸ Nat.gcd_dvd_left _ _
          exact Int.natCast_dvd.mpr h1
        have hsub : k - j = 1 := by omega
        simp only [hndvd, hdvd1, ↓reduceIte, hsub, pow_one, Nat.totient_prime hp,
          ArithmeticFunction.moebius_apply_prime hp, Int.cast_neg, Int.cast_one,
          Nat.totient_prime_pow hp hk]
        push_cast
        ring
      · have hj_lt : j < k - 1 := by omega
        have hndvd : ¬ ((p ^ k : ℤ) ∣ a) := by
          intro h
          have h2 : p ^ k ∣ g := Nat.dvd_gcd (Int.natCast_dvd.mp h) (dvd_refl _)
          rw [hg_eq] at h2
          have hle : p ^ k ≤ p ^ j := Nat.le_of_dvd (pow_pos hp.pos _) h2
          have hlt : p ^ j < p ^ k := Nat.pow_lt_pow_right hp.one_lt (by omega)
          omega
        have hndvd1 : ¬ ((p ^ (k - 1) : ℤ) ∣ a) := by
          intro h
          have h2 : p ^ (k - 1) ∣ g :=
            Nat.dvd_gcd (Int.natCast_dvd.mp h) (pow_dvd_pow p (Nat.sub_le k 1))
          rw [hg_eq] at h2
          have hle : p ^ (k - 1) ≤ p ^ j := Nat.le_of_dvd (pow_pos hp.pos _) h2
          have hlt : p ^ j < p ^ (k - 1) := Nat.pow_lt_pow_right hp.one_lt hj_lt
          omega
        have hge2 : 2 ≤ k - j := by omega
        have hsq : ¬ Squarefree (p ^ (k - j)) := by
          intro hsf
          exact hp.prime.not_isUnit (hsf p (by rw [← sq]; exact pow_dvd_pow p hge2))
        have hmob0 : ArithmeticFunction.moebius (p ^ (k - j)) = 0 :=
          ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq
        simp [hndvd, hndvd1, hmob0]
  | zero => omega
  | one => simp [ramanujanSum]
  | coprime q₁ q₂ hq₁ hq₂ hcop ih₁ ih₂ =>
    have h1 : 1 ≤ q₁ := by omega
    have h2 : 1 ≤ q₂ := by omega
    rw [ramanujanSum_mul_coprime h1 h2 hcop a]
    have hgcd_mul : Nat.gcd a.natAbs (q₁ * q₂) = Nat.gcd a.natAbs q₁ * Nat.gcd a.natAbs q₂ :=
      hcop.gcd_mul a.natAbs
    have hdiv_mul : q₁ * q₂ / Nat.gcd a.natAbs (q₁ * q₂) =
        (q₁ / Nat.gcd a.natAbs q₁) * (q₂ / Nat.gcd a.natAbs q₂) := by
      rw [hgcd_mul]
      exact Nat.mul_div_mul_comm (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _)
    have hm_cop : Nat.Coprime (q₁ / Nat.gcd a.natAbs q₁) (q₂ / Nat.gcd a.natAbs q₂) :=
      hcop.coprime_dvd_left (Nat.div_dvd_of_dvd (Nat.gcd_dvd_right _ _))
        |>.coprime_dvd_right (Nat.div_dvd_of_dvd (Nat.gcd_dvd_right _ _))
    rw [hdiv_mul, Nat.totient_mul hm_cop, Nat.totient_mul hcop,
      ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hm_cop]
    push_cast
    have e1 := ih₁ h1
    have e2 := ih₂ h2
    calc ramanujanSum q₁ a * ramanujanSum q₂ a *
          ((Nat.totient (q₁ / Nat.gcd a.natAbs q₁) : ℂ) * (Nat.totient (q₂ / Nat.gcd a.natAbs q₂) : ℂ))
        = (ramanujanSum q₁ a * (Nat.totient (q₁ / Nat.gcd a.natAbs q₁) : ℂ)) *
          (ramanujanSum q₂ a * (Nat.totient (q₂ / Nat.gcd a.natAbs q₂) : ℂ)) := by ring
      _ = ((Nat.totient q₁ : ℂ) * (ArithmeticFunction.moebius (q₁ / Nat.gcd a.natAbs q₁) : ℂ)) *
          ((Nat.totient q₂ : ℂ) * (ArithmeticFunction.moebius (q₂ / Nat.gcd a.natAbs q₂) : ℂ)) := by
          rw [e1, e2]
      _ = (Nat.totient q₁ : ℂ) * (Nat.totient q₂ : ℂ) *
          ((ArithmeticFunction.moebius (q₁ / Nat.gcd a.natAbs q₁) : ℂ) *
            (ArithmeticFunction.moebius (q₂ / Nat.gcd a.natAbs q₂) : ℂ)) := by ring

/-- **Hölder's Formula (Division Form)**:
For every `q ≥ 1` and `a : ℤ`, letting `m = q / Nat.gcd a.natAbs q`,
`ramanujanSum q a = (Nat.totient q : ℂ) / (Nat.totient m : ℂ) * (μ(m) : ℂ)`. -/
theorem ramanujanSum_holder (q : ℕ) (hq : 1 ≤ q) (a : ℤ) :
    ramanujanSum q a =
      (Nat.totient q : ℂ) / (Nat.totient (q / Nat.gcd a.natAbs q) : ℂ) *
        (ArithmeticFunction.moebius (q / Nat.gcd a.natAbs q) : ℂ) := by
  have hm_pos : 0 < q / Nat.gcd a.natAbs q :=
    Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right _ _))
      (Nat.gcd_pos_of_pos_right _ (by omega))
  have htot_ne : (Nat.totient (q / Nat.gcd a.natAbs q) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr hm_pos).ne'
  have hmul := ramanujanSum_holder_mul q hq a
  rw [div_mul_eq_mul_div, eq_div_iff htot_ne]
  exact hmul

/-- **Squarefree Singular-Series `q`-Term Identity** (distinct from a local Euler factor `1 + ...`;
for the `(ZMod q)ˣ` formulation on `main`, see `GoldbachCircleToolkit.CongruenceVarianceCircleKit`):
for squarefree `q ≥ 1` with `Nat.Coprime a.natAbs q`,
`‖ramanujanSum q a‖ ^ 2 / (Nat.totient q : ℝ) ^ 2 = ∏ p ∈ q.primeFactors, (1 : ℝ) / ((p : ℝ) - 1) ^ 2`. -/
theorem singular_series_term_sq_of_squarefree (q : ℕ) (hq : 1 ≤ q) (hsq : Squarefree q) (a : ℤ)
    (hcop : Nat.Coprime a.natAbs q) :
    ‖ramanujanSum q a‖ ^ 2 / (Nat.totient q : ℝ) ^ 2 =
      ∏ p ∈ q.primeFactors, (1 : ℝ) / ((p : ℝ) - 1) ^ 2 := by
  rw [ramanujanSum_coprime_eq_moebius q hq a hcop]
  have hmob_norm : ‖(ArithmeticFunction.moebius q : ℂ)‖ = 1 := by
    rw [ArithmeticFunction.moebius_apply_of_squarefree hsq]
    simp
  rw [hmob_norm, one_pow]
  have htot_eq : (Nat.totient q : ℝ) = ∏ p ∈ q.primeFactors, ((p : ℝ) - 1) := by
    have htot_nat : Nat.totient q = ∏ p ∈ q.primeFactors, (p - 1) := by
      have h1 := Nat.totient_eq_prod_factorization (show q ≠ 0 by omega)
      rw [h1, Finsupp.prod]
      refine Finset.prod_congr (Nat.support_factorization q) fun p hp => ?_
      have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
      have hfac1 : q.factorization p = 1 := by
        have hpos : 0 < q.factorization p := Nat.Prime.factorization_pos_of_dvd hp_prime (by omega)
          (Nat.dvd_of_mem_primeFactors hp)
        have hle1 : q.factorization p ≤ 1 := by
          by_contra hgt
          have h2 : 2 ≤ q.factorization p := by omega
          have hdvd : p ^ 2 ∣ q :=
            dvd_trans (pow_dvd_pow p h2) (Nat.ordProj_dvd q p)
          exact hp_prime.prime.not_isUnit (hsq p (by simpa [sq] using hdvd))
        omega
      simp [hfac1]
    rw [htot_nat, Nat.cast_prod]
    refine Finset.prod_congr rfl fun p hp => ?_
    have hp1 : 1 ≤ p := (Nat.prime_of_mem_primeFactors hp).one_le
    rw [Nat.cast_sub hp1, Nat.cast_one]
  rw [htot_eq, ← Finset.prod_pow]
  simp [one_div, Finset.prod_inv_distrib]

end GoldbachCircleToolkit.CoprimeRamanujan
