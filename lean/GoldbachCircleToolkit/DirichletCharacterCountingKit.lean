/-
Copyright (c) 2026 waw129420-tech. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Pure-Mathlib Dirichlet character counting and average log-conductor kit:
1. `card_dirichletCharacter_eq_totient`: `#{χ mod d} = φ(d)`.
2. `card_even_characters` & `card_odd_characters`: for `d ≥ 3`, exactly half of
   the Dirichlet characters mod `d` are even and half are odd.
3. `card_conductor_dvd_eq`: for `k ∣ d`, `#{χ mod d : cond(χ) ∣ k} = φ(k)`.
4. `sum_log_conductor_eq_prime_sum`: the exact classical average log-conductor
   identity
     `∑ χ : DirichletCharacter ℂ d, log (cond χ) = φ(d) * (log d - ∑_{p ∣ d} log p / (p - 1))`.
5. `sum_log_conductor_le`: `∑ χ : DirichletCharacter ℂ d, log (cond χ) ≤ φ(d) * log d`.
-/
import Mathlib

open scoped BigOperators Classical

namespace GoldbachCircleToolkit.DirichletCharacterCounting

/-- The number of complex Dirichlet characters modulo `d` equals `φ(d)`. -/
theorem card_dirichletCharacter_eq_totient (d : ℕ) [NeZero d] :
    (Finset.univ : Finset (DirichletCharacter ℂ d)).card = Nat.totient d := by
  have h1 : IsUnit (1 : ZMod d) := isUnit_one
  have hsum := DirichletCharacter.sum_char_inv_mul_char_eq (R := ℂ) (n := d) h1 (1 : ZMod d)
  have h1inv : (1 : ZMod d)⁻¹ = 1 := by
    have := ZMod.mul_inv_of_unit (1 : ZMod d) h1
    rwa [one_mul] at this
  simp only [h1inv, map_one, mul_one, ↓reduceIte, Finset.sum_const, nsmul_eq_mul] at hsum
  exact_mod_cast hsum

/-- For every modulus `d ≥ 3`, exactly half of the Dirichlet characters modulo `d` are even. -/
theorem card_even_characters (d : ℕ) [NeZero d] (hd : 3 ≤ d) :
    ((Finset.univ : Finset (DirichletCharacter ℂ d)).filter (fun χ => χ.Even)).card * 2 =
      Nat.totient d := by
  have hneg1_ne : (-1 : ZMod d) ≠ (1 : ZMod d) := by
    intro h
    have h2 : (2 : ZMod d) = 0 := by
      have : (1 : ZMod d) + (1 : ZMod d) = 0 := by linear_combination -h
      simpa [one_add_one_eq_two] using this
    have hdvd : d ∣ 2 := (ZMod.natCast_eq_zero_iff 2 d).mp h2
    have hle : d ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
    omega
  have h1u : IsUnit (1 : ZMod d) := isUnit_one
  have hsum := DirichletCharacter.sum_char_inv_mul_char_eq (R := ℂ) (n := d) h1u (-1 : ZMod d)
  have h1inv : (1 : ZMod d)⁻¹ = 1 := by
    have := ZMod.mul_inv_of_unit (1 : ZMod d) h1u
    rwa [one_mul] at this
  have hne : (1 : ZMod d) ≠ (-1 : ZMod d) := hneg1_ne.symm
  simp only [h1inv, map_one, one_mul, ite_eq_right hne] at hsum
  have hsplit : ∑ χ : DirichletCharacter ℂ d, χ (-1 : ZMod d) =
      (((Finset.univ : Finset (DirichletCharacter ℂ d)).filter (fun χ => χ.Even)).card : ℂ) -
      (((Finset.univ : Finset (DirichletCharacter ℂ d)).filter (fun χ => ¬χ.Even)).card : ℂ) := by
    have hterm : ∀ χ : DirichletCharacter ℂ d, χ (-1 : ZMod d) = if χ.Even then (1 : ℂ) else -1 := by
      intro χ
      by_cases hev : χ.Even
      · rw [ite_eq_left hev]; exact hev
      · rw [ite_eq_right hev]
        rcases χ.even_or_odd with h | h
        · exact absurd h hev
        · exact h
    simp_rw [hterm]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun χ : DirichletCharacter ℂ d => χ.Even)]
    have h1 : ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ.Even),
        (if χ.Even then (1 : ℂ) else -1) =
        ((Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ.Even)).card : ℂ) := by
      rw [Finset.sum_congr rfl fun χ hχ => ite_eq_left (Finset.mem_filter.mp hχ).2]
      simp
    have h2 : ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ d => ¬χ.Even),
        (if χ.Even then (1 : ℂ) else -1) =
        -((Finset.univ.filter (fun χ : DirichletCharacter ℂ d => ¬χ.Even)).card : ℂ) := by
      rw [Finset.sum_congr rfl fun χ hχ => ite_eq_right (Finset.mem_filter.mp hχ).2]
      simp
    rw [h1, h2]; ring
  rw [hsplit] at hsum
  have heq : ((Finset.univ : Finset (DirichletCharacter ℂ d)).filter (fun χ => χ.Even)).card =
      ((Finset.univ : Finset (DirichletCharacter ℂ d)).filter (fun χ => ¬χ.Even)).card := by
    have hsub : (((Finset.univ : Finset (DirichletCharacter ℂ d)).filter (fun χ => χ.Even)).card : ℂ) =
        (((Finset.univ : Finset (DirichletCharacter ℂ d)).filter (fun χ => ¬χ.Even)).card : ℂ) :=
      sub_eq_zero.mp hsum
    exact_mod_cast hsub
  have htot : ((Finset.univ : Finset (DirichletCharacter ℂ d)).filter (fun χ => χ.Even)).card +
      ((Finset.univ : Finset (DirichletCharacter ℂ d)).filter (fun χ => ¬χ.Even)).card =
      (Finset.univ : Finset (DirichletCharacter ℂ d)).card := by
    have h1 := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (DirichletCharacter ℂ d))
      (fun χ => χ.Even) (fun _ => (1 : ℕ))
    simpa using h1
  rw [card_dirichletCharacter_eq_totient d] at htot
  omega

/-- For every modulus `d ≥ 3`, exactly half of the Dirichlet characters modulo `d` are odd. -/
theorem card_odd_characters (d : ℕ) [NeZero d] (hd : 3 ≤ d) :
    ((Finset.univ : Finset (DirichletCharacter ℂ d)).filter (fun χ => χ.Odd)).card * 2 =
      Nat.totient d := by
  have hfilt : (Finset.univ : Finset (DirichletCharacter ℂ d)).filter (fun χ => χ.Odd) =
      (Finset.univ : Finset (DirichletCharacter ℂ d)).filter (fun χ => ¬χ.Even) := by
    ext χ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hodd hev
      have h1 : (1 : ℂ) = -1 := hev.symm.trans hodd
      norm_num at h1
    · intro hnev
      rcases χ.even_or_odd with hev | hodd
      · exact absurd hev hnev
      · exact hodd
  have htot : ((Finset.univ : Finset (DirichletCharacter ℂ d)).filter (fun χ => χ.Even)).card +
      ((Finset.univ : Finset (DirichletCharacter ℂ d)).filter (fun χ => ¬χ.Even)).card =
      Nat.totient d := by
    have h1 := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (DirichletCharacter ℂ d))
      (fun χ => χ.Even) (fun _ => (1 : ℕ))
    simpa [card_dirichletCharacter_eq_totient d] using h1
  have hev := card_even_characters d hd
  rw [hfilt]
  omega

/-- For any divisor `k ∣ d` (`k ≠ 0`), the number of Dirichlet characters modulo `d` whose
    conductor divides `k` is exactly `φ(k)`. -/
theorem card_conductor_dvd_eq (d k : ℕ) [NeZero d] [NeZero k] (hk : k ∣ d) :
    ((Finset.univ : Finset (DirichletCharacter ℂ d)).filter (fun χ => χ.conductor ∣ k)).card =
      Nat.totient k := by
  have hbij : ((Finset.univ : Finset (DirichletCharacter ℂ d)).filter (fun χ => χ.conductor ∣ k)) =
      Finset.univ.image (DirichletCharacter.changeLevel (R := ℂ) hk) := by
    ext χ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hcond
      refine ⟨DirichletCharacter.changeLevel hcond χ.primitiveCharacter, ?_⟩
      rw [← DirichletCharacter.changeLevel_trans χ.primitiveCharacter hcond hk,
        DirichletCharacter.changeLevel_primitiveCharacter]
    · rintro ⟨ψ, rfl⟩
      rw [DirichletCharacter.conductor_changeLevel ψ hk]
      exact ψ.conductor_dvd_level
  rw [hbij, Finset.card_image_of_injective _ (DirichletCharacter.changeLevel_injective hk),
    card_dirichletCharacter_eq_totient k]

/-- Exact average log-conductor formula in prime-power geometric form. -/
private noncomputable def avgLogCondRaw (d : ℕ) : ℝ :=
  Real.log (d : ℝ) - ∑ p ∈ d.primeFactors,
    ((Nat.totient (p ^ d.factorization p) : ℝ)⁻¹ +
      ∑ j ∈ Finset.Ico 1 (d.factorization p), ((p ^ (d.factorization p - j) : ℕ) : ℝ)⁻¹) *
      Real.log (p : ℝ)

private lemma sum_log_conductor_eq_raw (d : ℕ) [NeZero d] :
    ∑ χ : DirichletCharacter ℂ d, Real.log (χ.conductor : ℝ) =
      (Nat.totient d : ℝ) * avgLogCondRaw d := by
  have hd0 : d ≠ 0 := NeZero.ne d
  have hlog_chi : ∀ χ : DirichletCharacter ℂ d,
      Real.log (χ.conductor : ℝ) = Real.log (d : ℝ) -
        ∑ p ∈ d.primeFactors, ((d.factorization p - χ.conductor.factorization p : ℕ) : ℝ) * Real.log (p : ℝ) := by
    intro χ
    have hq0 : χ.conductor ≠ 0 := χ.conductor_ne_zero
    have hdvd : χ.conductor ∣ d := χ.conductor_dvd_level
    have hquot_ne : d / χ.conductor ≠ 0 := Nat.div_ne_zero_iff_of_dvd hdvd |>.mpr ⟨hd0, hq0⟩
    have hmul : d = χ.conductor * (d / χ.conductor) := (Nat.mul_div_cancel' hdvd).symm
    have hlog_split : Real.log (d : ℝ) = Real.log (χ.conductor : ℝ) + Real.log ((d / χ.conductor : ℕ) : ℝ) := by
      conv_lhs => rw [hmul]
      push_cast
      exact Real.log_mul (by exact_mod_cast hq0) (by exact_mod_cast hquot_ne)
    have hfac : ((d / χ.conductor : ℕ) : ℝ) =
        ∏ p ∈ d.primeFactors, ((p : ℝ) ^ (d.factorization p - χ.conductor.factorization p)) := by
      have hprod : d / χ.conductor = ∏ p ∈ d.primeFactors, p ^ ((d / χ.conductor).factorization p) := by
        have h1 : d / χ.conductor = ∏ p ∈ (d / χ.conductor).factorization.support,
            p ^ ((d / χ.conductor).factorization p) := (Nat.prod_factorization_pow_eq_self hquot_ne).symm
        conv_lhs => rw [h1]
        have hsub_pf : (d / χ.conductor).factorization.support ⊆ d.primeFactors := by
          rw [Nat.support_factorization]
          exact Nat.primeFactors_mono (Nat.div_dvd_of_dvd hdvd) hd0
        exact Finset.prod_subset (f := fun p => p ^ ((d / χ.conductor).factorization p)) hsub_pf
          fun p _ hp => by rw [Finsupp.notMem_support_iff.mp hp, pow_zero]
      have hsub : ∀ p ∈ d.primeFactors, (d / χ.conductor).factorization p =
          d.factorization p - χ.conductor.factorization p := by
        intro p _
        rw [Nat.factorization_div hdvd]; rfl
      rw [hprod]
      push_cast
      exact Finset.prod_congr rfl fun p hp => by rw [hsub p hp]
    have hlog_quot : Real.log ((d / χ.conductor : ℕ) : ℝ) =
        ∑ p ∈ d.primeFactors, ((d.factorization p - χ.conductor.factorization p : ℕ) : ℝ) * Real.log (p : ℝ) := by
      rw [hfac, Real.log_prod]
      · refine Finset.sum_congr rfl fun p _ => Real.log_pow (p : ℝ) _
      · intro p hp
        have hp_pos : (0 : ℝ) < p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos
        positivity
    linarith
  simp_rw [hlog_chi, Finset.sum_sub_distrib, Finset.sum_const, card_dirichletCharacter_eq_totient d,
    nsmul_eq_mul]
  rw [Finset.sum_comm]
  unfold avgLogCondRaw
  rw [mul_sub, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun p hp => ?_
  have hp_prime : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
  set e : ℕ := d.factorization p with he_def
  have he_pos : 1 ≤ e := Nat.pos_of_ne_zero (by
    rw [he_def, ← Finsupp.mem_support_iff, Nat.support_factorization]; exact hp)
  have hcount : ∀ χ : DirichletCharacter ℂ d,
      ((e - χ.conductor.factorization p : ℕ) : ℝ) =
        ∑ j ∈ Finset.range e, if χ.conductor ∣ d / p ^ (e - j) then (1 : ℝ) else 0 := by
    intro χ
    have hiff : ∀ j ∈ Finset.range e, χ.conductor ∣ d / p ^ (e - j) ↔ χ.conductor.factorization p ≤ j := by
      intro j hj
      have hj_lt : j < e := Finset.mem_range.mp hj
      have hpe_dvd : p ^ (e - j) ∣ d := (Nat.pow_dvd_pow p (Nat.sub_le e j)).trans
        (Nat.ordProj_dvd d p)
      have hquot0 : d / p ^ (e - j) ≠ 0 :=
        (Nat.div_ne_zero_iff_of_dvd hpe_dvd).mpr ⟨hd0, pow_ne_zero _ hp_prime.ne_zero⟩
      rw [← Nat.factorization_le_iff_dvd χ.conductor_ne_zero hquot0]
      constructor
      · intro hle
        have hp_le := hle p
        rw [Nat.factorization_div hpe_dvd, Finsupp.tsub_apply, Nat.Prime.factorization_pow hp_prime,
          Finsupp.single_eq_same] at hp_le
        omega
      · intro hle r
        rw [Nat.factorization_div hpe_dvd, Finsupp.tsub_apply, Nat.Prime.factorization_pow hp_prime]
        by_cases hrp : r = p
        · subst hrp; rw [Finsupp.single_eq_same]; omega
        · rw [Finsupp.single_eq_of_ne hrp, Nat.sub_zero]
          exact (Nat.factorization_le_iff_dvd χ.conductor_ne_zero hd0).mpr χ.conductor_dvd_level r
    have hcard_eq : (∑ j ∈ Finset.range e, if χ.conductor ∣ d / p ^ (e - j) then (1 : ℝ) else 0) =
        ((Finset.Ico (χ.conductor.factorization p) e).card : ℝ) := by
      have hcongr : ∑ j ∈ Finset.range e, (if χ.conductor ∣ d / p ^ (e - j) then (1 : ℝ) else 0) =
          ∑ j ∈ Finset.range e, (if χ.conductor.factorization p ≤ j then (1 : ℝ) else 0) :=
        Finset.sum_congr rfl fun j hj => by
          by_cases h : χ.conductor.factorization p ≤ j
          · rw [ite_eq_left ((hiff j hj).mpr h), ite_eq_left h]
          · rw [ite_eq_right (fun h' => h ((hiff j hj).mp h')), ite_eq_right h]
      rw [hcongr, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      congr 1
      have hfilt : (Finset.range e).filter (fun j => χ.conductor.factorization p ≤ j) =
          Finset.Ico (χ.conductor.factorization p) e := by
        ext j; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico, and_comm]
      rw [hfilt]
    rw [hcard_eq, Nat.card_Ico]
  simp_rw [hcount, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hj_eval : ∀ j ∈ Finset.range e,
      ∑ χ : DirichletCharacter ℂ d, (if χ.conductor ∣ d / p ^ (e - j) then (1 : ℝ) else 0) * Real.log (p : ℝ) =
      (Nat.totient (d / p ^ (e - j)) : ℝ) * Real.log (p : ℝ) := by
    intro j _
    have hpe_dvd : p ^ (e - j) ∣ d := (Nat.pow_dvd_pow p (Nat.sub_le e j)).trans (Nat.ordProj_dvd d p)
    have hquot_dvd : d / p ^ (e - j) ∣ d := Nat.div_dvd_of_dvd hpe_dvd
    have hquot0 : d / p ^ (e - j) ≠ 0 :=
      (Nat.div_ne_zero_iff_of_dvd hpe_dvd).mpr ⟨hd0, pow_ne_zero _ hp_prime.ne_zero⟩
    have : NeZero (d / p ^ (e - j)) := ⟨hquot0⟩
    rw [← Finset.sum_mul, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one,
      card_conductor_dvd_eq d (d / p ^ (e - j)) hquot_dvd]
  rw [Finset.sum_congr rfl hj_eval, ← Finset.sum_mul]
  have hrange : Finset.range e = insert 0 (Finset.Ico 1 e) := by
    ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
  rw [hrange, Finset.sum_insert (by simp)]
  have hcop : (d / p ^ e).Coprime (p ^ e) := (Nat.coprime_ordCompl hp_prime hd0).symm.pow_right e
  have hd_eq : (d / p ^ e) * p ^ e = d := Nat.div_mul_cancel (Nat.ordProj_dvd d p)
  have hphi_split : Nat.totient d = Nat.totient (d / p ^ e) * Nat.totient (p ^ e) := by
    conv_lhs => rw [← hd_eq]
    exact Nat.totient_mul hcop
  have hphi_pe_pos : (0 : ℝ) < Nat.totient (p ^ e) := by
    exact_mod_cast Nat.totient_pos.mpr (pow_pos hp_prime.pos e)
  have h0_eq : (Nat.totient (d / p ^ (e - 0)) : ℝ) = (Nat.totient d : ℝ) * (Nat.totient (p ^ e) : ℝ)⁻¹ := by
    rw [Nat.sub_zero]
    have h1 : (Nat.totient d : ℝ) = (Nat.totient (d / p ^ e) : ℝ) * (Nat.totient (p ^ e) : ℝ) := by
      exact_mod_cast hphi_split
    rw [h1, mul_inv_cancel_right₀ hphi_pe_pos.ne']
  have hj_eq : ∀ j ∈ Finset.Ico 1 e,
      (Nat.totient (d / p ^ (e - j)) : ℝ) = (Nat.totient d : ℝ) * ((p ^ (e - j) : ℕ) : ℝ)⁻¹ := by
    intro j hj
    have hj1 : 1 ≤ j := (Finset.mem_Ico.mp hj).1
    have hje : j < e := (Finset.mem_Ico.mp hj).2
    have hdiv_eq : d / p ^ (e - j) = (d / p ^ e) * p ^ j := by
      have hpow : p ^ e = p ^ j * p ^ (e - j) := by rw [← pow_add, Nat.add_sub_of_le hje.le]
      have h1 : d = ((d / p ^ e) * p ^ j) * p ^ (e - j) := by
        calc d = (d / p ^ e) * p ^ e := hd_eq.symm
          _ = (d / p ^ e) * (p ^ j * p ^ (e - j)) := by rw [hpow]
          _ = ((d / p ^ e) * p ^ j) * p ^ (e - j) := by ring
      exact Nat.div_eq_of_eq_mul_left (pow_pos hp_prime.pos _) h1
    have hcop_j : (d / p ^ e).Coprime (p ^ j) :=
      (Nat.Coprime.coprime_dvd_right (dvd_pow_self p (Nat.ne_of_gt he_pos)) hcop).pow_right j
    have hphi_j : Nat.totient (d / p ^ (e - j)) = Nat.totient (d / p ^ e) * Nat.totient (p ^ j) := by
      rw [hdiv_eq, Nat.totient_mul hcop_j]
    have hphi_pow : Nat.totient (p ^ e) = Nat.totient (p ^ j) * p ^ (e - j) := by
      rw [Nat.totient_prime_pow hp_prime he_pos, Nat.totient_prime_pow hp_prime hj1]
      have : p ^ (e - 1) = p ^ (j - 1) * p ^ (e - j) := by rw [← pow_add]; congr 1; omega
      rw [this]; ring
    have hphi_d : Nat.totient d = Nat.totient (d / p ^ (e - j)) * p ^ (e - j) := by
      rw [hphi_split, hphi_j, hphi_pow]; ring
    have hpj_pos : (0 : ℝ) < (p ^ (e - j) : ℕ) := by exact_mod_cast pow_pos hp_prime.pos _
    have hphi_dR : (Nat.totient d : ℝ) = (Nat.totient (d / p ^ (e - j)) : ℝ) * ((p ^ (e - j) : ℕ) : ℝ) := by
      exact_mod_cast hphi_d
    rw [hphi_dR, mul_inv_cancel_right₀ hpj_pos.ne']
  rw [h0_eq, Finset.sum_congr rfl hj_eq, ← Finset.mul_sum, ← mul_add]
  ring

private lemma avgLogCondRaw_eq (d : ℕ) [NeZero d] :
    avgLogCondRaw d = Real.log (d : ℝ) - ∑ p ∈ d.primeFactors, Real.log (p : ℝ) / ((p : ℝ) - 1) := by
  unfold avgLogCondRaw
  congr 1
  refine Finset.sum_congr rfl fun p hp => ?_
  have hp_prime : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp_prime.two_le
  set e : ℕ := d.factorization p with he_def
  have he_pos : 1 ≤ e := Nat.pos_of_ne_zero (by
    rw [he_def, ← Finsupp.mem_support_iff, Nat.support_factorization]; exact hp)
  have hgeom : (Nat.totient (p ^ e) : ℝ)⁻¹ +
      ∑ j ∈ Finset.Ico 1 e, ((p ^ (e - j) : ℕ) : ℝ)⁻¹ = ((p : ℝ) - 1)⁻¹ := by
    have hphi : (Nat.totient (p ^ e) : ℝ) = ((p : ℝ) - 1) * (p : ℝ) ^ (e - 1) := by
      have h1 := Nat.totient_prime_pow hp_prime he_pos
      have h1R : (Nat.totient (p ^ e) : ℝ) = ((p ^ (e - 1) : ℕ) : ℝ) * ((p - 1 : ℕ) : ℝ) := by
        exact_mod_cast h1
      rw [h1R, Nat.cast_pow, Nat.cast_sub hp_prime.one_le, Nat.cast_one]; ring
    have hsum_eq : ∑ j ∈ Finset.Ico 1 e, ((p ^ (e - j) : ℕ) : ℝ)⁻¹ =
        (1 - ((p : ℝ) ^ (e - 1))⁻¹) / ((p : ℝ) - 1) := by
      have hbij : Finset.Ico 1 e = (Finset.range (e - 1)).image (fun i => e - 1 - i) := by
        ext j
        simp only [Finset.mem_Ico, Finset.mem_image, Finset.mem_range]
        constructor
        · intro ⟨h1, h2⟩; exact ⟨e - 1 - j, by omega, by omega⟩
        · rintro ⟨i, hi, rfl⟩; omega
      have hinj : Set.InjOn (fun i : ℕ => e - 1 - i) (Finset.range (e - 1) : Set ℕ) := by
        intro a ha b hb hab
        simp only [Finset.mem_coe, Finset.mem_range] at ha hb
        dsimp only at hab
        omega
      rw [hbij, Finset.sum_image hinj]
      have hcongr : ∑ i ∈ Finset.range (e - 1), ((p ^ (e - (e - 1 - i)) : ℕ) : ℝ)⁻¹ =
          ((p : ℝ)⁻¹) * ∑ i ∈ Finset.range (e - 1), ((p : ℝ)⁻¹) ^ i := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hi' : i < e - 1 := Finset.mem_range.mp hi
        have hexp : e - (e - 1 - i) = i + 1 := by omega
        rw [hexp, Nat.cast_pow, pow_succ, mul_inv, inv_pow, mul_comm]
      rw [hcongr, geom_sum_eq (by
        intro h; have hp1 : (p : ℝ) = 1 := inv_eq_one.mp h; linarith)]
      have hp0 : (p : ℝ) ≠ 0 := by linarith
      have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
      have h1mp : 1 - (p : ℝ) ≠ 0 := by linarith
      have h1p : (p : ℝ)⁻¹ - 1 ≠ 0 := by
        intro h
        have h1 : (p : ℝ)⁻¹ = 1 := by linarith
        have h2 : (p : ℝ) = 1 := inv_eq_one.mp h1
        linarith
      have hpow : (p : ℝ) ^ (e - 1) ≠ 0 := by positivity
      rw [inv_pow]
      field_simp [hp0, hp1, h1mp, h1p, hpow]
      ring
    rw [hphi, hsum_eq]
    have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
    have hpow : (p : ℝ) ^ (e - 1) ≠ 0 := by positivity
    field_simp [hp1, hpow]
    ring
  rw [hgeom, div_eq_mul_inv, mul_comm]

/-- **Exact Average Log-Conductor Identity**:
    `∑ χ : DirichletCharacter ℂ d, log (cond χ) = φ(d) * (log d - ∑_{p ∣ d} log p / (p - 1))`. -/
theorem sum_log_conductor_eq_prime_sum (d : ℕ) [NeZero d] :
    ∑ χ : DirichletCharacter ℂ d, Real.log (χ.conductor : ℝ) =
      (Nat.totient d : ℝ) *
        (Real.log (d : ℝ) - ∑ p ∈ d.primeFactors, Real.log (p : ℝ) / ((p : ℝ) - 1)) := by
  rw [sum_log_conductor_eq_raw d, avgLogCondRaw_eq d]

/-- Upper bound `∑ χ : DirichletCharacter ℂ d, log (cond χ) ≤ φ(d) * log d`. -/
theorem sum_log_conductor_le (d : ℕ) [NeZero d] :
    ∑ χ : DirichletCharacter ℂ d, Real.log (χ.conductor : ℝ) ≤
      (Nat.totient d : ℝ) * Real.log (d : ℝ) := by
  rw [sum_log_conductor_eq_prime_sum d]
  have hsum_nonneg : 0 ≤ ∑ p ∈ d.primeFactors, Real.log (p : ℝ) / ((p : ℝ) - 1) := by
    refine Finset.sum_nonneg fun p hp => ?_
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    exact div_nonneg (Real.log_nonneg (by linarith)) (by linarith)
  have hphi_nonneg : (0 : ℝ) ≤ Nat.totient d := Nat.cast_nonneg _
  nlinarith

end GoldbachCircleToolkit.DirichletCharacterCounting
