/-
Copyright (c) 2026 waw129420-tech. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

L2 General Pure-Mathlib Analytic Number Theory Toolkit:
Character-Averaged Logarithmic Derivative Bounds for Dirichlet L-Functions,
Imprimitive-to-Primitive Euler Factor Difference Bounds, and Euler-Weight Monotonicity.

Provides:
1. `sum_re_logDeriv_LFunction_le_zero`: for any modulus `d ≥ 1` and real `σ > 1`,
   `∑_{χ mod d} Re(L'/L(σ, χ)) ≤ 0` via character orthogonality and `Λ(n) ≥ 0`.
2. `re_logDeriv_prim_sub_LFunction_le`: for any `χ mod d` and real `σ > 1`,
   `Re(L'/L(σ, χ*) - L'/L(σ, χ)) ≤ ∑_{p ∣ d, p ∤ cond(χ)} log(p) / (p^σ - 1)`
   (with `χ* = ζ` when `χ = 1` and `χ* = χ.primitiveCharacter` when `χ ≠ 1`).
3. `sum_re_logDeriv_prim_le`: combined character-sum upper bound for induced primitive
   logarithmic derivatives at real `σ > 1`.
4. `div_p_rpow_sub_one_antitone`: monotonicity of `u ↦ u / (p^(u + 1/2) - 1)` for
   `p ≥ 3` and `u ≥ 4/5`.

Pure Mathlib, zero external axioms.
-/
import Mathlib

open Complex ArithmeticFunction Finset
open scoped BigOperators Classical

namespace GoldbachCircleToolkit.DirichletLogDerivAveraging

/-- Character-sum non-positivity of the logarithmic derivative of Dirichlet L-functions
on the real axis `σ > 1`:
`∑_{χ mod d} Re(L'(σ, χ) / L(σ, χ)) ≤ 0`. -/
theorem sum_re_logDeriv_LFunction_le_zero (d : ℕ) [NeZero d] {σ : ℝ} (hσ : 1 < σ) :
    ∑ χ : DirichletCharacter ℂ d, (logDeriv (DirichletCharacter.LFunction χ) (σ : ℂ)).re ≤ 0 := by
  have hre : 1 < (σ : ℂ).re := by simp; linarith
  have htw : ∀ χ : DirichletCharacter ℂ d,
      -logDeriv (DirichletCharacter.LFunction χ) (σ : ℂ) =
        LSeries (fun n => χ (n : ZMod d) * (Λ n : ℂ)) (σ : ℂ) := fun χ => by
    rw [logDeriv_apply, χ.deriv_LFunction_eq_deriv_LSeries hre, χ.LFunction_eq_LSeries hre, ← neg_div]
    exact (χ.LSeries_twist_vonMangoldt_eq hre).symm
  have hneg : 0 ≤ ∑ χ : DirichletCharacter ℂ d, (-logDeriv (DirichletCharacter.LFunction χ) (σ : ℂ)).re := by
    simp_rw [htw]
    have hsum : ∀ χ : DirichletCharacter ℂ d,
        Summable (fun n : ℕ => LSeries.term (fun k => χ (k : ZMod d) * (Λ k : ℂ)) (σ : ℂ) n) :=
      fun χ => χ.LSeriesSummable_twist_vonMangoldt hre
    have hswap : (∑ χ : DirichletCharacter ℂ d, LSeries (fun n => χ (n : ZMod d) * (Λ n : ℂ)) (σ : ℂ)) =
        ∑' n : ℕ, ∑ χ : DirichletCharacter ℂ d, LSeries.term (fun k => χ (k : ZMod d) * (Λ k : ℂ)) (σ : ℂ) n :=
      (hasSum_sum fun χ _ => (hsum χ).hasSum).tsum_eq.symm
    have hsum_tot : Summable (fun n : ℕ => ∑ χ : DirichletCharacter ℂ d,
        LSeries.term (fun k => χ (k : ZMod d) * (Λ k : ℂ)) (σ : ℂ) n) :=
      summable_sum fun χ _ => hsum χ
    rw [← Complex.re_sum, hswap, Complex.re_tsum hsum_tot]
    refine tsum_nonneg fun n => ?_
    by_cases hn0 : n = 0
    · subst hn0; simp [LSeries.term_zero]
    · have hn_pos : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn0
      have hterm : (∑ χ : DirichletCharacter ℂ d, LSeries.term (fun k => χ (k : ZMod d) * (Λ k : ℂ)) (σ : ℂ) n) =
          ((Λ n / (n : ℝ) ^ σ : ℝ) : ℂ) * ∑ χ : DirichletCharacter ℂ d, χ (n : ZMod d) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun χ _ => ?_
        rw [LSeries.term_of_ne_zero hn0, ← Complex.ofReal_natCast n, ← Complex.ofReal_cpow hn_pos.le]
        push_cast; ring
      rw [hterm]
      have h1u : IsUnit (1 : ZMod d) := isUnit_one
      have h1inv : (1 : ZMod d)⁻¹ = 1 := by
        have := ZMod.mul_inv_of_unit (1 : ZMod d) h1u; rwa [one_mul] at this
      have horth := DirichletCharacter.sum_char_inv_mul_char_eq (R := ℂ) (n := d) h1u (n : ZMod d)
      simp only [h1inv, map_one, one_mul] at horth
      rw [horth]
      split_ifs
      · rw [← Complex.ofReal_natCast, ← Complex.ofReal_mul, Complex.ofReal_re]
        exact mul_nonneg (div_nonneg vonMangoldt_nonneg (by positivity)) (Nat.cast_nonneg _)
      · simp
  simp only [Complex.neg_re, Finset.sum_neg_distrib] at hneg
  linarith

/-- Explicit Euler-factor upper bound on the real-part difference between the logarithmic
derivative of the inducing primitive L-function (or `riemannZeta` for `χ = 1`) and
`DirichletCharacter.LFunction χ` at real `σ > 1`:
`Re(L'/L(σ, χ*) - L'/L(σ, χ)) ≤ ∑_{p ∣ d, p ∤ cond(χ)} log(p) / (p^σ - 1)`. -/
theorem re_logDeriv_prim_sub_LFunction_le (d : ℕ) [NeZero d] (χ : DirichletCharacter ℂ d)
    {σ : ℝ} (hσ : 1 < σ) :
    (have : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩;
      (if χ = 1 then (logDeriv riemannZeta (σ : ℂ)).re
       else (logDeriv (DirichletCharacter.LFunction χ.primitiveCharacter) (σ : ℂ)).re) -
      (logDeriv (DirichletCharacter.LFunction χ) (σ : ℂ)).re) ≤
      ∑ p ∈ d.primeFactors.filter (fun p => ¬p ∣ χ.conductor),
        Real.log (p : ℝ) / ((p : ℝ) ^ σ - 1) := by
  have hd0 : d ≠ 0 := NeZero.ne d
  have hre : 1 < (σ : ℂ).re := by simp; linarith
  have : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  let a_prim : ℕ → ℂ := fun n =>
    (if χ = 1 then (1 : ℂ) else χ.primitiveCharacter (n : ZMod χ.conductor)) * (Λ n : ℂ)
  have hprim_eq : -LSeries a_prim (σ : ℂ) =
      if χ = 1 then logDeriv riemannZeta (σ : ℂ)
      else logDeriv (DirichletCharacter.LFunction χ.primitiveCharacter) (σ : ℂ) := by
    by_cases hχ1 : χ = 1
    · simp only [hχ1, ↓reduceIte]
      have ha : a_prim = fun n => (Λ n : ℂ) := by ext n; simp [a_prim, hχ1]
      rw [ha, LSeries_vonMangoldt_eq_deriv_riemannZeta_div hre, neg_div, neg_neg, logDeriv_apply]
    · simp only [hχ1, ↓reduceIte]
      have ha : a_prim = fun n : ℕ => χ.primitiveCharacter (n : ZMod χ.conductor) * (Λ n : ℂ) := by
        funext n; simp [a_prim, hχ1]
      rw [ha, logDeriv_apply, χ.primitiveCharacter.deriv_LFunction_eq_deriv_LSeries hre,
        χ.primitiveCharacter.LFunction_eq_LSeries hre]
      have htw : LSeries (fun n : ℕ => χ.primitiveCharacter (n : ZMod χ.conductor) * (Λ n : ℂ)) (σ : ℂ) =
          -deriv (LSeries fun x => χ.primitiveCharacter x) (σ : ℂ) /
            LSeries (fun x => χ.primitiveCharacter x) (σ : ℂ) :=
        χ.primitiveCharacter.LSeries_twist_vonMangoldt_eq hre
      rw [htw]; ring
  have hchi_eq : -LSeries (fun n : ℕ => χ (n : ZMod d) * (Λ n : ℂ)) (σ : ℂ) =
      logDeriv (DirichletCharacter.LFunction χ) (σ : ℂ) := by
    rw [logDeriv_apply, χ.deriv_LFunction_eq_deriv_LSeries hre, χ.LFunction_eq_LSeries hre]
    have htw : LSeries (fun n : ℕ => χ (n : ZMod d) * (Λ n : ℂ)) (σ : ℂ) =
        -deriv (LSeries fun x => χ x) (σ : ℂ) / LSeries (fun x => χ x) (σ : ℂ) :=
      χ.LSeries_twist_vonMangoldt_eq hre
    rw [htw]; ring
  have hs_prim : Summable (fun n => LSeries.term a_prim (σ : ℂ) n) := by
    by_cases hχ1 : χ = 1
    · have ha : a_prim = fun n : ℕ => (Λ n : ℂ) := by funext n; simp [a_prim, hχ1]
      rw [ha]; exact LSeriesSummable_vonMangoldt hre
    · have ha : a_prim = fun n : ℕ => χ.primitiveCharacter (n : ZMod χ.conductor) * (Λ n : ℂ) := by
        funext n; simp [a_prim, hχ1]
      rw [ha]; exact χ.primitiveCharacter.LSeriesSummable_twist_vonMangoldt hre
  have hs_chi : Summable (fun n => LSeries.term (fun k => χ (k : ZMod d) * (Λ k : ℂ)) (σ : ℂ) n) :=
    χ.LSeriesSummable_twist_vonMangoldt hre
  have hdiff_eq : (if χ = 1 then (logDeriv riemannZeta (σ : ℂ)).re
       else (logDeriv (DirichletCharacter.LFunction χ.primitiveCharacter) (σ : ℂ)).re) -
      (logDeriv (DirichletCharacter.LFunction χ) (σ : ℂ)).re =
      (∑' n : ℕ, (LSeries.term (fun k => χ (k : ZMod d) * (Λ k : ℂ)) (σ : ℂ) n -
        LSeries.term a_prim (σ : ℂ) n)).re := by
    have hif_re : (if χ = 1 then (logDeriv riemannZeta (σ : ℂ)).re
        else (logDeriv (DirichletCharacter.LFunction χ.primitiveCharacter) (σ : ℂ)).re) =
        (if χ = 1 then logDeriv riemannZeta (σ : ℂ)
        else logDeriv (DirichletCharacter.LFunction χ.primitiveCharacter) (σ : ℂ)).re := by
      split_ifs <;> rfl
    rw [hif_re, ← hprim_eq, ← hchi_eq, ← Complex.sub_re, sub_neg_eq_add, neg_add_eq_sub,
      LSeries, LSeries, ← hs_chi.tsum_sub hs_prim]
  rw [hdiff_eq]
  have hdom : Summable (fun n : ℕ => if ¬n.Coprime d ∧ n.Coprime χ.conductor then Λ n / (n : ℝ) ^ σ else 0) := by
    have hvm := (LSeriesSummable_vonMangoldt hre).norm
    refine hvm.of_nonneg_of_le (fun n => by split_ifs <;> positivity) fun n => ?_
    rw [LSeries.norm_term_eq]
    split_ifs with hcond hn0
    · subst hn0; simp
    · simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg vonMangoldt_nonneg, ofReal_re]
      exact le_rfl
    · exact le_rfl
    · positivity
  have hterm_le : ∀ n : ℕ,
      ‖LSeries.term (fun k => χ (k : ZMod d) * (Λ k : ℂ)) (σ : ℂ) n - LSeries.term a_prim (σ : ℂ) n‖ ≤
        if ¬n.Coprime d ∧ n.Coprime χ.conductor then Λ n / (n : ℝ) ^ σ else 0 := by
    intro n
    by_cases hn0 : n = 0
    · subst hn0; simp [LSeries.term_zero]
    · rw [LSeries.term_of_ne_zero hn0, LSeries.term_of_ne_zero hn0, ← sub_div, norm_div,
        ← Complex.ofReal_natCast n,
        Complex.norm_cpow_eq_rpow_re_of_pos (by exact_mod_cast Nat.pos_of_ne_zero hn0),
        ofReal_re]
      by_cases hcop_d : n.Coprime d
      · have hzero : χ (n : ZMod d) * (Λ n : ℂ) - a_prim n = 0 := by
          dsimp [a_prim]
          by_cases hχ1 : χ = 1
          · simp only [hχ1, ↓reduceIte, MulChar.one_apply ((ZMod.isUnit_iff_coprime n d).mpr hcop_d)]
            ring
          · simp only [hχ1, ↓reduceIte]
            have heq := χ.primitiveCharacter_apply_of_isCoprime (Nat.isCoprime_iff_coprime.mpr hcop_d)
            have heq' : χ.primitiveCharacter (n : ZMod χ.conductor) = χ (n : ZMod d) := by
              simpa using heq
            rw [heq']; ring
        rw [hzero, norm_zero, zero_div]; split_ifs <;> positivity
      · have hnu_d : ¬IsUnit (n : ZMod d) := fun hu => hcop_d ((ZMod.isUnit_iff_coprime n d).mp hu)
        rw [MulChar.map_nonunit χ hnu_d, zero_mul, zero_sub, norm_neg]
        by_cases hcop_q : n.Coprime χ.conductor
        · rw [ite_eq_left ⟨hcop_d, hcop_q⟩]
          apply div_le_div_of_nonneg_right _ (by positivity)
          dsimp [a_prim]
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg vonMangoldt_nonneg]
          have h1 : ‖if χ = 1 then (1 : ℂ) else χ.primitiveCharacter (n : ZMod χ.conductor)‖ ≤ 1 := by
            split_ifs
            · simp
            · exact χ.primitiveCharacter.norm_le_one _
          exact (mul_le_mul_of_nonneg_right h1 vonMangoldt_nonneg).trans (by linarith)
        · have hχ1 : χ ≠ 1 := by
            intro h1
            have : χ.conductor = 1 := by rw [h1]; exact DirichletCharacter.conductor_one
            rw [this] at hcop_q
            exact hcop_q (Nat.coprime_one_right n)
          have hnu_q : ¬IsUnit (n : ZMod χ.conductor) := fun hu =>
            hcop_q ((ZMod.isUnit_iff_coprime n χ.conductor).mp hu)
          dsimp [a_prim]
          simp only [hχ1, ↓reduceIte, MulChar.map_nonunit χ.primitiveCharacter hnu_q,
            zero_mul, norm_zero, zero_div]
          split_ifs <;> positivity
  have hns := hdom.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_le
  have hre_le : (∑' n : ℕ, (LSeries.term (fun k => χ (k : ZMod d) * (Λ k : ℂ)) (σ : ℂ) n -
      LSeries.term a_prim (σ : ℂ) n)).re ≤
      ∑' n : ℕ, (if ¬n.Coprime d ∧ n.Coprime χ.conductor then Λ n / (n : ℝ) ^ σ else 0) :=
    (Complex.re_le_norm _).trans ((norm_tsum_le_tsum_norm hns).trans (hns.tsum_le_tsum hterm_le hdom))
  refine hre_le.trans ?_
  refine hdom.tsum_le_of_sum_le fun s => ?_
  have hpt : ∀ n ∈ s, (if ¬n.Coprime d ∧ n.Coprime χ.conductor then Λ n / (n : ℝ) ^ σ else 0) ≤
      ∑ p ∈ d.primeFactors.filter (fun p => ¬p ∣ χ.conductor),
        ∑ k ∈ Finset.Ico 1 (s.sup id + 1),
          if n = p ^ k then Real.log (p : ℝ) / ((p : ℝ) ^ σ) ^ k else 0 := by
    intro n hn
    split_ifs with hcond
    · by_cases hpp : IsPrimePow n
      · rcases hpp with ⟨p, k, hp_nat, hk_pos, rfl⟩
        have hp_prime : Nat.Prime p := Nat.prime_iff.mpr hp_nat
        have hp_dvd : p ∣ d := by
          have hnotp : ¬Nat.Coprime p d := fun hc => hcond.1 (hc.pow_left k)
          exact not_not.mp (hp_prime.coprime_iff_not_dvd.not.mp hnotp)
        have hp_ndvd_q : ¬p ∣ χ.conductor := by
          intro hdiv
          have hcop_p : Nat.Coprime p χ.conductor :=
            Nat.Coprime.coprime_dvd_left (dvd_pow_self p hk_pos.ne') hcond.2
          exact hp_prime.coprime_iff_not_dvd.mp hcop_p hdiv
        have hp_mem : p ∈ d.primeFactors.filter (fun p => ¬p ∣ χ.conductor) :=
          Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp_prime, hp_dvd, hd0⟩, hp_ndvd_q⟩
        have hk_mem : k ∈ Finset.Ico 1 (s.sup id + 1) := by
          have hkn : k < p ^ k :=
            Nat.lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_left hp_prime.two_le k)
          have hns : p ^ k ≤ s.sup id := Finset.le_sup (f := id) hn
          exact Finset.mem_Ico.mpr ⟨hk_pos, by omega⟩
        have hΛ : Λ (p ^ k) = Real.log (p : ℝ) := by
          rw [vonMangoldt_apply_pow hk_pos.ne', vonMangoldt_apply_prime hp_prime]
        have hpow : ((p ^ k : ℕ) : ℝ) ^ σ = ((p : ℝ) ^ σ) ^ k := by
          rw [Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg p),
            mul_comm (k : ℝ) σ, Real.rpow_mul (Nat.cast_nonneg p), Real.rpow_natCast]
        rw [hΛ, hpow]
        have hsingle : Real.log (p : ℝ) / ((p : ℝ) ^ σ) ^ k ≤
            ∑ k' ∈ Finset.Ico 1 (s.sup id + 1),
              if p ^ k = p ^ k' then Real.log (p : ℝ) / ((p : ℝ) ^ σ) ^ k' else 0 := by
          have hle := Finset.single_le_sum (f := fun k' =>
            if p ^ k = p ^ k' then Real.log (p : ℝ) / ((p : ℝ) ^ σ) ^ k' else 0)
            (fun _ _ => by
              split_ifs
              · exact div_nonneg (Real.log_nonneg (by exact_mod_cast hp_prime.one_le)) (by positivity)
              · exact le_rfl)
            hk_mem
          simpa using hle
        exact hsingle.trans (Finset.single_le_sum
          (f := fun p' => ∑ k' ∈ Finset.Ico 1 (s.sup id + 1),
            if p ^ k = p' ^ k' then Real.log (p' : ℝ) / ((p' : ℝ) ^ σ) ^ k' else 0)
          (fun p' hp' => Finset.sum_nonneg fun _ _ => by
            split_ifs
            · have hpp' := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp').1
              exact div_nonneg (Real.log_nonneg (by exact_mod_cast hpp'.one_le)) (by positivity)
            · exact le_rfl) hp_mem)
      · rw [vonMangoldt_eq_zero_iff.mpr hpp, zero_div]
        refine Finset.sum_nonneg fun p' hp' => Finset.sum_nonneg fun _ _ => by
          split_ifs
          · have hpp' := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp').1
            exact div_nonneg (Real.log_nonneg (by exact_mod_cast hpp'.one_le)) (by positivity)
          · exact le_rfl
    · refine Finset.sum_nonneg fun p' hp' => Finset.sum_nonneg fun _ _ => by
        split_ifs
        · have hpp' := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp').1
          exact div_nonneg (Real.log_nonneg (by exact_mod_cast hpp'.one_le)) (by positivity)
        · exact le_rfl
  refine (Finset.sum_le_sum hpt).trans ?_
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun p hp => ?_
  have hp_prime : Nat.Prime p := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp_prime.two_le
  have hpσ_gt : (1 : ℝ) < (p : ℝ) ^ σ := Real.one_lt_rpow (by linarith) (by linarith)
  rw [Finset.sum_comm]
  have hstep1 : ∑ k ∈ Finset.Ico 1 (s.sup id + 1), ∑ n ∈ s,
      (if n = p ^ k then Real.log (p : ℝ) / ((p : ℝ) ^ σ) ^ k else 0) ≤
      ∑ k ∈ Finset.Ico 1 (s.sup id + 1), Real.log (p : ℝ) / ((p : ℝ) ^ σ) ^ k := by
    refine Finset.sum_le_sum fun k _ => ?_
    have hcard : (s.filter (fun n => n = p ^ k)).card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb =>
      (Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hcardR : ((s.filter (fun n => n = p ^ k)).card : ℝ) ≤ 1 := by exact_mod_cast hcard
    have hnn : 0 ≤ Real.log (p : ℝ) / ((p : ℝ) ^ σ) ^ k :=
      div_nonneg (Real.log_nonneg (by linarith)) (by positivity)
    nlinarith
  refine hstep1.trans ?_
  have hgeom_sum : Summable (fun k : ℕ => ((p : ℝ) ^ σ)⁻¹ ^ k) :=
    summable_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hpσ_gt)
  have hshift : ∑ k ∈ Finset.Ico 1 (s.sup id + 1), Real.log (p : ℝ) / ((p : ℝ) ^ σ) ^ k =
      Real.log (p : ℝ) * ((p : ℝ) ^ σ)⁻¹ * ∑ j ∈ Finset.range (s.sup id), ((p : ℝ) ^ σ)⁻¹ ^ j := by
    rw [Finset.mul_sum]
    have hbij : Finset.Ico 1 (s.sup id + 1) = (Finset.range (s.sup id)).image (· + 1) := by
      ext k; simp only [Finset.mem_Ico, Finset.mem_image, Finset.mem_range]
      constructor
      · intro ⟨h1, h2⟩; exact ⟨k - 1, by omega, by omega⟩
      · rintro ⟨j, hj, rfl⟩; omega
    rw [hbij, Finset.sum_image (fun _ _ _ _ h => Nat.succ.inj h)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [pow_succ, div_eq_mul_inv, inv_pow, mul_inv]; ring
  rw [hshift]
  have hpart : ∑ j ∈ Finset.range (s.sup id), ((p : ℝ) ^ σ)⁻¹ ^ j ≤
      ∑' j : ℕ, ((p : ℝ) ^ σ)⁻¹ ^ j :=
    hgeom_sum.sum_le_tsum _ fun _ _ => by positivity
  have htsum : ∑' j : ℕ, ((p : ℝ) ^ σ)⁻¹ ^ j = (1 - ((p : ℝ) ^ σ)⁻¹)⁻¹ :=
    tsum_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hpσ_gt)
  rw [htsum] at hpart
  have hlogp0 : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by linarith)
  calc Real.log (p : ℝ) * ((p : ℝ) ^ σ)⁻¹ * ∑ j ∈ Finset.range (s.sup id), ((p : ℝ) ^ σ)⁻¹ ^ j
      ≤ Real.log (p : ℝ) * ((p : ℝ) ^ σ)⁻¹ * (1 - ((p : ℝ) ^ σ)⁻¹)⁻¹ :=
        mul_le_mul_of_nonneg_left hpart (by positivity)
    _ = Real.log (p : ℝ) / ((p : ℝ) ^ σ - 1) := by
        have h1 : (p : ℝ) ^ σ ≠ 0 := by positivity
        have h2 : (p : ℝ) ^ σ - 1 ≠ 0 := by linarith
        have h3 : 1 - ((p : ℝ) ^ σ)⁻¹ ≠ 0 := by
          intro h; have : ((p : ℝ) ^ σ)⁻¹ = 1 := by linarith
          have : (p : ℝ) ^ σ = 1 := inv_eq_one.mp this
          linarith
        field_simp [h1, h2, h3]

/-- Combined character-sum upper bound for the logarithmic derivatives of the inducing
primitive L-functions (and `riemannZeta` for `χ = 1`) at real `σ > 1`. -/
theorem sum_re_logDeriv_prim_le (d : ℕ) [NeZero d] {σ : ℝ} (hσ : 1 < σ) :
    ∑ χ : DirichletCharacter ℂ d,
      (have : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩;
        if χ = 1 then (logDeriv riemannZeta (σ : ℂ)).re
        else (logDeriv (DirichletCharacter.LFunction χ.primitiveCharacter) (σ : ℂ)).re) ≤
      ∑ χ : DirichletCharacter ℂ d,
        ∑ p ∈ d.primeFactors.filter (fun p => ¬p ∣ χ.conductor),
          Real.log (p : ℝ) / ((p : ℝ) ^ σ - 1) := by
  have hsum_diff :
      (∑ χ : DirichletCharacter ℂ d,
        ((have : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩;
          if χ = 1 then (logDeriv riemannZeta (σ : ℂ)).re
          else (logDeriv (DirichletCharacter.LFunction χ.primitiveCharacter) (σ : ℂ)).re) -
        (logDeriv (DirichletCharacter.LFunction χ) (σ : ℂ)).re)) ≤
      ∑ χ : DirichletCharacter ℂ d,
        ∑ p ∈ d.primeFactors.filter (fun p => ¬p ∣ χ.conductor),
          Real.log (p : ℝ) / ((p : ℝ) ^ σ - 1) :=
    Finset.sum_le_sum fun χ _ => re_logDeriv_prim_sub_LFunction_le d χ hσ
  rw [Finset.sum_sub_distrib] at hsum_diff
  have hnonpos := sum_re_logDeriv_LFunction_le_zero d hσ
  linarith

/-- Monotonicity of the Euler-factor weight `u ↦ u / (p ^ (u + 1 / 2) - 1)` for `p ≥ 3`
and `4 / 5 ≤ u1 ≤ u2`. -/
theorem div_p_rpow_sub_one_antitone {p : ℕ} (hp : 3 ≤ p) {u1 u2 : ℝ}
    (hu1 : 4 / 5 ≤ u1) (hle : u1 ≤ u2) :
    u2 / ((p : ℝ) ^ (u2 + 1 / 2) - 1) ≤ u1 / ((p : ℝ) ^ (u1 + 1 / 2) - 1) := by
  have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast hp
  have hp_pos : (0 : ℝ) < p := by linarith
  have hlog3 : 21 / 20 ≤ Real.log (3 : ℝ) := by
    have hexp : Real.exp (21 : ℝ) ≤ (3 : ℝ) ^ (20 : ℕ) := by
      have h1 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
      have h2 : Real.exp (21 : ℝ) = (Real.exp 1) ^ (21 : ℕ) := by
        rw [← Real.exp_nat_mul]; norm_num
      rw [h2]
      calc (Real.exp 1) ^ (21 : ℕ) ≤ (2.7182818286 : ℝ) ^ (21 : ℕ) :=
            pow_le_pow_left₀ (Real.exp_pos 1).le h1.le 21
        _ ≤ (3 : ℝ) ^ (20 : ℕ) := by norm_num
    have hlog := Real.log_le_log (Real.exp_pos 21) hexp
    rw [Real.log_exp, Real.log_pow] at hlog
    push_cast at hlog
    linarith
  have hlogp : 21 / 20 ≤ Real.log (p : ℝ) := hlog3.trans (Real.log_le_log (by norm_num) hp3)
  let g : ℝ → ℝ := fun u => ((p : ℝ) ^ (u + 1 / 2) - 1) / u
  have hg_deriv : ∀ u : ℝ, 4 / 5 ≤ u →
      HasDerivAt g (((p : ℝ) ^ (u + 1 / 2) * (u * Real.log (p : ℝ) - 1) + 1) / u ^ 2) u := by
    intro u hu
    have h1 : HasDerivAt (fun t : ℝ => t + 1 / 2) 1 u := (hasDerivAt_id u).add_const (1 / 2)
    have h2 : HasDerivAt (fun t : ℝ => (p : ℝ) ^ (t + 1 / 2) - 1)
        (Real.log (p : ℝ) * 1 * (p : ℝ) ^ (u + 1 / 2) - 0) u :=
      (h1.const_rpow hp_pos).fun_sub (hasDerivAt_const u (1 : ℝ))
    have h3 := h2.fun_div (hasDerivAt_id u) (ne_of_gt (by linarith [hu] : (0 : ℝ) < u))
    exact h3.congr_deriv (by simp only [id_eq]; ring)
  have hg_mono : MonotoneOn g (Set.Ici (4 / 5)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici _) (fun u hu => ?_) (fun u hu => ?_) (fun u hu => ?_)
    · exact (hg_deriv u hu).continuousAt.continuousWithinAt
    · rw [interior_Ici] at hu; exact (hg_deriv u hu.le).differentiableAt.differentiableWithinAt
    · rw [interior_Ici] at hu
      rw [(hg_deriv u hu.le).deriv]
      apply div_nonneg _ (sq_nonneg u)
      by_cases hbig : 1 ≤ u * Real.log (p : ℝ)
      · have : 0 ≤ (p : ℝ) ^ (u + 1 / 2) * (u * Real.log (p : ℝ) - 1) :=
          mul_nonneg (by positivity) (by linarith)
        linarith
      · push Not at hbig
        have hp_lt4 : p < 4 := by
          by_contra hge4
          push Not at hge4
          have hp4 : (4 : ℝ) ≤ p := by exact_mod_cast hge4
          have hlog4 : 2 * Real.log 2 ≤ Real.log (p : ℝ) := by
            have h1 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
              rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
            rw [← h1]
            exact Real.log_le_log (by norm_num) hp4
          have h2 : 0.693 < Real.log 2 := by linarith [Real.log_two_gt_d9]
          nlinarith [Set.mem_Ioi.mp hu]
        have hp_eq3 : p = 3 := by omega
        subst hp_eq3
        push_cast at hbig
        have hu_lt1 : u < 1 := by nlinarith [hlog3]
        have hpow_le6 : (3 : ℝ) ^ (u + 1 / 2) ≤ 6 := by
          have h1 : (3 : ℝ) ^ (u + 1 / 2) ≤ (3 : ℝ) ^ (3 / 2 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
          have h2 : ((3 : ℝ) ^ (3 / 2 : ℝ)) ^ 2 ≤ 6 ^ 2 := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
            norm_num
          exact h1.trans (le_of_sq_le_sq h2 (by norm_num))
        have hdiff_le : 1 - u * Real.log (3 : ℝ) ≤ 4 / 25 := by
          have : (4 / 5 : ℝ) * (21 / 20) ≤ u * Real.log (3 : ℝ) :=
            mul_le_mul (Set.mem_Ioi.mp hu).le hlog3 (by norm_num) (by linarith [Set.mem_Ioi.mp hu])
          linarith
        nlinarith [show (0 : ℝ) ≤ (3 : ℝ) ^ (u + 1 / 2) by positivity]
  have hgle : g u1 ≤ g u2 := hg_mono hu1 (hu1.trans hle) hle
  have hden1 : 0 < (p : ℝ) ^ (u1 + 1 / 2) - 1 := by
    have : (1 : ℝ) < (p : ℝ) ^ (u1 + 1 / 2) := Real.one_lt_rpow (by linarith) (by linarith)
    linarith
  have hden2 : 0 < (p : ℝ) ^ (u2 + 1 / 2) - 1 := by
    have : (1 : ℝ) < (p : ℝ) ^ (u2 + 1 / 2) := Real.one_lt_rpow (by linarith) (by linarith)
    linarith
  have hinv := inv_anti₀ (div_pos hden1 (by linarith)) hgle
  simpa [g, inv_div] using hinv

end GoldbachCircleToolkit.DirichletLogDerivAveraging
