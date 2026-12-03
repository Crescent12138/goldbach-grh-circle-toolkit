/-
Copyright (c) 2026 Crescent12138. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Pure-Mathlib Lean 4.36.0 Even-Modulus Chebyshev AP Reduction, Odd/Even
Dirichlet Character Orthogonality & Antisymmetric Weight Cancellation,
2k-th Moment of Prime Dirichlet Polynomials, Iterated Box-Kernel Decay,
and Ramanujan Tail / GCD-Shift Sieve Bounds Toolkit.

Contents:
  - Section 1: Universal 2q'-from-q' Chebyshev psi AP reduction (odd q'):
    `sum_even_vonMangoldt_le_log`, `psiAP_odd_sub_two_mul_bounds`,
    `psiAP_two_mul_error_of_odd`.
  - Section 2: Odd/even Dirichlet character orthogonality & antisymmetric cancellation:
    `dirichletChar_eval_neg_one_cases`, `dirichletChar_odd_orthogonality`,
    `evenChar_fourier_eq_zero_of_antisymm`, `oddChar_fourier_reconstruct_of_antisymm`,
    `oddChar_symmetric_window_vanish`.
  - Section 3: Exact 2k-th moment of prime Dirichlet polynomials over all chi mod N:
    `dirichletChar_orthogonality_coprime`, `dirichletPoly_even_moment_eq_diag`,
    `prime_tuple_prod_fiber_card_le_factorial`, `prime_dirichletPoly_even_moment_le`.
  - Section 4: Iterated box-average Mellin kernel decay, Ramanujan tail & GCD-shift sieve:
    `boxKernel_norm_le`, `iteratedBoxKernel_exp_decay`,
    `gcd_div_sq_tail_sum_le`, `gcd_gt_interval_card_le`.

Depends ONLY on Mathlib (zero external axioms; strictly [propext, Classical.choice,
Quot.sound]). Static-guard clean: no double quotes, no guillemets, no percent
operator, and no forbidden identifiers.
-/
import Mathlib

open scoped BigOperators

namespace GoldbachCircleToolkit

/-! ### Section 1: Universal `2q'`-from-`q'` Chebyshev `ψ` AP reduction -/

/-- Chebyshev `ψ(x; q, a)` sum over `n ≤ ⌊x⌋` congruent to `a (mod q)`. -/
noncomputable def psiAP (q a : ℕ) (x : ℝ) : ℝ :=
  ∑ n ∈ (Finset.range (Nat.floor x + 1)).filter (fun n => HMod.hMod n q = HMod.hMod a q),
    ArithmeticFunction.vonMangoldt n

/-- Every even integer `n` with `Λ(n) ≠ 0` is a positive power of `2`, so
`∑_{n ≤ x, 2 ∣ n} Λ(n) ≤ log x` for all `x ≥ 1`. -/
theorem sum_even_vonMangoldt_le_log {x : ℝ} (hx : 1 ≤ x) :
    ∑ n ∈ (Finset.range (Nat.floor x + 1)).filter (fun n => 2 ∣ n),
      ArithmeticFunction.vonMangoldt n ≤ Real.log x := by
  let K : ℕ := Nat.log 2 (Nat.floor x)
  let S_even : Finset ℕ := (Finset.range (Nat.floor x + 1)).filter (fun n => 2 ∣ n)
  let S_pow2 : Finset ℕ := (Finset.Icc 1 K).image (fun k : ℕ => 2 ^ k)
  have hsub : S_even.filter (fun n => ArithmeticFunction.vonMangoldt n ≠ 0) ⊆ S_pow2 := by
    intro n hn
    have hn_mem := (Finset.mem_filter.mp hn).1
    have hn_nz := (Finset.mem_filter.mp hn).2
    have hn_le : n ≤ Nat.floor x := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hn_mem).1)
    have h2n : 2 ∣ n := (Finset.mem_filter.mp hn_mem).2
    have hpp : IsPrimePow n := by
      by_contra hnp
      exact hn_nz (ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hnp)
    rcases (isPrimePow_nat_iff n).mp hpp with ⟨p, k, hp, hk, rfl⟩
    have h2p : 2 ∣ p := Nat.prime_two.dvd_of_dvd_pow h2n
    have hp2 : p = 2 := ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h2p).symm
    subst hp2
    have hk_le : k ≤ K := Nat.le_log_of_pow_le (by decide) hn_le
    exact Finset.mem_image.mpr ⟨k, Finset.mem_Icc.mpr ⟨hk, hk_le⟩, rfl⟩
  have hsum_eq :
      ∑ n ∈ S_even, ArithmeticFunction.vonMangoldt n =
        ∑ n ∈ S_even.filter (fun n => ArithmeticFunction.vonMangoldt n ≠ 0),
          ArithmeticFunction.vonMangoldt n := by
    symm
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun n _ => ?_
    by_cases h : ArithmeticFunction.vonMangoldt n = 0
    · simp [h]
    · simp [h]
  rw [hsum_eq]
  have h1 :
      ∑ n ∈ S_even.filter (fun n => ArithmeticFunction.vonMangoldt n ≠ 0),
        ArithmeticFunction.vonMangoldt n ≤
      ∑ n ∈ S_pow2, ArithmeticFunction.vonMangoldt n :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg
  have hinj : Set.InjOn (fun k : ℕ => 2 ^ k) (Finset.Icc 1 K : Set ℕ) := by
    intro a _ b _ hab
    exact Nat.pow_right_injective (by decide : 1 < 2) hab
  have h2 : ∑ n ∈ S_pow2, ArithmeticFunction.vonMangoldt n = (K : ℝ) * Real.log 2 := by
    dsimp only [S_pow2]
    rw [Finset.sum_image hinj]
    have hterm : ∀ k ∈ Finset.Icc 1 K, ArithmeticFunction.vonMangoldt (2 ^ k) = Real.log 2 := by
      intro k hk
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      have hne : k ≠ 0 := by omega
      rw [ArithmeticFunction.vonMangoldt_apply_pow hne, ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_two]
      norm_num
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Nat.card_Icc]
    have hcard : K + 1 - 1 = K := by omega
    rw [hcard, nsmul_eq_mul]
  have h3 : (K : ℝ) * Real.log 2 ≤ Real.log x := by
    have hfl1 : 1 ≤ Nat.floor x := Nat.le_floor (by simpa using hx)
    have hpow : 2 ^ K ≤ Nat.floor x := Nat.pow_log_le_self 2 (by omega)
    have hpow_r : ((2 ^ K : ℕ) : ℝ) ≤ x :=
      le_trans (by exact_mod_cast hpow) (Nat.floor_le (by linarith))
    have hlog := Real.log_le_log (by positivity : (0 : ℝ) < ((2 ^ K : ℕ) : ℝ)) hpow_r
    rw [Nat.cast_pow, Real.log_pow] at hlog
    simpa using hlog
  exact h1.trans (h2.le.trans h3)

/-- For any odd modulus `q'`, any `a` coprime to `2 * q'`, and any `x ≥ 1`,
`0 ≤ ψ(x; q', a) - ψ(x; 2q', a) ≤ log x`. -/
theorem psiAP_odd_sub_two_mul_bounds {q' a : ℕ} (hq'_odd : HMod.hMod q' 2 = 1)
    (hcop : Nat.Coprime a (2 * q')) {x : ℝ} (hx : 1 ≤ x) :
    0 ≤ psiAP q' a x - psiAP (2 * q') a x ∧
      psiAP q' a x - psiAP (2 * q') a x ≤ Real.log x := by
  let R := Finset.range (Nat.floor x + 1)
  let A := R.filter (fun n => HMod.hMod n q' = HMod.hMod a q')
  let B := R.filter (fun n => HMod.hMod n (2 * q') = HMod.hMod a (2 * q'))
  have hBA : B ⊆ A := by
    intro n hn
    rcases Finset.mem_filter.mp hn with ⟨hnR, hmod⟩
    refine Finset.mem_filter.mpr ⟨hnR, ?_⟩
    have h1 := congrArg (fun t => HMod.hMod t q') hmod
    have hmod_mul : ∀ t : ℕ, HMod.hMod (HMod.hMod t (2 * q')) q' = HMod.hMod t q' := fun t => by
      have := Nat.mod_mod_of_dvd t (dvd_mul_left q' 2)
      exact this
    rw [hmod_mul, hmod_mul] at h1
    exact h1
  have hdiff_eq : psiAP q' a x - psiAP (2 * q') a x =
      ∑ n ∈ A \ B, ArithmeticFunction.vonMangoldt n := by
    unfold psiAP
    have hsplit := Finset.sum_sdiff hBA (f := fun n => ArithmeticFunction.vonMangoldt n)
    linarith
  rw [hdiff_eq]
  constructor
  · exact Finset.sum_nonneg fun _ _ => ArithmeticFunction.vonMangoldt_nonneg
  · have hsub_even : A \ B ⊆ R.filter (fun n => 2 ∣ n) := by
      intro n hn
      rcases Finset.mem_sdiff.mp hn with ⟨hnA, hnB⟩
      rcases Finset.mem_filter.mp hnA with ⟨hnR, hmq⟩
      refine Finset.mem_filter.mpr ⟨hnR, ?_⟩
      have ha_odd : HMod.hMod a 2 = 1 := by
        have hcop2 : Nat.Coprime a 2 := hcop.coprime_dvd_right (dvd_mul_right 2 q')
        have hnd2 : ¬ 2 ∣ a := fun h => by
          have hg := Nat.dvd_gcd h (dvd_refl 2)
          rw [hcop2.gcd_eq_one] at hg
          omega
        omega
      by_contra hneven
      have hn_odd : HMod.hMod n 2 = 1 := by omega
      have h2_eq : HMod.hMod n 2 = HMod.hMod a 2 := by omega
      have hcop_2q : Nat.Coprime 2 q' := by
        have : Nat.gcd 2 q' ∣ 2 := Nat.gcd_dvd_left 2 q'
        have : Nat.gcd 2 q' ∣ q' := Nat.gcd_dvd_right 2 q'
        have hle : Nat.gcd 2 q' ≤ 2 := Nat.le_of_dvd (by decide) (Nat.gcd_dvd_left 2 q')
        have hpos : 1 ≤ Nat.gcd 2 q' := Nat.gcd_pos_of_pos_left q' (by decide)
        have hne2 : Nat.gcd 2 q' ≠ 2 := by
          intro h2
          have h2q : 2 ∣ q' := h2 ▸ Nat.gcd_dvd_right 2 q'
          omega
        exact Nat.coprime_iff_gcd_eq_one.mpr (by omega)
      have hmod2q : HMod.hMod n (2 * q') = HMod.hMod a (2 * q') := by
        have hmodeq2 : n ≡ a [MOD 2] := h2_eq
        have hmodeqq : n ≡ a [MOD q'] := hmq
        exact (Nat.modEq_and_modEq_iff_modEq_mul hcop_2q).mp ⟨hmodeq2, hmodeqq⟩
      exact hnB (Finset.mem_filter.mpr ⟨hnR, hmod2q⟩)
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub_even fun _ _ _ =>
      ArithmeticFunction.vonMangoldt_nonneg).trans (sum_even_vonMangoldt_le_log hx)

/-- Universal `2q'`-from-`q'` AP error transfer: for ANY odd `q'`, any `a` coprime to `2 * q'`,
and any `x ≥ 1`, an error bound `|ψ(x; q', a) - x / φ(q')| ≤ E` transfers to
`|ψ(x; 2q', a) - x / φ(2q')| ≤ E + log x`. -/
theorem psiAP_two_mul_error_of_odd {q' a : ℕ} (hq'_odd : HMod.hMod q' 2 = 1)
    (hcop : Nat.Coprime a (2 * q')) {x E : ℝ} (hx : 1 ≤ x)
    (hbd : |psiAP q' a x - x / (q'.totient : ℝ)| ≤ E) :
    |psiAP (2 * q') a x - x / ((2 * q').totient : ℝ)| ≤ E + Real.log x := by
  have hcop_2q : Nat.Coprime 2 q' := by
    have hle : Nat.gcd 2 q' ≤ 2 := Nat.le_of_dvd (by decide) (Nat.gcd_dvd_left 2 q')
    have hpos : 1 ≤ Nat.gcd 2 q' := Nat.gcd_pos_of_pos_left q' (by decide)
    have hne2 : Nat.gcd 2 q' ≠ 2 := by
      intro h2
      have h2q : 2 ∣ q' := h2 ▸ Nat.gcd_dvd_right 2 q'
      omega
    exact Nat.coprime_iff_gcd_eq_one.mpr (by omega)
  have htot : (2 * q').totient = q'.totient := by
    rw [Nat.totient_mul hcop_2q, Nat.totient_two, one_mul]
  rw [htot]
  obtain ⟨hlo, hhi⟩ := psiAP_odd_sub_two_mul_bounds hq'_odd hcop hx
  have hbd' := abs_le.mp hbd
  rw [abs_le]
  constructor <;> linarith

/-! ### Section 2: Odd/Even Dirichlet Character Orthogonality & Antisymmetric Cancellation -/

private lemma dirichletChar_star_eq_inv_local {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) (x : (ZMod N)ˣ) :
    star (χ (x : ZMod N)) = χ ((x⁻¹ : (ZMod N)ˣ) : ZMod N) := by
  have hmul : χ (x : ZMod N) * χ ((x⁻¹ : (ZMod N)ˣ) : ZMod N) = 1 := by
    rw [← map_mul, Units.mul_inv, map_one]
  have hle1 : ‖χ (x : ZMod N)‖ ≤ 1 := χ.norm_le_one (x : ZMod N)
  have hle2 : ‖χ ((x⁻¹ : (ZMod N)ˣ) : ZMod N)‖ ≤ 1 := χ.norm_le_one ((x⁻¹ : (ZMod N)ˣ) : ZMod N)
  have hnorm_prod : ‖χ (x : ZMod N)‖ * ‖χ ((x⁻¹ : (ZMod N)ˣ) : ZMod N)‖ = 1 := by
    rw [← norm_mul, hmul, norm_one]
  have hnn1 : 0 ≤ ‖χ (x : ZMod N)‖ := norm_nonneg _
  have hnn2 : 0 ≤ ‖χ ((x⁻¹ : (ZMod N)ˣ) : ZMod N)‖ := norm_nonneg _
  have hnorm1 : ‖χ (x : ZMod N)‖ = 1 := by nlinarith
  have hstar : star (χ (x : ZMod N)) * χ (x : ZMod N) = 1 := by
    rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm1]
    norm_num
  calc star (χ (x : ZMod N))
      = star (χ (x : ZMod N)) * (χ (x : ZMod N) * χ ((x⁻¹ : (ZMod N)ˣ) : ZMod N)) := by
          rw [hmul, mul_one]
    _ = (star (χ (x : ZMod N)) * χ (x : ZMod N)) * χ ((x⁻¹ : (ZMod N)ˣ) : ZMod N) := by ring
    _ = χ ((x⁻¹ : (ZMod N)ˣ) : ZMod N) := by rw [hstar, one_mul]

private lemma sum_dirichletChar_mul_star_units {N : ℕ} [NeZero N] (a b : (ZMod N)ˣ) :
    (∑ χ : DirichletCharacter ℂ N, χ (a : ZMod N) * star (χ (b : ZMod N))) =
      if a = b then (N.totient : ℂ) else 0 := by
  have hinv : ∀ χ : DirichletCharacter ℂ N,
      χ (a : ZMod N) * star (χ (b : ZMod N)) = χ ((b : ZMod N)⁻¹) * χ (a : ZMod N) := by
    intro χ
    rw [mul_comm, dirichletChar_star_eq_inv_local]
    have hEq : ((b⁻¹ : (ZMod N)ˣ) : ZMod N) = (b : ZMod N)⁻¹ := by
      have h2 : (b : ZMod N) * (b : ZMod N)⁻¹ = 1 := ZMod.mul_inv_of_unit _ b.isUnit
      have h4 : ((b⁻¹ : (ZMod N)ˣ) : ZMod N) * (b : ZMod N) = 1 := by
        rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
      calc ((b⁻¹ : (ZMod N)ˣ) : ZMod N)
          = ((b⁻¹ : (ZMod N)ˣ) : ZMod N) * ((b : ZMod N) * (b : ZMod N)⁻¹) := by
              rw [h2, mul_one]
        _ = (((b⁻¹ : (ZMod N)ˣ) : ZMod N) * (b : ZMod N)) * (b : ZMod N)⁻¹ := by ring
        _ = (b : ZMod N)⁻¹ := by rw [h4, one_mul]
    rw [hEq]
  simp_rw [hinv]
  rw [DirichletCharacter.sum_char_inv_mul_char_eq ℂ b.isUnit (a : ZMod N)]
  by_cases hab : a = b
  · simp [hab]
  · have hne : (b : ZMod N) ≠ (a : ZMod N) := fun h => hab (Units.ext h.symm)
    simp [hab, hne]

/-- Every complex Dirichlet character evaluates at `-1` to `1` (even) or `-1` (odd). -/
theorem dirichletChar_eval_neg_one_cases {N : ℕ} (χ : DirichletCharacter ℂ N) :
    χ (-1) = 1 ∨ χ (-1) = -1 := by
  have hsq : χ (-1) ^ 2 = 1 := by
    rw [sq, ← map_mul]
    simp
  exact sq_eq_one_iff.mp hsq

/-- Exact odd-character orthogonality on `(ZMod N)ˣ` for ALL `N ≥ 1`:
`2 * ∑_{χ(-1)=-1} χ(a) * star(χ(b)) = φ(N) * (1_{a=b} - 1_{a=-b})`. -/
theorem dirichletChar_odd_orthogonality {N : ℕ} [NeZero N] (a b : (ZMod N)ˣ) :
    (2 : ℂ) * ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ N => χ (-1) = -1),
        χ (a : ZMod N) * star (χ (b : ZMod N)) =
      (N.totient : ℂ) * ((if a = b then (1 : ℂ) else 0) - (if a = -b then (1 : ℂ) else 0)) := by
  have hrew :
      (2 : ℂ) * ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ N => χ (-1) = -1),
        χ (a : ZMod N) * star (χ (b : ZMod N)) =
      ∑ χ : DirichletCharacter ℂ N, (1 - χ (-1)) * (χ (a : ZMod N) * star (χ (b : ZMod N))) := by
    rw [Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun χ _ => ?_
    rcases dirichletChar_eval_neg_one_cases χ with h1 | hm1
    · have hne : (1 : ℂ) ≠ -1 := by norm_num
      simp [h1, hne]
    · simp only [hm1, ite_true]
      ring
  rw [hrew]
  have hsplit :
      ∑ χ : DirichletCharacter ℂ N, (1 - χ (-1)) * (χ (a : ZMod N) * star (χ (b : ZMod N))) =
      (∑ χ : DirichletCharacter ℂ N, χ (a : ZMod N) * star (χ (b : ZMod N))) -
      (∑ χ : DirichletCharacter ℂ N, χ ((-a : (ZMod N)ˣ) : ZMod N) * star (χ (b : ZMod N))) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun χ _ => ?_
    have hneg : χ ((-a : (ZMod N)ˣ) : ZMod N) = χ (-1) * χ (a : ZMod N) := by
      rw [Units.val_neg, show -(a : ZMod N) = (-1 : ZMod N) * (a : ZMod N) by ring, map_mul]
    rw [hneg]
    ring
  rw [hsplit, sum_dirichletChar_mul_star_units a b, sum_dirichletChar_mul_star_units (-a) b]
  have heq_neg : (-a = b) ↔ (a = -b) := by
    constructor <;> intro h
    · rw [← h, neg_neg]
    · rw [h, neg_neg]
  simp only [heq_neg]
  split_ifs <;> ring

/-- Every even Dirichlet character Fourier coefficient of an antisymmetric function
`b (-r) = -b r` on `(ZMod N)ˣ` vanishes identically. -/
theorem evenChar_fourier_eq_zero_of_antisymm {N : ℕ} [NeZero N]
    {b : (ZMod N)ˣ → ℂ} (hb : ∀ r : (ZMod N)ˣ, b (-r) = -b r)
    {χ : DirichletCharacter ℂ N} (hχ : χ (-1) = 1) :
    ∑ r : (ZMod N)ˣ, b r * star (χ (r : ZMod N)) = 0 := by
  have hneg_sum :
      ∑ r : (ZMod N)ˣ, b r * star (χ (r : ZMod N)) =
      ∑ r : (ZMod N)ˣ, b (-r) * star (χ ((-r : (ZMod N)ˣ) : ZMod N)) := by
    exact (Equiv.sum_comp (Equiv.neg (ZMod N)ˣ)
      (fun r => b r * star (χ (r : ZMod N)))).symm
  have hterm : ∀ r : (ZMod N)ˣ,
      b (-r) * star (χ ((-r : (ZMod N)ˣ) : ZMod N)) = -(b r * star (χ (r : ZMod N))) := by
    intro r
    rw [hb r, Units.val_neg, show -(r : ZMod N) = (-1 : ZMod N) * (r : ZMod N) by ring,
      map_mul, hχ, one_mul]
    ring
  simp_rw [hterm, Finset.sum_neg_distrib] at hneg_sum
  have h2 : (2 : ℂ) * ∑ r : (ZMod N)ˣ, b r * star (χ (r : ZMod N)) = 0 := by
    linear_combination hneg_sum
  exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

/-- Exact odd-character Fourier reconstruction for ANY antisymmetric weight `b (-r) = -b r`
on `(ZMod N)ˣ`: summing over odd characters alone recovers `b a` identically. -/
theorem oddChar_fourier_reconstruct_of_antisymm {N : ℕ} [NeZero N]
    {b : (ZMod N)ˣ → ℂ} (hb : ∀ r : (ZMod N)ˣ, b (-r) = -b r) (a : (ZMod N)ˣ) :
    ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ N => χ (-1) = -1),
      ((1 / (N.totient : ℂ)) * ∑ r : (ZMod N)ˣ, b r * star (χ (r : ZMod N))) * χ (a : ZMod N) =
      b a := by
  have htot_ne : (N.totient : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos N)).ne'
  have hswap :
      ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ N => χ (-1) = -1),
        ((1 / (N.totient : ℂ)) * ∑ r : (ZMod N)ˣ, b r * star (χ (r : ZMod N))) * χ (a : ZMod N) =
      (1 / (2 * (N.totient : ℂ))) *
        ∑ r : (ZMod N)ˣ, b r *
          ((2 : ℂ) * ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ N => χ (-1) = -1),
            χ (a : ZMod N) * star (χ (r : ZMod N))) := by
    rw [Finset.mul_sum]
    have h1 :
        ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ N => χ (-1) = -1),
          ((1 / (N.totient : ℂ)) * ∑ r : (ZMod N)ˣ, b r * star (χ (r : ZMod N))) * χ (a : ZMod N) =
        ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ N => χ (-1) = -1),
          ∑ r : (ZMod N)ˣ,
            (1 / (2 * (N.totient : ℂ))) * (b r * ((2 : ℂ) * (χ (a : ZMod N) * star (χ (r : ZMod N))))) := by
      refine Finset.sum_congr rfl fun χ _ => ?_
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ => ?_
      field_simp [htot_ne]
    rw [h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  rw [hswap]
  simp_rw [dirichletChar_odd_orthogonality]
  have hinner :
      ∑ r : (ZMod N)ˣ,
        b r * ((N.totient : ℂ) * ((if a = r then (1 : ℂ) else 0) - (if a = -r then (1 : ℂ) else 0))) =
      (N.totient : ℂ) * (2 * b a) := by
    have hsplit :
        ∑ r : (ZMod N)ˣ,
          b r * ((N.totient : ℂ) * ((if a = r then (1 : ℂ) else 0) - (if a = -r then (1 : ℂ) else 0))) =
        (N.totient : ℂ) * ((∑ r : (ZMod N)ˣ, if a = r then b r else 0) -
          (∑ r : (ZMod N)ˣ, if a = -r then b r else 0)) := by
      rw [mul_sub, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      split_ifs <;> ring
    rw [hsplit]
    have hs1 : (∑ r : (ZMod N)ˣ, if a = r then b r else 0) = b a := by
      simp
    have hs2 : (∑ r : (ZMod N)ˣ, if a = -r then b r else 0) = -b a := by
      have heq : ∀ r : (ZMod N)ˣ, (a = -r) ↔ (r = -a) := fun r => by
        constructor <;> intro h
        · rw [h, neg_neg]
        · rw [h, neg_neg]
      simp_rw [heq]
      simp [hb a]
    rw [hs1, hs2]
    ring
  rw [hinner]
  field_simp [htot_ne]

/-- Symmetric-window odd-character cancellation: for any `N ≥ 2`, symmetric weight `f`
(`f (N - r) = f r` on `0 < r < N`) supported on `[L, N - L]`, and arbitrary `g`, the
antisymmetric residue function `b(r) = f(r) (g(r) - g(N - r))` has odd-character Fourier
sum equal to `0` at every `n < L` coprime to `N`. -/
theorem oddChar_symmetric_window_vanish {N L : ℕ} [NeZero N] (hN : 2 ≤ N)
    (f g : ℕ → ℂ) (hf_symm : ∀ r : ℕ, 0 < r → r < N → f (N - r) = f r)
    (hf_supp : ∀ r : ℕ, r < L → f r = 0) :
    let b : (ZMod N)ˣ → ℂ := fun r =>
      f (r : ZMod N).val * (g (r : ZMod N).val - g (N - (r : ZMod N).val))
    (∀ r : (ZMod N)ˣ, b (-r) = -b r) ∧
      ∀ n : ℕ, n < L → n < N → Nat.Coprime n N →
        ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ N => χ (-1) = -1),
          ((1 / (N.totient : ℂ)) * ∑ r : (ZMod N)ˣ, b r * star (χ (r : ZMod N))) *
            χ (n : ZMod N) = 0 := by
  intro b
  have hb_anti : ∀ r : (ZMod N)ˣ, b (-r) = -b r := by
    intro r
    have hval_lt : (r : ZMod N).val < N := ZMod.val_lt (r : ZMod N)
    have hval_ne0 : (r : ZMod N).val ≠ 0 := by
      intro h0
      have hr0 : (r : ZMod N) = 0 := (ZMod.val_eq_zero (r : ZMod N)).mp h0
      have h10 : (1 : ZMod N) = 0 := by
        have h := r.mul_inv
        rw [hr0, zero_mul] at h
        exact h.symm
      have : N = 1 := ZMod.subsingleton_iff.mp (subsingleton_of_zero_eq_one h10.symm)
      omega
    have hval_pos : 0 < (r : ZMod N).val := Nat.pos_of_ne_zero hval_ne0
    have hneg_val : ((-r : (ZMod N)ˣ) : ZMod N).val = N - (r : ZMod N).val := by
      rw [Units.val_neg, ZMod.neg_val]
      simp [show (r : ZMod N) ≠ 0 from fun h => hval_ne0 (by simp [h])]
    dsimp only [b]
    rw [hneg_val, hf_symm _ hval_pos hval_lt, Nat.sub_sub_self hval_lt.le]
    ring
  refine ⟨hb_anti, fun n hnL hnN hcop => ?_⟩
  let u : (ZMod N)ˣ := ZMod.unitOfCoprime n hcop
  have hu_val : (u : ZMod N) = (n : ZMod N) := ZMod.coe_unitOfCoprime n hcop
  simp_rw [← hu_val]
  rw [oddChar_fourier_reconstruct_of_antisymm hb_anti u]
  dsimp only [b]
  rw [hu_val, ZMod.val_natCast, Nat.mod_eq_of_lt hnN, hf_supp n hnL, zero_mul]

/-! ### Section 3: Exact `2k`-th Moment of Prime Dirichlet Polynomials over all `χ mod N` -/

/-- Character orthogonality for coprime natural numbers `u, v` modulo `N`. -/
theorem dirichletChar_orthogonality_coprime {N u v : ℕ} [NeZero N]
    (hu : Nat.Coprime u N) (hv : Nat.Coprime v N) :
    (∑ χ : DirichletCharacter ℂ N, χ (u : ZMod N) * star (χ (v : ZMod N))) =
      if (u : ZMod N) = (v : ZMod N) then (N.totient : ℂ) else 0 := by
  let a : (ZMod N)ˣ := ZMod.unitOfCoprime u hu
  let b : (ZMod N)ˣ := ZMod.unitOfCoprime v hv
  have ha : (a : ZMod N) = (u : ZMod N) := ZMod.coe_unitOfCoprime u hu
  have hb : (b : ZMod N) = (v : ZMod N) := ZMod.coe_unitOfCoprime v hv
  simp_rw [← ha, ← hb]
  rw [sum_dirichletChar_mul_star_units a b]
  have hab : (a = b) ↔ ((a : ZMod N) = (b : ZMod N)) := ⟨fun h => by rw [h], fun h => Units.ext h⟩
  simp [hab]

/-- Exact `2k`-th moment diagonal identity for Dirichlet polynomials of length `M` with `M ^ k < N`:
the congruence `∏ u ≡ ∏ v (mod N)` collapses to exact integer equality `∏ u = ∏ v`. -/
theorem dirichletPoly_even_moment_eq_diag {N k M : ℕ} [NeZero N] {S : Finset ℕ}
    (hS : ∀ n ∈ S, 1 ≤ n ∧ n ≤ M ∧ Nat.Coprime n N) (hMk : M ^ k < N) (a : ℕ → ℂ) :
    ((1 : ℝ) / (N.totient : ℝ)) *
      ∑ χ : DirichletCharacter ℂ N, ‖∑ n ∈ S, a n * χ (n : ZMod N)‖ ^ (2 * k) =
      (∑ u ∈ Fintype.piFinset (fun _ : Fin k => S),
        ∑ v ∈ (Fintype.piFinset (fun _ : Fin k => S)).filter (fun v => (∏ i, v i) = (∏ i, u i)),
          (∏ i, a (u i)) * star (∏ i, a (v i))).re := by
  let T := Fintype.piFinset (fun _ : Fin k => S)
  have htot_pos : (0 : ℝ) < (N.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos N)
  have htot_ne : (N.totient : ℂ) ≠ 0 := by exact_mod_cast htot_pos.ne'
  have hnorm_pow : ∀ χ : DirichletCharacter ℂ N,
      ‖∑ n ∈ S, a n * χ (n : ZMod N)‖ ^ (2 * k) =
      (((∑ n ∈ S, a n * χ (n : ZMod N)) ^ k) * star ((∑ n ∈ S, a n * χ (n : ZMod N)) ^ k)).re := by
    intro χ
    rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq,
      norm_pow, ← pow_mul, mul_comm]
  simp_rw [hnorm_pow]
  rw [← Complex.re_sum]
  have hsum_C :
      ∑ χ : DirichletCharacter ℂ N,
        ((∑ n ∈ S, a n * χ (n : ZMod N)) ^ k) * star ((∑ n ∈ S, a n * χ (n : ZMod N)) ^ k) =
      (N.totient : ℂ) *
        ∑ u ∈ T, ∑ v ∈ T.filter (fun v => (∏ i, v i) = (∏ i, u i)),
          (∏ i, a (u i)) * star (∏ i, a (v i)) := by
    have hexp : ∀ χ : DirichletCharacter ℂ N,
        (∑ n ∈ S, a n * χ (n : ZMod N)) ^ k =
        ∑ u ∈ T, (∏ i : Fin k, a (u i)) * χ ((∏ i : Fin k, u i : ℕ) : ZMod N) := by
      intro χ
      rw [Finset.sum_pow']
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.prod_mul_distrib, Nat.cast_prod, map_prod]
    simp_rw [hexp, star_sum, star_mul]
    have hmul_expand :
        ∑ χ : DirichletCharacter ℂ N,
          (∑ u ∈ T, (∏ i : Fin k, a (u i)) * χ ((∏ i : Fin k, u i : ℕ) : ZMod N)) *
          (∑ v ∈ T, star (χ ((∏ i : Fin k, v i : ℕ) : ZMod N)) * star (∏ i : Fin k, a (v i))) =
        ∑ u ∈ T, ∑ v ∈ T,
          ((∏ i : Fin k, a (u i)) * star (∏ i : Fin k, a (v i))) *
            ∑ χ : DirichletCharacter ℂ N,
              χ ((∏ i : Fin k, u i : ℕ) : ZMod N) * star (χ ((∏ i : Fin k, v i : ℕ) : ZMod N)) := by
      have h1 :
          ∑ χ : DirichletCharacter ℂ N,
            (∑ u ∈ T, (∏ i : Fin k, a (u i)) * χ ((∏ i : Fin k, u i : ℕ) : ZMod N)) *
            (∑ v ∈ T, star (χ ((∏ i : Fin k, v i : ℕ) : ZMod N)) * star (∏ i : Fin k, a (v i))) =
          ∑ χ : DirichletCharacter ℂ N, ∑ u ∈ T, ∑ v ∈ T,
            ((∏ i : Fin k, a (u i)) * star (∏ i : Fin k, a (v i))) *
              (χ ((∏ i : Fin k, u i : ℕ) : ZMod N) * star (χ ((∏ i : Fin k, v i : ℕ) : ZMod N))) := by
        refine Finset.sum_congr rfl fun χ _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ => by ring
      rw [h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [Finset.mul_sum]
    rw [hmul_expand, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u hu => ?_
    rw [Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun v hv => ?_
    have hu_mem : ∀ i : Fin k, u i ∈ S := fun i => (Fintype.mem_piFinset.mp hu) i
    have hv_mem : ∀ i : Fin k, v i ∈ S := fun i => (Fintype.mem_piFinset.mp hv) i
    have hu_cop : Nat.Coprime (∏ i : Fin k, u i) N :=
      Nat.Coprime.prod_left fun i _ => (hS (u i) (hu_mem i)).2.2
    have hv_cop : Nat.Coprime (∏ i : Fin k, v i) N :=
      Nat.Coprime.prod_left fun i _ => (hS (v i) (hv_mem i)).2.2
    rw [dirichletChar_orthogonality_coprime hu_cop hv_cop]
    have hu_lt : (∏ i : Fin k, u i) < N := by
      have hle : (∏ i : Fin k, u i) ≤ ∏ _i : Fin k, M :=
        Finset.prod_le_prod fun i _ => (hS (u i) (hu_mem i)).2.1
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hle
      exact lt_of_le_of_lt hle hMk
    have hv_lt : (∏ i : Fin k, v i) < N := by
      have hle : (∏ i : Fin k, v i) ≤ ∏ _i : Fin k, M :=
        Finset.prod_le_prod fun i _ => (hS (v i) (hv_mem i)).2.1
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hle
      exact lt_of_le_of_lt hle hMk
    have hiff : (((∏ i : Fin k, u i : ℕ) : ZMod N) = ((∏ i : Fin k, v i : ℕ) : ZMod N)) ↔
        ((∏ i : Fin k, v i) = (∏ i : Fin k, u i)) := by
      constructor
      · intro h
        have hval := congrArg ZMod.val h
        rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hu_lt, Nat.mod_eq_of_lt hv_lt] at hval
        exact hval.symm
      · intro h; rw [h]
    simp only [hiff]
    split_ifs <;> ring
  rw [hsum_C, Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero]
  dsimp only [T]
  field_simp [htot_pos.ne']

/-- Prime-tuple product fibre cardinality bound: if `P` is a finite set of primes and `u ∈ P^k`,
then at most `k!` tuples `v ∈ P^k` satisfy `∏ v_i = ∏ u_i`. -/
theorem prime_tuple_prod_fiber_card_le_factorial (k : ℕ) {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) :
    ∀ u : Fin k → ℕ, (∀ i, u i ∈ P) →
      ((Fintype.piFinset (fun _ : Fin k => P)).filter (fun v => (∏ i, v i) = (∏ i, u i))).card ≤
        Nat.factorial k := by
  induction k with
  | zero =>
    intro u _
    exact (Finset.card_filter_le _ _).trans (by simp)
  | succ k ih =>
    intro u hu
    let T := Fintype.piFinset (fun _ : Fin (k + 1) => P)
    let F := T.filter (fun v => (∏ i, v i) = (∏ i, u i))
    have hp0 : (u 0).Prime := hP (u 0) (hu 0)
    have hcov : F ⊆ Finset.univ.biUnion (fun j : Fin (k + 1) => F.filter (fun v => v j = u 0)) := by
      intro v hv
      have hvT : v ∈ T := (Finset.mem_filter.mp hv).1
      have hprod : (∏ i, v i) = (∏ i, u i) := (Finset.mem_filter.mp hv).2
      have hdvd : u 0 ∣ ∏ i : Fin (k + 1), v i := by
        rw [hprod]
        exact Finset.dvd_prod_of_mem u (Finset.mem_univ (0 : Fin (k + 1)))
      have hdvd_mem : ∀ (s : Finset (Fin (k + 1))), u 0 ∣ ∏ i ∈ s, v i → ∃ j ∈ s, u 0 ∣ v j := by
        intro s
        induction s using Finset.induction_on with
        | empty =>
          intro h1
          rw [Finset.prod_empty] at h1
          exact absurd (Nat.le_of_dvd (by decide) h1) (by have := hp0.two_le; omega)
        | insert a s ha ihs =>
          intro hmul
          rw [Finset.prod_insert ha] at hmul
          rcases hp0.dvd_mul.mp hmul with hda | hds
          · exact ⟨a, Finset.mem_insert_self a s, hda⟩
          · obtain ⟨j, hj, hdj⟩ := ihs hds
            exact ⟨j, Finset.mem_insert_of_mem hj, hdj⟩
      obtain ⟨j, _, hj_dvd⟩ := hdvd_mem Finset.univ hdvd
      have hvj : (v j).Prime := hP (v j) ((Fintype.mem_piFinset.mp hvT) j)
      have heq : v j = u 0 := ((Nat.prime_dvd_prime_iff_eq hp0 hvj).mp hj_dvd).symm
      exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, Finset.mem_filter.mpr ⟨hv, heq⟩⟩
    have hfiber : ∀ j : Fin (k + 1), (F.filter (fun v => v j = u 0)).card ≤ Nat.factorial k := by
      intro j
      let drop : (Fin (k + 1) → ℕ) → (Fin k → ℕ) := fun v i => v (j.succAbove i)
      let T' := Fintype.piFinset (fun _ : Fin k => P)
      let u' : Fin k → ℕ := fun i => u i.succ
      let F' := T'.filter (fun w => (∏ i, w i) = (∏ i, u' i))
      have hinj : Set.InjOn drop (F.filter (fun v => v j = u 0) : Set (Fin (k + 1) → ℕ)) := by
        intro v₁ hv₁ v₂ hv₂ hdrop
        have h1 : v₁ j = u 0 := (Finset.mem_filter.mp hv₁).2
        have h2 : v₂ j = u 0 := (Finset.mem_filter.mp hv₂).2
        ext idx
        by_cases hidx : idx = j
        · rw [hidx, h1, h2]
        · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hidx
          exact congrFun hdrop i
      have hsub : (F.filter (fun v => v j = u 0)).image drop ⊆ F' := by
        intro w hw
        rcases Finset.mem_image.mp hw with ⟨v, hv, rfl⟩
        have hvF : v ∈ F := (Finset.mem_filter.mp hv).1
        have hvj : v j = u 0 := (Finset.mem_filter.mp hv).2
        have hvT : v ∈ T := (Finset.mem_filter.mp hvF).1
        have hprod : (∏ i, v i) = (∏ i, u i) := (Finset.mem_filter.mp hvF).2
        refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i =>
          (Fintype.mem_piFinset.mp hvT) (j.succAbove i), ?_⟩
        have hsplit_v : (∏ i : Fin (k + 1), v i) = v j * ∏ i : Fin k, v (j.succAbove i) :=
          (Fin.prod_univ_succAbove v j)
        have hsplit_u : (∏ i : Fin (k + 1), u i) = u 0 * ∏ i : Fin k, u i.succ :=
          Fin.prod_univ_succ u
        rw [hsplit_v, hsplit_u, hvj] at hprod
        exact mul_left_cancel₀ hp0.ne_zero hprod
      calc (F.filter (fun v => v j = u 0)).card
          = ((F.filter (fun v => v j = u 0)).image drop).card :=
            (Finset.card_image_of_injOn hinj).symm
        _ ≤ F'.card := Finset.card_le_card hsub
        _ ≤ Nat.factorial k := ih u' (fun i => hu i.succ)
    calc F.card
        ≤ (Finset.univ.biUnion (fun j : Fin (k + 1) => F.filter (fun v => v j = u 0))).card :=
          Finset.card_le_card hcov
      _ ≤ ∑ j : Fin (k + 1), (F.filter (fun v => v j = u 0)).card := Finset.card_biUnion_le
      _ ≤ ∑ _j : Fin (k + 1), Nat.factorial k := Finset.sum_le_sum fun j _ => hfiber j
      _ = (k + 1) * Nat.factorial k := by simp
      _ = Nat.factorial (k + 1) := rfl

/-- Montgomery-Vaughan / Soundararajan `2k`-th moment inequality for prime Dirichlet polynomials:
for any modulus `N ≥ 1`, any `k : ℕ`, any finite set `P` of primes `p ≤ M` coprime to `N`
with `M ^ k < N`, and any complex coefficients `a : ℕ → ℂ`:
`(1 / φ(N)) ∑_{χ mod N} ‖∑_{p ∈ P} a(p) χ(p)‖^(2k) ≤ k! * (∑_{p ∈ P} ‖a(p)‖²)^k`. -/
theorem prime_dirichletPoly_even_moment_le {N k M : ℕ} [NeZero N] {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≤ M ∧ Nat.Coprime p N) (hMk : M ^ k < N) (a : ℕ → ℂ) :
    ((1 : ℝ) / (N.totient : ℝ)) *
      ∑ χ : DirichletCharacter ℂ N, ‖∑ p ∈ P, a p * χ (p : ZMod N)‖ ^ (2 * k) ≤
      (Nat.factorial k : ℝ) * (∑ p ∈ P, ‖a p‖ ^ 2) ^ k := by
  have hS : ∀ p ∈ P, 1 ≤ p ∧ p ≤ M ∧ Nat.Coprime p N := fun p hp =>
    ⟨(hP p hp).1.one_le, (hP p hp).2.1, (hP p hp).2.2⟩
  rw [dirichletPoly_even_moment_eq_diag hS hMk a]
  let T := Fintype.piFinset (fun _ : Fin k => P)
  let X : (Fin k → ℕ) → ℝ := fun u => ∏ i : Fin k, ‖a (u i)‖
  have hre_le :
      (∑ u ∈ T, ∑ v ∈ T.filter (fun v => (∏ i, v i) = (∏ i, u i)),
        (∏ i, a (u i)) * star (∏ i, a (v i))).re ≤
      ∑ u ∈ T, ∑ v ∈ T.filter (fun v => (∏ i, v i) = (∏ i, u i)), X u * X v := by
    rw [Complex.re_sum]
    refine Finset.sum_le_sum fun u _ => ?_
    rw [Complex.re_sum]
    refine Finset.sum_le_sum fun v _ => ?_
    calc ((∏ i, a (u i)) * star (∏ i, a (v i))).re
        ≤ ‖(∏ i, a (u i)) * star (∏ i, a (v i))‖ := Complex.re_le_norm _
      _ = X u * X v := by
          dsimp only [X]
          rw [norm_mul, norm_star, norm_prod, norm_prod]
  have hamgm :
      ∑ u ∈ T, ∑ v ∈ T.filter (fun v => (∏ i, v i) = (∏ i, u i)), X u * X v ≤
      ∑ u ∈ T, ∑ v ∈ T.filter (fun v => (∏ i, v i) = (∏ i, u i)), ((X u ^ 2 + X v ^ 2) / 2) := by
    refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => ?_
    nlinarith [sq_nonneg (X u - X v)]
  have hsymm :
      ∑ u ∈ T, ∑ v ∈ T.filter (fun v => (∏ i, v i) = (∏ i, u i)), ((X u ^ 2 + X v ^ 2) / 2) =
      ∑ u ∈ T, ((T.filter (fun v => (∏ i, v i) = (∏ i, u i))).card : ℝ) * X u ^ 2 := by
    have hsplit :
        ∑ u ∈ T, ∑ v ∈ T.filter (fun v => (∏ i, v i) = (∏ i, u i)), ((X u ^ 2 + X v ^ 2) / 2) =
        (∑ u ∈ T, ∑ v ∈ T.filter (fun v => (∏ i, v i) = (∏ i, u i)), (X u ^ 2 / 2)) +
        (∑ u ∈ T, ∑ v ∈ T.filter (fun v => (∏ i, v i) = (∏ i, u i)), (X v ^ 2 / 2)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ => by ring
    have hswap :
        ∑ u ∈ T, ∑ v ∈ T.filter (fun v => (∏ i, v i) = (∏ i, u i)), (X v ^ 2 / 2) =
        ∑ v ∈ T, ∑ u ∈ T.filter (fun u => (∏ i, u i) = (∏ i, v i)), (X v ^ 2 / 2) := by
      simp_rw [Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ => ?_
      simp [eq_comm]
    rw [hsplit, hswap, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    simp only [Finset.sum_const, nsmul_eq_mul]
    ring
  have hfac :
      ∑ u ∈ T, ((T.filter (fun v => (∏ i, v i) = (∏ i, u i))).card : ℝ) * X u ^ 2 ≤
      (Nat.factorial k : ℝ) * ∑ u ∈ T, X u ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun u hu => ?_
    have hcard_le : ((T.filter (fun v => (∏ i, v i) = (∏ i, u i))).card : ℝ) ≤ (Nat.factorial k : ℝ) := by
      exact_mod_cast prime_tuple_prod_fiber_card_le_factorial k (fun p hp => (hP p hp).1) u
        (fun i => (Fintype.mem_piFinset.mp hu) i)
    exact mul_le_mul_of_nonneg_right hcard_le (sq_nonneg _)
  have hpow_eq : ∑ u ∈ T, X u ^ 2 = (∑ p ∈ P, ‖a p‖ ^ 2) ^ k := by
    rw [Finset.sum_pow']
    refine Finset.sum_congr rfl fun u _ => ?_
    dsimp only [X]
    rw [Finset.prod_pow]
  exact hre_le.trans (hamgm.trans (hsymm.le.trans (hfac.trans_eq (by rw [hpow_eq]))))

/-! ### Section 4: Iterated Box-Kernel Exponential Decay, Ramanujan Tail & GCD-Shift Sieve -/

/-- Box-average Mellin kernel frequency decay: for `h > 0`, `w.re ≤ 0`, and `w.im ≠ 0`,
`‖(exp(h * w) - 1) / (h * w)‖ ≤ 2 / (h * |w.im|)`. -/
theorem boxKernel_norm_le {h : ℝ} (hh : 0 < h) {w : ℂ} (hre : w.re ≤ 0) (him : w.im ≠ 0) :
    ‖(Complex.exp ((h : ℂ) * w) - 1) / ((h : ℂ) * w)‖ ≤ 2 / (h * |w.im|) := by
  have him_pos : 0 < |w.im| := abs_pos.mpr him
  have hnum : ‖Complex.exp ((h : ℂ) * w) - 1‖ ≤ 2 := by
    have hexp_le : ‖Complex.exp ((h : ℂ) * w)‖ ≤ 1 := by
      rw [Complex.norm_exp]
      have hre_hw : ((h : ℂ) * w).re = h * w.re := by simp
      rw [hre_hw]
      exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hh.le hre)
    calc ‖Complex.exp ((h : ℂ) * w) - 1‖
        ≤ ‖Complex.exp ((h : ℂ) * w)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ ≤ 1 + 1 := by rw [norm_one]; linarith
      _ = 2 := by norm_num
  have hden : h * |w.im| ≤ ‖(h : ℂ) * w‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hh.le]
    exact mul_le_mul_of_nonneg_left (Complex.abs_im_le_norm w) hh.le
  rw [norm_div]
  calc ‖Complex.exp ((h : ℂ) * w) - 1‖ / ‖(h : ℂ) * w‖
      ≤ 2 / ‖(h : ℂ) * w‖ := div_le_div_of_nonneg_right hnum (norm_nonneg _)
    _ ≤ 2 / (h * |w.im|) := div_le_div_of_nonneg_left (by norm_num) (mul_pos hh him_pos) hden

/-- Exponential off-window decay of the `m`-fold iterated box-average Mellin kernel:
for `h > 0`, `w.re ≤ 0`, and `4 ≤ h * |w.im|`,
`‖((exp(h * w) - 1) / (h * w)) ^ m‖ ≤ (1 / 2) ^ m`. -/
theorem iteratedBoxKernel_exp_decay {h : ℝ} (hh : 0 < h) {w : ℂ} (hre : w.re ≤ 0)
    (hfar : 4 ≤ h * |w.im|) (m : ℕ) :
    ‖((Complex.exp ((h : ℂ) * w) - 1) / ((h : ℂ) * w)) ^ m‖ ≤ (1 / 2 : ℝ) ^ m := by
  have him : w.im ≠ 0 := by
    intro h0
    rw [h0, abs_zero, mul_zero] at hfar
    linarith
  have h1 : ‖(Complex.exp ((h : ℂ) * w) - 1) / ((h : ℂ) * w)‖ ≤ 1 / 2 := by
    refine (boxKernel_norm_le hh hre him).trans ?_
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith
  rw [norm_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) h1 m

private lemma sum_inv_sq_tail_le (M₀ K : ℕ) (hM₀ : 1 ≤ M₀) :
    ∑ m ∈ Finset.Ioc M₀ K, (1 : ℝ) / (m : ℝ) ^ 2 ≤ 1 / (M₀ : ℝ) := by
  by_cases hle : K ≤ M₀
  · have hemp : Finset.Ioc M₀ K = ∅ := Finset.Ioc_eq_empty (by omega)
    rw [hemp, Finset.sum_empty]
    positivity
  · have hstep : ∀ m ∈ Finset.Ioc M₀ K,
        (1 : ℝ) / (m : ℝ) ^ 2 ≤ 1 / ((m - 1 : ℕ) : ℝ) - 1 / (m : ℝ) := by
      intro m hm
      have hm2 : 2 ≤ m := by have := (Finset.mem_Ioc.mp hm).1; omega
      have hcast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
      rw [hcast]
      have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
      have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by
        have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
        linarith
      have hdiff : 1 / ((m : ℝ) - 1) - 1 / (m : ℝ) = 1 / (((m : ℝ) - 1) * (m : ℝ)) := by
        field_simp [hm_pos.ne', hm1_pos.ne']; ring
      rw [hdiff, one_div_le_one_div (by positivity) (by positivity)]
      nlinarith
    refine (Finset.sum_le_sum hstep).trans ?_
    have htel : ∀ t : ℕ, ∑ m ∈ Finset.Ioc M₀ (M₀ + t),
        (1 / ((m - 1 : ℕ) : ℝ) - 1 / (m : ℝ)) = 1 / (M₀ : ℝ) - 1 / ((M₀ + t : ℕ) : ℝ) := by
      intro t
      induction t with
      | zero => simp
      | succ t ih =>
        have hIoc : Finset.Ioc M₀ (M₀ + (t + 1)) = insert (M₀ + t + 1) (Finset.Ioc M₀ (M₀ + t)) := by
          ext x
          simp only [Finset.mem_Ioc, Finset.mem_insert]
          omega
        have hnot : M₀ + t + 1 ∉ Finset.Ioc M₀ (M₀ + t) := by
          simp only [Finset.mem_Ioc]; omega
        rw [hIoc, Finset.sum_insert hnot, ih]
        have hsub : M₀ + t + 1 - 1 = M₀ + t := by omega
        have hadd : M₀ + (t + 1) = M₀ + t + 1 := by omega
        rw [hsub, hadd]
        ring
    have hK : K = M₀ + (K - M₀) := by omega
    rw [hK, htel (K - M₀)]
    have hnn : (0 : ℝ) ≤ 1 / ((M₀ + (K - M₀) : ℕ) : ℝ) := by positivity
    linarith

private lemma sum_inv_sq_from_one_le (K : ℕ) :
    ∑ m ∈ Finset.Ioc 0 K, (1 : ℝ) / (m : ℝ) ^ 2 ≤ 2 := by
  by_cases hK : K = 0
  · subst hK; simp
  · have hsplit : Finset.Ioc 0 K = insert 1 (Finset.Ioc 1 K) := by
      ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
    have hnot : 1 ∉ Finset.Ioc 1 K := by simp
    rw [hsplit, Finset.sum_insert hnot]
    have htail := sum_inv_sq_tail_le 1 K le_rfl
    norm_num at htail ⊢
    linarith

/-- Universal Ramanujan-sum / GCD quadratic tail bound: for any `ℓ ≥ 1`, `P ≥ 1`, and `R : ℕ`,
`∑_{P < r ≤ R} gcd(r, ℓ) / r^2 ≤ 2 * τ(ℓ) / P`.
Since `‖c_r(ℓ)‖ ≤ gcd(r, ℓ)`, this immediately yields `∑_{P < r ≤ R} ‖c_r(ℓ)‖ / r^2 ≤ 2 * τ(ℓ) / P`. -/
theorem gcd_div_sq_tail_sum_le {ℓ P : ℕ} (hℓ : 1 ≤ ℓ) (hP : 1 ≤ P) (R : ℕ) :
    ∑ r ∈ Finset.Ioc P R, (Nat.gcd r ℓ : ℝ) / (r : ℝ) ^ 2 ≤
      2 * (ℓ.divisors.card : ℝ) / (P : ℝ) := by
  have hℓ0 : ℓ ≠ 0 := by omega
  have hP_pos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast hP
  have hpart :
      ∑ r ∈ Finset.Ioc P R, (Nat.gcd r ℓ : ℝ) / (r : ℝ) ^ 2 =
      ∑ d ∈ ℓ.divisors,
        ∑ r ∈ (Finset.Ioc P R).filter (fun r => Nat.gcd r ℓ = d),
          (Nat.gcd r ℓ : ℝ) / (r : ℝ) ^ 2 := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun r => Nat.gcd r ℓ)]
    intro r _
    exact Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right r ℓ, hℓ0⟩
  rw [hpart]
  have hfiber : ∀ d ∈ ℓ.divisors,
      ∑ r ∈ (Finset.Ioc P R).filter (fun r => Nat.gcd r ℓ = d),
        (Nat.gcd r ℓ : ℝ) / (r : ℝ) ^ 2 ≤ 2 / (P : ℝ) := by
    intro d hd
    have hd_pos : 1 ≤ d := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hd).1 (by omega)
    have hd_rpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
    let M₀ : ℕ := P / d
    let K : ℕ := R / d
    let F := (Finset.Ioc P R).filter (fun r => Nat.gcd r ℓ = d)
    have hinj : Set.InjOn (fun r : ℕ => r / d) (F : Set ℕ) := by
      intro r₁ hr₁ r₂ hr₂ hq
      dsimp only at hq
      have hd1 : d ∣ r₁ := (Finset.mem_filter.mp hr₁).2 ▸ Nat.gcd_dvd_left r₁ ℓ
      have hd2 : d ∣ r₂ := (Finset.mem_filter.mp hr₂).2 ▸ Nat.gcd_dvd_left r₂ ℓ
      rw [← Nat.mul_div_cancel' hd1, ← Nat.mul_div_cancel' hd2, hq]
    have hsub : F.image (fun r => r / d) ⊆ Finset.Ioc M₀ K := by
      intro m hm
      rcases Finset.mem_image.mp hm with ⟨r, hr, rfl⟩
      have hrIoc := (Finset.mem_filter.mp hr).1
      have hgcd := (Finset.mem_filter.mp hr).2
      have hdvd : d ∣ r := hgcd ▸ Nat.gcd_dvd_left r ℓ
      have hrP : P < r := (Finset.mem_Ioc.mp hrIoc).1
      have hrR : r ≤ R := (Finset.mem_Ioc.mp hrIoc).2
      refine Finset.mem_Ioc.mpr ⟨?_, Nat.div_le_div_right hrR⟩
      by_contra hle
      have hle' : r / d ≤ P / d := not_lt.mp hle
      have h1 : d * (r / d) ≤ d * (P / d) := Nat.mul_le_mul_left d hle'
      rw [Nat.mul_div_cancel' hdvd] at h1
      have h2 : d * (P / d) ≤ P := Nat.mul_div_le P d
      omega
    have hrew :
        ∑ r ∈ F, (Nat.gcd r ℓ : ℝ) / (r : ℝ) ^ 2 =
        (1 / (d : ℝ)) * ∑ m ∈ F.image (fun r => r / d), (1 : ℝ) / (m : ℝ) ^ 2 := by
      rw [Finset.sum_image hinj, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r hr => ?_
      have hgcd : Nat.gcd r ℓ = d := (Finset.mem_filter.mp hr).2
      have hdvd : d ∣ r := hgcd ▸ Nat.gcd_dvd_left r ℓ
      have hr_eq : (r : ℝ) = (d : ℝ) * ((r / d : ℕ) : ℝ) := by
        exact_mod_cast (Nat.mul_div_cancel' hdvd).symm
      rw [hgcd, hr_eq]
      have hm_ne : ((r / d : ℕ) : ℝ) ≠ 0 := by
        have hr0 : 0 < r := lt_of_le_of_lt (by omega : 0 ≤ P) (Finset.mem_Ioc.mp (Finset.mem_filter.mp hr).1).1
        have hdm : 0 < r / d := Nat.div_pos (Nat.le_of_dvd hr0 hdvd) hd_pos
        exact_mod_cast hdm.ne'
      field_simp [hd_rpos.ne', hm_ne]
    rw [hrew]
    have hle_tail :
        (1 / (d : ℝ)) * ∑ m ∈ F.image (fun r => r / d), (1 : ℝ) / (m : ℝ) ^ 2 ≤
        (1 / (d : ℝ)) * ∑ m ∈ Finset.Ioc M₀ K, (1 : ℝ) / (m : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity) (by positivity)
    refine hle_tail.trans ?_
    by_cases hM0 : M₀ = 0
    · have hd_gt : P < d := by
        dsimp only [M₀] at hM0
        exact (Nat.div_eq_zero_iff_lt hd_pos).mp hM0
      have hd_rgt : (P : ℝ) < (d : ℝ) := by exact_mod_cast hd_gt
      rw [hM0]
      have hsum2 := sum_inv_sq_from_one_le K
      calc (1 / (d : ℝ)) * ∑ m ∈ Finset.Ioc 0 K, (1 : ℝ) / (m : ℝ) ^ 2
          ≤ (1 / (d : ℝ)) * 2 := mul_le_mul_of_nonneg_left hsum2 (by positivity)
        _ = 2 / (d : ℝ) := by ring
        _ ≤ 2 / (P : ℝ) := div_le_div_of_nonneg_left (by norm_num) hP_pos hd_rgt.le
    · have hM1 : 1 ≤ M₀ := Nat.pos_of_ne_zero hM0
      have hsumM := sum_inv_sq_tail_le M₀ K hM1
      have h2dM : P < 2 * d * M₀ := by
        have hdiv : P < d * (M₀ + 1) := by
          dsimp only [M₀]
          have := Nat.lt_div_mul_add (a := P) hd_pos
          nlinarith [Nat.mul_comm (P / d) d]
        nlinarith
      have h2dM_r : (P : ℝ) ≤ 2 * (d : ℝ) * (M₀ : ℝ) := by exact_mod_cast h2dM.le
      have hM_rpos : (0 : ℝ) < (M₀ : ℝ) := by exact_mod_cast hM1
      calc (1 / (d : ℝ)) * ∑ m ∈ Finset.Ioc M₀ K, (1 : ℝ) / (m : ℝ) ^ 2
          ≤ (1 / (d : ℝ)) * (1 / (M₀ : ℝ)) := mul_le_mul_of_nonneg_left hsumM (by positivity)
        _ = 1 / ((d : ℝ) * (M₀ : ℝ)) := by ring
        _ ≤ 2 / (P : ℝ) := by
            rw [div_le_div_iff₀ (mul_pos hd_rpos hM_rpos) hP_pos]
            linarith
  calc ∑ d ∈ ℓ.divisors,
        ∑ r ∈ (Finset.Ioc P R).filter (fun r => Nat.gcd r ℓ = d),
          (Nat.gcd r ℓ : ℝ) / (r : ℝ) ^ 2
      ≤ ∑ _d ∈ ℓ.divisors, (2 / (P : ℝ)) := Finset.sum_le_sum hfiber
    _ = (ℓ.divisors.card : ℝ) * (2 / (P : ℝ)) := by simp
    _ = 2 * (ℓ.divisors.card : ℝ) / (P : ℝ) := by ring

/-- High-GCD interval count bound: in any interval `[a, a + M)`, the number of integers `n`
with `gcd(n, ℓ) > Y` is at most `τ(ℓ) * (1 + M / (Y + 1))`. -/
theorem gcd_gt_interval_card_le {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (a M Y : ℕ) :
    ((Finset.Ico a (a + M)).filter (fun n => Y < Nat.gcd n ℓ)).card ≤
      ℓ.divisors.card * (1 + M / (Y + 1)) := by
  have hℓ0 : ℓ ≠ 0 := by omega
  let S := (Finset.Ico a (a + M)).filter (fun n => Y < Nat.gcd n ℓ)
  have hcov : S ⊆ ℓ.divisors.biUnion (fun d => S.filter (fun n => Nat.gcd n ℓ = d)) := by
    intro n hn
    exact Finset.mem_biUnion.mpr ⟨Nat.gcd n ℓ,
      Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right n ℓ, hℓ0⟩,
      Finset.mem_filter.mpr ⟨hn, rfl⟩⟩
  have hfiber : ∀ d ∈ ℓ.divisors,
      (S.filter (fun n => Nat.gcd n ℓ = d)).card ≤ 1 + M / (Y + 1) := by
    intro d _
    let F := S.filter (fun n => Nat.gcd n ℓ = d)
    by_cases hne : F.Nonempty
    · let n₀ := F.min' hne
      have hn₀F : n₀ ∈ F := Finset.min'_mem F hne
      have hn₀S : n₀ ∈ S := (Finset.mem_filter.mp hn₀F).1
      have hd_eq : Nat.gcd n₀ ℓ = d := (Finset.mem_filter.mp hn₀F).2
      have hd_gt : Y + 1 ≤ d := by
        have := (Finset.mem_filter.mp hn₀S).2
        omega
      have hd_pos : 0 < d := by omega
      have hd_n0 : d ∣ n₀ := hd_eq ▸ Nat.gcd_dvd_left n₀ ℓ
      have ha_le : a ≤ n₀ := (Finset.mem_Ico.mp (Finset.mem_filter.mp hn₀S).1).1
      have hinj : Set.InjOn (fun n : ℕ => (n - n₀) / d) (F : Set ℕ) := by
        intro x hx y hy hq
        dsimp only at hq
        have hx_ge : n₀ ≤ x := Finset.min'_le F x hx
        have hy_ge : n₀ ≤ y := Finset.min'_le F y hy
        have hdx : d ∣ x := (Finset.mem_filter.mp hx).2 ▸ Nat.gcd_dvd_left x ℓ
        have hdy : d ∣ y := (Finset.mem_filter.mp hy).2 ▸ Nat.gcd_dvd_left y ℓ
        have hd_subx : d ∣ x - n₀ := Nat.dvd_sub hdx hd_n0
        have hd_suby : d ∣ y - n₀ := Nat.dvd_sub hdy hd_n0
        have heq_sub : x - n₀ = y - n₀ := by
          rw [← Nat.mul_div_cancel' hd_subx, ← Nat.mul_div_cancel' hd_suby, hq]
        omega
      have hsub : F.image (fun n => (n - n₀) / d) ⊆ Finset.range (1 + M / (Y + 1)) := by
        intro k hk
        rcases Finset.mem_image.mp hk with ⟨n, hn, rfl⟩
        have hn_lt : n < a + M := (Finset.mem_Ico.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hn).1).1).2
        have hdiff_le : n - n₀ ≤ M := by omega
        have hdiv_le : (n - n₀) / d ≤ M / (Y + 1) :=
          (Nat.div_le_div_right hdiff_le).trans (Nat.div_le_div_left hd_gt (by omega))
        exact Finset.mem_range.mpr (by omega)
      calc F.card = (F.image (fun n => (n - n₀) / d)).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ (Finset.range (1 + M / (Y + 1))).card := Finset.card_le_card hsub
        _ = 1 + M / (Y + 1) := Finset.card_range _
    · change F.card ≤ _
      rw [Finset.not_nonempty_iff_eq_empty.mp hne]
      simp
  calc S.card
      ≤ (ℓ.divisors.biUnion (fun d => S.filter (fun n => Nat.gcd n ℓ = d))).card :=
        Finset.card_le_card hcov
    _ ≤ ∑ d ∈ ℓ.divisors, (S.filter (fun n => Nat.gcd n ℓ = d)).card := Finset.card_biUnion_le
    _ ≤ ∑ _d ∈ ℓ.divisors, (1 + M / (Y + 1)) := Finset.sum_le_sum hfiber
    _ = ℓ.divisors.card * (1 + M / (Y + 1)) := by simp

end GoldbachCircleToolkit
