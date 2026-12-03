/-
Copyright (c) 2026 Goldbach Proofs Third-Party Resources Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

L2 General Pure-Mathlib Analytic Number Theory Toolkit:
Dirichlet Character Cancellation, Right-Half-Plane & Critical-Strip Upper/Derivative Bounds
for `DirichletCharacter.LFunction`, Vertical-Line & Strip Lower Bounds (`nonprincipal_line_lower`,
`nonprincipal_strip_lower`, `nonprincipal_strip_extension_lower`), and Real-Character Positivity
on `σ ≥ 1` (`real_character_LFunction_pos_of_one_le`).

Distilled and generalized from the community high-frequency cluster (`32–33` independent
occurrences across `CGandGameEngineLearner/goldbach-proofs`, Apache-2.0, including
`Conjectures/Cuts/Task99e80d58f6e0903252cdff36.lean`), placed in
`GoldbachCircleToolkit.DirichletLStrip` with zero external axioms.
-/
import Mathlib

open Complex Set Topology Metric
open scoped BigOperators

namespace GoldbachCircleToolkit.DirichletLStrip

/-! ### Section 1: Character Value & Partial-Sum Cancellation Bounds -/

/-- Every value of a complex Dirichlet character has norm at most `1`. -/
theorem dirichletChar_norm_le_one {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (a : ZMod q) :
    ‖χ a‖ ≤ 1 := by
  by_cases hu : IsUnit a
  · rcases hu with ⟨u, rfl⟩
    have hpow : χ (u : ZMod q) ^ Fintype.card (ZMod q)ˣ = 1 := by
      rw [← map_pow, ← Units.val_pow_eq_pow_val, pow_card_eq_one, Units.val_one, map_one]
    have hnorm_pow : ‖χ (u : ZMod q)‖ ^ Fintype.card (ZMod q)ˣ = 1 := by
      rw [← norm_pow, hpow, norm_one]
    have hpos : 0 < Fintype.card (ZMod q)ˣ := Fintype.card_pos
    have hnorm_eq : ‖χ (u : ZMod q)‖ = 1 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : ‖χ (u : ZMod q)‖ ^ Fintype.card (ZMod q)ˣ < 1 ^ Fintype.card (ZMod q)ˣ :=
          pow_lt_pow_left₀ hlt (norm_nonneg _) (ne_of_gt hpos)
        rw [hnorm_pow, one_pow] at this; exact lt_irrefl _ this
      · have : 1 ^ Fintype.card (ZMod q)ˣ < ‖χ (u : ZMod q)‖ ^ Fintype.card (ZMod q)ˣ :=
          pow_lt_pow_left₀ hgt zero_le_one (ne_of_gt hpos)
        rw [hnorm_pow, one_pow] at this; exact lt_irrefl _ this
    exact le_of_eq hnorm_eq
  · rw [MulChar.map_nonunit χ hu, norm_zero]
    exact zero_le_one

/-- Every full period of `q` consecutive integers sums to `0` under a non-principal
Dirichlet character modulo `q`. -/
theorem dirichletChar_full_period_sum_eq_zero {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) (m : ℕ) :
    (∑ n ∈ Finset.Ico m (m + q), χ (n : ZMod q)) = 0 := by
  have hsum : (∑ a : ZMod q, χ a) = 0 := MulChar.sum_eq_zero_of_ne_one hχ
  have hbij : (∑ n ∈ Finset.Ico m (m + q), χ (n : ZMod q)) = ∑ a : ZMod q, χ a := by
    refine Finset.sum_bij (fun n _ => (n : ZMod q)) (fun _ _ => Finset.mem_univ _) ?_ ?_ (fun _ _ => rfl)
    · intro a ha b hb hab
      rw [Finset.mem_Ico] at ha hb

      have hEq : (a : ZMod q) = (b : ZMod q) := hab
      rw [ZMod.natCast_eq_natCast_iff] at hEq
      by_cases hle : a ≤ b
      · have hd : q ∣ b - a := (Nat.modEq_iff_dvd' hle).mp hEq
        have hlt : b - a < q := by omega
        have h0 : b - a = 0 := Nat.eq_zero_of_dvd_of_lt hd hlt
        omega
      · have hle' : b ≤ a := Nat.le_of_not_le hle
        have hd : q ∣ a - b := (Nat.modEq_iff_dvd' hle').mp hEq.symm
        have hlt : a - b < q := by omega
        have h0 : a - b = 0 := Nat.eq_zero_of_dvd_of_lt hd hlt
        omega
    · intro a _
      have hq : 0 < q := NeZero.pos q
      let r := (a.val + q - m % q) % q
      refine ⟨m + r, ?_, ?_⟩
      · rw [Finset.mem_Ico]
        exact ⟨Nat.le_add_right m r, by have := Nat.mod_lt (a.val + q - m % q) hq; omega⟩
      · have hval : ((m + r : ℕ) : ZMod q) = (a.val : ZMod q) := by
          rw [ZMod.natCast_eq_natCast_iff]
          show (m + r) % q = a.val % q
          have hm_lt : m % q < q := Nat.mod_lt m hq
          have hadd : m % q + (a.val + q - m % q) = a.val + q := by omega
          calc (m + r) % q = (m % q + r % q) % q := Nat.add_mod m r q
            _ = (m % q + (a.val + q - m % q) % q) % q := by dsimp only [r]; rw [Nat.mod_mod]
            _ = ((m % q) % q + (a.val + q - m % q) % q) % q := by rw [Nat.mod_mod]
            _ = (m % q + (a.val + q - m % q)) % q := (Nat.add_mod (m % q) _ q).symm
            _ = (a.val + q) % q := by rw [hadd]
            _ = a.val % q := Nat.add_mod_right a.val q
        rw [hval, ZMod.natCast_zmod_val]
  rw [hbij, hsum]

/-- Trivial period cancellation bound: for any non-principal Dirichlet character `χ` mod `q`
and any `N : ℕ`, `‖∑ n ∈ Finset.Icc 1 N, χ n‖ ≤ q`. -/
theorem dirichletChar_partial_sum_norm_le {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) (N : ℕ) :
    ‖∑ n ∈ Finset.Icc 1 N, χ (n : ZMod q)‖ ≤ (q : ℝ) := by
  have hq : 0 < q := NeZero.pos q
  have hIco : Finset.Icc 1 N = Finset.Ico 1 (N + 1) := by
    ext n; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
  rw [hIco]
  clear hIco
  -- Strong induction on N subtracting full blocks of length q
  induction N using Nat.strong_induction_on with
  | ind k ih =>
    by_cases hkq : k < q
    · refine le_trans (norm_sum_le _ _) ?_
      calc (∑ n ∈ Finset.Ico 1 (k + 1), ‖χ (n : ZMod q)‖)
          ≤ ∑ _n ∈ Finset.Ico 1 (k + 1), (1 : ℝ) :=
            Finset.sum_le_sum fun n _ => dirichletChar_norm_le_one χ _
        _ = (k : ℝ) := by simp
        _ ≤ (q : ℝ) := by exact_mod_cast le_of_lt hkq
    · have hle : q ≤ k := Nat.le_of_not_lt hkq
      have hsplit : Finset.Ico 1 (k + 1) =
          Finset.Ico 1 (k - q + 1) ∪ Finset.Ico (k - q + 1) (k - q + 1 + q) := by
        ext n; simp only [Finset.mem_Ico, Finset.mem_union]; omega
      have hdisj : Disjoint (Finset.Ico 1 (k - q + 1)) (Finset.Ico (k - q + 1) (k - q + 1 + q)) := by
        rw [Finset.disjoint_left]
        intro n hn1 hn2
        rw [Finset.mem_Ico] at hn1 hn2
        omega
      rw [hsplit, Finset.sum_union hdisj, dirichletChar_full_period_sum_eq_zero hχ (k - q + 1),
        add_zero]
      exact ih (k - q) (by omega)

/-! ### Section 2: Explicit Upper Bounds for `L(s, χ)` and `L'(s, χ)` on `Re(s) > 1` -/

private lemma sum_rpow_neg_le_one_add_inv {σ : ℝ} (hσ : 1 < σ) (N : ℕ) :
    (∑ n ∈ Finset.Icc 1 N, (n : ℝ) ^ (-σ)) ≤ 1 + 1 / (σ - 1) := by
  have hσ1 : 0 < σ - 1 := sub_pos.mpr hσ
  have hstrong : ∀ M : ℕ, 1 ≤ M →
      (∑ n ∈ Finset.Icc 1 M, (n : ℝ) ^ (-σ)) ≤ 1 + (1 - (M : ℝ) ^ (1 - σ)) / (σ - 1) := by
    intro M hM
    induction M, hM using Nat.le_induction with
    | base => simp
    | succ k hk ih =>
      have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnotmem : k + 1 ∉ Finset.Icc 1 k := by simp
      rw [hIcc, Finset.sum_insert hnotmem]
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
      have hlt : (k : ℝ) < ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_self k
      have hcont : ContinuousOn (fun u : ℝ => -(u ^ (1 - σ))) (Set.Icc (k : ℝ) ((k + 1 : ℕ) : ℝ)) := by
        intro u hu
        have hu_pos : 0 < u := lt_of_lt_of_le hk_pos hu.1
        exact (Real.continuousAt_rpow_const u (1 - σ) (Or.inl (ne_of_gt hu_pos))).neg.continuousWithinAt
      have hdiff : ∀ u ∈ Set.Ioo (k : ℝ) ((k + 1 : ℕ) : ℝ),
          HasDerivAt (fun x : ℝ => -(x ^ (1 - σ))) ((σ - 1) * u ^ (-σ)) u := by
        intro u hu
        have hu_pos : 0 < u := lt_trans hk_pos hu.1
        have h := (Real.hasDerivAt_rpow_const (p := 1 - σ) (Or.inl (ne_of_gt hu_pos))).neg
        have hval : -((1 - σ) * u ^ (1 - σ - 1)) = (σ - 1) * u ^ (-σ) := by
          have hexp : 1 - σ - 1 = -σ := by ring
          rw [hexp]; ring
        rwa [hval] at h
      rcases exists_hasDerivAt_eq_slope (fun u : ℝ => -(u ^ (1 - σ)))
          (fun u => (σ - 1) * u ^ (-σ)) hlt hcont hdiff with ⟨c, hc, hc_eq⟩
      have hdiff1 : ((k + 1 : ℕ) : ℝ) - (k : ℝ) = 1 := by push_cast; ring
      rw [hdiff1, div_one] at hc_eq
      have hc_pos : 0 < c := lt_trans hk_pos hc.1
      have hmono : ((k + 1 : ℕ) : ℝ) ^ (-σ) ≤ c ^ (-σ) :=
        Real.rpow_le_rpow_of_nonpos hc_pos (le_of_lt hc.2) (by linarith)
      have hstep : ((k + 1 : ℕ) : ℝ) ^ (-σ) ≤
          ((k : ℝ) ^ (1 - σ) - ((k + 1 : ℕ) : ℝ) ^ (1 - σ)) / (σ - 1) := by
        rw [le_div_iff₀ hσ1]
        have hmul : (σ - 1) * ((k + 1 : ℕ) : ℝ) ^ (-σ) ≤ (σ - 1) * c ^ (-σ) :=
          mul_le_mul_of_nonneg_left hmono (le_of_lt hσ1)
        linarith
      have hcomb : (1 - (k : ℝ) ^ (1 - σ)) / (σ - 1) +
          ((k : ℝ) ^ (1 - σ) - ((k + 1 : ℕ) : ℝ) ^ (1 - σ)) / (σ - 1) =
          (1 - ((k + 1 : ℕ) : ℝ) ^ (1 - σ)) / (σ - 1) := by ring
      linarith
  cases N with
  | zero => simp; positivity
  | succ m =>
    have h1 := hstrong (m + 1) (Nat.succ_pos m)
    have hpow_nonneg : 0 ≤ ((m + 1 : ℕ) : ℝ) ^ (1 - σ) :=
      Real.rpow_nonneg (Nat.cast_nonneg _) _
    have hdiv : (1 - ((m + 1 : ℕ) : ℝ) ^ (1 - σ)) / (σ - 1) ≤ 1 / (σ - 1) :=
      div_le_div_of_nonneg_right (by linarith) (le_of_lt hσ1)
    linarith

private lemma tsum_rpow_inv_le {σ : ℝ} (hσ : 1 < σ) :
    (∑' n : ℕ, ((n : ℝ) ^ σ)⁻¹) ≤ 1 + 1 / (σ - 1) := by
  have hs : Summable (fun n : ℕ => ((n : ℝ) ^ σ)⁻¹) := Real.summable_nat_rpow_inv.mpr hσ
  refine hs.tsum_le_of_sum_range_le (fun N => ?_)
  cases N with
  | zero =>
    simp; positivity
  | succ m =>
    have h0 : ((0 : ℝ) ^ σ)⁻¹ = 0 := by
      rw [Real.zero_rpow (by linarith), inv_zero]
    have hsplit : (∑ n ∈ Finset.range (m + 1), ((n : ℝ) ^ σ)⁻¹) =
        ∑ n ∈ Finset.Icc 1 m, (n : ℝ) ^ (-σ) := by
      rw [Finset.sum_range_succ', Nat.cast_zero, h0, add_zero]
      refine Finset.sum_bij (fun n _ => n + 1) (fun n hn => ?_) (fun _ _ _ _ h => by omega) ?_ ?_
      · rw [Finset.mem_range] at hn; rw [Finset.mem_Icc]; omega
      · intro b hb; rw [Finset.mem_Icc] at hb
        exact ⟨b - 1, Finset.mem_range.mpr (by omega), by omega⟩
      · intro n _
        rw [Real.rpow_neg (Nat.cast_nonneg _)]
    rw [hsplit]
    exact sum_rpow_neg_le_one_add_inv hσ m

private lemma norm_LSeries_term_le {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (s : ℂ) (n : ℕ) :
    ‖LSeries.term (fun k => χ (k : ZMod q)) s n‖ ≤ ((n : ℝ) ^ s.re)⁻¹ := by
  cases n with
  | zero =>
    simp [LSeries.term, Real.rpow_nonneg]
  | succ k =>
    have hpos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos k)
    simp only [LSeries.term, Nat.succ_ne_zero, ↓reduceIte, norm_div]
    have hden : ‖((k + 1 : ℕ) : ℂ) ^ s‖ = ((k + 1 : ℕ) : ℝ) ^ s.re := by
      have hcast : (((k + 1 : ℕ) : ℝ) : ℂ) = ((k + 1 : ℕ) : ℂ) := Complex.ofReal_natCast _
      rw [← hcast, Complex.norm_cpow_eq_rpow_re_of_pos hpos]
    rw [hden, div_eq_mul_inv]
    simpa [one_mul] using
      mul_le_mul_of_nonneg_right (dirichletChar_norm_le_one χ _)
        (inv_nonneg.mpr (Real.rpow_nonneg (le_of_lt hpos) _))

/-- Explicit constant-free upper bound on `DirichletCharacter.LFunction χ s` for `1 < s.re`:
`‖DirichletCharacter.LFunction χ s‖ ≤ 1 + 1 / (s.re - 1)`. -/
theorem LFunction_norm_le_of_one_lt_re {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 1 < s.re) :
    ‖DirichletCharacter.LFunction χ s‖ ≤ 1 + 1 / (s.re - 1) := by
  rw [DirichletCharacter.LFunction_eq_LSeries χ hs]
  change ‖∑' n : ℕ, LSeries.term (fun k => χ (k : ZMod q)) s n‖ ≤ 1 + 1 / (s.re - 1)
  have hdom : Summable (fun n : ℕ => ((n : ℝ) ^ s.re)⁻¹) := Real.summable_nat_rpow_inv.mpr hs
  have hnorm_sum : Summable (fun n : ℕ => ‖LSeries.term (fun k => χ (k : ZMod q)) s n‖) :=
    hdom.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => norm_LSeries_term_le χ s n)
  calc ‖∑' n : ℕ, LSeries.term (fun k => χ (k : ZMod q)) s n‖
      ≤ ∑' n : ℕ, ‖LSeries.term (fun k => χ (k : ZMod q)) s n‖ :=
        norm_tsum_le_tsum_norm hnorm_sum
    _ ≤ ∑' n : ℕ, ((n : ℝ) ^ s.re)⁻¹ :=
        hnorm_sum.tsum_le_tsum (fun n => norm_LSeries_term_le χ s n) hdom
    _ ≤ 1 + 1 / (s.re - 1) := tsum_rpow_inv_le hs

/-- Explicit Cauchy-disk upper bound on `deriv (DirichletCharacter.LFunction χ) s` for `1 < s.re`:
`‖deriv (DirichletCharacter.LFunction χ) s‖ ≤ (2 / (s.re - 1)) * (1 + 2 / (s.re - 1))`. -/
theorem LFunction_deriv_norm_le_of_one_lt_re {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 1 < s.re) :
    ‖deriv (DirichletCharacter.LFunction χ) s‖ ≤
      (2 / (s.re - 1)) * (1 + 2 / (s.re - 1)) := by
  set R : ℝ := (s.re - 1) / 2 with hR_def
  have hR_pos : 0 < R := by linarith
  have hdiff : DiffContOnCl ℂ (DirichletCharacter.LFunction χ) (Metric.ball s R) := by
    refine DifferentiableOn.diffContOnCl ?_
    intro z hz
    have hdist : ‖z - s‖ ≤ R := by
      simpa [Metric.mem_closedBall, dist_eq_norm] using Metric.closure_ball_subset_closedBall hz
    have hre_diff : |z.re - s.re| ≤ R := by
      calc |z.re - s.re| = |(z - s).re| := by simp
        _ ≤ ‖z - s‖ := Complex.abs_re_le_norm _
        _ ≤ R := hdist
    have hz_re : 1 < z.re := by linarith [(abs_le.mp hre_diff).1]
    have hz_ne1 : z ≠ 1 := by
      intro h1; rw [h1] at hz_re; simp at hz_re
    exact (DirichletCharacter.differentiableAt_LFunction χ z (Or.inl hz_ne1)).differentiableWithinAt
  have hbound : ∀ z ∈ Metric.sphere s R,
      ‖DirichletCharacter.LFunction χ z‖ ≤ 1 + 2 / (s.re - 1) := by
    intro z hz
    have hdist : ‖z - s‖ = R := by simpa [Metric.mem_sphere, dist_eq_norm] using hz
    have hre_diff : |z.re - s.re| ≤ R := by
      calc |z.re - s.re| = |(z - s).re| := by simp
        _ ≤ ‖z - s‖ := Complex.abs_re_le_norm _
        _ = R := hdist
    have hz_ge : 1 + R ≤ z.re := by linarith [(abs_le.mp hre_diff).1]
    have hz_gt : 1 < z.re := by linarith
    have h1 := LFunction_norm_le_of_one_lt_re χ hz_gt
    have hinv : 1 / (z.re - 1) ≤ 2 / (s.re - 1) := by
      have hsub : (s.re - 1) / 2 ≤ z.re - 1 := by linarith
      have hpos1 : 0 < (s.re - 1) / 2 := by linarith
      have hle := one_div_le_one_div_of_le hpos1 hsub
      have heq : 1 / ((s.re - 1) / 2) = 2 / (s.re - 1) := by field_simp
      linarith
    linarith
  have hcauchy := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hR_pos hdiff hbound
  have heq : (1 + 2 / (s.re - 1)) / R = (2 / (s.re - 1)) * (1 + 2 / (s.re - 1)) := by
    rw [hR_def]; field_simp
  rwa [heq] at hcauchy

/-- Explicit quantitative lower bound on `DirichletCharacter.LFunction χ s` for `2 < s.re`:
`1 - 1 / (s.re - 1) ≤ ‖DirichletCharacter.LFunction χ s‖`. -/
theorem LFunction_norm_ge_of_two_lt_re {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 2 < s.re) :
    1 - 1 / (s.re - 1) ≤ ‖DirichletCharacter.LFunction χ s‖ := by
  have hs1 : 1 < s.re := by linarith
  rw [DirichletCharacter.LFunction_eq_LSeries χ hs1]
  change 1 - 1 / (s.re - 1) ≤ ‖∑' n : ℕ, LSeries.term (fun k => χ (k : ZMod q)) s n‖
  have hdom : Summable (fun n : ℕ => ((n : ℝ) ^ s.re)⁻¹) := Real.summable_nat_rpow_inv.mpr hs1
  have hnorm_sum : Summable (fun n : ℕ => ‖LSeries.term (fun k => χ (k : ZMod q)) s n‖) :=
    hdom.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => norm_LSeries_term_le χ s n)
  have hsum : Summable (fun n : ℕ => LSeries.term (fun k => χ (k : ZMod q)) s n) :=
    hnorm_sum.of_norm
  have hsum1 : Summable (fun n : ℕ => LSeries.term (fun k => χ (k : ZMod q)) s (n + 1)) :=
    hsum.comp_injective Nat.succ_injective
  have hsplit : (∑' n : ℕ, LSeries.term (fun k => χ (k : ZMod q)) s n) =
      1 + ∑' n : ℕ, LSeries.term (fun k => χ (k : ZMod q)) s (n + 2) := by
    rw [hsum.tsum_eq_zero_add, hsum1.tsum_eq_zero_add]
    simp [LSeries.term, add_assoc, one_add_one_eq_two]
  have htail_dom : Summable (fun n : ℕ => (((n + 2 : ℕ) : ℝ) ^ s.re)⁻¹) :=
    hdom.comp_injective (fun _ _ h => by omega)
  have htail_norm : Summable (fun n : ℕ => ‖LSeries.term (fun k => χ (k : ZMod q)) s (n + 2)‖) :=
    hnorm_sum.comp_injective (fun _ _ h => by omega)
  have htail_le : ‖∑' n : ℕ, LSeries.term (fun k => χ (k : ZMod q)) s (n + 2)‖ ≤ 1 / (s.re - 1) := by
    have h1 : ‖∑' n : ℕ, LSeries.term (fun k => χ (k : ZMod q)) s (n + 2)‖ ≤
        ∑' n : ℕ, (((n + 2 : ℕ) : ℝ) ^ s.re)⁻¹ :=
      le_trans (norm_tsum_le_tsum_norm htail_norm)
        (htail_norm.tsum_le_tsum (fun n => norm_LSeries_term_le χ s (n + 2)) htail_dom)
    have hdom1 : Summable (fun n : ℕ => (((n + 1 : ℕ) : ℝ) ^ s.re)⁻¹) :=
      hdom.comp_injective Nat.succ_injective
    have hsplit_dom : (∑' n : ℕ, ((n : ℝ) ^ s.re)⁻¹) =
        1 + ∑' n : ℕ, (((n + 2 : ℕ) : ℝ) ^ s.re)⁻¹ := by
      rw [hdom.tsum_eq_zero_add, hdom1.tsum_eq_zero_add]
      have h0 : ((0 : ℝ) ^ s.re)⁻¹ = 0 := by
        rw [Real.zero_rpow (by linarith), inv_zero]
      simp [h0, add_assoc, one_add_one_eq_two]
    have htot := tsum_rpow_inv_le hs1
    linarith
  rw [hsplit]
  have htri := norm_sub_norm_le (1 : ℂ) (-(∑' n : ℕ, LSeries.term (fun k => χ (k : ZMod q)) s (n + 2)))
  simp only [sub_neg_eq_add, norm_one, norm_neg] at htri
  linarith

/-! ### Section 3: Vertical-Line & Critical-Strip Lower Bounds and Real-Character Positivity -/

/-- For any non-principal Dirichlet character `χ`, `DirichletCharacter.LFunction χ` is
continuous on `ℂ`. -/
theorem LFunction_continuous_of_ne_one {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) :
    Continuous (DirichletCharacter.LFunction χ) :=
  (DirichletCharacter.differentiable_LFunction hχ).continuous

/-- **Vertical-Line Positive Lower Bound**:
For any non-principal Dirichlet character `χ`, `1 ≤ σ`, and `0 ≤ T`, there exists `c > 0`
such that `c ≤ ‖DirichletCharacter.LFunction χ (σ + t * I)‖` for all `|t| ≤ T`. -/
theorem nonprincipal_line_lower {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) (σ T : ℝ) (hσ : 1 ≤ σ) (hT : 0 ≤ T) :
    ∃ c > 0, ∀ t : ℝ, |t| ≤ T → c ≤ ‖DirichletCharacter.LFunction χ ((σ : ℂ) + (t : ℂ) * Complex.I)‖ := by
  have hcomp : IsCompact (Set.Icc (-T) T) := isCompact_Icc
  have hne : (Set.Icc (-T) T).Nonempty := ⟨0, by linarith, hT⟩
  have hcont : Continuous (fun t : ℝ => ‖DirichletCharacter.LFunction χ ((σ : ℂ) + (t : ℂ) * Complex.I)‖) := by
    have hline : Continuous (fun t : ℝ => (σ : ℂ) + (t : ℂ) * Complex.I) :=
      continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
    exact continuous_norm.comp ((LFunction_continuous_of_ne_one hχ).comp hline)
  rcases hcomp.exists_isMinOn hne hcont.continuousOn with ⟨t₀, _, ht₀_min⟩
  refine ⟨‖DirichletCharacter.LFunction χ ((σ : ℂ) + (t₀ : ℂ) * Complex.I)‖, ?_, ?_⟩
  · refine norm_pos_iff.mpr (DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ) ?_)
    simp [hσ]
  · intro t ht
    exact ht₀_min (abs_le.mp ht)

/-- **Compact Right-Half-Plane Box Lower Bound**:
For any non-principal Dirichlet character `χ`, `1 ≤ σ₁ ≤ σ₂`, and `0 ≤ T`, there exists `c > 0`
such that `c ≤ ‖DirichletCharacter.LFunction χ s‖` for all `s` with `σ₁ ≤ s.re ≤ σ₂` and `|s.im| ≤ T`. -/
theorem nonprincipal_strip_lower {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) (σ₁ σ₂ T : ℝ)
    (hσ₁ : 1 ≤ σ₁) (hσ : σ₁ ≤ σ₂) (hT : 0 ≤ T) :
    ∃ c > 0, ∀ s : ℂ, σ₁ ≤ s.re → s.re ≤ σ₂ → |s.im| ≤ T →
      c ≤ ‖DirichletCharacter.LFunction χ s‖ := by
  let S : Set ℂ := {s : ℂ | s.re ∈ Set.Icc σ₁ σ₂ ∧ s.im ∈ Set.Icc (-T) T}
  have hS_eq : S = Complex.equivRealProdCLM.symm '' (Set.Icc σ₁ σ₂ ×ˢ Set.Icc (-T) T) := by
    ext s
    constructor
    · intro ⟨hre, him⟩
      refine ⟨(s.re, s.im), ⟨hre, him⟩, ?_⟩
      apply Complex.ext <;> simp
    · rintro ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
      exact ⟨by simpa using hx, by simpa using hy⟩
  have hcomp : IsCompact S := by
    rw [hS_eq]
    exact (isCompact_Icc.prod isCompact_Icc).image Complex.equivRealProdCLM.symm.continuous
  have hne : S.Nonempty := ⟨(σ₁ : ℂ), ⟨by simp, by simp [hσ]⟩, ⟨by simp; linarith, by simp [hT]⟩⟩
  have hcont : Continuous (fun s : ℂ => ‖DirichletCharacter.LFunction χ s‖) :=
    continuous_norm.comp (LFunction_continuous_of_ne_one hχ)
  rcases hcomp.exists_isMinOn hne hcont.continuousOn with ⟨s₀, hs₀_mem, hs₀_min⟩
  refine ⟨‖DirichletCharacter.LFunction χ s₀‖, ?_, ?_⟩
  · refine norm_pos_iff.mpr (DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ) ?_)
    exact le_trans hσ₁ hs₀_mem.1.1
  · intro s h1 h2 him
    exact hs₀_min ⟨⟨h1, h2⟩, abs_le.mp him⟩

/-- **Zero-Free Strip Extension Left of `Re(s) = 1`**:
For any non-principal Dirichlet character `χ` and height `T ≥ 0`, there exist `δ > 0` and `c > 0`
such that `c ≤ ‖DirichletCharacter.LFunction χ s‖` throughout the extended strip
`1 - δ ≤ s.re ≤ 2`, `|s.im| ≤ T`. -/
theorem nonprincipal_strip_extension_lower {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) (T : ℝ) (hT : 0 ≤ T) :
    ∃ δ > 0, ∃ c > 0, ∀ s : ℂ, 1 - δ ≤ s.re → s.re ≤ 2 → |s.im| ≤ T →
      c ≤ ‖DirichletCharacter.LFunction χ s‖ := by
  rcases nonprincipal_strip_lower hχ 1 2 T (le_refl 1) (by norm_num) hT with ⟨c₀, hc₀, hc₀_bound⟩
  let K : Set ℂ := {s : ℂ | s.re ∈ Set.Icc (1 / 2 : ℝ) 2 ∧ s.im ∈ Set.Icc (-T) T}
  have hK_eq : K = Complex.equivRealProdCLM.symm '' (Set.Icc (1 / 2 : ℝ) 2 ×ˢ Set.Icc (-T) T) := by
    ext s
    constructor
    · intro ⟨hre, him⟩
      refine ⟨(s.re, s.im), ⟨hre, him⟩, ?_⟩
      apply Complex.ext <;> simp
    · rintro ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
      exact ⟨by simpa using hx, by simpa using hy⟩
  have hK_comp : IsCompact K := by
    rw [hK_eq]
    exact (isCompact_Icc.prod isCompact_Icc).image Complex.equivRealProdCLM.symm.continuous
  have huc : UniformContinuousOn (DirichletCharacter.LFunction χ) K :=
    hK_comp.uniformContinuousOn_of_continuous (LFunction_continuous_of_ne_one hχ).continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc
  rcases huc (c₀ / 2) (by linarith) with ⟨η, hη, hη_bound⟩
  refine ⟨min (1 / 2) (η / 2), by positivity, c₀ / 2, by linarith, ?_⟩
  intro s hs1 hs2 him
  by_cases hre1 : 1 ≤ s.re
  · exact le_trans (by linarith) (hc₀_bound s hre1 hs2 him)
  · have hs_lt : s.re < 1 := lt_of_not_ge hre1
    let s₁ : ℂ := (1 : ℂ) + (s.im : ℂ) * Complex.I
    have hsK : s ∈ K := ⟨⟨by linarith [min_le_left (1 / 2 : ℝ) (η / 2)], hs2⟩, abs_le.mp him⟩
    have hs₁K : s₁ ∈ K := ⟨⟨by simp [s₁]; norm_num, by simp [s₁]⟩, by simpa [s₁] using abs_le.mp him⟩
    have hdist : dist s s₁ < η := by
      rw [dist_eq_norm]
      have hsub : s - s₁ = ((s.re - 1 : ℝ) : ℂ) := by
        apply Complex.ext <;> simp [s₁]
      rw [hsub, Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith)]
      have hmin : min (1 / 2 : ℝ) (η / 2) ≤ η / 2 := min_le_right _ _
      linarith
    have hclose : ‖DirichletCharacter.LFunction χ s - DirichletCharacter.LFunction χ s₁‖ < c₀ / 2 := by
      simpa [dist_eq_norm] using hη_bound s hsK s₁ hs₁K hdist
    have hs₁_lb : c₀ ≤ ‖DirichletCharacter.LFunction χ s₁‖ :=
      hc₀_bound s₁ (by simp [s₁]) (by simp [s₁]) (by simpa [s₁] using him)
    have htri := norm_sub_norm_le (DirichletCharacter.LFunction χ s₁) (DirichletCharacter.LFunction χ s)
    rw [norm_sub_rev] at htri
    linarith

/-- **Real-Character Positivity on `σ ≥ 1`**:
For any real non-principal Dirichlet character `χ` (i.e., `χ ≠ 1` and `(χ a).im = 0` for all `a`)
and every real `σ ≥ 1`, `DirichletCharacter.LFunction χ σ` is real and strictly positive. -/
theorem real_character_LFunction_pos_of_one_le {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) (hχ_real : ∀ a : ZMod q, (χ a).im = 0)
    {σ : ℝ} (hσ : 1 ≤ σ) :
    (DirichletCharacter.LFunction χ (σ : ℂ)).im = 0 ∧
      0 < (DirichletCharacter.LFunction χ (σ : ℂ)).re := by
  have him_gt : ∀ x : ℝ, 1 < x → (DirichletCharacter.LFunction χ (x : ℂ)).im = 0 := by
    intro x hx
    rw [DirichletCharacter.LFunction_eq_LSeries χ (by simpa using hx)]
    change (∑' n : ℕ, LSeries.term (fun k => χ (k : ZMod q)) (x : ℂ) n).im = 0
    have hdom : Summable (fun n : ℕ => ((n : ℝ) ^ x)⁻¹) := Real.summable_nat_rpow_inv.mpr hx
    have hsum : Summable (fun n : ℕ => LSeries.term (fun k => χ (k : ZMod q)) (x : ℂ) n) :=
      (hdom.of_nonneg_of_le (fun _ => norm_nonneg _)
        (fun n => by simpa using norm_LSeries_term_le χ (x : ℂ) n)).of_norm
    rw [Complex.im_tsum hsum]
    have hterm0 : (fun n : ℕ => (LSeries.term (fun k => χ (k : ZMod q)) (x : ℂ) n).im) = fun _ => 0 := by
      ext n
      cases n with
      | zero => simp [LSeries.term]
      | succ k =>
        simp only [LSeries.term, Nat.succ_ne_zero, ↓reduceIte]
        have hcpow : (((k + 1 : ℕ) : ℂ) ^ (x : ℂ)) = ((((k + 1 : ℕ) : ℝ) ^ x : ℝ) : ℂ) := by
          rw [← Complex.ofReal_natCast, Complex.ofReal_cpow (Nat.cast_nonneg _)]
        rw [hcpow, Complex.div_ofReal_im, hχ_real, zero_div]
    rw [hterm0, tsum_zero]
  have him_ge : ∀ x : ℝ, 1 ≤ x → (DirichletCharacter.LFunction χ (x : ℂ)).im = 0 := by
    intro x hx
    rcases lt_or_eq_of_le hx with hlt | rfl
    · exact him_gt x hlt
    · have hcont_im : Continuous (fun u : ℝ => (DirichletCharacter.LFunction χ (u : ℂ)).im) :=
        Complex.continuous_im.comp ((LFunction_continuous_of_ne_one hχ).comp Complex.continuous_ofReal)
      have hseq : Filter.Tendsto (fun n : ℕ => (1 : ℝ) + 1 / ((n : ℝ) + 1)) Filter.atTop (nhds 1) := by
        have h0 : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) Filter.atTop (nhds 0) :=
          tendsto_one_div_add_atTop_nhds_zero_nat
        simpa using tendsto_const_nhds.add h0
      have hlim : Filter.Tendsto (fun n : ℕ => (DirichletCharacter.LFunction χ (((1 : ℝ) + 1 / ((n : ℝ) + 1) : ℝ) : ℂ)).im)
          Filter.atTop (nhds (DirichletCharacter.LFunction χ ((1 : ℝ) : ℂ)).im) :=
        (hcont_im.tendsto 1).comp hseq
      have hzero : (fun n : ℕ => (DirichletCharacter.LFunction χ (((1 : ℝ) + 1 / ((n : ℝ) + 1) : ℝ) : ℂ)).im) =
          fun _ => (0 : ℝ) := by
        ext n
        exact him_gt _ (by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity])
      rw [hzero] at hlim
      exact tendsto_nhds_unique hlim tendsto_const_nhds
  refine ⟨him_ge σ hσ, ?_⟩
  -- At x = 3, Re(L(3, χ)) ≥ 1 - 1/2 > 0
  have hre3 : 0 < (DirichletCharacter.LFunction χ (3 : ℂ)).re := by

    rw [DirichletCharacter.LFunction_eq_LSeries χ (by norm_num)]
    change 0 < (∑' n : ℕ, LSeries.term (fun k => χ (k : ZMod q)) (3 : ℂ) n).re
    have hdom : Summable (fun n : ℕ => ((n : ℝ) ^ (3 : ℝ))⁻¹) :=
      Real.summable_nat_rpow_inv.mpr (by norm_num)
    have hnorm_sum : Summable (fun n : ℕ => ‖LSeries.term (fun k => χ (k : ZMod q)) (3 : ℂ) n‖) :=
      hdom.of_nonneg_of_le (fun _ => norm_nonneg _)
        (fun n => by simpa using norm_LSeries_term_le χ (3 : ℂ) n)
    have hsum : Summable (fun n : ℕ => LSeries.term (fun k => χ (k : ZMod q)) (3 : ℂ) n) :=
      hnorm_sum.of_norm
    have hsum1 : Summable (fun n : ℕ => LSeries.term (fun k => χ (k : ZMod q)) (3 : ℂ) (n + 1)) :=
      hsum.comp_injective Nat.succ_injective
    have hsplit : (∑' n : ℕ, LSeries.term (fun k => χ (k : ZMod q)) (3 : ℂ) n) =
        1 + ∑' n : ℕ, LSeries.term (fun k => χ (k : ZMod q)) (3 : ℂ) (n + 2) := by
      rw [hsum.tsum_eq_zero_add, hsum1.tsum_eq_zero_add]
      simp [LSeries.term, add_assoc, one_add_one_eq_two]
    rw [hsplit, Complex.add_re, Complex.one_re]
    have htail_dom : Summable (fun n : ℕ => (((n + 2 : ℕ) : ℝ) ^ (3 : ℝ))⁻¹) :=
      hdom.comp_injective (fun _ _ h => by omega)
    have htail_norm : Summable (fun n : ℕ => ‖LSeries.term (fun k => χ (k : ZMod q)) (3 : ℂ) (n + 2)‖) :=
      hnorm_sum.comp_injective (fun _ _ h => by omega)
    have htail_le : ‖∑' n : ℕ, LSeries.term (fun k => χ (k : ZMod q)) (3 : ℂ) (n + 2)‖ ≤ 1 / 2 := by
      have h1 : ‖∑' n : ℕ, LSeries.term (fun k => χ (k : ZMod q)) (3 : ℂ) (n + 2)‖ ≤
          ∑' n : ℕ, (((n + 2 : ℕ) : ℝ) ^ (3 : ℝ))⁻¹ :=
        le_trans (norm_tsum_le_tsum_norm htail_norm)
          (htail_norm.tsum_le_tsum (fun n => by simpa using norm_LSeries_term_le χ (3 : ℂ) (n + 2)) htail_dom)
      have hdom1 : Summable (fun n : ℕ => (((n + 1 : ℕ) : ℝ) ^ (3 : ℝ))⁻¹) :=
        hdom.comp_injective Nat.succ_injective
      have hsplit_dom : (∑' n : ℕ, ((n : ℝ) ^ (3 : ℝ))⁻¹) =
          1 + ∑' n : ℕ, (((n + 2 : ℕ) : ℝ) ^ (3 : ℝ))⁻¹ := by
        rw [hdom.tsum_eq_zero_add, hdom1.tsum_eq_zero_add]
        simp [add_assoc, one_add_one_eq_two]
      have htot := tsum_rpow_inv_le (σ := (3 : ℝ)) (by norm_num)
      linarith
    have habs := Complex.abs_re_le_norm (∑' n : ℕ, LSeries.term (fun k => χ (k : ZMod q)) (3 : ℂ) (n + 2))
    linarith [(abs_le.mp (le_trans habs htail_le)).1]
  -- By IVT on [min σ 3, max σ 3], Re(L(u, χ)) cannot vanish on [1, ∞) so Re(L(σ, χ)) > 0
  have hre_ne : ∀ u : ℝ, 1 ≤ u → (DirichletCharacter.LFunction χ (u : ℂ)).re ≠ 0 := by
    intro u hu h0
    have hne := DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (s := (u : ℂ)) (Or.inl hχ) (by simpa using hu)
    exact hne (Complex.ext h0 (him_ge u hu))
  have hcont_re : Continuous (fun u : ℝ => (DirichletCharacter.LFunction χ (u : ℂ)).re) :=
    Complex.continuous_re.comp ((LFunction_continuous_of_ne_one hχ).comp Complex.continuous_ofReal)
  by_contra hle
  have hneg : (DirichletCharacter.LFunction χ (σ : ℂ)).re < 0 :=
    lt_of_le_of_ne (not_lt.mp hle) (hre_ne σ hσ)
  rcases le_total σ 3 with hσ3 | h3σ
  · have hmem : (0 : ℝ) ∈ Set.Icc (DirichletCharacter.LFunction χ (σ : ℂ)).re
        (DirichletCharacter.LFunction χ (3 : ℂ)).re := ⟨le_of_lt hneg, le_of_lt hre3⟩
    rcases intermediate_value_Icc hσ3 hcont_re.continuousOn hmem with ⟨u, hu, hu0⟩
    exact hre_ne u (le_trans hσ hu.1) hu0
  · have hmem : (0 : ℝ) ∈ Set.Icc (DirichletCharacter.LFunction χ (σ : ℂ)).re
        (DirichletCharacter.LFunction χ (3 : ℂ)).re := ⟨le_of_lt hneg, le_of_lt hre3⟩
    rcases intermediate_value_Icc' h3σ hcont_re.continuousOn hmem with ⟨u, hu, hu0⟩
    exact hre_ne u (by linarith [hu.1]) hu0

end GoldbachCircleToolkit.DirichletLStrip
