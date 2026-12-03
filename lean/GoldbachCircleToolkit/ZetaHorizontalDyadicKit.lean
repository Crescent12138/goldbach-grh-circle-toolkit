/-
Copyright (c) 2026 waw129420-tech. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

GoldbachCircleToolkit.ZetaHorizontalDyadicKit: 鸽巢水平线高度选取 T' ∈ [T, T+1]、Hadamard 部分分式水平线界、二进 Selberg L² 和与显式公式二阶矩桥接
-/
import GoldbachCircleToolkit.ZetaSelbergMeanValueKit
import GoldbachCircleToolkit.ZetaMultiplicityHadamardKit

open Complex Metric Finset Filter Topology

namespace ZetaZeroDensityFoundation

/-!
## Part 13: Unconditional Horizontal-Line Bound on `hadamardPartialFractionMult` &
Dyadic Short-Window `L²` Sum Above `log N` (`cc757ec7` Bridge)

We prove fully unconditionally:
1. `exists_pigeonhole_horizontal_height`: for every `T ≥ 4`, there exists `T' ∈ [T, T + 1]`
   separated from the imaginary parts of ALL nontrivial zeros by
   `≥ 1 / (2 * (2 * log (132 * T) / log (31 / 30) + 1))`.
2. `hadamardPartialFractionMult_horizontal_line_bound`: unconditional Davenport/Titchmarsh
   horizontal-line bound on the partial-fraction difference:
     `∃ C_h > 0, ∀ T ≥ 4, ∃ T' ∈ [T, T + 1], ∀ σ ∈ [-1, 2],`
       `‖hadamardPartialFractionMult (σ + I * T') - hadamardPartialFractionMult (2 + I * T')‖`
         `≤ C_h * (Real.log (132 * (T + 1))) ^ 2`.
3. `dyadic_inv_pow_two_sum_le`: exact geometric bound `∑ k ∈ Ico k₀ k₁, ((2 : ℝ) ^ k)⁻¹ ≤ 2 / (2 : ℝ) ^ k₀`.
4. `selberg_dyadic_zero_sum_l2_sum_le`: summing Part 11's normalized Selberg `L²` mean-value
   estimate over all dyadic window lengths `H_k = 2^k` (`k₀ ≤ k < k₁`, `2^k₁ ≤ N`) yields
     `∑ k ∈ Ico k₀ k₁, ((2^k : ℝ) / N)⁻¹ * (N⁻¹ * ∫ u in a..(a + L), ‖S(2^k/N, T; u)‖^2)`
       `≤ (2 * C_sel / (2^k₀ : ℝ)) * (Real.log (132 * (T + 1)))^2`,
   and when `Real.log N ≤ 2^k₀`, `≤ 2 * C_sel * (Real.log (132 * (T + 1)))^2 / Real.log N`.
5. `selberg_dyadic_second_moment_of_explicit_formula`: explicit-formula-to-Selberg `L²` bridge
   converting any RH truncated explicit-formula approximation of short-interval prime counts
   into the summed dyadic normalized second-moment bound above `log N`.
-/

/-- Helper: multiplicity-weighted count of `NontrivialZetaZeroMult` in any unit strip
    `[t, t + 1]` (`t ≥ 4`) is at most `2 * log (132 * t) / log (31 / 30)`. -/
private lemma nontrivialZetaZerosMult_unit_strip_card_le {t : ℝ} (ht : 4 ≤ t)
    (S : Finset NontrivialZetaZeroMult) (hS : ∀ p ∈ S, t ≤ p.1.1.im ∧ p.1.1.im ≤ t + 1) :
    (S.card : ℝ) ≤ 2 * Real.log (132 * t) / Real.log (31 / 30) := by
  classical
  have hsub_fib : S.card ≤
      ∑ z ∈ stripZerosFinset t (t + 1), (analyticOrderAt riemannXi z).toNat := by
    have himg_sub : S.image (fun p => p.1.1) ⊆ stripZerosFinset t (t + 1) := by
      intro z hz
      rcases Finset.mem_image.mp hz with ⟨p, hp, rfl⟩
      simp only [stripZerosFinset, Set.Finite.mem_toFinset, stripZerosIn, Set.mem_ofPred_eq]
      exact ⟨p.1.2.1, p.1.2.2.1, (hS p hp).1, (hS p hp).2, p.1.2.2.2⟩
    have hfiber_le : ∀ z ∈ S.image (fun p => p.1.1),
        (S.filter (fun p => p.1.1 = z)).card ≤ (analyticOrderAt riemannXi z).toNat := by
      intro z hz
      rcases Finset.mem_image.mp hz with ⟨p₀, _, rfl⟩
      have hinj : ∀ p ∈ S.filter (fun p => p.1.1 = p₀.1.1), p.1 = p₀.1 :=
        fun p hp => Subtype.ext (Finset.mem_filter.mp hp).2
      let f : NontrivialZetaZeroMult → Fin (riemannXiZeroMult p₀.1) := fun p =>
        if h : p.1 = p₀.1 then h ▸ p.2 else ⟨0, riemannXiZeroMult_pos p₀.1⟩
      have hf_inj : Set.InjOn f (S.filter (fun p => p.1.1 = p₀.1.1)) := by
        intro a ha b hb hab
        have ha' : a.1 = p₀.1 := hinj a ha
        have hb' : b.1 = p₀.1 := hinj b hb
        dsimp [f] at hab
        simp only [ha', hb', ↓reduceDIte] at hab
        cases a with | mk a1 a2 =>
        cases b with | mk b1 b2 =>
        dsimp at ha' hb' hab
        subst ha'; subst hb'
        simp only [Sigma.mk.inj_iff, heq_eq_eq, true_and]
        exact hab
      calc (S.filter (fun p => p.1.1 = p₀.1.1)).card
          = ((S.filter (fun p => p.1.1 = p₀.1.1)).image f).card :=
            (Finset.card_image_of_injOn hf_inj).symm
        _ ≤ Fintype.card (Fin (riemannXiZeroMult p₀.1)) := Finset.card_le_univ _
        _ = (analyticOrderAt riemannXi p₀.1.1).toNat := by rw [Fintype.card_fin]; rfl
    calc S.card
        = ∑ z ∈ S.image (fun p => p.1.1), (S.filter (fun p => p.1.1 = z)).card :=
          Finset.card_eq_sum_card_image (fun p => p.1.1) S
      _ ≤ ∑ z ∈ S.image (fun p => p.1.1), (analyticOrderAt riemannXi z).toNat :=
          Finset.sum_le_sum hfiber_le
      _ ≤ ∑ z ∈ stripZerosFinset t (t + 1), (analyticOrderAt riemannXi z).toNat :=
          Finset.sum_le_sum_of_subset himg_sub
  have hcast : (S.card : ℝ) ≤
      ∑ z ∈ stripZerosFinset t (t + 1), ((analyticOrderAt riemannXi z).toNat : ℝ) := by
    exact_mod_cast hsub_fib
  exact le_trans hcast (riemann_von_mangoldt_strip_mult_unconditional ht)

/-- **PIGEONHOLE HORIZONTAL HEIGHT (UNCONDITIONAL)**:
    For every `T ≥ 4`, there exists `T' ∈ [T, T + 1]` such that every nontrivial zero `p` satisfies
      `|T' - p.1.1.im| ≥ 1 / (2 * (2 * log (132 * T) / log (31 / 30) + 1))`. -/
theorem exists_pigeonhole_horizontal_height {T : ℝ} (hT : 4 ≤ T) :
    ∃ T' : ℝ, T ≤ T' ∧ T' ≤ T + 1 ∧
      ∀ p : NontrivialZetaZeroMult,
        (2 * (2 * Real.log (132 * T) / Real.log (31 / 30) + 1))⁻¹ ≤ |T' - p.1.1.im| := by
  classical
  have hlog31 : 0 < Real.log (31 / 30 : ℝ) := Real.log_pos (by norm_num)
  let S_box : Finset NontrivialZetaZeroMult :=
    ((finite_nontrivialZetaZerosMult_norm_le (T + 2)).toFinset).filter
      (fun p => T ≤ p.1.1.im ∧ p.1.1.im ≤ T + 1)
  have hmemS : ∀ p : NontrivialZetaZeroMult, p ∈ S_box ↔ T ≤ p.1.1.im ∧ p.1.1.im ≤ T + 1 := by
    intro p
    simp only [S_box, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, and_iff_right_iff_imp]
    intro him
    have hre0 : 0 < p.1.1.re := p.1.2.1
    have hre1 : p.1.1.re < 1 := p.1.2.2.1
    have hsq : ‖p.1.1‖ ^ 2 ≤ (T + 2) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      nlinarith [him.1, him.2]
    nlinarith [norm_nonneg p.1.1]
  let K : ℕ := S_box.card
  have hK_le : (K : ℝ) ≤ 2 * Real.log (132 * T) / Real.log (31 / 30) :=
    nontrivialZetaZerosMult_unit_strip_card_le hT S_box (fun p hp => (hmemS p).mp hp)
  let L_int : ℝ := 1 / ((K : ℝ) + 1)
  have hL_pos : 0 < L_int := by positivity
  let idx : NontrivialZetaZeroMult → ℕ := fun p => Nat.floor ((p.1.1.im - T) / L_int)
  have hcard_lt : (S_box.image idx).card < (Finset.range (K + 1)).card := by
    calc (S_box.image idx).card ≤ S_box.card := Finset.card_image_le
      _ = K := rfl
      _ < K + 1 := Nat.lt_succ_self K
      _ = (Finset.range (K + 1)).card := (Finset.card_range (K + 1)).symm
  rcases Finset.exists_mem_notMem_of_card_lt_card hcard_lt with ⟨j, hj_mem, hj_not⟩
  have hj_lt : j < K + 1 := Finset.mem_range.mp hj_mem
  let T' : ℝ := T + ((j : ℝ) + 1 / 2) * L_int
  have hT'_lo : T ≤ T' := by
    have : 0 ≤ ((j : ℝ) + 1 / 2) * L_int := by positivity
    dsimp [T']; linarith
  have hT'_hi : T' ≤ T + 1 := by
    have hj_le : (j : ℝ) + 1 / 2 ≤ (K : ℝ) + 1 := by
      have : (j : ℝ) + 1 ≤ (K : ℝ) + 1 := by exact_mod_cast hj_lt
      linarith
    have hmul : ((j : ℝ) + 1 / 2) * L_int ≤ 1 := by
      calc ((j : ℝ) + 1 / 2) * L_int
          ≤ ((K : ℝ) + 1) * (1 / ((K : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_right hj_le (le_of_lt hL_pos)
        _ = 1 := mul_div_cancel₀ 1 (by positivity)
    dsimp [T']; linarith
  refine ⟨T', hT'_lo, hT'_hi, fun p => ?_⟩
  have hinv_le : (2 * (2 * Real.log (132 * T) / Real.log (31 / 30) + 1))⁻¹ ≤ L_int / 2 := by
    have h1 : L_int / 2 = (2 * ((K : ℝ) + 1))⁻¹ := by
      dsimp [L_int]; field_simp
    rw [h1]
    exact inv_anti₀ (by positivity) (by linarith)
  refine le_trans hinv_le ?_
  by_cases hp_in : T ≤ p.1.1.im ∧ p.1.1.im ≤ T + 1
  · have hpS : p ∈ S_box := (hmemS p).mpr hp_in
    by_cases hlo : p.1.1.im < T + (j : ℝ) * L_int
    · have hdiff : L_int / 2 < T' - p.1.1.im := by dsimp [T']; linarith
      exact le_trans (le_of_lt hdiff) (le_abs_self _)
    · push Not at hlo
      by_cases hhi : T + ((j : ℝ) + 1) * L_int ≤ p.1.1.im
      · have hdiff : L_int / 2 ≤ p.1.1.im - T' := by dsimp [T']; linarith
        rw [abs_sub_comm]
        exact le_trans hdiff (le_abs_self _)
      · push Not at hhi
        exfalso
        apply hj_not
        refine Finset.mem_image.mpr ⟨p, hpS, ?_⟩
        dsimp [idx]
        rw [Nat.floor_eq_iff (div_nonneg (by nlinarith) (le_of_lt hL_pos))]
        constructor
        · rw [le_div_iff₀ hL_pos]; linarith
        · rw [div_lt_iff₀ hL_pos]; linarith
  · push Not at hp_in
    by_cases hlt : p.1.1.im < T
    · have hdiff : L_int / 2 ≤ T' - p.1.1.im := by
        have h1 : (1 / 2 : ℝ) * L_int ≤ ((j : ℝ) + 1 / 2) * L_int := by
          nlinarith [Nat.cast_nonneg (α := ℝ) j, hL_pos]
        dsimp [T']; linarith
      exact le_trans hdiff (le_abs_self _)
    · push Not at hlt
      have hgt : T + 1 < p.1.1.im := hp_in hlt
      have hdiff : L_int / 2 ≤ p.1.1.im - T' := by
        have hj_le : (j : ℝ) + 1 ≤ (K : ℝ) + 1 := by exact_mod_cast hj_lt
        have hmul : ((j : ℝ) + 1) * L_int ≤ 1 := by
          calc ((j : ℝ) + 1) * L_int
              ≤ ((K : ℝ) + 1) * (1 / ((K : ℝ) + 1)) :=
                mul_le_mul_of_nonneg_right hj_le (le_of_lt hL_pos)
            _ = 1 := mul_div_cancel₀ 1 (by positivity)
        dsimp [T']; linarith
      rw [abs_sub_comm]
      exact le_trans hdiff (le_abs_self _)

private lemma finset_le_sup_nat {α : Type*} (s : Finset α) (f : α → ℕ) {x : α} (hx : x ∈ s) :
    f x ≤ s.sup f :=
  Finset.le_sup (f := f) hx

set_option maxHeartbeats 800000 in
/-- **UNCONDITIONAL HORIZONTAL-LINE BOUND ON `hadamardPartialFractionMult`**:
    There exists a universal constant `C_h > 0` such that for every `T ≥ 4`, there exists
    `T' ∈ [T, T + 1]` where, for ALL `σ ∈ [-1, 2]`:
      `‖hadamardPartialFractionMult (σ + I * T') - hadamardPartialFractionMult (2 + I * T')‖`
        `≤ C_h * (Real.log (132 * (T + 1))) ^ 2`. -/
theorem hadamardPartialFractionMult_horizontal_line_bound :
    ∃ C_h : ℝ, 0 < C_h ∧ ∀ {T : ℝ}, 4 ≤ T →
      ∃ T' : ℝ, T ≤ T' ∧ T' ≤ T + 1 ∧ ∀ {σ : ℝ}, -1 ≤ σ → σ ≤ 2 →
        ‖hadamardPartialFractionMult ((σ : ℂ) + Complex.I * (T' : ℂ)) -
          hadamardPartialFractionMult ((2 : ℂ) + Complex.I * (T' : ℂ))‖ ≤
          C_h * (Real.log (132 * (T + 1))) ^ 2 := by
  classical
  have hlog31 : 0 < Real.log (31 / 30 : ℝ) := Real.log_pos (by norm_num)
  let S2 : ℝ := ∑' p : NontrivialZetaZeroMult, (‖p.1.1‖ ^ 2)⁻¹
  have hS2_nonneg : 0 ≤ S2 := tsum_nonneg fun _ => by positivity
  let F_mid : Finset NontrivialZetaZeroMult := (finite_nontrivialZetaZerosMult_norm_le 5).toFinset
  let M4 : ℝ := (F_mid.card : ℝ)
  have hM4_nonneg : 0 ≤ M4 := Nat.cast_nonneg _
  have hsum_nat2 : Summable (fun k : ℕ => (((k + 1 : ℕ) : ℝ) ^ 2)⁻¹) := by
    have h1 : Summable (fun n : ℕ => ((n : ℝ) ^ (2 : ℕ))⁻¹) :=
      Real.summable_nat_pow_inv.mpr (by norm_num)
    exact (summable_nat_add_iff 1).mpr h1
  let S_nat2 : ℝ := ∑' k : ℕ, (((k + 1 : ℕ) : ℝ) ^ 2)⁻¹
  have hSnat2_nonneg : 0 ≤ S_nat2 := tsum_nonneg fun _ => by positivity
  let C_near : ℝ := (M4 + 6 / Real.log (31 / 30)) * (12 / Real.log (31 / 30) + 6)
  let C_shells : ℝ := 3 * (8 / Real.log (31 / 30)) * S_nat2
  let C_h : ℝ := C_near + C_shells + 3 * M4 + 24 * S2 + 1
  refine ⟨C_h, by positivity, fun {T} hT => ?_⟩
  rcases exists_pigeonhole_horizontal_height hT with ⟨T', hT'_lo, hT'_hi, hsep⟩
  refine ⟨T', hT'_lo, hT'_hi, fun {σ} hσ_lo hσ_hi => ?_⟩
  set s : ℂ := (σ : ℂ) + Complex.I * (T' : ℂ)
  set s₂ : ℂ := (2 : ℂ) + Complex.I * (T' : ℂ)
  have hsum_s : Summable (fun p : NontrivialZetaZeroMult => (1 : ℂ) / (s - p.1.1) + 1 / p.1.1) :=
    (summable_hadamard_partial_fraction_mult s).of_norm
  have hsum_s2 : Summable (fun p : NontrivialZetaZeroMult => (1 : ℂ) / (s₂ - p.1.1) + 1 / p.1.1) :=
    (summable_hadamard_partial_fraction_mult s₂).of_norm
  have hterm_id : ∀ p : NontrivialZetaZeroMult,
      ((1 : ℂ) / (s - p.1.1) + 1 / p.1.1) - ((1 : ℂ) / (s₂ - p.1.1) + 1 / p.1.1) =
        (2 - σ : ℂ) / ((s - p.1.1) * (s₂ - p.1.1)) := by
    intro p
    have hs_ne : s - p.1.1 ≠ 0 := by
      intro h0
      have him := congrArg Complex.im h0
      simp only [s, Complex.sub_im, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
        Complex.I_re, Complex.I_im, Complex.ofReal_re, zero_mul, one_mul, zero_add,
        Complex.zero_im] at him
      have hlog_nn : 0 ≤ Real.log (132 * T) := Real.log_nonneg (by linarith)
      have hpos : 0 < |T' - p.1.1.im| := lt_of_lt_of_le (by positivity) (hsep p)
      rw [him, abs_zero] at hpos
      exact lt_irrefl 0 hpos
    have hs2_ne : s₂ - p.1.1 ≠ 0 := by
      intro h0
      have hre := congrArg Complex.re h0
      simp only [s₂, Complex.sub_re, Complex.add_re, Complex.re_ofNat, Complex.mul_re,
        Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
        mul_zero, sub_self, add_zero, Complex.zero_re] at hre
      linarith [p.1.2.2.1]
    have hsub_s : s₂ - s = (2 - σ : ℂ) := by simp only [s, s₂]; ring
    field_simp [hs_ne, hs2_ne]
    linear_combination -hsub_s
  have hdiff_eq : hadamardPartialFractionMult s - hadamardPartialFractionMult s₂ =
      ∑' p : NontrivialZetaZeroMult, ((2 - σ : ℂ) / ((s - p.1.1) * (s₂ - p.1.1))) := by
    unfold hadamardPartialFractionMult
    rw [← hsum_s.tsum_sub hsum_s2]
    congr 1; ext p; exact hterm_id p
  have hsum_diff : Summable (fun p : NontrivialZetaZeroMult =>
      ‖(2 - σ : ℂ) / ((s - p.1.1) * (s₂ - p.1.1))‖) := by
    have hnorm_raw : Summable (fun p : NontrivialZetaZeroMult =>
        ‖((1 : ℂ) / (s - p.1.1) + 1 / p.1.1) - ((1 : ℂ) / (s₂ - p.1.1) + 1 / p.1.1)‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
        (fun p => norm_sub_le _ _)
        ((summable_hadamard_partial_fraction_mult s).add (summable_hadamard_partial_fraction_mult s₂))
    exact hnorm_raw.congr fun p => congrArg norm (hterm_id p)
  have hlogT_ge1 : 1 ≤ Real.log (132 * (T + 1)) := by
    have : Real.exp 1 ≤ 132 * (T + 1) := by have := Real.exp_one_lt_d9; linarith
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (132 * (T + 1)) := Real.log_le_log (Real.exp_pos 1) this
  have hlogT_sq_ge1 : 1 ≤ (Real.log (132 * (T + 1))) ^ 2 := by nlinarith
  have hlogT_le_sq : Real.log (132 * (T + 1)) ≤ (Real.log (132 * (T + 1))) ^ 2 := by nlinarith
  have hnorm_num : ‖(2 - σ : ℂ)‖ ≤ 3 := by
    have : (2 - σ : ℂ) = ((2 - σ : ℝ) : ℂ) := by push_cast; rfl
    rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
    linarith
  have him_dist_s : ∀ p : NontrivialZetaZeroMult, |T' - p.1.1.im| ≤ ‖s - p.1.1‖ := by
    intro p
    have h := Complex.abs_im_le_norm (s - p.1.1)
    simpa [s] using h
  have him_dist_s2 : ∀ p : NontrivialZetaZeroMult, |T' - p.1.1.im| ≤ ‖s₂ - p.1.1‖ := by
    intro p
    have h := Complex.abs_im_le_norm (s₂ - p.1.1)
    simpa [s₂] using h
  have hre_dist_s2 : ∀ p : NontrivialZetaZeroMult, 1 ≤ ‖s₂ - p.1.1‖ := by
    intro p
    have h := Complex.abs_re_le_norm (s₂ - p.1.1)
    have hre : (s₂ - p.1.1).re = 2 - p.1.1.re := by simp [s₂]
    rw [hre, abs_of_pos (by linarith [p.1.2.2.1])] at h
    linarith [p.1.2.2.1]
  have hfin_bound : ∀ F_fin : Finset NontrivialZetaZeroMult,
      (∑ p ∈ F_fin, ‖(2 - σ : ℂ) / ((s - p.1.1) * (s₂ - p.1.1))‖) ≤
        C_h * (Real.log (132 * (T + 1))) ^ 2 := by
    intro F_fin
    let A := F_fin.filter (fun p => |T' - p.1.1.im| ≤ 1)
    let C := F_fin.filter (fun p => ¬ (|T' - p.1.1.im| ≤ 1) ∧ 2 * (T + 4) < ‖p.1.1‖)
    let B := F_fin.filter (fun p => ¬ (|T' - p.1.1.im| ≤ 1) ∧ ¬ (2 * (T + 4) < ‖p.1.1‖))
    have hsplit_sum : (∑ p ∈ F_fin, ‖(2 - σ : ℂ) / ((s - p.1.1) * (s₂ - p.1.1))‖) =
        (∑ p ∈ A, ‖(2 - σ : ℂ) / ((s - p.1.1) * (s₂ - p.1.1))‖) +
        (∑ p ∈ B, ‖(2 - σ : ℂ) / ((s - p.1.1) * (s₂ - p.1.1))‖) +
        (∑ p ∈ C, ‖(2 - σ : ℂ) / ((s - p.1.1) * (s₂ - p.1.1))‖) := by
      have hsub : F_fin = A ∪ (B ∪ C) := by
        ext p; simp only [A, B, C, Finset.mem_union, Finset.mem_filter]; tauto
      rw [hsub, Finset.sum_union, Finset.sum_union]
      · ring
      · rw [Finset.disjoint_left]; intro p hpB hpC
        exact (Finset.mem_filter.mp hpB).2.2 (Finset.mem_filter.mp hpC).2.2
      · rw [Finset.disjoint_left]; intro p hpA hpBC
        have h1 := (Finset.mem_filter.mp hpA).2
        rcases Finset.mem_union.mp hpBC with hB | hC
        · exact (Finset.mem_filter.mp hB).2.1 h1
        · exact (Finset.mem_filter.mp hC).2.1 h1
    -- 1. Bound A (`|T' - im| ≤ 1`)
    have hA_card : (A.card : ℝ) ≤ M4 + 6 * Real.log (132 * (T + 1)) / Real.log (31 / 30) := by
      let A0 := A.filter (fun p => p.1.1.im < 4)
      let A1 := A.filter (fun p => 4 ≤ p.1.1.im ∧ p.1.1.im < T)
      let A2 := A.filter (fun p => T ≤ p.1.1.im ∧ p.1.1.im < T + 1)
      let A3 := A.filter (fun p => T + 1 ≤ p.1.1.im)
      have hA_sub : A ⊆ A0 ∪ (A1 ∪ (A2 ∪ A3)) := by
        intro p hp
        by_cases h0 : p.1.1.im < 4
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp, h0⟩)
        · push Not at h0
          by_cases h1 : p.1.1.im < T
          · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp, h0, h1⟩))
          · push Not at h1
            by_cases h2 : p.1.1.im < T + 1
            · exact Finset.mem_union_right _ (Finset.mem_union_right _
                (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp, h1, h2⟩)))
            · push Not at h2
              exact Finset.mem_union_right _ (Finset.mem_union_right _
                (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp, h2⟩)))
      have hcard_le : A.card ≤ A0.card + A1.card + A2.card + A3.card := by
        calc A.card ≤ (A0 ∪ (A1 ∪ (A2 ∪ A3))).card := Finset.card_le_card hA_sub
          _ ≤ A0.card + (A1 ∪ (A2 ∪ A3)).card := Finset.card_union_le _ _
          _ ≤ A0.card + (A1.card + (A2 ∪ A3).card) := by linarith [Finset.card_union_le A1 (A2 ∪ A3)]
          _ ≤ A0.card + (A1.card + (A2.card + A3.card)) := by linarith [Finset.card_union_le A2 A3]
          _ = A0.card + A1.card + A2.card + A3.card := by ring
      have hA0_le : (A0.card : ℝ) ≤ M4 := by
        have hsub0 : A0 ⊆ F_mid := by
          intro p hp
          have him4 : p.1.1.im < 4 := (Finset.mem_filter.mp hp).2
          have hnear : |T' - p.1.1.im| ≤ 1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
          have him_lo : 3 ≤ p.1.1.im := by linarith [(abs_le.mp hnear).2]
          have hsq : ‖p.1.1‖ ^ 2 ≤ 5 ^ 2 := by
            rw [Complex.sq_norm, Complex.normSq_apply]
            nlinarith [p.1.2.1, p.1.2.2.1]
          have hnorm5 : ‖p.1.1‖ ≤ 5 := by nlinarith [hsq, norm_nonneg p.1.1]
          exact (Set.Finite.mem_toFinset (finite_nontrivialZetaZerosMult_norm_le 5)).mpr hnorm5
        dsimp [M4]
        exact_mod_cast Finset.card_le_card hsub0
      have hA1_le : (A1.card : ℝ) ≤ 2 * Real.log (132 * (T + 1)) / Real.log (31 / 30) := by
        by_cases hT5 : T ≤ 5
        · have h1 := nontrivialZetaZerosMult_unit_strip_card_le (t := 4) (by norm_num) A1 (fun p hp => by
            have hm := (Finset.mem_filter.mp hp).2
            exact ⟨hm.1, by linarith⟩)
          have hlog : Real.log (132 * 4) ≤ Real.log (132 * (T + 1)) :=
            Real.log_le_log (by norm_num) (by linarith)
          exact le_trans h1 (div_le_div_of_nonneg_right (by linarith) (le_of_lt hlog31))
        · push Not at hT5
          have h1 := nontrivialZetaZerosMult_unit_strip_card_le (t := T - 1) (by linarith) A1 (fun p hp => by
            have hm := (Finset.mem_filter.mp hp).2
            have hnear : |T' - p.1.1.im| ≤ 1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
            exact ⟨by linarith [(abs_le.mp hnear).2], by linarith⟩)
          have hlog : Real.log (132 * (T - 1)) ≤ Real.log (132 * (T + 1)) :=
            Real.log_le_log (by linarith) (by linarith)
          exact le_trans h1 (div_le_div_of_nonneg_right (by linarith) (le_of_lt hlog31))
      have hA2_le : (A2.card : ℝ) ≤ 2 * Real.log (132 * (T + 1)) / Real.log (31 / 30) := by
        have h1 := nontrivialZetaZerosMult_unit_strip_card_le hT A2 (fun p hp => by
          have hm := (Finset.mem_filter.mp hp).2
          exact ⟨hm.1, le_of_lt hm.2⟩)
        have hlog : Real.log (132 * T) ≤ Real.log (132 * (T + 1)) :=
          Real.log_le_log (by linarith) (by linarith)
        exact le_trans h1 (div_le_div_of_nonneg_right (by linarith) (le_of_lt hlog31))
      have hA3_le : (A3.card : ℝ) ≤ 2 * Real.log (132 * (T + 1)) / Real.log (31 / 30) :=
        nontrivialZetaZerosMult_unit_strip_card_le (by linarith : 4 ≤ T + 1) A3 (fun p hp => by
          have hm := (Finset.mem_filter.mp hp).2
          have hnear : |T' - p.1.1.im| ≤ 1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
          exact ⟨hm, by linarith [(abs_le.mp hnear).1]⟩)
      have hcast : (A.card : ℝ) ≤ (A0.card : ℝ) + (A1.card : ℝ) + (A2.card : ℝ) + (A3.card : ℝ) := by
        exact_mod_cast hcard_le
      have h6 : 6 * Real.log (132 * (T + 1)) / Real.log (31 / 30) =
          2 * Real.log (132 * (T + 1)) / Real.log (31 / 30) +
          2 * Real.log (132 * (T + 1)) / Real.log (31 / 30) +
          2 * Real.log (132 * (T + 1)) / Real.log (31 / 30) := by ring
      linarith
    have hA_sum : (∑ p ∈ A, ‖(2 - σ : ℂ) / ((s - p.1.1) * (s₂ - p.1.1))‖) ≤
        C_near * (Real.log (132 * (T + 1))) ^ 2 := by
      have hterm_A : ∀ p ∈ A,
          ‖(2 - σ : ℂ) / ((s - p.1.1) * (s₂ - p.1.1))‖ ≤
            (12 / Real.log (31 / 30) + 6) * Real.log (132 * (T + 1)) := by
        intro p _
        rw [norm_div, norm_mul]
        have hsep_p := le_trans (hsep p) (him_dist_s p)
        have hsep_pos : 0 < (2 * (2 * Real.log (132 * T) / Real.log (31 / 30) + 1))⁻¹ := by
          have : 0 ≤ Real.log (132 * T) := Real.log_nonneg (by linarith)
          positivity
        have hden_ge : (2 * (2 * Real.log (132 * T) / Real.log (31 / 30) + 1))⁻¹ ≤
            ‖s - p.1.1‖ * ‖s₂ - p.1.1‖ := by
          calc _ = (2 * (2 * Real.log (132 * T) / Real.log (31 / 30) + 1))⁻¹ * 1 := (mul_one _).symm
            _ ≤ ‖s - p.1.1‖ * ‖s₂ - p.1.1‖ :=
                mul_le_mul hsep_p (hre_dist_s2 p) zero_le_one (norm_nonneg _)
        have hlog_le : Real.log (132 * T) ≤ Real.log (132 * (T + 1)) :=
          Real.log_le_log (by linarith) (by linarith)
        calc ‖(2 - σ : ℂ)‖ / (‖s - p.1.1‖ * ‖s₂ - p.1.1‖)
            ≤ 3 / (2 * (2 * Real.log (132 * T) / Real.log (31 / 30) + 1))⁻¹ :=
              div_le_div₀ (by norm_num) hnorm_num hsep_pos hden_ge
          _ = 6 * (2 * Real.log (132 * T) / Real.log (31 / 30) + 1) := by
              rw [div_inv_eq_mul]; ring
          _ ≤ 6 * (2 * Real.log (132 * (T + 1)) / Real.log (31 / 30) + Real.log (132 * (T + 1))) := by
              have hdiv_le : 2 * Real.log (132 * T) / Real.log (31 / 30) ≤
                  2 * Real.log (132 * (T + 1)) / Real.log (31 / 30) :=
                div_le_div_of_nonneg_right (by linarith) (le_of_lt hlog31)
              linarith
          _ = (12 / Real.log (31 / 30) + 6) * Real.log (132 * (T + 1)) := by ring
      calc (∑ p ∈ A, ‖(2 - σ : ℂ) / ((s - p.1.1) * (s₂ - p.1.1))‖)
          ≤ ∑ _p ∈ A, (12 / Real.log (31 / 30) + 6) * Real.log (132 * (T + 1)) :=
            Finset.sum_le_sum hterm_A
        _ = (A.card : ℝ) * ((12 / Real.log (31 / 30) + 6) * Real.log (132 * (T + 1))) := by simp
        _ ≤ ((M4 + 6 / Real.log (31 / 30)) * Real.log (132 * (T + 1))) *
              ((12 / Real.log (31 / 30) + 6) * Real.log (132 * (T + 1))) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            have : (M4 + 6 / Real.log (31 / 30)) * Real.log (132 * (T + 1)) =
                M4 * Real.log (132 * (T + 1)) + 6 * Real.log (132 * (T + 1)) / Real.log (31 / 30) := by ring
            rw [this]
            nlinarith
        _ = C_near * (Real.log (132 * (T + 1))) ^ 2 := by dsimp [C_near]; ring
    -- 2. Bound C (`‖p.1.1‖ > 2 * (T + 4)`)
    have hC_sum : (∑ p ∈ C, ‖(2 - σ : ℂ) / ((s - p.1.1) * (s₂ - p.1.1))‖) ≤ 12 * S2 := by
      have hs_norm_le : ‖s‖ ≤ T + 4 := by
        have htri : ‖s‖ ≤ ‖(σ : ℂ)‖ + ‖Complex.I * (T' : ℂ)‖ := norm_add_le _ _
        rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_I, one_mul,
            Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith : 0 < T')] at htri
        have hσa : |σ| ≤ 2 := abs_le.mpr ⟨by linarith, by linarith⟩
        linarith
      have hs2_norm_le : ‖s₂‖ ≤ T + 4 := by
        have htri : ‖s₂‖ ≤ ‖(2 : ℂ)‖ + ‖Complex.I * (T' : ℂ)‖ := norm_add_le _ _
        rw [Complex.norm_ofNat, norm_mul, Complex.norm_I, one_mul,
            Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)] at htri
        linarith
      have hterm_C : ∀ p ∈ C,
          ‖(2 - σ : ℂ) / ((s - p.1.1) * (s₂ - p.1.1))‖ ≤ 12 * (‖p.1.1‖ ^ 2)⁻¹ := by
        intro p hp
        have hp_gt : 2 * (T + 4) < ‖p.1.1‖ := (Finset.mem_filter.mp hp).2.2
        have hp_pos : 0 < ‖p.1.1‖ := by linarith
        have h1 : ‖p.1.1‖ / 2 ≤ ‖s - p.1.1‖ := by
          have := norm_sub_norm_le p.1.1 s; rw [norm_sub_rev] at this; linarith
        have h2 : ‖p.1.1‖ / 2 ≤ ‖s₂ - p.1.1‖ := by
          have := norm_sub_norm_le p.1.1 s₂; rw [norm_sub_rev] at this; linarith
        rw [norm_div, norm_mul]
        calc ‖(2 - σ : ℂ)‖ / (‖s - p.1.1‖ * ‖s₂ - p.1.1‖)
            ≤ 3 / ((‖p.1.1‖ / 2) * (‖p.1.1‖ / 2)) :=
              div_le_div₀ (by norm_num) hnorm_num (by positivity)
                (mul_le_mul h1 h2 (by positivity) (norm_nonneg _))
          _ = 12 * (‖p.1.1‖ ^ 2)⁻¹ := by field_simp [ne_of_gt hp_pos]; ring
      calc (∑ p ∈ C, ‖(2 - σ : ℂ) / ((s - p.1.1) * (s₂ - p.1.1))‖)
          ≤ ∑ p ∈ C, 12 * (‖p.1.1‖ ^ 2)⁻¹ := Finset.sum_le_sum hterm_C
        _ = 12 * ∑ p ∈ C, (‖p.1.1‖ ^ 2)⁻¹ := (Finset.mul_sum ..).symm
        _ ≤ 12 * S2 := mul_le_mul_of_nonneg_left
            (summable_nontrivialZetaZerosMult_inv_norm_sq.sum_le_tsum C (fun _ _ => by positivity))
            (by norm_num)
    -- 3. Bound B (`|T' - im| > 1` and `‖p.1.1‖ ≤ 2 * (T + 4)`)
    have hB_sum : (∑ p ∈ B, ‖(2 - σ : ℂ) / ((s - p.1.1) * (s₂ - p.1.1))‖) ≤
        C_shells * Real.log (132 * (T + 1)) + 3 * M4 + 12 * S2 := by
      let B_mid := B.filter (fun p => |p.1.1.im| ≤ 4)
      let B_neg := B.filter (fun p => p.1.1.im < -4)
      let B_pos := B.filter (fun p => 4 < p.1.1.im)
      have hB_split : (∑ p ∈ B, ‖(2 - σ : ℂ) / ((s - p.1.1) * (s₂ - p.1.1))‖) =
          (∑ p ∈ B_mid, ‖(2 - σ : ℂ) / ((s - p.1.1) * (s₂ - p.1.1))‖) +
          (∑ p ∈ B_pos, ‖(2 - σ : ℂ) / ((s - p.1.1) * (s₂ - p.1.1))‖) +
          (∑ p ∈ B_neg, ‖(2 - σ : ℂ) / ((s - p.1.1) * (s₂ - p.1.1))‖) := by
        have hsub : B = B_mid ∪ (B_pos ∪ B_neg) := by
          ext p
          simp only [B_mid, B_pos, B_neg, Finset.mem_union, Finset.mem_filter, abs_le]
          constructor
          · intro hp
            by_cases h1 : 4 < p.1.1.im
            · exact Or.inr (Or.inl ⟨hp, h1⟩)
            · by_cases h2 : p.1.1.im < -4
              · exact Or.inr (Or.inr ⟨hp, h2⟩)
              · exact Or.inl ⟨hp, by linarith, by linarith⟩
          · rintro (⟨hp, _⟩ | ⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
        rw [hsub, Finset.sum_union, Finset.sum_union]
        · ring
        · rw [Finset.disjoint_left]; intro p h1 h2
          linarith [(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2]
        · rw [Finset.disjoint_left]; intro p hm hu
          have hma := abs_le.mp (Finset.mem_filter.mp hm).2
          rcases Finset.mem_union.mp hu with hp | hn
          · linarith [(Finset.mem_filter.mp hp).2]
          · linarith [(Finset.mem_filter.mp hn).2]
      have hBmid_le : (∑ p ∈ B_mid, ‖(2 - σ : ℂ) / ((s - p.1.1) * (s₂ - p.1.1))‖) ≤ 3 * M4 := by
        have hsub : B_mid ⊆ F_mid := by
          intro p hp
          have him := abs_le.mp (Finset.mem_filter.mp hp).2
          have hsq : ‖p.1.1‖ ^ 2 ≤ 5 ^ 2 := by
            rw [Complex.sq_norm, Complex.normSq_apply]
            nlinarith [p.1.2.1, p.1.2.2.1]
          have hnorm5 : ‖p.1.1‖ ≤ 5 := by nlinarith [hsq, norm_nonneg p.1.1]
          exact (Set.Finite.mem_toFinset (finite_nontrivialZetaZerosMult_norm_le 5)).mpr hnorm5
        have hterm : ∀ p ∈ B_mid, ‖(2 - σ : ℂ) / ((s - p.1.1) * (s₂ - p.1.1))‖ ≤ 3 := by
          intro p hp
          have hgt1 : 1 < |T' - p.1.1.im| := not_le.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.1
          rw [norm_div, norm_mul]
          calc ‖(2 - σ : ℂ)‖ / (‖s - p.1.1‖ * ‖s₂ - p.1.1‖)
              ≤ 3 / (1 * 1) :=
                div_le_div₀ (by norm_num) hnorm_num (by norm_num)
                  (mul_le_mul (le_trans (le_of_lt hgt1) (him_dist_s p))
                    (le_trans (le_of_lt hgt1) (him_dist_s2 p)) zero_le_one (norm_nonneg _))
            _ = 3 := by norm_num
        calc (∑ p ∈ B_mid, ‖(2 - σ : ℂ) / ((s - p.1.1) * (s₂ - p.1.1))‖)
            ≤ ∑ _p ∈ B_mid, (3 : ℝ) := Finset.sum_le_sum hterm
          _ = 3 * (B_mid.card : ℝ) := by simp [mul_comm]
          _ ≤ 3 * M4 := mul_le_mul_of_nonneg_left (by dsimp [M4]; exact_mod_cast Finset.card_le_card hsub) (by norm_num)
      have hBneg_le : (∑ p ∈ B_neg, ‖(2 - σ : ℂ) / ((s - p.1.1) * (s₂ - p.1.1))‖) ≤ 12 * S2 := by
        have hterm : ∀ p ∈ B_neg,
            ‖(2 - σ : ℂ) / ((s - p.1.1) * (s₂ - p.1.1))‖ ≤ 12 * (‖p.1.1‖ ^ 2)⁻¹ := by
          intro p hp
          have hlt : p.1.1.im < -4 := (Finset.mem_filter.mp hp).2
          have hp_pos : 0 < ‖p.1.1‖ := norm_pos_iff.mpr (nontrivialZetaZero_ne_zero p.1)
          have hhalf : ‖p.1.1‖ / 2 ≤ |T' - p.1.1.im| := by
            set x := p.1.1.re
            set y := p.1.1.im
            have hx0 : 0 < x := p.1.2.1
            have hx1 : x < 1 := p.1.2.2.1
            have hsq : ‖p.1.1‖ ^ 2 ≤ (2 * (-y)) ^ 2 := by
              rw [Complex.sq_norm, Complex.normSq_apply]
              change x * x + y * y ≤ (2 * (-y)) ^ 2
              nlinarith only [hx0, hx1, hlt]
            have h1 : ‖p.1.1‖ ≤ 2 * (-y) := by
              have hnn : 0 ≤ ‖p.1.1‖ := norm_nonneg p.1.1
              nlinarith only [hsq, hnn, hlt]
            have hT'y : 0 < T' - y := by linarith only [hT, hT'_lo, hlt]
            rw [abs_of_pos hT'y]
            linarith only [h1, hT, hT'_lo, hlt]
          rw [norm_div, norm_mul]
          calc ‖(2 - σ : ℂ)‖ / (‖s - p.1.1‖ * ‖s₂ - p.1.1‖)
              ≤ 3 / ((‖p.1.1‖ / 2) * (‖p.1.1‖ / 2)) :=
                div_le_div₀ (by norm_num) hnorm_num (by positivity)
                  (mul_le_mul (le_trans hhalf (him_dist_s p))
                    (le_trans hhalf (him_dist_s2 p)) (by positivity) (norm_nonneg _))
            _ = 12 * (‖p.1.1‖ ^ 2)⁻¹ := by field_simp [ne_of_gt hp_pos]; ring
        calc (∑ p ∈ B_neg, ‖(2 - σ : ℂ) / ((s - p.1.1) * (s₂ - p.1.1))‖)
            ≤ ∑ p ∈ B_neg, 12 * (‖p.1.1‖ ^ 2)⁻¹ := Finset.sum_le_sum hterm
          _ = 12 * ∑ p ∈ B_neg, (‖p.1.1‖ ^ 2)⁻¹ := (Finset.mul_sum ..).symm
          _ ≤ 12 * S2 := mul_le_mul_of_nonneg_left
              (summable_nontrivialZetaZerosMult_inv_norm_sq.sum_le_tsum B_neg (fun _ _ => by positivity))
              (by norm_num)
      have hBpos_le : (∑ p ∈ B_pos, ‖(2 - σ : ℂ) / ((s - p.1.1) * (s₂ - p.1.1))‖) ≤
          C_shells * Real.log (132 * (T + 1)) := by
        by_cases hBe : B_pos = ∅
        · rw [hBe, Finset.sum_empty]; positivity
        set M : ℕ := B_pos.sup (fun p => Nat.floor |T' - p.1.1.im|) with hM_def
        have hsub_buck : B_pos ⊆ (Finset.range (M + 1)).biUnion
            (fun k => B_pos.filter (fun p => Nat.floor |T' - p.1.1.im| = k + 1)) := by
          intro p hp
          have hgt1 : 1 < |T' - p.1.1.im| :=
            not_le.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.1
          have hfl_ge : 1 ≤ Nat.floor |T' - p.1.1.im| := Nat.le_floor (le_of_lt hgt1)
          have hfl_le : Nat.floor |T' - p.1.1.im| ≤ M :=
            finset_le_sup_nat B_pos (fun p => Nat.floor |T' - p.1.1.im|) hp
          refine Finset.mem_biUnion.mpr ⟨Nat.floor |T' - p.1.1.im| - 1,
            Finset.mem_range.mpr (by omega), Finset.mem_filter.mpr ⟨hp, by omega⟩⟩
        have hstep1 : (∑ p ∈ B_pos, ‖(2 - σ : ℂ) / ((s - p.1.1) * (s₂ - p.1.1))‖) ≤
            ∑ k ∈ Finset.range (M + 1),
              ∑ p ∈ B_pos.filter (fun p => Nat.floor |T' - p.1.1.im| = k + 1),
                ‖(2 - σ : ℂ) / ((s - p.1.1) * (s₂ - p.1.1))‖ := by
          calc _ ≤ ∑ p ∈ (Finset.range (M + 1)).biUnion
                (fun k => B_pos.filter (fun p => Nat.floor |T' - p.1.1.im| = k + 1)),
                ‖(2 - σ : ℂ) / ((s - p.1.1) * (s₂ - p.1.1))‖ :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub_buck (fun _ _ _ => norm_nonneg _)
            _ = _ := by
              refine Finset.sum_biUnion fun i _ j _ hij => ?_
              dsimp [Function.onFun]; rw [Finset.disjoint_left]
              intro p hpi hpj
              have hi := (Finset.mem_filter.mp hpi).2
              have hj := (Finset.mem_filter.mp hpj).2
              exact hij (by omega)
        have hlog2_le : Real.log (132 * (2 * (T + 4))) ≤ 2 * Real.log (132 * (T + 1)) := by
          have h1 : 132 * (2 * (T + 4)) ≤ (132 * (T + 1)) ^ 2 := by nlinarith only [hT]
          have h2 : Real.log (132 * (2 * (T + 4))) ≤ Real.log ((132 * (T + 1)) ^ 2) :=
            Real.log_le_log (by linarith only [hT]) h1
          rw [Real.log_pow] at h2; push_cast at h2; exact h2
        have hstep2 : ∀ k ∈ Finset.range (M + 1),
            (∑ p ∈ B_pos.filter (fun p => Nat.floor |T' - p.1.1.im| = k + 1),
              ‖(2 - σ : ℂ) / ((s - p.1.1) * (s₂ - p.1.1))‖) ≤
            (3 * (8 / Real.log (31 / 30)) * Real.log (132 * (T + 1))) *
              (((k + 1 : ℕ) : ℝ) ^ 2)⁻¹ := by
          intro k _
          let Sk := B_pos.filter (fun p => Nat.floor |T' - p.1.1.im| = k + 1)
          have hterm_k : ∀ p ∈ Sk,
              ‖(2 - σ : ℂ) / ((s - p.1.1) * (s₂ - p.1.1))‖ ≤ 3 * (((k + 1 : ℕ) : ℝ) ^ 2)⁻¹ := by
            intro p hp
            have hfl : Nat.floor |T' - p.1.1.im| = k + 1 := (Finset.mem_filter.mp hp).2
            have hge : ((k + 1 : ℕ) : ℝ) ≤ |T' - p.1.1.im| := by
              rw [← hfl]; exact Nat.floor_le (abs_nonneg _)
            have hk_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
            rw [norm_div, norm_mul]
            calc ‖(2 - σ : ℂ)‖ / (‖s - p.1.1‖ * ‖s₂ - p.1.1‖)
                ≤ 3 / (((k + 1 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ)) :=
                  div_le_div₀ (by norm_num) hnorm_num (by positivity)
                    (mul_le_mul (le_trans hge (him_dist_s p))
                      (le_trans hge (him_dist_s2 p)) (le_of_lt hk_pos) (norm_nonneg _))
              _ = 3 * (((k + 1 : ℕ) : ℝ) ^ 2)⁻¹ := by rw [sq, div_eq_mul_inv]
          -- Split `Sk` into `above` (`T' ≤ im`) and `below` (`im < T'`)
          let Sk_up := Sk.filter (fun p => T' ≤ p.1.1.im)
          let Sk_dn := Sk.filter (fun p => ¬ T' ≤ p.1.1.im)
          have hSk_card : (Sk.card : ℝ) ≤ 8 * Real.log (132 * (T + 1)) / Real.log (31 / 30) := by
            have hcard_split : Sk.card = Sk_up.card + Sk_dn.card :=
              (Finset.card_filter_add_card_filter_not (s := Sk) (p := fun p => T' ≤ p.1.1.im)).symm
            have hup_le : (Sk_up.card : ℝ) ≤ 4 * Real.log (132 * (T + 1)) / Real.log (31 / 30) := by
              by_cases hu : Sk_up = ∅
              · rw [hu, Finset.card_empty]; simp; positivity
              rcases Finset.nonempty_iff_ne_empty.mpr hu with ⟨p₀, hp₀⟩
              have hp₀_B : p₀ ∈ B := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp₀).1).1).1
              have hp₀_norm : ‖p₀.1.1‖ ≤ 2 * (T + 4) := not_lt.mp (Finset.mem_filter.mp hp₀_B).2.2
              have hp₀_im_le : p₀.1.1.im ≤ 2 * (T + 4) :=
                le_trans (le_abs_self _) (le_trans (Complex.abs_im_le_norm _) hp₀_norm)
              have hp₀_fl : Nat.floor |T' - p₀.1.1.im| = k + 1 :=
                (Finset.mem_filter.mp (Finset.mem_filter.mp hp₀).1).2
              have hp₀_ge : T' + ((k + 1 : ℕ) : ℝ) ≤ p₀.1.1.im := by
                have h1 : ((k + 1 : ℕ) : ℝ) ≤ |T' - p₀.1.1.im| := by rw [← hp₀_fl]; exact Nat.floor_le (abs_nonneg _)
                rw [abs_sub_comm, abs_of_nonneg (by linarith [(Finset.mem_filter.mp hp₀).2])] at h1
                linarith
              have hbase := nontrivialZetaZerosMult_unit_strip_card_le
                (t := T' + ((k + 1 : ℕ) : ℝ)) (by linarith [Nat.cast_nonneg (α := ℝ) (k + 1)]) Sk_up (fun p hp => by
                  have hgeT' : T' ≤ p.1.1.im := (Finset.mem_filter.mp hp).2
                  have hfl : Nat.floor |T' - p.1.1.im| = k + 1 :=
                    (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
                  have hlo : ((k + 1 : ℕ) : ℝ) ≤ p.1.1.im - T' := by
                    have h1 : ((k + 1 : ℕ) : ℝ) ≤ |T' - p.1.1.im| := by rw [← hfl]; exact Nat.floor_le (abs_nonneg _)
                    rwa [abs_sub_comm, abs_of_nonneg (by linarith)] at h1
                  have hhi : p.1.1.im - T' ≤ ((k + 1 : ℕ) : ℝ) + 1 := by
                    have h1 := Nat.lt_floor_add_one |T' - p.1.1.im|
                    rw [hfl, abs_sub_comm, abs_of_nonneg (by linarith)] at h1
                    linarith
                  exact ⟨by linarith, by linarith⟩)
              have hlog_step : Real.log (132 * (T' + ((k + 1 : ℕ) : ℝ))) ≤ 2 * Real.log (132 * (T + 1)) :=
                le_trans (Real.log_le_log (by linarith [Nat.cast_nonneg (α := ℝ) (k + 1)]) (by linarith)) hlog2_le
              calc (Sk_up.card : ℝ)
                  ≤ 2 * Real.log (132 * (T' + ((k + 1 : ℕ) : ℝ))) / Real.log (31 / 30) := hbase
                _ ≤ 2 * (2 * Real.log (132 * (T + 1))) / Real.log (31 / 30) :=
                    div_le_div_of_nonneg_right (by linarith) (le_of_lt hlog31)
                _ = 4 * Real.log (132 * (T + 1)) / Real.log (31 / 30) := by ring
            have hdn_le : (Sk_dn.card : ℝ) ≤ 4 * Real.log (132 * (T + 1)) / Real.log (31 / 30) := by
              let t₀ : ℝ := max 4 (T' - ((k + 1 : ℕ) : ℝ) - 1)
              have ht₀_ge4 : 4 ≤ t₀ := le_max_left _ _
              have ht₀_le : t₀ ≤ T + 1 := max_le (by linarith) (by linarith [Nat.cast_nonneg (α := ℝ) (k + 1)])
              have hbase := nontrivialZetaZerosMult_unit_strip_card_le ht₀_ge4 Sk_dn (fun p hp => by
                have hltT' : p.1.1.im < T' := not_le.mp (Finset.mem_filter.mp hp).2
                have hgt4 : 4 < p.1.1.im :=
                  (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).2
                have hfl : Nat.floor |T' - p.1.1.im| = k + 1 :=
                  (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
                have hlo : ((k + 1 : ℕ) : ℝ) ≤ T' - p.1.1.im := by
                  have h1 : ((k + 1 : ℕ) : ℝ) ≤ |T' - p.1.1.im| := by rw [← hfl]; exact Nat.floor_le (abs_nonneg _)
                  rwa [abs_of_pos (by linarith)] at h1
                have hhi : T' - p.1.1.im ≤ ((k + 1 : ℕ) : ℝ) + 1 := by
                  have h1 := Nat.lt_floor_add_one |T' - p.1.1.im|
                  rw [hfl, abs_of_pos (by linarith)] at h1
                  linarith
                refine ⟨max_le (le_of_lt hgt4) (by linarith), ?_⟩
                have : T' - ((k + 1 : ℕ) : ℝ) - 1 ≤ t₀ := le_max_right _ _
                linarith)
              have hlog_step : Real.log (132 * t₀) ≤ Real.log (132 * (T + 1)) :=
                Real.log_le_log (by linarith) (by linarith)
              calc (Sk_dn.card : ℝ)
                  ≤ 2 * Real.log (132 * t₀) / Real.log (31 / 30) := hbase
                _ ≤ 2 * Real.log (132 * (T + 1)) / Real.log (31 / 30) :=
                    div_le_div_of_nonneg_right (by linarith) (le_of_lt hlog31)
                _ ≤ 4 * Real.log (132 * (T + 1)) / Real.log (31 / 30) :=
                    div_le_div_of_nonneg_right (by linarith) (le_of_lt hlog31)
            have hcast : (Sk.card : ℝ) = (Sk_up.card : ℝ) + (Sk_dn.card : ℝ) := by
              exact_mod_cast hcard_split
            have h8 : 8 * Real.log (132 * (T + 1)) / Real.log (31 / 30) =
                4 * Real.log (132 * (T + 1)) / Real.log (31 / 30) +
                4 * Real.log (132 * (T + 1)) / Real.log (31 / 30) := by ring
            linarith
          calc (∑ p ∈ Sk, ‖(2 - σ : ℂ) / ((s - p.1.1) * (s₂ - p.1.1))‖)
              ≤ ∑ _p ∈ Sk, 3 * (((k + 1 : ℕ) : ℝ) ^ 2)⁻¹ := Finset.sum_le_sum hterm_k
            _ = (Sk.card : ℝ) * (3 * (((k + 1 : ℕ) : ℝ) ^ 2)⁻¹) := by simp
            _ ≤ (8 * Real.log (132 * (T + 1)) / Real.log (31 / 30)) *
                  (3 * (((k + 1 : ℕ) : ℝ) ^ 2)⁻¹) :=
                mul_le_mul_of_nonneg_right hSk_card (by positivity)
            _ = (3 * (8 / Real.log (31 / 30)) * Real.log (132 * (T + 1))) *
                  (((k + 1 : ℕ) : ℝ) ^ 2)⁻¹ := by ring
        calc (∑ p ∈ B_pos, ‖(2 - σ : ℂ) / ((s - p.1.1) * (s₂ - p.1.1))‖)
            ≤ ∑ k ∈ Finset.range (M + 1),
                (3 * (8 / Real.log (31 / 30)) * Real.log (132 * (T + 1))) *
                  (((k + 1 : ℕ) : ℝ) ^ 2)⁻¹ :=
              le_trans hstep1 (Finset.sum_le_sum hstep2)
          _ = (3 * (8 / Real.log (31 / 30)) * Real.log (132 * (T + 1))) *
                ∑ k ∈ Finset.range (M + 1), (((k + 1 : ℕ) : ℝ) ^ 2)⁻¹ := (Finset.mul_sum ..).symm
          _ ≤ (3 * (8 / Real.log (31 / 30)) * Real.log (132 * (T + 1))) * S_nat2 :=
              mul_le_mul_of_nonneg_left
                (hsum_nat2.sum_le_tsum (Finset.range (M + 1)) (fun _ _ => by positivity))
                (by positivity)
          _ = C_shells * Real.log (132 * (T + 1)) := by dsimp [C_shells]; ring
      linarith only [hB_split, hBmid_le, hBneg_le, hBpos_le]
    have hcomb : C_near * (Real.log (132 * (T + 1))) ^ 2 +
        (C_shells * Real.log (132 * (T + 1)) + 3 * M4 + 12 * S2) + 12 * S2 ≤
        C_h * (Real.log (132 * (T + 1))) ^ 2 := by
      dsimp [C_h]
      have hCsh_nn : 0 ≤ C_shells := by positivity
      have hL1 : 1 ≤ Real.log (132 * (T + 1)) := by
        have he3 : Real.exp 1 ≤ 132 * (T + 1) := by
          have := Real.exp_one_lt_d9
          linarith only [this, hT]
        calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
          _ ≤ Real.log (132 * (T + 1)) := Real.log_le_log (Real.exp_pos 1) he3
      have hL_sq : Real.log (132 * (T + 1)) ≤ (Real.log (132 * (T + 1))) ^ 2 := by nlinarith only [hL1]
      have h1_sq : 1 ≤ (Real.log (132 * (T + 1))) ^ 2 := by nlinarith only [hL1]
      nlinarith only [hL_sq, h1_sq, hCsh_nn, hM4_nonneg, hS2_nonneg]
    linarith only [hsplit_sum, hA_sum, hB_sum, hC_sum, hcomb]
  rw [hdiff_eq]
  calc ‖∑' p : NontrivialZetaZeroMult, ((2 - σ : ℂ) / ((s - p.1.1) * (s₂ - p.1.1)))‖
      ≤ ∑' p : NontrivialZetaZeroMult, ‖(2 - σ : ℂ) / ((s - p.1.1) * (s₂ - p.1.1))‖ :=
        norm_tsum_le_tsum_norm hsum_diff
    _ ≤ C_h * (Real.log (132 * (T + 1))) ^ 2 :=
        le_of_tendsto hsum_diff.hasSum (Filter.Eventually.of_forall hfin_bound)

/-- Elementary dyadic geometric sum bound:
    `∑ k ∈ Finset.Ico k₀ k₁, ((2 : ℝ) ^ k)⁻¹ ≤ 2 / (2 : ℝ) ^ k₀`. -/
theorem dyadic_inv_pow_two_sum_le (k₀ k₁ : ℕ) :
    (∑ k ∈ Finset.Ico k₀ k₁, ((2 : ℝ) ^ k)⁻¹) ≤ 2 / (2 : ℝ) ^ k₀ := by
  by_cases hle : k₀ ≤ k₁
  · have hshift : (∑ k ∈ Finset.Ico k₀ k₁, ((2 : ℝ) ^ k)⁻¹) =
        ((2 : ℝ) ^ k₀)⁻¹ * ∑ j ∈ Finset.range (k₁ - k₀), ((1 / 2 : ℝ) ^ j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun k _ => k - k₀) ?_ ?_ ?_ ?_
      · intro k hk
        have hmem := Finset.mem_Ico.mp hk
        exact Finset.mem_range.mpr (by omega)
      · intro a ha b hb hab
        have ha' := Finset.mem_Ico.mp ha
        have hb' := Finset.mem_Ico.mp hb
        omega
      · intro j hj
        have hj' := Finset.mem_range.mp hj
        exact ⟨k₀ + j, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro k hk
        have hk' := Finset.mem_Ico.mp hk
        have hkeq : k = k₀ + (k - k₀) := by omega
        conv_lhs => rw [hkeq]
        rw [pow_add, mul_inv, one_div, inv_pow]
    rw [hshift]
    have hgeom : (∑ j ∈ Finset.range (k₁ - k₀), ((1 / 2 : ℝ) ^ j)) ≤ 2 := by
      rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
      have hdiv : ((1 / 2 : ℝ) ^ (k₁ - k₀) - 1) / (1 / 2 - 1) =
          2 - 2 * (1 / 2 : ℝ) ^ (k₁ - k₀) := by ring
      rw [hdiv]
      have hnn : 0 ≤ (1 / 2 : ℝ) ^ (k₁ - k₀) := by positivity
      linarith
    calc ((2 : ℝ) ^ k₀)⁻¹ * ∑ j ∈ Finset.range (k₁ - k₀), ((1 / 2 : ℝ) ^ j)
        ≤ ((2 : ℝ) ^ k₀)⁻¹ * 2 := mul_le_mul_of_nonneg_left hgeom (by positivity)
      _ = 2 / (2 : ℝ) ^ k₀ := by rw [div_eq_mul_inv]; ring
  · have hemp : Finset.Ico k₀ k₁ = ∅ := Finset.Ico_eq_empty (by omega)
    rw [hemp, Finset.sum_empty]
    positivity

/-- **UNCONDITIONAL DYADIC SELBERG SHORT-WINDOW `L²` SUM BOUND (ABOVE `log N`)**:
    For every log-window length `L > 0`, there exists `C_dyad > 0` such that for all `N ≥ 4`,
    `T ≥ 4`, `a : ℝ`, and dyadic scales `k₀ ≤ k < k₁` with `(2 : ℝ) ^ k₁ ≤ N`:
      `∑ k ∈ Finset.Ico k₀ k₁, ((2 : ℝ) ^ k)⁻¹ * (N / (2 : ℝ) ^ k) *`
        `(∫ u in a..(a + L), ‖∑ γ ∈ criticalLineZerosFinset 4 T, selbergCoeff ((2^k : ℝ) / N) γ * exp (I * γ * u)‖^2)`
        `≤ (C_dyad / (2 : ℝ) ^ k₀) * (Real.log (132 * (T + 1))) ^ 2`.
    In particular, whenever `Real.log N ≤ (2 : ℝ) ^ k₀` (dyadic window lengths above `log N`),
    the total sum is `≤ C_dyad * (Real.log (132 * (T + 1))) ^ 2 / Real.log N`. -/
theorem selberg_dyadic_zero_sum_l2_sum_le {L : ℝ} (hL : 0 < L) :
    ∃ C_dyad : ℝ, 0 < C_dyad ∧ ∀ {N T : ℝ} {k₀ k₁ : ℕ},
      4 ≤ N → 4 ≤ T → (2 : ℝ) ^ k₁ ≤ N → ∀ a : ℝ,
        (∑ k ∈ Finset.Ico k₀ k₁,
          ((2 : ℝ) ^ k)⁻¹ * (N / (2 : ℝ) ^ k) *
            (∫ u in a..(a + L),
              ‖∑ γ ∈ criticalLineZerosFinset 4 T,
                selbergCoeff ((2 : ℝ) ^ k / N) γ *
                  Complex.exp (Complex.I * (γ : ℂ) * (u : ℂ))‖ ^ 2)) ≤
          (C_dyad / (2 : ℝ) ^ k₀) * (Real.log (132 * (T + 1))) ^ 2 := by
  rcases selberg_short_window_zero_sum_l2_le hL with ⟨C_sel, hC_sel, hsel⟩
  refine ⟨2 * C_sel, by positivity, fun {N T k₀ k₁} hN hT hk₁ a => ?_⟩
  have hN_pos : 0 < N := by linarith
  have hterm : ∀ k ∈ Finset.Ico k₀ k₁,
      ((2 : ℝ) ^ k)⁻¹ * (N / (2 : ℝ) ^ k) *
        (∫ u in a..(a + L),
          ‖∑ γ ∈ criticalLineZerosFinset 4 T,
            selbergCoeff ((2 : ℝ) ^ k / N) γ *
              Complex.exp (Complex.I * (γ : ℂ) * (u : ℂ))‖ ^ 2) ≤
      ((2 : ℝ) ^ k)⁻¹ * (C_sel * (Real.log (132 * (T + 1))) ^ 2) := by
    intro k hk
    have hk_lt : k < k₁ := (Finset.mem_Ico.mp hk).2
    have h2k_le : (2 : ℝ) ^ k ≤ N := by
      have hpow : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ k₁ :=
        pow_le_pow_right₀ (by norm_num) (le_of_lt hk_lt)
      linarith
    have hδ0 : 0 < (2 : ℝ) ^ k / N := by positivity
    have hδ1 : (2 : ℝ) ^ k / N ≤ 1 := (div_le_one hN_pos).mpr h2k_le
    have hsel_k := hsel hδ0 hδ1 hT a
    have hcancel : (N / (2 : ℝ) ^ k) * (C_sel * ((2 : ℝ) ^ k / N) * (Real.log (132 * (T + 1))) ^ 2) =
        C_sel * (Real.log (132 * (T + 1))) ^ 2 := by
      have h2k_ne : (2 : ℝ) ^ k ≠ 0 := by positivity
      have hN_ne : N ≠ 0 := ne_of_gt hN_pos
      field_simp [h2k_ne, hN_ne]
    calc ((2 : ℝ) ^ k)⁻¹ * (N / (2 : ℝ) ^ k) * _
        ≤ ((2 : ℝ) ^ k)⁻¹ * (N / (2 : ℝ) ^ k) *
            (C_sel * ((2 : ℝ) ^ k / N) * (Real.log (132 * (T + 1))) ^ 2) :=
          mul_le_mul_of_nonneg_left hsel_k (by positivity)
      _ = ((2 : ℝ) ^ k)⁻¹ * ((N / (2 : ℝ) ^ k) *
            (C_sel * ((2 : ℝ) ^ k / N) * (Real.log (132 * (T + 1))) ^ 2)) := by ring
      _ = ((2 : ℝ) ^ k)⁻¹ * (C_sel * (Real.log (132 * (T + 1))) ^ 2) := by rw [hcancel]
  calc (∑ k ∈ Finset.Ico k₀ k₁, _)
      ≤ ∑ k ∈ Finset.Ico k₀ k₁, ((2 : ℝ) ^ k)⁻¹ * (C_sel * (Real.log (132 * (T + 1))) ^ 2) :=
        Finset.sum_le_sum hterm
    _ = (∑ k ∈ Finset.Ico k₀ k₁, ((2 : ℝ) ^ k)⁻¹) * (C_sel * (Real.log (132 * (T + 1))) ^ 2) :=
        (Finset.sum_mul ..).symm
    _ ≤ (2 / (2 : ℝ) ^ k₀) * (C_sel * (Real.log (132 * (T + 1))) ^ 2) :=
        mul_le_mul_of_nonneg_right (dyadic_inv_pow_two_sum_le k₀ k₁) (by positivity)
    _ = ((2 * C_sel) / (2 : ℝ) ^ k₀) * (Real.log (132 * (T + 1))) ^ 2 := by ring

/-- **EXPLICIT-FORMULA-TO-SELBERG DYADIC SECOND-MOMENT BRIDGE (`cc757ec7` TARGET)**:
    Given ANY real-valued normalized short-interval discrepancy `Δ H u` (representing
    `(ψ(e^u + H) - ψ(e^u) - H) / e^{u/2}`) that is approximated on `u ∈ [a, a + L]` by the
    RH critical-line zero sum `-∑_{γ ∈ [4, T]} selbergCoeff (H / N) γ * e^{iγu}` up to
    pointwise truncation error `E H` (with `Δ H` continuous on `[a, a + L]`):
      `∑ k ∈ Ico k₀ k₁, ((2^k : ℝ))⁻¹ * (N / (2^k : ℝ)) * ∫ u in a..(a + L), (Δ (2^k) u)^2`
        `≤ (2 * C_dyad / (2^k₀ : ℝ)) * (Real.log (132 * (T + 1)))^2`
          `+ 2 * L * ∑ k ∈ Ico k₀ k₁, ((2^k : ℝ))⁻¹ * (N / (2^k : ℝ)) * (E (2^k))^2`. -/
theorem selberg_dyadic_second_moment_of_explicit_formula {L : ℝ} (hL : 0 < L) :
    ∃ C_dyad : ℝ, 0 < C_dyad ∧ ∀ {N T : ℝ} {k₀ k₁ : ℕ}
      (Δ : ℝ → ℝ → ℝ) (E : ℝ → ℝ),
      4 ≤ N → 4 ≤ T → (2 : ℝ) ^ k₁ ≤ N → ∀ a : ℝ,
      (∀ k ∈ Finset.Ico k₀ k₁, ContinuousOn (Δ ((2 : ℝ) ^ k)) (Set.uIcc a (a + L))) →
      (∀ k ∈ Finset.Ico k₀ k₁, ∀ u ∈ Set.Icc a (a + L),
        ‖(Δ ((2 : ℝ) ^ k) u : ℂ) +
          ∑ γ ∈ criticalLineZerosFinset 4 T,
            selbergCoeff ((2 : ℝ) ^ k / N) γ *
              Complex.exp (Complex.I * (γ : ℂ) * (u : ℂ))‖ ≤ E ((2 : ℝ) ^ k)) →
      (∑ k ∈ Finset.Ico k₀ k₁,
        ((2 : ℝ) ^ k)⁻¹ * (N / (2 : ℝ) ^ k) *
          (∫ u in a..(a + L), (Δ ((2 : ℝ) ^ k) u) ^ 2)) ≤
        (2 * C_dyad / (2 : ℝ) ^ k₀) * (Real.log (132 * (T + 1))) ^ 2 +
        2 * L * ∑ k ∈ Finset.Ico k₀ k₁,
          ((2 : ℝ) ^ k)⁻¹ * (N / (2 : ℝ) ^ k) * (E ((2 : ℝ) ^ k)) ^ 2 := by
  rcases selberg_dyadic_zero_sum_l2_sum_le hL with ⟨C_dyad, hC_dyad, hdyad⟩
  refine ⟨C_dyad, hC_dyad, fun {N T k₀ k₁} Δ E hN hT hk₁ a hcont happ => ?_⟩
  have hle_a : a ≤ a + L := by linarith
  have hterm_int : ∀ k ∈ Finset.Ico k₀ k₁,
      (∫ u in a..(a + L), (Δ ((2 : ℝ) ^ k) u) ^ 2) ≤
        2 * (∫ u in a..(a + L),
          ‖∑ γ ∈ criticalLineZerosFinset 4 T,
            selbergCoeff ((2 : ℝ) ^ k / N) γ *
              Complex.exp (Complex.I * (γ : ℂ) * (u : ℂ))‖ ^ 2) +
        2 * L * (E ((2 : ℝ) ^ k)) ^ 2 := by
    intro k hk
    let Z := criticalLineZerosFinset 4 T
    let S : ℝ → ℂ := fun u =>
      ∑ γ ∈ Z, selbergCoeff ((2 : ℝ) ^ k / N) γ * Complex.exp (Complex.I * (γ : ℂ) * (u : ℂ))
    have hpt : ∀ u ∈ Set.Icc a (a + L),
        (Δ ((2 : ℝ) ^ k) u) ^ 2 ≤ 2 * ‖S u‖ ^ 2 + 2 * (E ((2 : ℝ) ^ k)) ^ 2 := by
      intro u hu
      have hE := happ k hk u hu
      have htri : |Δ ((2 : ℝ) ^ k) u| ≤ ‖(Δ ((2 : ℝ) ^ k) u : ℂ) + S u‖ + ‖S u‖ := by
        have h1 : ‖(Δ ((2 : ℝ) ^ k) u : ℂ)‖ ≤ ‖(Δ ((2 : ℝ) ^ k) u : ℂ) + S u‖ + ‖S u‖ := by
          have := norm_sub_le ((Δ ((2 : ℝ) ^ k) u : ℂ) + S u) (S u)
          simpa using this
        simpa [Complex.norm_real] using h1
      have hle_sum : |Δ ((2 : ℝ) ^ k) u| ≤ E ((2 : ℝ) ^ k) + ‖S u‖ := by linarith
      have hsq : (Δ ((2 : ℝ) ^ k) u) ^ 2 ≤ (E ((2 : ℝ) ^ k) + ‖S u‖) ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) hle_sum 2
      nlinarith [sq_nonneg (E ((2 : ℝ) ^ k) - ‖S u‖)]
    have hcont_S : Continuous (fun u : ℝ => ‖S u‖ ^ 2) := by
      have hS_cont : Continuous S := by
        dsimp only [S]
        induction Z using Finset.induction_on with
        | empty => simp [continuous_const]
        | insert γ s hγ ih =>
          have hterm : Continuous (fun u : ℝ =>
              selbergCoeff ((2 : ℝ) ^ k / N) γ * Complex.exp (Complex.I * (γ : ℂ) * (u : ℂ))) :=
            Continuous.mul continuous_const
              (Complex.continuous_exp.comp (Continuous.mul continuous_const Complex.continuous_ofReal))
          have hfun : (fun u : ℝ => ∑ x ∈ insert γ s,
                selbergCoeff ((2 : ℝ) ^ k / N) x * Complex.exp (Complex.I * (x : ℂ) * (u : ℂ))) =
              (fun u : ℝ =>
                selbergCoeff ((2 : ℝ) ^ k / N) γ * Complex.exp (Complex.I * (γ : ℂ) * (u : ℂ)) +
                ∑ x ∈ s, selbergCoeff ((2 : ℝ) ^ k / N) x *
                  Complex.exp (Complex.I * (x : ℂ) * (u : ℂ))) :=
            funext fun u => Finset.sum_insert hγ
          rw [hfun]
          exact hterm.add ih
      exact (continuous_norm.comp hS_cont).pow 2
    have hint_lhs : IntervalIntegrable (fun u => (Δ ((2 : ℝ) ^ k) u) ^ 2) MeasureTheory.volume a (a + L) :=
      ((hcont k hk).pow 2).intervalIntegrable
    have hint_rhs : IntervalIntegrable (fun u => 2 * ‖S u‖ ^ 2 + 2 * (E ((2 : ℝ) ^ k)) ^ 2)
        MeasureTheory.volume a (a + L) :=
      ((continuous_const.mul hcont_S).add continuous_const).intervalIntegrable a (a + L)
    have hmono := intervalIntegral.integral_mono_on hle_a hint_lhs hint_rhs hpt
    have hsplit : (∫ u in a..(a + L), (2 * ‖S u‖ ^ 2 + 2 * (E ((2 : ℝ) ^ k)) ^ 2)) =
        2 * (∫ u in a..(a + L), ‖S u‖ ^ 2) + 2 * L * (E ((2 : ℝ) ^ k)) ^ 2 := by
      have hint1 : IntervalIntegrable (fun u => 2 * ‖S u‖ ^ 2) MeasureTheory.volume a (a + L) :=
        (continuous_const.mul hcont_S).intervalIntegrable a (a + L)
      have hint2 : IntervalIntegrable (fun _ => 2 * (E ((2 : ℝ) ^ k)) ^ 2) MeasureTheory.volume a (a + L) :=
        continuous_const.intervalIntegrable a (a + L)
      rw [intervalIntegral.integral_add hint1 hint2,
          intervalIntegral.integral_const_mul,
          intervalIntegral.integral_const, smul_eq_mul]
      ring
    linarith
  have hsum_le : (∑ k ∈ Finset.Ico k₀ k₁,
      ((2 : ℝ) ^ k)⁻¹ * (N / (2 : ℝ) ^ k) * (∫ u in a..(a + L), (Δ ((2 : ℝ) ^ k) u) ^ 2)) ≤
      2 * (∑ k ∈ Finset.Ico k₀ k₁,
        ((2 : ℝ) ^ k)⁻¹ * (N / (2 : ℝ) ^ k) *
          (∫ u in a..(a + L),
            ‖∑ γ ∈ criticalLineZerosFinset 4 T,
              selbergCoeff ((2 : ℝ) ^ k / N) γ *
                Complex.exp (Complex.I * (γ : ℂ) * (u : ℂ))‖ ^ 2)) +
      2 * L * ∑ k ∈ Finset.Ico k₀ k₁,
        ((2 : ℝ) ^ k)⁻¹ * (N / (2 : ℝ) ^ k) * (E ((2 : ℝ) ^ k)) ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun k hk => ?_
    have hk_int := hterm_int k hk
    have hcoeff_nn : 0 ≤ ((2 : ℝ) ^ k)⁻¹ * (N / (2 : ℝ) ^ k) := by positivity
    have hmul := mul_le_mul_of_nonneg_left hk_int hcoeff_nn
    linarith
  have hdyad_bound := hdyad (k₀ := k₀) (k₁ := k₁) hN hT hk₁ a
  calc _ ≤ 2 * ((C_dyad / (2 : ℝ) ^ k₀) * (Real.log (132 * (T + 1))) ^ 2) +
          2 * L * ∑ k ∈ Finset.Ico k₀ k₁,
            ((2 : ℝ) ^ k)⁻¹ * (N / (2 : ℝ) ^ k) * (E ((2 : ℝ) ^ k)) ^ 2 := by linarith
    _ = (2 * C_dyad / (2 : ℝ) ^ k₀) * (Real.log (132 * (T + 1))) ^ 2 +
          2 * L * ∑ k ∈ Finset.Ico k₀ k₁,
            ((2 : ℝ) ^ k)⁻¹ * (N / (2 : ℝ) ^ k) * (E ((2 : ℝ) ^ k)) ^ 2 := by ring

end ZetaZeroDensityFoundation
