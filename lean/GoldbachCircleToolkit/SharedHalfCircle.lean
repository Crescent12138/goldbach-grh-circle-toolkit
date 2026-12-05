import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Analysis.Complex.Basic

/-! Finite half-circle collision counts and common weighted refinements. -/

open scoped BigOperators
open Finset

namespace GoldbachCircleToolkit.SharedHalfCircle

namespace HalfCircleCollision

private theorem sum_min_split (d m : ℕ) (hcut : m + 1 ≤ d)
    (hleft : 2 * m ≤ d) (hright : d ≤ 2 * m + 1) :
    (∑ j ∈ range d, min j (d - j)) =
      (∑ j ∈ range (m + 1), j) + ∑ j ∈ range (d - m), j := by
  have hlo : (∑ j ∈ range (m + 1), min j (d - j)) = ∑ j ∈ range (m + 1), j := by
    refine sum_congr rfl fun j hj => min_eq_left ?_
    rw [mem_range] at hj
    omega
  have hup : (∑ j ∈ Ico (m + 1) d, min j (d - j)) = ∑ j ∈ range (d - m), j := by
    calc
      _ = ∑ j ∈ Ico (m + 1) d, (d - j) := by
        refine sum_congr rfl fun j hj => min_eq_right ?_
        rw [mem_Ico] at hj
        omega
      _ = ∑ j ∈ Ico 1 (d - m), j := by
        rw [sum_Ico_reflect (fun j : ℕ => j) (m + 1) (Nat.le_succ d)]
        rw [show d + 1 - d = 1 by omega, show d + 1 - (m + 1) = d - m by omega]
      _ = _ := by
        symm
        simpa only [zero_add] using sum_range_eq_add_Ico (fun j => j) (show 0 < d - m by omega)
  rw [← sum_range_add_sum_Ico (fun j => min j (d - j)) hcut, hlo, hup]

/-- For `2m` evenly spaced phases the sum of their circular distances in
mesh units is `m²`. -/
theorem sum_min_even (m : ℕ) : (∑ j ∈ range (2 * m), min j (2 * m - j)) = m * m := by
  cases m with
  | zero => simp
  | succ m =>
    have hs := sum_min_split (2 * (m + 1)) (m + 1) (by omega) le_rfl (by omega)
    change (∑ j ∈ range (2 * (m + 1)), min j (2 * (m + 1) - j)) = (m + 1) * (m + 1)
    rw [hs, show 2 * (m + 1) - (m + 1) = m + 1 by omega]
    apply Nat.eq_of_mul_eq_mul_right (by decide : 0 < 2)
    rw [add_mul, sum_range_id_mul_two, sum_range_id_mul_two]
    simp only [Nat.add_sub_cancel]
    ring

/-- For `2m + 1` evenly spaced phases the sum of their circular distances in
mesh units is `m(m + 1)`. -/
theorem sum_min_odd (m : ℕ) :
    (∑ j ∈ range (2 * m + 1), min j (2 * m + 1 - j)) = m * (m + 1) := by
  rw [sum_min_split (2 * m + 1) m (by omega) (by omega) le_rfl,
    show 2 * m + 1 - m = m + 1 by omega, ← two_mul,
    mul_comm 2, sum_range_id_mul_two, Nat.add_sub_cancel, mul_comm]

/-- The circular distance sum as a product of two rounded half-lengths. -/
theorem sum_min_eq (d : ℕ) :
    (∑ j ∈ range d, min j (d - j)) = (d / 2) * ((d + 1) / 2) := by
  have hd : ∃ m, d = 2 * m ∨ d = 2 * m + 1 := ⟨d / 2, by omega⟩
  obtain ⟨m, hd | hd⟩ := hd
  · rw [hd, sum_min_even, show 2 * m / 2 = m by omega, show (2 * m + 1) / 2 = m by omega]
  · rw [hd, sum_min_odd, show (2 * m + 1) / 2 = m by omega,
      show (2 * m + 1 + 1) / 2 = m + 1 by omega]

/-- Mean of the common half-circle collision probabilities over the uniform
`d`-point phase mesh. Each phase separation contributes `1 - 2·dist`. -/
noncomputable def collisionAverage (d : ℕ) : ℝ :=
  (∑ j ∈ range d, (1 - 2 * ((min j (d - j) : ℕ) : ℝ) / d)) / d

private theorem collisionAverage_eq (d : ℕ) (hd : 0 < d) :
    collisionAverage d = 1 - 2 * ((∑ j ∈ range d, min j (d - j) : ℕ) : ℝ) / (d : ℝ) ^ 2 := by
  have hdR : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  unfold collisionAverage
  rw [sum_sub_distrib, ← sum_div, ← mul_sum, ← Nat.cast_sum]
  simp only [sum_const, card_range, nsmul_eq_mul, mul_one]
  field_simp

/-- The even-order uniform half-circle collision probability is one half. -/
theorem collisionAverage_even (m : ℕ) (hm : 0 < m) : collisionAverage (2 * m) = 1 / 2 := by
  rw [collisionAverage_eq _ (by omega), sum_min_even]
  push_cast
  have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  field_simp
  norm_num

/-- The odd-order mesh adds exactly `1 / (2d²)` to the mean collision. -/
theorem collisionAverage_odd (m : ℕ) :
    collisionAverage (2 * m + 1) = 1 / 2 + 1 / (2 * ((2 * m + 1 : ℕ) : ℝ) ^ 2) := by
  rw [collisionAverage_eq _ (by omega), sum_min_odd]
  push_cast
  field_simp
  ring

/-- The common half-circle collision bound for a cyclic phase group of order
at least two. It is sharp at order three. -/
theorem collisionAverage_le_five_ninths (d : ℕ) (hd : 2 ≤ d) : collisionAverage d ≤ 5 / 9 := by
  have hparity : ∃ m, d = 2 * m ∨ d = 2 * m + 1 := ⟨d / 2, by omega⟩
  obtain ⟨m, he | ho⟩ := hparity
  · rw [he, collisionAverage_even m (by omega)]
    norm_num
  · rw [ho, collisionAverage_odd]
    have hthree : (3 : ℝ) ≤ ((2 * m + 1 : ℕ) : ℝ) := by exact_mod_cast (show 3 ≤ 2 * m + 1 by omega)
    have hden : (18 : ℝ) ≤ 2 * ((2 * m + 1 : ℕ) : ℝ) ^ 2 := by nlinarith
    have hrec := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 18) hden
    linarith

/-- Number of half-circle cuts at which a phase and its rotate by `s` occupy
the same half. A cut is sampled on the cyclic `2d`-cell mesh. -/
def halfCircleCount (d s : ℕ) : ℕ :=
  ((range (2 * d)).filter fun r => r < d ↔ (r + s) % (2 * d) < d).card

private theorem wrap_once (d s r : ℕ) (hs : s < 2 * d) (hr : r < 2 * d) :
    (r + s) % (2 * d) = if r + s < 2 * d then r + s else r + s - 2 * d := by
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

private theorem noncollision_count (d s : ℕ) (hs : s < 2 * d) :
    ((range (2 * d)).filter fun r => ¬ (r < d ↔ (r + s) % (2 * d) < d)).card =
      2 * min s (2 * d - s) := by
  by_cases hsmall : s ≤ d
  · have hset : ((range (2 * d)).filter fun r => ¬ (r < d ↔ (r + s) % (2 * d) < d)) =
        Ico (d - s) d ∪ Ico (2 * d - s) (2 * d) := by
      ext r
      simp only [mem_filter, mem_range, mem_union, mem_Ico]
      by_cases hr : r < 2 * d
      · rw [wrap_once d s r hs hr]
        split <;> omega
      · omega
    have hdisj : Disjoint (Ico (d - s) d) (Ico (2 * d - s) (2 * d)) := by
      refine disjoint_left.mpr fun r hl hr => ?_
      rw [mem_Ico] at hl hr
      omega
    rw [hset, card_union_of_disjoint hdisj, Nat.card_Ico, Nat.card_Ico, min_eq_left (by omega)]
    omega
  · let e := 2 * d - s
    have he : e < d := by dsimp [e]; omega
    have hset : ((range (2 * d)).filter fun r => ¬ (r < d ↔ (r + s) % (2 * d) < d)) =
        range e ∪ Ico d (d + e) := by
      ext r
      simp only [mem_filter, mem_range, mem_union, mem_Ico]
      by_cases hr : r < 2 * d
      · rw [wrap_once d s r hs hr]
        dsimp [e]
        split <;> omega
      · omega
    have hdisj : Disjoint (range e) (Ico d (d + e)) := by
      refine disjoint_left.mpr fun r hl hr => ?_
      rw [mem_range] at hl
      rw [mem_Ico] at hr
      omega
    rw [hset, card_union_of_disjoint hdisj, card_range, Nat.card_Ico, min_eq_right (by omega)]
    change e + (d + e - d) = 2 * e
    omega

/-- The cuts separating the two phases occupy two intervals, each of length
the shorter cyclic distance between the phases. -/
theorem halfCircleCount_eq (d s : ℕ) (hs : s < 2 * d) :
    halfCircleCount d s = 2 * d - 2 * min s (2 * d - s) := by
  have hcount := card_filter_add_card_filter_not (s := range (2 * d))
    (fun r => r < d ↔ (r + s) % (2 * d) < d)
  rw [noncollision_count d s hs, card_range] at hcount
  change halfCircleCount d s + 2 * min s (2 * d - s) = 2 * d at hcount
  omega

/-- The `j`th relative phase among the `d` roots is the shift by `2j` cells.
Its normalized half-circle collision count is the circular-distance formula. -/
theorem halfCircleProbability_eq (d j : ℕ) (hj : j < d) :
    (halfCircleCount d (2 * j) : ℝ) / (2 * (d : ℝ)) =
      1 - 2 * ((min j (d - j) : ℕ) : ℝ) / d := by
  have hmin : min (2 * j) (2 * d - 2 * j) = 2 * min j (d - j) := by
    rcases le_total j (d - j) with h | h
    · rw [min_eq_left h, min_eq_left (by omega)]
    · rw [min_eq_right h, min_eq_right (by omega)]
      omega
  have hbound : 2 * min j (d - j) ≤ d := by
    have h₁ := min_le_left j (d - j)
    have h₂ := min_le_right j (d - j)
    omega
  have hdR : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [halfCircleCount_eq d (2 * j) (by omega), hmin,
    Nat.cast_sub (by omega : 2 * (2 * min j (d - j)) ≤ 2 * d)]
  push_cast
  field_simp

/-- The uniform mean of the actual finite half-circle counts. -/
theorem collisionAverage_eq_grid_sum (d : ℕ) :
    collisionAverage d =
      (∑ j ∈ range d, (halfCircleCount d (2 * j) : ℝ) / (2 * (d : ℝ))) / d := by
  unfold collisionAverage
  congr 1
  exact sum_congr rfl fun j hj => (halfCircleProbability_eq d j (mem_range.mp hj)).symm

/-- The choices of relative phase and cut for which the two phases collide. -/
def gridCollisions (d : ℕ) : Finset (ℕ × ℕ) :=
  ((range d) ×ˢ (range (2 * d))).filter fun jr =>
    jr.2 < d ↔ (jr.2 + 2 * jr.1) % (2 * d) < d

/-- Counting joint collisions is the same as summing the cut count over the
possible relative phases. -/
theorem gridCollisions_card_eq (d : ℕ) :
    (gridCollisions d).card = ∑ j ∈ range d, halfCircleCount d (2 * j) := by
  simp only [gridCollisions, halfCircleCount, card_eq_sum_ones, sum_filter, sum_product]

/-- Uniform sampling of the product grid realizes the stated mean as a single
fraction of choices. -/
theorem collisionAverage_eq_grid_density (d : ℕ) :
    collisionAverage d = (gridCollisions d).card / (((range d) ×ˢ (range (2 * d))).card : ℝ) := by
  rw [collisionAverage_eq_grid_sum, ← sum_div, ← Nat.cast_sum, ← gridCollisions_card_eq,
    card_product, card_range, card_range, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, div_div,
    mul_comm (2 * (d : ℝ)) (d : ℝ)]

/-- The collision count satisfies the budget for a common uniform choice
of both a relative phase and a half-circle cut. -/
theorem gridCollisions_card_le (d : ℕ) (hd : 2 ≤ d) :
    ((gridCollisions d).card : ℝ) ≤
      (5 / 9) * (((range d) ×ˢ (range (2 * d))).card : ℝ) := by
  have hdR : 0 < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hpos : 0 < (((range d) ×ˢ (range (2 * d))).card : ℝ) := by
    simp only [card_product, card_range, Nat.cast_mul, Nat.cast_ofNat]
    positivity
  rw [← div_le_iff₀ hpos, ← collisionAverage_eq_grid_density]
  exact collisionAverage_le_five_ninths d hd

end HalfCircleCollision

namespace TableCollisionBudget

/-- The mass of the witnesses that survive a common choice `b`. -/
def survivingMass {B I : Type*} (W : Finset I) (w : I → ℝ)
    (kept : B → I → Prop) [∀ b i, Decidable (kept b i)] (b : B) : ℝ :=
  ∑ i ∈ W.filter (kept b), w i

/-- Transpose the weighted average so that each witness is charged its own
survival probability. -/
theorem weighted_survivingMass_eq {B I : Type*} (F : Finset B) (W : Finset I)
    (μ : B → ℝ) (w : I → ℝ) (kept : B → I → Prop) [∀ b i, Decidable (kept b i)] :
    (∑ b ∈ F, μ b * survivingMass W w kept b) =
      ∑ i ∈ W, w i * ∑ b ∈ F.filter (fun b => kept b i), μ b := by
  simp only [survivingMass, sum_filter, mul_sum, mul_ite, mul_zero]
  rw [sum_comm]
  simp only [mul_comm (μ _) (w _)]

/-- A single choice of positive probability achieves the common survival budget. -/
theorem exists_positive_choice_le {B I : Type*} (F : Finset B) (W : Finset I)
    (μ : B → ℝ) (w : I → ℝ) (kept : B → I → Prop) [∀ b i, Decidable (kept b i)]
    {ρ : ℝ} (hμ : ∀ b ∈ F, 0 ≤ μ b) (hμsum : (∑ b ∈ F, μ b) = 1)
    (hw : ∀ i ∈ W, 0 ≤ w i)
    (hkeep : ∀ i ∈ W, (∑ b ∈ F.filter (fun b => kept b i), μ b) ≤ ρ) :
    ∃ b ∈ F, 0 < μ b ∧ survivingMass W w kept b ≤ ρ * ∑ i ∈ W, w i := by
  let L := ρ * ∑ i ∈ W, w i
  have havg : (∑ b ∈ F, μ b * survivingMass W w kept b) ≤ L := by
    rw [weighted_survivingMass_eq, show L = (∑ i ∈ W, w i * ρ) by
      simp only [L, sum_mul, mul_comm ρ]]
    exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hkeep i hi) (hw i hi)
  have hconst : (∑ b ∈ F, μ b * L) = L := by rw [← sum_mul, hμsum, one_mul]
  have hpos : ∃ b ∈ F, 0 < μ b := by
    by_contra hn
    have hsum : (∑ b ∈ F, μ b) ≤ 0 := sum_nonpos fun b hb =>
      le_of_not_gt fun h => hn ⟨b, hb, h⟩
    rw [hμsum] at hsum
    exact not_le_of_gt zero_lt_one hsum
  by_contra hn
  have hlt (b : B) (hb : b ∈ F) (hp : 0 < μ b) : L < survivingMass W w kept b :=
    lt_of_not_ge fun h => hn ⟨b, hb, hp, h⟩
  have hterm (b : B) (hb : b ∈ F) : μ b * L ≤ μ b * survivingMass W w kept b := by
    rcases (hμ b hb).eq_or_lt with h | h
    · simp only [← h, zero_mul, le_refl]
    · exact (mul_lt_mul_of_pos_left (hlt b hb h) h).le
  obtain ⟨b, hb, hp⟩ := hpos
  have hstrict := sum_lt_sum hterm ⟨b, hb, mul_lt_mul_of_pos_left (hlt b hb hp) hp⟩
  rw [hconst] at hstrict
  exact (not_lt_of_ge havg) hstrict

/-- For the uniform choice, each witness must survive at most `ρ` times the
number of choices. -/
theorem exists_uniform_choice_le {B I : Type*} (F : Finset B) (W : Finset I)
    (w : I → ℝ) (kept : B → I → Prop) [∀ b i, Decidable (kept b i)]
    {ρ : ℝ} (hF : F.Nonempty) (hw : ∀ i ∈ W, 0 ≤ w i)
    (hkeep : ∀ i ∈ W, ((F.filter (fun b => kept b i)).card : ℝ) ≤ ρ * F.card) :
    ∃ b ∈ F, survivingMass W w kept b ≤ ρ * ∑ i ∈ W, w i := by
  have hn : 0 < (F.card : ℝ) := Nat.cast_pos.mpr hF.card_pos
  have hμ : (∑ _ ∈ F, (1 : ℝ) / F.card) = 1 := by
    simp only [sum_const, nsmul_eq_mul, one_div, mul_inv_cancel₀ hn.ne']
  obtain ⟨b, hb, _, hbound⟩ := exists_positive_choice_le F W (fun _ => 1 / F.card) w kept
    (fun _ _ => div_nonneg zero_le_one hn.le) hμ hw (fun i hi => by
      simp only [sum_const, nsmul_eq_mul, mul_one_div]
      exact (div_le_iff₀ hn).2 (hkeep i hi))
  exact ⟨b, hb, hbound⟩

/-- All rows can be included in the same choice, with dependent witness types. -/
theorem exists_positive_choice_rows_le {B R : Type*} {I : R → Type*}
    (F : Finset B) (rows : Finset R) (W : (r : R) → Finset (I r))
    (μ : B → ℝ) (w : (r : R) → I r → ℝ) (kept : B → (r : R) → I r → Prop)
    [∀ b r i, Decidable (kept b r i)] {ρ : ℝ}
    (hμ : ∀ b ∈ F, 0 ≤ μ b) (hμsum : (∑ b ∈ F, μ b) = 1)
    (hw : ∀ r ∈ rows, ∀ i ∈ W r, 0 ≤ w r i)
    (hkeep : ∀ r ∈ rows, ∀ i ∈ W r, (∑ b ∈ F.filter (fun b => kept b r i), μ b) ≤ ρ) :
    ∃ b ∈ F, 0 < μ b ∧
      (∑ r ∈ rows, ∑ i ∈ (W r).filter (kept b r), w r i) ≤
        ρ * ∑ r ∈ rows, ∑ i ∈ W r, w r i := by
  have h := exists_positive_choice_le F (rows.sigma W) μ (fun j => w j.1 j.2)
    (fun b j => kept b j.1 j.2) hμ hμsum
    (fun j hj => hw j.1 (mem_sigma.mp hj).1 j.2 (mem_sigma.mp hj).2)
    (fun j hj => hkeep j.1 (mem_sigma.mp hj).1 j.2 (mem_sigma.mp hj).2)
  simpa only [survivingMass, sum_filter, sum_sigma] using h

/-- Deleting witnesses or tightening the survival predicate only decreases the
surviving mass, provided the original weights are nonnegative. -/
theorem survivingMass_mono {B I : Type*} {W' W : Finset I} (w : I → ℝ)
    (kept' kept : B → I → Prop) [∀ b i, Decidable (kept' b i)] [∀ b i, Decidable (kept b i)]
    (b : B) (hsub : W' ⊆ W) (hkeep : ∀ i ∈ W', kept' b i → kept b i)
    (hw : ∀ i ∈ W, 0 ≤ w i) :
    survivingMass W' w kept' b ≤ survivingMass W w kept b := by
  apply sum_le_sum_of_subset_of_nonneg
  · intro i hi
    obtain ⟨hiW, hikept⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨hsub hiW, hkeep i hiW hikept⟩
  · intro i hi _
    exact hw i (mem_filter.mp hi).1

end TableCollisionBudget

namespace SignedBucketBound

/-- Signed bucket product with an allowance for each ordered off-diagonal pair. -/
noncomputable def surrogate {ι : Type*} [DecidableEq ι] (S : Finset ι)
    (x y : ι → ℂ) : ℝ :=
  ((∑ i ∈ S, x i) * (∑ j ∈ S, y j)).re + ∑ i ∈ S, ∑ j ∈ S.erase i, ‖x i‖ * ‖y j‖

/-- The gap at any off-diagonal pair is nonnegative. -/
theorem pair_gap_nonneg (z w : ℂ) : 0 ≤ ‖z‖ * ‖w‖ + (z * w).re := by
  have h : -(z * w).re ≤ ‖z‖ * ‖w‖ := by
    simpa only [Complex.neg_re, norm_neg, Complex.norm_mul] using Complex.re_le_norm (-(z * w))
  exact (neg_le_iff_add_nonneg.mp h)

/-- The exact gap sums the real signed product and norm product at each ordered
pair of distinct indices. -/
theorem gap_eq_sum_offDiagonal {ι : Type*} [DecidableEq ι] (S : Finset ι)
    (x y : ι → ℂ) :
    surrogate S x y - (∑ i ∈ S, (x i * y i).re) =
      ∑ i ∈ S, ∑ j ∈ S.erase i, (‖x i‖ * ‖y j‖ + (x i * y j).re) := by
  have hsplit : (∑ i ∈ S, ∑ j ∈ S, (x i * y j).re) =
      ∑ i ∈ S, ((∑ j ∈ S.erase i, (x i * y j).re) + (x i * y i).re) := by
    apply Finset.sum_congr rfl
    intro i hi
    exact (Finset.sum_erase_add S (fun j => (x i * y j).re) hi).symm
  unfold surrogate
  rw [Finset.sum_mul_sum]
  simp_rw [Complex.re_sum]
  rw [hsplit]
  simp only [Finset.sum_add_distrib]
  ring

/-- The surrogate is an upper bound for the true sum of diagonal real products. -/
theorem diagonal_le_surrogate {ι : Type*} [DecidableEq ι] (S : Finset ι)
    (x y : ι → ℂ) : (∑ i ∈ S, (x i * y i).re) ≤ surrogate S x y := by
  rw [← sub_nonneg, gap_eq_sum_offDiagonal]
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => pair_gap_nonneg (x i) (y j)

end SignedBucketBound

/-- A common law can refine heterogeneous rows if the survival probability of each
old pair is bounded by the half-circle grid density for its relative order. -/
theorem exists_shared_cut {B R : Type*} {I : R → Type*}
    (choices : Finset B) (rows : Finset R) (pairs : (r : R) → Finset (I r))
    (μ : B → ℝ) (w : (r : R) → I r → ℝ) (kept : B → (r : R) → I r → Prop)
    [∀ b r i, Decidable (kept b r i)]
    (order : (r : R) → I r → ℕ)
    (hμ : ∀ b ∈ choices, 0 ≤ μ b) (hμsum : (∑ b ∈ choices, μ b) = 1)
    (hw : ∀ r ∈ rows, ∀ i ∈ pairs r, 0 ≤ w r i)
    (horder : ∀ r ∈ rows, ∀ i ∈ pairs r, 2 ≤ order r i)
    (hkeep : ∀ r ∈ rows, ∀ i ∈ pairs r,
      (∑ b ∈ choices.filter (fun b => kept b r i), μ b) ≤
        HalfCircleCollision.collisionAverage (order r i)) :
    ∃ b ∈ choices, 0 < μ b ∧
      (∑ r ∈ rows, ∑ i ∈ (pairs r).filter (kept b r), w r i) ≤
        (5 / 9 : ℝ) * ∑ r ∈ rows, ∑ i ∈ pairs r, w r i := by
  apply TableCollisionBudget.exists_positive_choice_rows_le choices rows pairs μ w kept hμ hμsum hw
  intro r hr i hi
  exact (hkeep r hr i hi).trans
    (HalfCircleCollision.collisionAverage_le_five_ninths _ (horder r hr i hi))

end GoldbachCircleToolkit.SharedHalfCircle
