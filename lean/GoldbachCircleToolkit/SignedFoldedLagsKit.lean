import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Group.Indicator
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Group.Fin.Basic
/-! 倍增折叠保留有符号滞后及重复深度，再对有限行和分块误差求界。 Source and attribution: see the module card. -/

namespace GoldbachCircleToolkit.SignedFoldedLagsKit
section
/-! Exact signed lag extraction from finite dyadic transfer averages. An indexed
finite family can represent a list with repeats by taking its positions as indices. -/

open scoped BigOperators
open Finset MeasureTheory

namespace FoldedLags

variable {I J D : Type*}

noncomputable section

def e (x : ℝ) : ℂ := Complex.exp ((2 * Real.pi * x : ℝ) * Complex.I)

def mode (h : ℤ) (x : ℝ) : ℂ := e ((h : ℝ) * x)

def polynomial (terms : Finset I) (freq : I → ℤ) (a : I → ℂ) (x : ℝ) : ℂ :=
  ∑ i ∈ terms, a i * mode (freq i) x

/-- Add the weights of all positions carrying the specified signed frequency. -/
def coefficient (terms : Finset I) (freq : I → ℤ) (a : I → ℂ) (h : ℤ) : ℂ :=
  ∑ i ∈ terms with freq i = h, a i

/-- Average over the `q` backward branches of multiplication by `q` on the circle. -/
def foldAt (q : ℕ) (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  (q : ℂ)⁻¹ * ∑ j ∈ Finset.range q, f ((x + (j : ℝ)) / q)

def averageFolds (depths : Finset D) (v : D → ℕ) (w : D → ℂ)
    (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  ∑ d ∈ depths, w d * foldAt (2 ^ v d) f x

private theorem e_add (x y : ℝ) : e (x + y) = e x * e y := by
  unfold e
  rw [← Complex.exp_add]
  push_cast
  congr 1
  ring

private theorem mode_add_frequency (h k : ℤ) (x : ℝ) :
    mode h x * mode k x = mode (h + k) x := by
  unfold mode
  rw [← e_add]
  congr 1
  push_cast
  ring

@[fun_prop] private theorem continuous_mode (h : ℤ) : Continuous (mode h) := by
  unfold mode e
  fun_prop

@[fun_prop] private theorem continuous_polynomial (terms : Finset I) (freq : I → ℤ) (a : I → ℂ) :
    Continuous (polynomial terms freq a) := by
  unfold polynomial
  fun_prop

@[fun_prop] private theorem continuous_foldAt (q : ℕ) (f : ℝ → ℂ) (hf : Continuous f) :
    Continuous (foldAt q f) := by
  unfold foldAt
  fun_prop

/-- Whole-circle orthogonality for an integer mode, including frequency zero. -/
theorem integral_mode (h : ℤ) : (∫ x in (0 : ℝ)..1, mode h x) = if h = 0 then 1 else 0 := by
  by_cases hh : h = 0
  · subst h
    simp [mode, e]
  · have hc : (h : ℂ) * (2 * Real.pi * Complex.I) ≠ 0 :=
      mul_ne_zero (by exact_mod_cast hh)
        (mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero)
    have heq (x : ℝ) : mode h x =
        Complex.exp (((h : ℂ) * (2 * Real.pi * Complex.I)) * x) := by
      unfold mode e
      push_cast
      congr 1
      ring
    simp_rw [heq]
    rw [integral_exp_mul_complex hc]
    simp [hh, Complex.exp_int_mul_two_pi_mul_I]

private theorem sum_stdAddChar_range (q : ℕ) [NeZero q] (k : ZMod q) :
    (∑ j ∈ Finset.range q, ZMod.stdAddChar ((j : ZMod q) * k)) =
      if k = 0 then (q : ℂ) else 0 := by
  classical
  rw [← Fin.sum_univ_eq_sum_range]
  calc
    _ = ∑ j : ZMod q, ZMod.stdAddChar (j * k) := by
      apply Fintype.sum_equiv (ZMod.finEquiv q).toEquiv
      intro j
      congr 2
      apply ZMod.val_injective
      rw [ZMod.val_natCast_of_lt j.isLt]
      cases q with
      | zero => exact (NeZero.ne 0 rfl).elim
      | succ q => rfl
    _ = _ := by
      rw [AddChar.sum_mulShift k (ZMod.isPrimitive_stdAddChar q), ZMod.card]
      split_ifs <;> simp

/-- A frequency survives `foldAt q` exactly when divisible by `q`. -/
theorem foldAt_mode (q : ℕ) [NeZero q] (h : ℤ) (x : ℝ) :
    foldAt q (mode h) x = if (q : ℤ) ∣ h then e ((h : ℝ) * x / q) else 0 := by
  classical
  have hphase (j : ℕ) : mode h ((x + (j : ℝ)) / q) =
      e ((h : ℝ) * x / q) * ZMod.stdAddChar ((j : ZMod q) * (h : ZMod q)) := by
    have hx : (h : ℝ) * ((x + (j : ℝ)) / q) =
        (h : ℝ) * x / q + (h : ℝ) * (j : ℝ) / q := by ring
    unfold mode
    rw [hx, e_add, ← Int.cast_natCast (R := ZMod q) j, ← Int.cast_mul, ZMod.stdAddChar_coe]
    congr 1
    unfold e
    push_cast
    congr 1
    ring
  unfold foldAt
  simp_rw [hphase]
  rw [← Finset.mul_sum, sum_stdAddChar_range]
  simp only [ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hq : (q : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne q
  split_ifs
  · rw [mul_comm (e _) (q : ℂ), ← mul_assoc, inv_mul_cancel₀ hq, one_mul]
  · simp

/-- The negative test mode selects the signed unaliased lag `q*k`. -/
theorem integral_foldAt_mode_mul_test (q : ℕ) [NeZero q] (h k : ℤ) :
    (∫ x in (0 : ℝ)..1, foldAt q (mode h) x * mode (-k) x) =
      if h = (q : ℤ) * k then 1 else 0 := by
  classical
  by_cases hd : (q : ℤ) ∣ h
  · obtain ⟨u, rfl⟩ := hd
    have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne q
    have hqI : (q : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne q
    have hfold (x : ℝ) : foldAt q (mode ((q : ℤ) * u)) x = mode u x := by
      rw [foldAt_mode, ite_eq_left (dvd_mul_right (q : ℤ) u)]
      unfold mode
      congr 1
      push_cast
      field_simp [hqR]
    simp_rw [hfold, mode_add_frequency]
    rw [integral_mode]
    simp only [mul_right_inj' hqI, add_neg_eq_zero]
  · have hneq : h ≠ (q : ℤ) * k := fun he => hd ⟨k, he⟩
    simp [foldAt_mode, hd, hneq]

private theorem foldAt_polynomial (q : ℕ) (terms : Finset I) (freq : I → ℤ)
    (a : I → ℂ) (x : ℝ) :
    foldAt q (polynomial terms freq a) x =
      ∑ i ∈ terms, a i * foldAt q (mode (freq i)) x := by
  simp only [foldAt, polynomial, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem integral_foldAt_polynomial_mul_mode (q : ℕ) [NeZero q]
    (terms : Finset I) (freq : I → ℤ) (a : I → ℂ) (k : ℤ) :
    (∫ x in (0 : ℝ)..1, foldAt q (polynomial terms freq a) x * mode (-k) x) =
      coefficient terms freq a ((q : ℤ) * k) := by
  classical
  simp_rw [foldAt_polynomial, Finset.sum_mul]
  rw [intervalIntegral.integral_finsetSum]
  · unfold coefficient
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    simp_rw [mul_assoc, intervalIntegral.integral_const_mul, integral_foldAt_mode_mul_test]
    split_ifs <;> simp
  · intro i _
    apply Continuous.intervalIntegrable
    fun_prop

/-- Testing a transferred polynomial with a fixed polynomial sums the signed
physical lags at that depth, with their original complex weights. -/
theorem integral_foldAt_polynomial_mul_test (q : ℕ) [NeZero q]
    (terms : Finset I) (freq : I → ℤ) (a : I → ℂ)
    (tests : Finset J) (lag : J → ℤ) (b : J → ℂ) :
    (∫ x in (0 : ℝ)..1, foldAt q (polynomial terms freq a) x *
      polynomial tests (fun j => -lag j) b x) =
        ∑ j ∈ tests, b j * coefficient terms freq a ((q : ℤ) * lag j) := by
  unfold polynomial at ⊢
  simp_rw [Finset.mul_sum, mul_left_comm (foldAt q _ _) (b _)]
  rw [intervalIntegral.integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro j _
    rw [intervalIntegral.integral_const_mul]
    exact congrArg (fun w => b j * w)
      (integral_foldAt_polynomial_mul_mode q terms freq a (lag j))
  · intro j _
    apply Continuous.intervalIntegrable
    fun_prop

/-- First average over backward branches at each chosen depth and over the depth
family, then test. The answer is the weighted average of the original signed
coefficients at the physical lags `2^v * k`. -/
theorem integral_averageFolds_mul_test
    (depths : Finset D) (v : D → ℕ) (w : D → ℂ)
    (terms : Finset I) (freq : I → ℤ) (a : I → ℂ)
    (tests : Finset J) (lag : J → ℤ) (b : J → ℂ) :
    (∫ x in (0 : ℝ)..1, averageFolds depths v w (polynomial terms freq a) x *
      polynomial tests (fun j => -lag j) b x) =
        ∑ d ∈ depths, w d * ∑ j ∈ tests,
          b j * coefficient terms freq a ((2 : ℤ) ^ v d * lag j) := by
  unfold averageFolds
  simp_rw [Finset.sum_mul, mul_assoc]
  rw [intervalIntegral.integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro d _
    rw [intervalIntegral.integral_const_mul]
    have h := integral_foldAt_polynomial_mul_test (2 ^ v d) terms freq a tests lag b
    push_cast at h
    rw [h]
  · intro d _
    apply Continuous.intervalIntegrable
    fun_prop

/-- The uniform average over a list of depths counts a repeated depth each time
it occurs in the list. The empty list gives zero on both sides. -/
theorem integral_uniformDepthList_mul_test (depths : List ℕ)
    (terms : Finset I) (freq : I → ℤ) (a : I → ℂ)
    (tests : Finset J) (lag : J → ℤ) (b : J → ℂ) :
    (∫ x in (0 : ℝ)..1, averageFolds (Finset.univ : Finset (Fin depths.length))
      depths.get (fun _ => (depths.length : ℂ)⁻¹) (polynomial terms freq a) x *
      polynomial tests (fun j => -lag j) b x) =
        (depths.length : ℂ)⁻¹ * ∑ d : Fin depths.length, ∑ j ∈ tests,
          b j * coefficient terms freq a ((2 : ℤ) ^ depths.get d * lag j) := by
  rw [integral_averageFolds_mul_test, Finset.mul_sum]

end

end FoldedLags
end

section
/-! Weighted block triggers, square aggregation, and pointwise event allocation. -/

namespace FrequencyBlocks

/-- Bound the mean by charging the upper cap only on the blocks above the threshold. -/
theorem weighted_sum_le_threshold_add_mul_filter {ι : Type*} (s : Finset ι) (w u : ι → ℝ)
    (threshold cap : ℝ) (hw : ∀ i ∈ s, 0 ≤ w i) (hu : ∀ i ∈ s, u i ≤ cap) :
    (∑ i ∈ s, w i * u i) ≤
      (∑ i ∈ s, w i) * threshold + (∑ i ∈ s.filter (fun i => threshold < u i), w i) *
        (cap - threshold) := by
  classical
  calc
    _ ≤ ∑ i ∈ s, (w i * threshold + if threshold < u i then w i * (cap - threshold) else 0) := by
      apply Finset.sum_le_sum
      intro i hi
      by_cases ht : threshold < u i
      · have hcap := mul_le_mul_of_nonneg_left (hu i hi) (hw i hi)
        rw [ite_eq_left ht]
        linarith
      · simpa only [ite_eq_right ht, add_zero] using
          (mul_le_mul_of_nonneg_left (le_of_not_gt ht) (hw i hi))
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_mul, Finset.sum_mul, Finset.sum_filter]

/-- Mean above forty percent forces more than a seventh of weight above thirty percent. -/
theorem one_seventh_lt_trigger_weight {ι : Type*} (s : Finset ι) (w u : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hmass : (∑ i ∈ s, w i) = 1)
    (hu : ∀ i ∈ s, u i ≤ 1) (havg : 2 / 5 < ∑ i ∈ s, w i * u i) :
    1 / 7 < ∑ i ∈ s.filter (fun i => 3 / 10 < u i), w i := by
  have hbound := weighted_sum_le_threshold_add_mul_filter s w u (3 / 10) 1 hw hu
  rw [hmass, one_mul] at hbound
  linarith

/-- Nonnegative normalized block weights allow square aggregation by weighted variance. -/
theorem sq_weighted_sum_le_weighted_sum_sq {ι : Type*} (s : Finset ι) (w u : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hmass : (∑ i ∈ s, w i) = 1) :
    (∑ i ∈ s, w i * u i) ^ 2 ≤ ∑ i ∈ s, w i * (u i) ^ 2 := by
  let mean := ∑ i ∈ s, w i * u i
  have hvariance : 0 ≤ ∑ i ∈ s, w i * (u i - mean) ^ 2 :=
    Finset.sum_nonneg fun i hi => mul_nonneg (hw i hi) (sq_nonneg _)
  have hexpand :
      (∑ i ∈ s, w i * (u i - mean) ^ 2) = (∑ i ∈ s, w i * (u i) ^ 2) - mean ^ 2 := by
    calc
      _ = ∑ i ∈ s, (w i * (u i) ^ 2 - (2 * mean) * (w i * u i) + mean ^ 2 * w i) :=
        Finset.sum_congr rfl fun i _ => by ring
      _ = _ := by
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hmass, mul_one]
        change (∑ i ∈ s, w i * (u i) ^ 2) - (2 * mean) * mean + mean ^ 2 = _
        ring
  rw [hexpand] at hvariance
  exact sub_nonneg.mp hvariance

/-- A large block mean forces large average squared magnitude. -/
theorem four_twentyfifths_lt_weighted_sum_sq {ι : Type*} (s : Finset ι) (w u : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hmass : (∑ i ∈ s, w i) = 1)
    (havg : 2 / 5 < ∑ i ∈ s, w i * u i) :
    4 / 25 < ∑ i ∈ s, w i * (u i) ^ 2 := by
  have hs := sq_weighted_sum_le_weighted_sum_sq s w u hw hmass
  nlinarith [sq_nonneg ((∑ i ∈ s, w i * u i) - 2 / 5)]

/-- A common event can be charged to the block events using the same normalized weights. -/
theorem event_indicator_le_block_indicators {ι α : Type*} (s : Finset ι) (w : ι → ℝ)
    (u : ι → α → ℝ) (E : Set α) (hw : ∀ i ∈ s, 0 ≤ w i)
    (hmass : (∑ i ∈ s, w i) = 1) (hu : ∀ a ∈ E, ∀ i ∈ s, u i a ≤ 1)
    (havg : ∀ a ∈ E, 2 / 5 < ∑ i ∈ s, w i * u i a) (a : α) :
    E.indicator (fun _ => (1 : ℝ)) a ≤
      7 * ∑ i ∈ s, w i * ({b | 3 / 10 < u i b} : Set α).indicator (fun _ => 1) a := by
  classical
  have hsum :
      (∑ i ∈ s, w i * ({b | 3 / 10 < u i b} : Set α).indicator (fun _ => 1) a) =
        ∑ i ∈ s.filter (fun i => 3 / 10 < u i a), w i := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : 3 / 10 < u i a
    · have hi' : a ∈ ({b | 3 / 10 < u i b} : Set α) := hi
      rw [Set.indicator_of_mem hi', ite_eq_left hi, mul_one]
    · have hi' : a ∉ ({b | 3 / 10 < u i b} : Set α) := hi
      rw [Set.indicator_of_notMem hi', ite_eq_right hi, mul_zero]
  rw [hsum]
  by_cases ha : a ∈ E
  · rw [Set.indicator_of_mem ha]
    have hhit := one_seventh_lt_trigger_weight s w (fun i => u i a) hw hmass (hu a ha) (havg a ha)
    linarith
  · rw [Set.indicator_of_notMem ha]
    exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun i hi => hw i (Finset.mem_filter.mp hi).1)

end FrequencyBlocks
end

section
open scoped BigOperators

namespace LateProgress.SparseRows

variable {K Q V R : Type*}

/-- Triangle inequality and Cauchy–Schwarz within a single row. -/
theorem sq_norm_sum_le_card_mul_sum_sq_norm [SeminormedAddCommGroup V]
    (s : Finset Q) (z : Q → V) :
    ‖∑ q ∈ s, z q‖ ^ 2 ≤ (s.card : ℝ) * ∑ q ∈ s, ‖z q‖ ^ 2 := by
  calc
    ‖∑ q ∈ s, z q‖ ^ 2 ≤ (∑ q ∈ s, ‖z q‖) ^ 2 :=
      (sq_le_sq₀ (norm_nonneg _) (Finset.sum_nonneg fun _ _ => norm_nonneg _)).2
        (norm_sum_le s z)
    _ ≤ (s.card : ℝ) * ∑ q ∈ s, ‖z q‖ ^ 2 := by
      simpa using Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) (fun q => ‖z q‖)

/-- If each row has at most `B` selected columns, its sum costs `B` times the selected energy. -/
theorem sum_sq_norm_sum_le_selected [SeminormedAddCommGroup V]
    (rows : Finset K) (selected : K → Finset Q) (z : K → Q → V) (B : ℕ)
    (hcard : ∀ k ∈ rows, (selected k).card ≤ B) :
    (∑ k ∈ rows, ‖∑ q ∈ selected k, z k q‖ ^ 2) ≤
      (B : ℝ) * ∑ k ∈ rows, ∑ q ∈ selected k, ‖z k q‖ ^ 2 := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun k hk => (sq_norm_sum_le_card_mul_sum_sq_norm (selected k) (z k)).trans ?_
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hcard k hk))
    (Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- Allow an arbitrary containing column set and return its energy in column-first order. -/
theorem sum_sq_norm_sum_le_full [SeminormedAddCommGroup V]
    (rows : Finset K) (cols : Finset Q) (selected : K → Finset Q) (z : K → Q → V)
    (B : ℕ) (hcard : ∀ k ∈ rows, (selected k).card ≤ B)
    (hsub : ∀ k ∈ rows, selected k ⊆ cols) :
    (∑ k ∈ rows, ‖∑ q ∈ selected k, z k q‖ ^ 2) ≤
      (B : ℝ) * ∑ q ∈ cols, ∑ k ∈ rows, ‖z k q‖ ^ 2 := by
  calc
    _ ≤ (B : ℝ) * ∑ k ∈ rows, ∑ q ∈ selected k, ‖z k q‖ ^ 2 :=
      sum_sq_norm_sum_le_selected rows selected z B hcard
    _ ≤ (B : ℝ) * ∑ k ∈ rows, ∑ q ∈ cols, ‖z k q‖ ^ 2 := by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg B)
      exact Finset.sum_le_sum fun k hk =>
        Finset.sum_le_sum_of_subset_of_nonneg (hsub k hk) (fun _ _ _ => sq_nonneg _)
    _ = _ := by rw [Finset.sum_comm (s := rows) (t := cols)]

/-- The full finite-grid form, in column-first order. -/
theorem sum_sq_norm_sum_le_univ [Fintype K] [Fintype Q] [SeminormedAddCommGroup V]
    (selected : K → Finset Q) (z : K → Q → V) (B : ℕ)
    (hcard : ∀ k, (selected k).card ≤ B) :
    (∑ k : K, ‖∑ q ∈ selected k, z k q‖ ^ 2) ≤
      (B : ℝ) * ∑ q : Q, ∑ k : K, ‖z k q‖ ^ 2 :=
  sum_sq_norm_sum_le_full Finset.univ Finset.univ selected z B (fun k _ => hcard k)
    (fun k _ => Finset.subset_univ (selected k))

/-- Multipliers bounded by `C` on the selected entries cost at most `C²` in energy. -/
theorem sum_sq_norm_sum_mul_le_selected [SeminormedRing R]
    (rows : Finset K) (selected : K → Finset Q) (w z : K → Q → R) (B : ℕ) (C : ℝ)
    (hcard : ∀ k ∈ rows, (selected k).card ≤ B) (hC : 0 ≤ C)
    (hw : ∀ k ∈ rows, ∀ q ∈ selected k, ‖w k q‖ ≤ C) :
    (∑ k ∈ rows, ‖∑ q ∈ selected k, w k q * z k q‖ ^ 2) ≤
      (B : ℝ) * C ^ 2 * ∑ k ∈ rows, ∑ q ∈ selected k, ‖z k q‖ ^ 2 := by
  calc
    _ ≤ (B : ℝ) * ∑ k ∈ rows, ∑ q ∈ selected k, ‖w k q * z k q‖ ^ 2 :=
      sum_sq_norm_sum_le_selected rows selected (fun k q => w k q * z k q) B hcard
    _ ≤ (B : ℝ) * ∑ k ∈ rows, ∑ q ∈ selected k, C ^ 2 * ‖z k q‖ ^ 2 := by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg B)
      refine Finset.sum_le_sum fun k hk => Finset.sum_le_sum fun q hq => ?_
      rw [← mul_pow]
      exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _))).2
        ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (hw k hk q hq) (norm_nonneg _)))
    _ = _ := by simp_rw [← Finset.mul_sum, mul_assoc]

end LateProgress.SparseRows
end

section
open scoped BigOperators

namespace TriangleSmoothing

variable {G : Type*} [Fintype G] [AddGroup G]

/-- The square of a finite sum of right translates expands into the full correlation of each
ordered pair of shifts. In a noncommutative additive group the relative shift is `-u + v`. -/
theorem sum_sq_eq_correlations_left_difference (shifts : Finset G) (g : G → ℝ) :
    (∑ x : G, (∑ u ∈ shifts, g (x + u)) ^ 2) =
      ∑ u ∈ shifts, ∑ v ∈ shifts, ∑ x : G, g x * g (x + (-u + v)) := by
  have translate (u v : G) :
      (∑ x : G, g (x + u) * g (x + v)) = ∑ x : G, g x * g (x + (-u + v)) := by
    apply Fintype.sum_equiv (Equiv.addRight u)
    intro x
    change g (x + u) * g (x + v) = g (x + u) * g ((x + u) + (-u + v))
    rw [add_assoc x u, ← add_assoc u (-u) v, add_neg_cancel, zero_add]
  calc
    _ = ∑ x : G, ∑ u ∈ shifts, ∑ v ∈ shifts, g (x + u) * g (x + v) := by
      simp_rw [pow_two, Finset.sum_mul_sum]
    _ = ∑ u ∈ shifts, ∑ v ∈ shifts, ∑ x : G, g (x + u) * g (x + v) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro u hu
      rw [Finset.sum_comm]
    _ = _ := by simp_rw [translate]

/-- Jensen, followed by translation invariance of the full group sum, bounds the unnormalized
square sum. The empty shift set is included. -/
theorem sum_sq_le_card_sq_mul_sum_sq (shifts : Finset G) (g : G → ℝ) :
    (∑ x : G, (∑ u ∈ shifts, g (x + u)) ^ 2) ≤
      (shifts.card : ℝ) ^ 2 * ∑ x : G, g x ^ 2 := by
  have translate (u : G) : (∑ x : G, g (x + u) ^ 2) = ∑ x : G, g x ^ 2 :=
    Fintype.sum_equiv (Equiv.addRight u) _ _ (fun _ => rfl)
  calc
    _ ≤ ∑ x : G, (shifts.card : ℝ) * ∑ u ∈ shifts, g (x + u) ^ 2 :=
      Finset.sum_le_sum fun x _ => sq_sum_le_card_mul_sum_sq
    _ = (shifts.card : ℝ) * ∑ u ∈ shifts, ∑ x : G, g (x + u) ^ 2 := by
      rw [← Finset.mul_sum, Finset.sum_comm]
    _ = _ := by
      simp_rw [translate]
      simp [nsmul_eq_mul, pow_two, mul_assoc]

/-- On a finite abelian group the relative shift in the correlation is `v - u`. -/
theorem sum_sq_eq_correlations {A : Type*} [Fintype A] [AddCommGroup A]
    (shifts : Finset A) (g : A → ℝ) :
    (∑ x : A, (∑ u ∈ shifts, g (x + u)) ^ 2) =
      ∑ u ∈ shifts, ∑ v ∈ shifts, ∑ x : A, g x * g (x + (v - u)) := by
  simpa [sub_eq_add_neg, add_comm] using sum_sq_eq_correlations_left_difference shifts g

end TriangleSmoothing
end

section
open scoped BigOperators

namespace LateProgress.SignedLagBudget

variable {V K : Type*}

/-- Charge discarded entries by absolute value, and sum retained entries with their signs at
each lag before applying Cauchy–Schwarz. The depth indices can label repeated samples, and `w`
can contain averaging weights. -/
theorem abs_weighted_lag_sum_le_discarded_add_retained
    (depths : Finset V) (lags : Finset K) (w : V → ℝ) (c : K → ℝ)
    (e : V → K → ℝ) (keep : V → K → Bool) :
    |∑ k ∈ lags, c k * ∑ v ∈ depths, w v * e v k| ≤
      (∑ v ∈ depths, ∑ k ∈ lags, if keep v k then 0 else |c k * (w v * e v k)|) +
        Real.sqrt (∑ k ∈ lags, (c k) ^ 2) *
          Real.sqrt (∑ k ∈ lags, (∑ v ∈ depths, if keep v k then w v * e v k else 0) ^ 2) := by
  let retained (k : K) := ∑ v ∈ depths, if keep v k then w v * e v k else 0
  let discarded (k : K) := ∑ v ∈ depths, if keep v k then 0 else w v * e v k
  have split (k : K) : (∑ v ∈ depths, w v * e v k) = discarded k + retained k := by
    dsimp only [discarded, retained]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun v _ => by cases keep v k <;> simp)
  have split_total :
      (∑ k ∈ lags, c k * ∑ v ∈ depths, w v * e v k) =
        (∑ k ∈ lags, c k * discarded k) + ∑ k ∈ lags, c k * retained k := by
    simp_rw [split, mul_add, Finset.sum_add_distrib]
  have h_discarded : |∑ k ∈ lags, c k * discarded k| ≤
      ∑ v ∈ depths, ∑ k ∈ lags, if keep v k then 0 else |c k * (w v * e v k)| := by
    simp_rw [discarded, Finset.mul_sum]
    rw [Finset.sum_comm (s := lags) (t := depths)]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    refine Finset.sum_le_sum fun v _ => (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
    exact Finset.sum_congr rfl (fun k _ => by cases keep v k <;> simp)
  have h_retained : |∑ k ∈ lags, c k * retained k| ≤
      Real.sqrt (∑ k ∈ lags, (c k) ^ 2) * Real.sqrt (∑ k ∈ lags, (retained k) ^ 2) := by
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    simpa only [abs_mul, sq_abs] using
      Real.sum_mul_le_sqrt_mul_sqrt lags (fun k => |c k|) (fun k => |retained k|)
  rw [split_total]
  exact (abs_add_le _ _).trans (add_le_add h_discarded h_retained)

end LateProgress.SignedLagBudget
end
end GoldbachCircleToolkit.SignedFoldedLagsKit
