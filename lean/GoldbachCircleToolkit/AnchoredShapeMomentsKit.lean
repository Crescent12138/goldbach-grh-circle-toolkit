import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
/-! 按最小坐标归一化元组并精确计数平移，或从带误差的矩下界抽取阈值。 Source and attribution: see the module card. -/

namespace GoldbachCircleToolkit.AnchoredShapeMomentsKit
section
/-! Algebraic floor and positive regime for a separated eighth moment. -/

namespace SeparatedMomentFloor

/-- Once the signal exceeds this multiple of the error scale, half of its eighth power survives. -/
noncomputable def cutoff (B : ℝ) : ℝ := max 1 (2 * B)

/-- A sixth-power envelope gives a global eighth-power floor and a positive regime. -/
theorem floor_and_half_of_max_error {P x u B : ℝ}
    (hx : 0 ≤ x) (hu : 0 ≤ u) (hB : 0 ≤ B)
    (herr : |P - x ^ 8| ≤ B * (max x u) ^ 6 * u ^ 2) :
    -(B * (cutoff B) ^ 6) * u ^ 8 ≤ P ∧
      (cutoff B * u ≤ x → x ^ 8 / 2 ≤ P) := by
  have hcut_one : 1 ≤ cutoff B := le_max_left _ _
  have hcut_nonneg : 0 ≤ cutoff B := zero_le_one.trans hcut_one
  have hu_cut : u ≤ cutoff B * u := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hcut_one hu
  have hcut_sq : 2 * B ≤ (cutoff B) ^ 2 := by
    calc
      2 * B ≤ cutoff B := le_max_right _ _
      _ ≤ cutoff B * cutoff B := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hcut_one hcut_nonneg
      _ = (cutoff B) ^ 2 := by rw [pow_two]
  have hlow : x ^ 8 - B * (max x u) ^ 6 * u ^ 2 ≤ P := by
    linarith only [(abs_le.mp herr).1]
  have hhalf (hcut : cutoff B * u ≤ x) : x ^ 8 / 2 ≤ P := by
    have hu_le_x : u ≤ x := hu_cut.trans hcut
    have hbu : 2 * B * u ^ 2 ≤ x ^ 2 := by
      calc
        _ ≤ (cutoff B) ^ 2 * u ^ 2 := mul_le_mul_of_nonneg_right hcut_sq (sq_nonneg u)
        _ = (cutoff B * u) ^ 2 := (mul_pow ..).symm
        _ ≤ _ := pow_le_pow_left₀ (mul_nonneg hcut_nonneg hu) hcut 2
    have hprod := mul_le_mul_of_nonneg_right hbu (pow_nonneg hx 6)
    have hrem : x ^ 8 / 2 ≤ x ^ 8 - B * x ^ 6 * u ^ 2 := by nlinarith only [hprod]
    exact hrem.trans (by simpa only [max_eq_left hu_le_x] using hlow)
  refine ⟨?_, hhalf⟩
  by_cases hcut : cutoff B * u ≤ x
  · have hfloor_nonpos : -(B * (cutoff B) ^ 6) * u ^ 8 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (mul_nonneg hB (pow_nonneg hcut_nonneg 6)))
        (pow_nonneg hu 8)
    exact hfloor_nonpos.trans ((div_nonneg (pow_nonneg hx 8) (by norm_num)).trans (hhalf hcut))
  · have hmax : max x u ≤ cutoff B * u := max_le (le_of_not_ge hcut) hu_cut
    have hp := pow_le_pow_left₀ (hx.trans (le_max_left x u)) hmax 6
    have herr_small : B * (max x u) ^ 6 * u ^ 2 ≤ B * (cutoff B) ^ 6 * u ^ 8 := by
      calc
        _ ≤ B * (cutoff B * u) ^ 6 * u ^ 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp hB) (sq_nonneg u)
        _ = _ := by ring
    nlinarith only [hlow, herr_small, pow_nonneg hx 8]

/-- The seven error monomials all contain two powers of the error scale. -/
theorem sum_monomials_le_max_envelope {x u : ℝ} (hx : 0 ≤ x) (hu : 0 ≤ u) :
    (∑ r ∈ Finset.range 7, x ^ r * u ^ (8 - r)) ≤ 7 * (max x u) ^ 6 * u ^ 2 := by
  calc
    _ ≤ ∑ _ ∈ Finset.range 7, (max x u) ^ 6 * u ^ 2 := by
      refine Finset.sum_le_sum fun r hr => ?_
      have hr₆ : r ≤ 6 := by
        have h := Finset.mem_range.mp hr
        omega
      have hpow_x := pow_le_pow_left₀ hx (le_max_left x u) r
      have hpow_u := pow_le_pow_left₀ hu (le_max_right x u) (6 - r)
      calc
        x ^ r * u ^ (8 - r) = x ^ r * u ^ (6 - r) * u ^ 2 := by
          rw [show 8 - r = (6 - r) + 2 by omega, pow_add, mul_assoc]
        _ ≤ ((max x u) ^ r * (max x u) ^ (6 - r)) * u ^ 2 :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul hpow_x hpow_u (pow_nonneg hu _) (pow_nonneg (hx.trans (le_max_left x u)) _))
            (sq_nonneg u)
        _ = (max x u) ^ 6 * u ^ 2 := by rw [← pow_add, Nat.add_sub_of_le hr₆]
    _ = _ := by simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_ofNat, mul_assoc]

/-- The original seven-term error gives an explicit global floor and a sufficient signal size. -/
theorem floor_and_half {P x u A : ℝ} (hx : 0 ≤ x) (hu : 0 ≤ u) (hA : 0 ≤ A)
    (herr : |P - x ^ 8| ≤ A * ∑ r ∈ Finset.range 7, x ^ r * u ^ (8 - r)) :
    -(7 * A * (cutoff (7 * A)) ^ 6) * u ^ 8 ≤ P ∧
      (cutoff (7 * A) * u ≤ x → x ^ 8 / 2 ≤ P) := by
  have herror : |P - x ^ 8| ≤ (7 * A) * (max x u) ^ 6 * u ^ 2 := by
    calc
      _ ≤ A * ∑ r ∈ Finset.range 7, x ^ r * u ^ (8 - r) := herr
      _ ≤ A * (7 * (max x u) ^ 6 * u ^ 2) :=
        mul_le_mul_of_nonneg_left (sum_monomials_le_max_envelope hx hu) hA
      _ = _ := by ring
  exact floor_and_half_of_max_error hx hu (mul_nonneg (by norm_num) hA) herror

/-- A fixed lower bound on the signal gives uniform positivity below an explicit error scale. -/
theorem half_pow_le_of_small_parameter {P x u A γ : ℝ}
    (hγ : 0 ≤ γ) (hγx : γ ≤ x) (hu : 0 ≤ u) (hA : 0 ≤ A)
    (hsmall : u ≤ γ / cutoff (7 * A))
    (herr : |P - x ^ 8| ≤ A * ∑ r ∈ Finset.range 7, x ^ r * u ^ (8 - r)) :
    γ ^ 8 / 2 ≤ P := by
  have hcut_pos : 0 < cutoff (7 * A) := zero_lt_one.trans_le (le_max_left _ _)
  have hcut : cutoff (7 * A) * u ≤ x := by
    rw [mul_comm]
    exact ((le_div_iff₀ hcut_pos).mp hsmall).trans hγx
  have hhalf := (floor_and_half (hγ.trans hγx) hu hA herr).2 hcut
  exact (div_le_div_of_nonneg_right (pow_le_pow_left₀ hγ hγx 8) (by norm_num)).trans hhalf

end SeparatedMomentFloor
end

section
open scoped BigOperators

namespace LateProgress.AnchoredShape

variable {I : Type*} [Fintype I] {m : ℕ}

private def values (f : I → ℕ) : Finset ℕ := Finset.univ.image f

private theorem mem_values (f : I → ℕ) (i : I) : f i ∈ values f :=
  Finset.mem_image_of_mem _ (Finset.mem_univ _)

variable [Nonempty I]

private theorem values_nonempty (f : I → ℕ) : (values f).Nonempty :=
  Finset.univ_nonempty.image f

/-- The least coordinate of a nonempty finite tuple. -/
def minimum (f : I → ℕ) : ℕ := (values f).min' (values_nonempty f)

/-- The greatest coordinate of a nonempty finite tuple. -/
def maximum (f : I → ℕ) : ℕ := (values f).max' (values_nonempty f)

theorem minimum_le (f : I → ℕ) (i : I) : minimum f ≤ f i :=
  Finset.min'_le _ _ (mem_values f i)

theorem le_minimum (f : I → ℕ) (n : ℕ) (h : ∀ i, n ≤ f i) : n ≤ minimum f := by
  apply Finset.le_min'
  intro x hx
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
  exact h i

theorem le_maximum (f : I → ℕ) (i : I) : f i ≤ maximum f :=
  Finset.le_max' _ _ (mem_values f i)

theorem maximum_le (f : I → ℕ) (n : ℕ) (h : ∀ i, f i ≤ n) : maximum f ≤ n := by
  apply Finset.max'_le
  intro x hx
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
  exact h i

theorem exists_minimum (f : I → ℕ) : ∃ i, f i = minimum f := by
  obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (Finset.min'_mem (values f) (values_nonempty f))
  exact ⟨i, hi⟩

theorem exists_maximum (f : I → ℕ) : ∃ i, f i = maximum f := by
  obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (Finset.max'_mem (values f) (values_nonempty f))
  exact ⟨i, hi⟩

/-- A shape is a tuple in the original box with at least one zero coordinate. -/
abbrev Shape (I : Type*) (m : ℕ) := {s : I → Fin m // ∃ i, (s i).val = 0}

noncomputable instance : Fintype (Shape I m) := by
  classical
  infer_instance

/-- The greatest coordinate of an anchored shape. -/
def span (s : Shape I m) : ℕ := maximum (fun i => (s.val i).val)

theorem minimum_shape (s : Shape I m) : minimum (fun i => (s.val i).val) = 0 := by
  obtain ⟨i, hi⟩ := s.property
  exact Nat.eq_zero_of_le_zero ((minimum_le _ i).trans_eq hi)

/-- The translation parameter of a tuple. -/
def origin (a : I → Fin m) : ℕ := minimum (fun i => (a i).val)

/-- Subtract the minimum from every coordinate, preserving the order of the coordinates. -/
def normalize (a : I → Fin m) : Shape I m := by
  refine ⟨fun i => ⟨(a i).val - origin a, (Nat.sub_le _ _).trans_lt (a i).isLt⟩, ?_⟩
  obtain ⟨i, hi⟩ := exists_minimum (fun i => (a i).val)
  exact ⟨i, Nat.sub_eq_zero_of_le hi.le⟩

theorem translation_bound_iff (s : Shape I m) (d : ℕ) :
    d + span s < m ↔ d < m - span s := by omega

/-- Counting valid translations in the original box gives `m - span s`. -/
theorem card_valid_translations (s : Shape I m) :
    ((Finset.range m).filter (fun d => d + span s < m)).card = m - span s := by
  have h : (Finset.range m).filter (fun d => d + span s < m) =
      Finset.range (m - span s) := by
    ext d
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [h, Finset.card_range]

/-- Reconstruct a tuple by adding an admissible translation to its shape. -/
def reconstruct (s : Shape I m) (d : Fin (m - span s)) : I → Fin m := fun i =>
  ⟨d.val + (s.val i).val, (Nat.add_le_add_left (le_maximum (fun i => (s.val i).val) i) _).trans_lt
    ((translation_bound_iff s d.val).2 d.isLt)⟩

theorem origin_add_span_normalize_lt (a : I → Fin m) : origin a + span (normalize a) < m := by
  obtain ⟨i, hi⟩ := exists_maximum (fun i => ((normalize a).val i).val)
  change (a i).val - origin a = span (normalize a) at hi
  have hmin : origin a ≤ (a i).val := minimum_le _ i
  have hi_lt : (a i).val < m := (a i).isLt
  omega

@[simp] theorem origin_reconstruct (s : Shape I m) (d : Fin (m - span s)) :
    origin (reconstruct s d) = d.val := by
  apply Nat.le_antisymm
  · obtain ⟨i, hi⟩ := s.property
    have h : origin (reconstruct s d) ≤ d.val + (s.val i).val := minimum_le _ i
    simpa [hi] using h
  · apply le_minimum
    intro i
    exact Nat.le_add_right _ _

@[simp] theorem normalize_reconstruct (s : Shape I m) (d : Fin (m - span s)) :
    normalize (reconstruct s d) = s := by
  apply Subtype.ext
  funext i
  apply Fin.ext
  change d.val + (s.val i).val - origin (reconstruct s d) = (s.val i).val
  simp

/-- Tuples in the box correspond bijectively to an anchored shape and its translation. -/
def tupleEquiv (I : Type*) [Fintype I] [Nonempty I] (m : ℕ) :
    (I → Fin m) ≃ Σ s : Shape I m, Fin (m - span s) where
  toFun a := ⟨normalize a, ⟨origin a,
    (translation_bound_iff _ _).1 (origin_add_span_normalize_lt a)⟩⟩
  invFun p := reconstruct p.1 p.2
  left_inv a := by
    funext i
    apply Fin.ext
    change origin a + ((a i).val - origin a) = (a i).val
    have hmin : origin a ≤ (a i).val := minimum_le _ i
    omega
  right_inv := by
    rintro ⟨s, d⟩
    have hs := normalize_reconstruct s d
    refine Sigma.ext hs ?_
    exact (Fin.heq_ext_iff (congrArg (fun s : Shape I m => m - span s) hs)).2
      (origin_reconstruct s d)

open Classical in
/-- Regroup any finite tuple sum, first by shape and then by translation within that shape. -/
theorem sum_tuples_by_shape {A : Type*} [AddCommMonoid A] (f : (I → Fin m) → A) :
    (∑ a, f a) = ∑ s : Shape I m, ∑ d : Fin (m - span s), f (reconstruct s d) := by
  calc
    _ = ∑ p : Σ s : Shape I m, Fin (m - span s), f (reconstruct p.1 p.2) := by
      exact Fintype.sum_equiv (tupleEquiv I m) _ _
        (fun a => congrArg f ((tupleEquiv I m).left_inv a).symm)
    _ = _ := Fintype.sum_sigma _

open Classical in
/-- A translation-invariant weight is counted once for each admissible translation. -/
theorem sum_tuples_of_shape {A : Type*} [AddCommMonoid A] (f : Shape I m → A) :
    (∑ a : I → Fin m, f (normalize a)) = ∑ s : Shape I m, (m - span s) • f s := by
  rw [sum_tuples_by_shape]
  simp

end LateProgress.AnchoredShape
end
end GoldbachCircleToolkit.AnchoredShapeMomentsKit
