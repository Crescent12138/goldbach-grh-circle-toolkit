import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Perturbations of finite weights preserving the total in each class. -/

open scoped BigOperators
open Finset

namespace GoldbachCircleToolkit.ClassMassPerturbations

/-- Clipping a real coefficient to the symmetric interval of radius `B`. -/
def clip (B z : ℝ) : ℝ := max (-B) (min B z)

theorem clip_mem {B z : ℝ} (hB : 0 ≤ B) : clip B z ∈ Set.Icc (-B) B :=
  ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

/-- Weighted average of the clipped coefficients on one finite class. -/
noncomputable def clippedMean {ι : Type*} (s : Finset ι) (w z : ι → ℝ) (B : ℝ) : ℝ :=
  (∑ i ∈ s, w i * clip B (z i)) / (∑ i ∈ s, w i)

/-- Centering after clipping gives zero weighted mass in the class. -/
theorem sum_centeredClip_eq_zero {ι : Type*} (s : Finset ι) (w z : ι → ℝ)
    (B : ℝ) (hW : 0 < ∑ i ∈ s, w i) :
    (∑ i ∈ s, w i * (clip B (z i) - clippedMean s w z B)) = 0 := by
  simp only [mul_sub, sum_sub_distrib, ← sum_mul, clippedMean]
  rw [mul_div_cancel₀ _ hW.ne']
  exact sub_self _

/-- Clipping and centering incurs at most twice the clipping radius. -/
theorem abs_centeredClip_le {ι : Type*} (s : Finset ι) (w z : ι → ℝ)
    {B : ℝ} (hB : 0 ≤ B) (hw : ∀ i ∈ s, 0 ≤ w i)
    (hW : 0 < ∑ i ∈ s, w i) (i : ι) :
    |clip B (z i) - clippedMean s w z B| ≤ 2 * B := by
  have hlo : -B ≤ clippedMean s w z B := by
    apply (le_div_iff₀ hW).2
    rw [mul_sum]
    exact sum_le_sum fun j hj => by
      simpa only [mul_comm (-B)] using
        mul_le_mul_of_nonneg_left (clip_mem (z := z j) hB).1 (hw j hj)
  have hhi : clippedMean s w z B ≤ B := by
    apply (div_le_iff₀ hW).2
    rw [mul_sum]
    exact sum_le_sum fun j hj => by
      simpa only [mul_comm B] using
        mul_le_mul_of_nonneg_left (clip_mem (z := z j) hB).2 (hw j hj)
  rcases clip_mem (z := z i) hB with ⟨hil, hiu⟩
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- If a response distinguishes two positions of one class, the class totals and positive
support allow arbitrarily small perturbations in either direction of that response.
The same perturbation formula works for every real or complex test. -/
theorem exists_exchange {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    (s : Finset ι) (cls : ι → κ) (w : ι → ℝ) {i j : ι}
    (hi : i ∈ s) (hj : j ∈ s) (hij : i ≠ j) (hcls : cls i = cls j)
    (hw : ∀ k ∈ s, 0 < w k) {ε : ℝ} (hε : 0 < ε)
    (hsmall : ε < w i ∧ ε < w j) :
    ∃ a : ι → ℝ,
      (∀ k ∈ s, 0 < a k) ∧ (∀ k, |a k - w k| ≤ ε) ∧
      (∀ c, (∑ k ∈ s.filter (fun k => cls k = c), a k) =
        ∑ k ∈ s.filter (fun k => cls k = c), w k) ∧
      (∀ z : ι → ℂ, (∑ k ∈ s, (a k : ℂ) * z k) =
        (∑ k ∈ s, (w k : ℂ) * z k) + (ε : ℂ) * (z i - z j)) := by
  let a : ι → ℝ := fun k => w k + (if k = i then ε else 0) - (if k = j then ε else 0)
  refine ⟨a, ?_, ?_, ?_, ?_⟩
  · intro k hk
    have hkpos := hw k hk
    by_cases hki : k = i
    · subst k
      simp [a, hij]
      linarith
    · by_cases hkj : k = j
      · subst k
        simp [a, hki, sub_pos.mpr hsmall.2]
      · simpa [a, hki, hkj] using hkpos
  · intro k
    by_cases hki : k = i
    · subst k
      rw [show a i - w i = ε by simp [a, hij]]
      rw [abs_of_pos hε]
    · by_cases hkj : k = j
      · subst k
        rw [show a j - w j = -ε by simp [a, hki], abs_neg, abs_of_pos hε]
      · simp [a, hki, hkj, hε.le]
  · intro c
    have heq : i ∈ s.filter (fun k => cls k = c) ↔
        j ∈ s.filter (fun k => cls k = c) := by simp [hi, hj, hcls]
    simp only [a, sum_sub_distrib, sum_add_distrib, sum_ite_eq', heq]
    ring
  · intro z
    have hterm (k : ι) :
        (a k : ℂ) * z k = (w k : ℂ) * z k +
          (if k = i then (ε : ℂ) * z k else 0) -
          (if k = j then (ε : ℂ) * z k else 0) := by
      by_cases hki : k = i <;> by_cases hkj : k = j <;>
        simp [a, hki, hkj, hij, Ne.symm hij, Complex.ofReal_add, Complex.ofReal_sub] <;> ring
    simp only [hterm, sum_sub_distrib, sum_add_distrib, sum_ite_eq', hi, hj, ite_true]
    ring

end GoldbachCircleToolkit.ClassMassPerturbations
