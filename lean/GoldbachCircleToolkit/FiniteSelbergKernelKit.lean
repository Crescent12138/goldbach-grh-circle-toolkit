/-
Copyright (c) 2026 Trisolar-ian. Released under Apache 2.0 as described in LICENSE.

Finite Selberg weights for independent Bernoulli events. Each allowed subset contributes
one orthogonal basis function. The all-clear configuration defines the normalization.
Theorems minimum_energy and optimal_kernel give the sharp second moment and an attaining
weight for any finite family of subsets. Independent formalization of the classical
finite Selberg variational argument.
-/
import Mathlib

open scoped BigOperators Classical
namespace GoldbachCircleToolkit.FiniteSelbergKernel
noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The odds of a local sieve event. -/
def odds (p : ℝ) : ℝ := p / (1 - p)
/-- Mass at an outcome. The event occurs at true. -/
def mass (p : ℝ) (b : Bool) : ℝ := if b then p else 1 - p
/-- Centered local function, normalized to minus one when the event occurs. -/
def localBasis (p : ℝ) (b : Bool) : ℝ := if b then -1 else odds p
/-- Product of the local odds over a subset. -/
def term (p : ι → ℝ) (A : Finset ι) : ℝ :=
  ∏ i, if i ∈ A then odds (p i) else 1
/-- Tensor product of centered local functions on the indicated subset. -/
def basis (p : ι → ℝ) (A : Finset ι) (x : ι → Bool) : ℝ :=
  ∏ i, if i ∈ A then localBasis (p i) (x i) else 1
/-- Expectation under the independent product of the local Bernoulli laws. -/
def expect (p : ι → ℝ) (f : (ι → Bool) → ℝ) : ℝ :=
  ∑ x : ι → Bool, (∏ i, mass (p i) (x i)) * f x
/-- Expansion on a finite set of allowed subsets. -/
def series (p : ι → ℝ) (D : Finset (Finset ι)) (c : Finset ι → ℝ) (x : ι → Bool) : ℝ :=
  ∑ A ∈ D, c A * basis p A x

/-- At the configuration where no local event occurs, the basis equals the product of the local odds. -/
theorem basis_zero (p : ι → ℝ) (A : Finset ι) :
    basis p A (fun _ => false) = term p A := by simp [basis, term, localBasis]

private theorem local_pair (p : ℝ) (hp : p < 1) (v w : Bool) :
    (∑ b : Bool, mass p b * (if v then localBasis p b else 1) *
      (if w then localBasis p b else 1)) =
      if v = w then (if v then odds p else 1) else 0 := by
  have hn : 1 - p ≠ 0 := by linarith
  cases v <;> cases w <;> simp [mass,localBasis,odds] <;>
    field_simp <;> ring

/-- Distinct subsets give orthogonal functions under the product law. -/
theorem orthogonal (p : ι → ℝ) (hp : ∀ i, p i < 1) (A B : Finset ι) :
    expect p (fun x => basis p A x * basis p B x) = if A = B then term p A else 0 := by
  classical
  unfold expect basis
  simp_rw [← mul_assoc, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun (i : ι) (b : Bool) => (mass (p i) b * (if i ∈ A then localBasis (p i) b else 1)) * (if i ∈ B then localBasis (p i) b else 1))]
  by_cases same : A = B
  · subst B
    simp only [ite_true]
    apply Finset.prod_congr rfl
    intro i hi
    by_cases ha : i ∈ A
    · simpa [ha] using local_pair (p i) (hp i) true true
    · simpa [ha] using local_pair (p i) (hp i) false false
  · rw [ite_eq_right same]
    have diff : ∃ i, ¬(i ∈ A ↔ i ∈ B) := by
      by_contra! h
      exact same (Finset.ext h)
    obtain ⟨i,hi⟩ := diff
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    by_cases ha : i ∈ A
    · have hb : i ∉ B := fun h => hi (iff_of_true ha h)
      simpa [ha,hb] using local_pair (p i) (hp i) true false
    · have hb : i ∈ B := by by_contra h; exact hi (iff_of_false ha h)
      simpa [ha,hb] using local_pair (p i) (hp i) false true

/-- Diagonal expression for the second moment of an expansion. -/
theorem energy (p : ι → ℝ) (hp : ∀ i, p i < 1)
    (D : Finset (Finset ι)) (c : Finset ι → ℝ) :
    expect p (fun x => (series p D c x) ^ 2) = ∑ A ∈ D, term p A * (c A) ^ 2 := by
  classical
  have cross (A B : Finset ι) :
      (∑ x : ι → Bool, ((∏ i, mass (p i) (x i)) *
          (c A * basis p A x * (c B * basis p B x)))) =
        (c A * c B) * (if A = B then term p A else 0) := by
    rw [← orthogonal p hp A B]
    unfold expect
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x hx
    ring
  unfold series expect
  simp_rw [sq, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro A hA
  rw [Finset.sum_comm]
  simp_rw [cross]
  rw [Finset.sum_eq_single A]
  · simp; ring
  · intro B hB ne
    simp [Ne.symm ne]
  · simp [hA]

/-- Evaluation at the configuration where no event occurs. -/
theorem normalization (p : ι → ℝ) (D : Finset (Finset ι)) (c : Finset ι → ℝ) :
    series p D c (fun _ => false) = ∑ A ∈ D, term p A * c A := by
  simp only [series,basis_zero,mul_comm]

/-- Every normalized expansion has second moment at least the reciprocal sum of the odds products. -/
theorem minimum_energy (p : ι → ℝ) (hp : ∀ i, p i < 1) (hn : ∀ i, 0 ≤ p i)
    (D : Finset (Finset ι)) (c : Finset ι → ℝ) (G : ℝ)
    (hG : G = ∑ A ∈ D, term p A) (pos : 0 < G)
    (normalized : series p D c (fun _ => false) = 1) :
    1 / G ≤ expect p (fun x => (series p D c x) ^ 2) := by
  rw [normalization] at normalized
  rw [energy p hp]
  have positive : 0 ≤ ∑ A ∈ D, term p A * (c A - 1 / G) ^ 2 := by
    apply Finset.sum_nonneg
    intro A hA
    apply mul_nonneg _ (sq_nonneg _)
    apply Finset.prod_nonneg
    intro i hi
    by_cases h : i ∈ A
    · simpa [h,odds] using div_nonneg (hn i) (by linarith [hp i] : 0≤1 - p i)
    · simp [h]
  have eqn : (∑ A ∈ D, term p A * (c A - 1 / G) ^ 2) =
      (∑ A ∈ D, term p A * (c A) ^ 2) - (∑ A ∈ D, term p A * c A)*(2 / G) +
        (∑ A ∈ D, term p A)*(1 / G) ^ 2 := by
    simp only [Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro A hA
    ring
  rw [eqn, normalized, ←hG] at positive
  have unit : G * (1 / G) ^ 2= 1 / G := by field_simp
  rw [unit, one_mul, show 2 / G = 2 * (1 / G) by ring] at positive
  linarith

/-- The constant coefficient choice attains the normalized minimum. -/
theorem optimal_kernel (p : ι → ℝ) (hp : ∀ i, p i < 1)
    (D : Finset (Finset ι)) (G : ℝ) (hG : G = ∑ A ∈ D, term p A) (pos : 0 < G) :
    series p D (fun _ => 1 / G) (fun _ => false) = 1 ∧
    expect p (fun x => (series p D (fun _ => 1 / G) x) ^ 2) = 1 / G := by
  rw [normalization, ←Finset.sum_mul, ←hG, energy p hp, ← Finset.sum_mul, ←hG]
  constructor <;> field_simp

end
end GoldbachCircleToolkit.FiniteSelbergKernel
