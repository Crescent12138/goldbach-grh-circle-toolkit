
import Mathlib

/-!
# A finite mixed large-sieve core

The analytic large-sieve input used in a Kuznetsov argument is normally an
estimate for a quadratic energy.  The mixed estimate is a separate
Cauchy--Schwarz step.  This file isolates that step in a form that is useful
for later arithmetic and spectral instantiations.

Every result below is a theorem over finite sums.  In particular, no
large-sieve or distribution hypothesis is hidden in a definition.  A later
file may provide an actual additive, multiplicative, or spectral energy bound
and then use `bilinearForm_bound_of_row_energy` to obtain its mixed form.
-/

public section

open scoped BigOperators

namespace GoldbachCircleToolkit
namespace MixedLargeSieve

/-! ## Energies and the mixed Cauchy--Schwarz inequality -/

noncomputable def energy {ι : Type*} (s : Finset ι) (f : ι → ℂ) : ℝ :=
  ∑ i ∈ s, ‖f i‖ ^ 2

theorem energy_nonneg {ι : Type*} (s : Finset ι) (f : ι → ℂ) :
    0 ≤ energy s f := by
  unfold energy
  exact Finset.sum_nonneg fun i hi ↦ sq_nonneg _

theorem mixed_cauchy {ι : Type*} (s : Finset ι) (a b : ι → ℂ) :
    ‖∑ i ∈ s, a i * b i‖ ≤
      Real.sqrt (energy s a) * Real.sqrt (energy s b) := by
  have h₁ : ‖∑ i ∈ s, a i * b i‖ ≤ ∑ i ∈ s, ‖a i‖ * ‖b i‖ := by
    refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun i hi ↦ ?_)
    simp
  have h₂ : (∑ i ∈ s, ‖a i‖ * ‖b i‖) ≤
      Real.sqrt (∑ i ∈ s, ‖a i‖ ^ 2) * Real.sqrt (∑ i ∈ s, ‖b i‖ ^ 2) := by
    exact Real.sum_mul_le_sqrt_mul_sqrt s (fun i ↦ ‖a i‖) (fun i ↦ ‖b i‖)
  exact h₁.trans (by simpa [energy] using h₂)

theorem mixed_cauchy_of_energy {ι : Type*} (s : Finset ι) (a b : ι → ℂ)
    {A B : ℝ} (hA : energy s a ≤ A) (hB : energy s b ≤ B) :
    ‖∑ i ∈ s, a i * b i‖ ≤ Real.sqrt A * Real.sqrt B := by
  have hA₀ : 0 ≤ A := (energy_nonneg s a).trans hA
  have hB₀ : 0 ≤ B := (energy_nonneg s b).trans hB
  have hsA : Real.sqrt (energy s a) ≤ Real.sqrt A := Real.sqrt_le_sqrt hA
  have hsB : Real.sqrt (energy s b) ≤ Real.sqrt B := Real.sqrt_le_sqrt hB
  calc
    ‖∑ i ∈ s, a i * b i‖ ≤ Real.sqrt (energy s a) * Real.sqrt (energy s b) :=
      mixed_cauchy s a b
    _ ≤ Real.sqrt A * Real.sqrt (energy s b) :=
      mul_le_mul_of_nonneg_right hsA (Real.sqrt_nonneg _)
    _ ≤ Real.sqrt A * Real.sqrt B :=
      mul_le_mul_of_nonneg_left hsB (Real.sqrt_nonneg _)

/-! ## Bilinear forms and a row-energy certificate -/

noncomputable def rowTransform {ι κ : Type*} (t : Finset κ)
    (K : ι → κ → ℂ) (b : κ → ℂ) : ι → ℂ :=
  fun i ↦ ∑ j ∈ t, K i j * b j

/--
An explicit certificate for the quadratic estimate that is usually called a
large-sieve input.  The certificate is a proposition, so introducing it does
not add an unproved analytic theorem: an arithmetic or spectral module must
prove `bound` for its own kernel.
-/
def RowEnergyCertificate {ι κ : Type*} (s : Finset ι) (t : Finset κ)
    (K : ι → κ → ℂ) (C : ℝ) : Prop :=
  ∀ b : κ → ℂ, energy s (rowTransform t K b) ≤ C * energy t b

theorem rowEnergyCertificate_mono {ι κ : Type*} (s : Finset ι) (t : Finset κ)
    (K : ι → κ → ℂ) {C D : ℝ} (h : RowEnergyCertificate s t K C)
    (hCD : C ≤ D) :
    RowEnergyCertificate s t K D := by
  intro b
  exact (h b).trans (mul_le_mul_of_nonneg_right hCD (energy_nonneg t b))

noncomputable def bilinearForm {ι κ : Type*} (s : Finset ι) (t : Finset κ)
    (K : ι → κ → ℂ) (a : ι → ℂ) (b : κ → ℂ) : ℂ :=
  ∑ i ∈ s, ∑ j ∈ t, a i * K i j * b j

theorem bilinearForm_eq_rowTransform {ι κ : Type*} (s : Finset ι) (t : Finset κ)
    (K : ι → κ → ℂ) (a : ι → ℂ) (b : κ → ℂ) :
    bilinearForm s t K a b = ∑ i ∈ s, a i * rowTransform t K b i := by
  unfold bilinearForm rowTransform
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  ring

theorem bilinearForm_bound_of_row_energy {ι κ : Type*} (s : Finset ι) (t : Finset κ)
    (K : ι → κ → ℂ) (a : ι → ℂ) (b : κ → ℂ) {A B : ℝ}
    (ha : energy s a ≤ A)
    (hrow : energy s (rowTransform t K b) ≤ B) :
    ‖bilinearForm s t K a b‖ ≤ Real.sqrt A * Real.sqrt B := by
  rw [bilinearForm_eq_rowTransform]
  exact mixed_cauchy_of_energy s a (rowTransform t K b) ha hrow

theorem bilinearForm_bound_of_certificate {ι κ : Type*} (s : Finset ι) (t : Finset κ)
    (K : ι → κ → ℂ) (a : ι → ℂ) (b : κ → ℂ) {A C : ℝ}
    (ha : energy s a ≤ A)
    (hK : RowEnergyCertificate s t K C) :
    ‖bilinearForm s t K a b‖ ≤
      Real.sqrt A * Real.sqrt (C * energy t b) := by
  apply bilinearForm_bound_of_row_energy s t K a b ha
  exact hK b

theorem hybrid_large_sieve_of_certificate {ι κ : Type*} (s : Finset ι) (t : Finset κ)
    (K : ι → κ → ℂ) (a : ι → ℂ) (b : κ → ℂ) {A C : ℝ}
    (ha : energy s a ≤ A) (hC : 0 ≤ C)
    (hK : RowEnergyCertificate s t K C) :
    ‖bilinearForm s t K a b‖ ≤
      Real.sqrt A * Real.sqrt C * Real.sqrt (energy t b) := by
  have hmain := bilinearForm_bound_of_certificate s t K a b ha hK
  calc
    ‖bilinearForm s t K a b‖ ≤ Real.sqrt A * Real.sqrt (C * energy t b) := hmain
    _ = Real.sqrt A * (Real.sqrt C * Real.sqrt (energy t b)) := by
      rw [Real.sqrt_mul hC]
    _ = Real.sqrt A * Real.sqrt C * Real.sqrt (energy t b) := by ring

end MixedLargeSieve
end GoldbachCircleToolkit
