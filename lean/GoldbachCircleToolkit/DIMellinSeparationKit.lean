import Mathlib.Analysis.MellinInversion

/-!
# Mellin separation for the DI oscillatory weight

This module proves the algebraic step that turns a Mellin weight evaluated at
`sqrt(x*y) / N` into a product of an `x` factor and a `y` factor. The analytic
Mellin inversion hypotheses remain explicit at the call site.
-/

public section

namespace GoldbachCircleToolkit
namespace DIMellinSeparation

/-- The positive geometric-mean scale used by the DI weight. -/
noncomputable def geometricMeanScale (x y N : ℝ) : ℝ :=
  Real.sqrt (x * y) / N

/-- The complex Mellin power at the geometric mean separates into two
one-variable powers. All real bases are assumed positive, fixing the principal
complex logarithm without branch ambiguity. -/
theorem cpow_sqrt_mul_div_separates {x y N : ℝ}
    (hx : 0 < x) (hy : 0 < y) (hN : 0 < N) (s : ℂ) :
    (((Real.sqrt (x * y) / N : ℝ) : ℂ) ^ (-s)) =
      (N : ℂ) ^ s * (x : ℂ) ^ (-s / 2) * (y : ℂ) ^ (-s / 2) := by
  have hxy : 0 < x * y := mul_pos hx hy
  have hsqrt : 0 < Real.sqrt (x * y) := Real.sqrt_pos.2 hxy
  have hratio : 0 < Real.sqrt (x * y) / N := div_pos hsqrt hN
  have hxc : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  have hyc : (y : ℂ) ≠ 0 := by exact_mod_cast hy.ne'
  have hNc : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have hrc : ((Real.sqrt (x * y) / N : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast hratio.ne'
  rw [Complex.cpow_def_of_ne_zero hrc, Complex.cpow_def_of_ne_zero hNc,
    Complex.cpow_def_of_ne_zero hxc, Complex.cpow_def_of_ne_zero hyc,
    ← Complex.ofReal_log hratio.le, ← Complex.ofReal_log hN.le,
    ← Complex.ofReal_log hx.le, ← Complex.ofReal_log hy.le,
    Real.log_div hsqrt.ne' hN.ne', Real.log_sqrt hxy.le,
    Real.log_mul hx.ne' hy.ne']
  rw [← Complex.exp_add, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- The Mellin inverse integrand after separating the square-root product.
This definition keeps the vertical parameter explicit so convergence is
controlled by the Mellin transform hypothesis, with no hidden exchange of
integrals or sums. -/
noncomputable def separatedMellinIntegrand (M : ℂ → ℂ)
    (x y N σ t : ℝ) : ℂ :=
  (N : ℂ) ^ ((σ : ℂ) + (t : ℂ) * Complex.I) *
    (x : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * Complex.I) / 2) *
    (y : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * Complex.I) / 2) *
    M ((σ : ℂ) + (t : ℂ) * Complex.I)

/-- Mellin inversion at `sqrt(x*y)/N` has an exactly separated integrand.
The identity is algebraic and holds for any `M`; convergence is needed only
when applying the inversion theorem to a particular weight. -/
theorem mellinInv_geometricMean_eq_separated (σ : ℝ) (M : ℂ → ℂ)
    {x y N : ℝ} (hx : 0 < x) (hy : 0 < y) (hN : 0 < N) :
    mellinInv σ M (geometricMeanScale x y N) =
      (1 / (2 * Real.pi) : ℝ) •
        ∫ t : ℝ, separatedMellinIntegrand M x y N σ t := by
  unfold mellinInv geometricMeanScale separatedMellinIntegrand
  apply congrArg (fun z : ℂ => (1 / (2 * Real.pi) : ℝ) • z)
  apply MeasureTheory.integral_congr_ae
  filter_upwards [] with t
  rw [smul_eq_mul]
  rw [cpow_sqrt_mul_div_separates hx hy hN ((σ : ℂ) + (t : ℂ) * Complex.I)]

/-- A Mellin-convergent continuous weight evaluated at a geometric-mean scale
is represented by a vertical integral whose two arithmetic variables have
separate complex powers. This is the exact Mellin separation step used before
applying a hybrid large sieve. -/
theorem mellinInversion_geometricMean_separates
    {f : ℝ → ℂ} {σ x y N : ℝ}
    (hx : 0 < x) (hy : 0 < y) (hN : 0 < N)
    (hf : MellinConvergent f σ)
    (hFf : Complex.VerticalIntegrable (mellin f) σ)
    (hfx : ContinuousAt f (geometricMeanScale x y N)) :
    f (geometricMeanScale x y N) =
      (1 / (2 * Real.pi) : ℝ) •
        ∫ t : ℝ,
          separatedMellinIntegrand (mellin f) x y N σ t := by
  calc
    f (geometricMeanScale x y N) =
        mellinInv σ (mellin f) (geometricMeanScale x y N) :=
      (mellinInv_mellin_eq σ f (by
        unfold geometricMeanScale
        exact div_pos (Real.sqrt_pos.2 (mul_pos hx hy)) hN) hf hFf hfx).symm
    _ = (1 / (2 * Real.pi) : ℝ) •
          ∫ t : ℝ, separatedMellinIntegrand (mellin f) x y N σ t :=
      mellinInv_geometricMean_eq_separated σ (mellin f) hx hy hN

/-- Finite bilinear sums with a weight at `sqrt(m*n)/N` can be rewritten term
by term as Mellin integrals with the `m` and `n` powers separated. This is the
finite algebraic reduction needed before the analytic large-sieve estimate;
the theorem makes no claim about a uniform bound for the resulting integral. -/
theorem finite_bilinear_mellin_separation
    (s : Finset ℕ) (b : ℕ → ℂ) (K : ℕ → ℕ → ℂ)
    (f : ℝ → ℂ) (σ N : ℝ) (hN : 0 < N)
    (hpos : ∀ m ∈ s, 0 < m)
    (hf : MellinConvergent f σ)
    (hFf : Complex.VerticalIntegrable (mellin f) σ)
    (hcont : ∀ m ∈ s, ∀ n ∈ s,
      ContinuousAt f (geometricMeanScale (m : ℝ) (n : ℝ) N)) :
    (∑ m ∈ s, ∑ n ∈ s,
      b m * star (b n) * K m n *
        f (geometricMeanScale (m : ℝ) (n : ℝ) N)) =
      ∑ m ∈ s, ∑ n ∈ s,
        b m * star (b n) * K m n *
          ((1 / (2 * Real.pi) : ℝ) •
            ∫ t : ℝ,
              separatedMellinIntegrand (mellin f) (m : ℝ) (n : ℝ) N σ t) := by
  apply Finset.sum_congr rfl
  intro m hm
  apply Finset.sum_congr rfl
  intro n hn
  rw [mellinInversion_geometricMean_separates
    (Nat.cast_pos.mpr (hpos m hm)) (Nat.cast_pos.mpr (hpos n hn)) hN hf hFf
    (hcont m hm n hn)]

end DIMellinSeparation
end GoldbachCircleToolkit
