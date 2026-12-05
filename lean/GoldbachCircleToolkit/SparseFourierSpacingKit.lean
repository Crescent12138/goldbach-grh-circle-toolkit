import Mathlib.Analysis.Fourier.AddCircle
import Mathlib
/-! 互异整数频率的 Haar Parseval，以及整除行列式导出的有理间距。 ZanyDReam 工作区的 Lean 实现；来源见归属卡。 -/

namespace GoldbachCircleToolkit
section
open MeasureTheory
open scoped BigOperators

namespace SparseRowParseval

/-- The reference measure is probability Haar on the unit circle. -/
theorem haar_fintype {ι : Type*} [Fintype ι] (k : ι → ℤ) (hk : Function.Injective k)
    (a : ι → ℂ) :
    (∫ t : AddCircle (1 : ℝ), ‖∑ i, a i * fourier (k i) t‖^2 ∂AddCircle.haarAddCircle) =
      ∑ i, ‖a i‖^2 := by
  classical
  let F : C(AddCircle (1 : ℝ), ℂ) := ∑ i, a i • fourier (k i)
  have orth : Orthonormal ℂ (fun i => fourierLp (T := (1 : ℝ)) 2 (k i)) :=
    orthonormal_fourier.comp k hk
  have lift : ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ F =
      ∑ i, a i • fourierLp (T := (1 : ℝ)) 2 (k i) := by
    simp [F, fourierLp]
  have h := orth.inner_sum a a Finset.univ
  rw [← lift, ContinuousMap.inner_toLp] at h
  simp_rw [Complex.mul_conj, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq] at h
  rw [integral_complex_ofReal (f := fun x => ‖F x‖^2), ← Complex.ofReal_sum] at h
  have h' := Complex.ofReal_injective h
  simpa only [F, ContinuousMap.sum_apply, ContinuousMap.smul_apply, smul_eq_mul] using h'

/-- Labelled sparse integer frequencies, with injectivity required only on the support. -/
theorem haar_finset {ι : Type*} (s : Finset ι) (k : ι → ℤ)
    (hk : Set.InjOn k s) (a : ι → ℂ) :
    (∫ t : AddCircle (1 : ℝ), ‖∑ i ∈ s, a i * fourier (k i) t‖^2 ∂AddCircle.haarAddCircle) =
      ∑ i ∈ s, ‖a i‖^2 := by
  classical
  have h := haar_fintype (fun i : s => k i) (fun i j hij =>
    Subtype.ext (hk i.property j.property hij)) (fun i : s => a i)
  have eval (t : AddCircle (1 : ℝ)) := Finset.sum_coe_sort s (fun i => a i * fourier (k i) t)
  simp_rw [eval] at h
  rwa [Finset.sum_coe_sort s (fun i => ‖a i‖^2)] at h

/-- The period-one Haar identity in the real interval convention for the frozen prime sum. -/
theorem unit_interval {ι : Type*} (s : Finset ι) (k : ι → ℤ)
    (hk : Set.InjOn k s) (a : ι → ℂ) :
    (∫ t in (0 : ℝ)..1, ‖∑ i ∈ s, a i *
      Complex.exp (2 * Real.pi * Complex.I * (k i : ℂ) * (t : ℂ))‖^2) =
      ∑ i ∈ s, ‖a i‖^2 := by
  have h := haar_finset s k hk a
  rw [AddCircle.integral_haarAddCircle, ← AddCircle.intervalIntegral_preimage (1 : ℝ) 0] at h
  simpa only [inv_one, one_smul, zero_add, fourier_coe_apply, Complex.ofReal_one, div_one] using h

end SparseRowParseval
end

section
namespace MinorArcRationalRatioSpacing

/-- Two vectors of the same ratio lattice have determinant divisible by its modulus. -/
theorem modulus_dvd_determinant {q h a b c d : ℤ}
    (hab : a ≡ h * b [ZMOD q]) (hcd : c ≡ h * d [ZMOD q]) :
    q ∣ a * d - c * b := by
  have h₁ := hab.mul_right d
  have h₂ := hcd.mul_right b
  have heq : h * b * d = h * d * b := by ring
  rw [heq] at h₁
  exact (h₂.trans h₁.symm).dvd

/-- A nonzero determinant of two vectors of the ratio lattice has magnitude at least
the modulus. No primality or invertibility assumption is needed. -/
theorem modulus_le_abs_determinant {q h a b c d : ℤ}
    (hab : a ≡ h * b [ZMOD q]) (hcd : c ≡ h * d [ZMOD q])
    (hne : a * d ≠ c * b) : q ≤ |a * d - c * b| := by
  have hdvd := modulus_dvd_determinant hab hcd
  have hpos : 0 < |a * d - c * b| := abs_pos.mpr (sub_ne_zero.mpr hne)
  exact Int.le_of_dvd hpos ((dvd_abs _ _).mpr hdvd)

/-- The strict short-vector bound forces exact collinearity. -/
theorem cross_products_eq_of_abs_lt {q h a b c d : ℤ}
    (hab : a ≡ h * b [ZMOD q]) (hcd : c ≡ h * d [ZMOD q])
    (hsmall : |a * d - c * b| < q) : a * d = c * b := by
  by_contra hne
  exact (not_lt_of_ge (modulus_le_abs_determinant hab hcd hne)) hsmall

/-- Distinct fractions in the same residue class with denominators at most twice
the box scale are separated by at least the modulus divided by four times its square. -/
theorem fraction_spacing {q h a b c d V : ℤ} (hq : 0 < q)
    (hab : a ≡ h * b [ZMOD q]) (hcd : c ≡ h * d [ZMOD q])
    (hb : 0 < b) (hd : 0 < d) (hbV : b ≤ 2 * V) (hdV : d ≤ 2 * V)
    (hne : a * d ≠ c * b) :
    (q : ℚ) / (4 * (V : ℚ) ^ 2) ≤ |(a : ℚ) / b - (c : ℚ) / d| := by
  have hV : 0 < V := by omega
  have hdet : (q : ℚ) ≤ |(a : ℚ) * d - c * b| := by
    exact_mod_cast modulus_le_abs_determinant hab hcd hne
  have hfrac : (a : ℚ) / b - (c : ℚ) / d =
      (a * (d : ℚ) - c * b) / (b * d) := by
    field_simp
  rw [hfrac, abs_div, abs_of_pos (by positivity : 0 < (b : ℚ) * d)]
  have hbd : (b : ℚ) * d ≤ 4 * (V : ℚ) ^ 2 := by
    have hi := mul_le_mul hbV hdV (le_of_lt hd) (by omega : 0 ≤ 2 * V)
    exact_mod_cast (by nlinarith [hi] : b * d ≤ 4 * V ^ 2)
  exact (div_le_div_of_nonneg_left (by positivity) (by positivity) hbd).trans
    (div_le_div_of_nonneg_right hdet (by positivity))


end MinorArcRationalRatioSpacing
end
end GoldbachCircleToolkit
