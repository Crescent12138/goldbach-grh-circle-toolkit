import Mathlib

/-!
# Sums of polynomial values modulo the square of a modulus

On a residue class modulo `q`, an integer polynomial acts affinely modulo `q ^ 2`.
If the derivative is coprime to `q` on that class, congruence of the sums of two
families of values over the same finite index set is equivalent to congruence of the sums
of their inputs.
-/

namespace GoldbachCircleToolkit.PolynomialSquareCongruence

private theorem eval_modEq_affine (P : Polynomial ℤ) {q r z : ℤ}
    (hz : z ≡ r [ZMOD q]) :
    P.eval z ≡ P.derivative.eval r * z + (P.eval r - P.derivative.eval r * r) [ZMOD q ^ 2] := by
  obtain ⟨k, hk⟩ := hz.symm.dvd
  have hz' : z = r + q * k := by linarith only [hk]
  obtain ⟨c, hc⟩ := P.exists_mul_sq_add_linear_part_eq_eval_add r (q * k)
  rw [hz', ← hc, Int.modEq_iff_dvd]
  exact ⟨-c * k ^ 2, by ring⟩

/-- On a residue class with invertible derivative, sums of polynomial values are congruent
modulo the square precisely when the corresponding sums of inputs are congruent. -/
theorem sum_eval_modEq_iff {ι : Type*} (P : Polynomial ℤ) (s : Finset ι) {q r : ℤ}
    {x y : ι → ℤ} (hx : ∀ i ∈ s, x i ≡ r [ZMOD q]) (hy : ∀ i ∈ s, y i ≡ r [ZMOD q])
    (hderiv : IsCoprime q (P.derivative.eval r)) :
    (∑ i ∈ s, P.eval (x i)) ≡ (∑ i ∈ s, P.eval (y i)) [ZMOD q ^ 2] ↔
      (∑ i ∈ s, x i) ≡ (∑ i ∈ s, y i) [ZMOD q ^ 2] := by
  let d := P.derivative.eval r
  let b := P.eval r - d * r
  have affine_sum (f : ι → ℤ) (hf : ∀ i ∈ s, f i ≡ r [ZMOD q]) :
      (∑ i ∈ s, P.eval (f i)) ≡ d * (∑ i ∈ s, f i) + ∑ _i ∈ s, b [ZMOD q ^ 2] := by
    simpa only [Finset.sum_add_distrib, ← Finset.mul_sum, d, b] using
      Int.ModEq.sum (fun i hi => eval_modEq_affine P (hf i hi))
  have hleft := affine_sum x hx
  have hright := affine_sum y hy
  constructor
  · intro h
    have hmul := Int.ModEq.add_right_cancel' _ (hleft.symm.trans (h.trans hright))
    apply Int.modEq_iff_dvd.mpr
    apply (hderiv.pow_left (m := 2)).dvd_of_dvd_mul_left
    simpa only [mul_sub, d] using hmul.dvd
  · intro h
    exact hleft.trans (((h.mul_left d).add_right _).trans hright.symm)

/-- Equality of the sums of values forces the difference of input sums to be divisible by `q ^ 2`. -/
theorem sq_dvd_sum_sub_sum_of_sum_eval_eq {ι : Type*} (P : Polynomial ℤ) (s : Finset ι)
    {q r : ℤ} {x y : ι → ℤ} (hx : ∀ i ∈ s, x i ≡ r [ZMOD q])
    (hy : ∀ i ∈ s, y i ≡ r [ZMOD q]) (hderiv : IsCoprime q (P.derivative.eval r))
    (hsum : (∑ i ∈ s, P.eval (x i)) = ∑ i ∈ s, P.eval (y i)) :
    q ^ 2 ∣ (∑ i ∈ s, x i) - ∑ i ∈ s, y i := by
  have heval : (∑ i ∈ s, P.eval (x i)) ≡ (∑ i ∈ s, P.eval (y i)) [ZMOD q ^ 2] := by rw [hsum]
  exact ((sum_eval_modEq_iff P s hx hy hderiv).mp heval).symm.dvd

end GoldbachCircleToolkit.PolynomialSquareCongruence
