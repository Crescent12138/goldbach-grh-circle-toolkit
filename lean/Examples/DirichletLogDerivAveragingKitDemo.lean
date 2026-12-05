import GoldbachCircleToolkit.DirichletLogDerivAveragingKit

open GoldbachCircleToolkit.DirichletLogDerivAveraging

namespace Examples.DirichletLogDerivAveragingKitDemo

/-! ### Smoke Demo for `DirichletLogDerivAveragingKit` -/

theorem demo_sum_re_logDeriv_le_zero (d : ℕ) [NeZero d] {σ : ℝ} (hσ : 1 < σ) :
    ∑ χ : DirichletCharacter ℂ d, (logDeriv (DirichletCharacter.LFunction χ) (σ : ℂ)).re ≤ 0 :=
  sum_re_logDeriv_LFunction_le_zero d hσ

theorem demo_re_logDeriv_prim_sub_le (d : ℕ) [NeZero d] (χ : DirichletCharacter ℂ d)
    {σ : ℝ} (hσ : 1 < σ) :
    (have : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩;
      (if χ = 1 then (logDeriv riemannZeta (σ : ℂ)).re
       else (logDeriv (DirichletCharacter.LFunction χ.primitiveCharacter) (σ : ℂ)).re) -
      (logDeriv (DirichletCharacter.LFunction χ) (σ : ℂ)).re) ≤
      ∑ p ∈ d.primeFactors.filter (fun p => ¬p ∣ χ.conductor),
        Real.log (p : ℝ) / ((p : ℝ) ^ σ - 1) :=
  re_logDeriv_prim_sub_LFunction_le d χ hσ

theorem demo_sum_re_logDeriv_prim_le (d : ℕ) [NeZero d] {σ : ℝ} (hσ : 1 < σ) :
    ∑ χ : DirichletCharacter ℂ d,
      (have : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩;
        if χ = 1 then (logDeriv riemannZeta (σ : ℂ)).re
        else (logDeriv (DirichletCharacter.LFunction χ.primitiveCharacter) (σ : ℂ)).re) ≤
      ∑ χ : DirichletCharacter ℂ d,
        ∑ p ∈ d.primeFactors.filter (fun p => ¬p ∣ χ.conductor),
          Real.log (p : ℝ) / ((p : ℝ) ^ σ - 1) :=
  sum_re_logDeriv_prim_le d hσ

theorem demo_div_p_rpow_sub_one_antitone {p : ℕ} (hp : 3 ≤ p) {u1 u2 : ℝ}
    (hu1 : 4 / 5 ≤ u1) (hle : u1 ≤ u2) :
    u2 / ((p : ℝ) ^ (u2 + 1 / 2) - 1) ≤ u1 / ((p : ℝ) ^ (u1 + 1 / 2) - 1) :=
  div_p_rpow_sub_one_antitone hp hu1 hle

end Examples.DirichletLogDerivAveragingKitDemo
