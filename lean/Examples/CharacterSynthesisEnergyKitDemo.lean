import GoldbachCircleToolkit.CharacterSynthesisEnergyKit

namespace GoldbachCircleToolkit
section
open Finset
open scoped BigOperators

namespace CharacterEnergyExamples

/-- Distinct phases on the two unit classes modulo three. -/
noncomputable def signs (a : (ZMod 3)ˣ) : ℂ := if a = 1 then 1 else -1

private theorem signs_norm (a : (ZMod 3)ˣ) : ‖signs a‖ = 1 := by
  unfold signs
  split <;> simp

theorem modThreePhaseMass :
    ∑ χ, ‖CharacterEnergy.coeff signs χ‖ ^ 2 = 4 := by
  rw [CharacterEnergy.phase_energy signs signs_norm]
  norm_num [show Nat.totient 3 = 2 by decide]

/-- The multiplier is bounded only on the selected character. -/
theorem selectedPrincipal :
    ∑ a : (ZMod 3)ˣ,
        ‖∑ χ ∈ ({1} : Finset (DirichletCharacter ℂ 3)),
          (CharacterEnergy.coeff (fun _ => 1) χ * (if χ = 1 then 2 else 7) /
            (Nat.totient 3 : ℂ)) * χ (a : ZMod 3)‖ ^ 2 ≤ 8 := by
  classical
  have h := CharacterEnergy.low_amplitude_energy (q := 3)
    (fun _ => 1) (by simp) {1} (fun χ => if χ = 1 then 2 else 7) 2 (by simp)
  calc
    _ ≤ (Nat.totient 3 : ℝ) * (2 : ℝ) ^ 2 := h
    _ = 8 := by norm_num [show Nat.totient 3 = 2 by decide]

/-- Gauss-weighted synthesis with arbitrary complex Gauss weights and error coefficients. -/
theorem CharacterSynthesisEnergyKitDemo {q : ℕ} [NeZero q] (τ E : DirichletCharacter ℂ q → ℂ) :
    (∑ a : (ZMod q)ˣ,
        ‖∑ χ, (τ χ * E χ / (q.totient : ℂ)) * χ (a : ZMod q)‖ ^ 2) =
      (∑ χ, ‖τ χ‖ ^ 2 * ‖E χ‖ ^ 2) / (q.totient : ℝ) := by
  classical
  have hφ : (q.totient : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos q)).ne'
  rw [CharacterEnergy.synthesis_energy Finset.univ]
  simp only [norm_div, norm_mul, Complex.norm_natCast, div_pow, mul_pow]
  rw [← Finset.sum_div]
  field_simp

end CharacterEnergyExamples
end
end GoldbachCircleToolkit
