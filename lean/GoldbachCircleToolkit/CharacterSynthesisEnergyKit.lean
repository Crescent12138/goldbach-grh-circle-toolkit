import Mathlib
/-! 单位相位的字符能量、截幅与归一化重构。 ZanyDReam 工作区的 Lean 实现；来源见归属卡。 -/

namespace GoldbachCircleToolkit
section
open Finset
open scoped BigOperators ComplexConjugate

namespace CharacterEnergy

private theorem moment_of_gram {ι κ : Type*} [Fintype κ] [DecidableEq ι]
    (S : Finset ι) (v : ι → κ → ℂ) (w : ι → ℂ) (N : ℕ)
    (hv : ∀ i j, ∑ a, v i a * conj (v j a) = if i = j then (N : ℂ) else 0) :
    ∑ a, ‖∑ i ∈ S, w i * v i a‖ ^ 2 = (N : ℝ) * ∑ i ∈ S, ‖w i‖ ^ 2 := by
  classical
  have expand (a : κ) :
      (∑ i ∈ S, w i * v i a) * conj (∑ j ∈ S, w j * v j a) =
      ∑ i ∈ S, ∑ j ∈ S, (w i * conj (w j)) * (v i a * conj (v j a)) := by
    simp_rw [map_sum, map_mul, sum_mul, mul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  have h : (∑ a, (∑ i ∈ S, w i * v i a) * conj (∑ j ∈ S, w j * v j a)) =
      ∑ i ∈ S, (w i * conj (w i)) * N := by
    simp_rw [expand]
    rw [sum_comm]
    apply sum_congr rfl
    intro i hi
    rw [sum_comm]
    simp_rw [← mul_sum, hv]
    simp [mul_ite, hi]
  apply Complex.ofReal_injective
  push_cast
  simp only [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow] at h
  simpa only [mul_comm (N : ℂ), sum_mul] using h

variable {q : ℕ} [NeZero q]

/-- The unnormalized multiplicative Fourier coefficient, with positive character phase. -/
noncomputable def coeff (z : (ZMod q)ˣ → ℂ) (χ : DirichletCharacter ℂ q) : ℂ :=
  ∑ a, z a * χ (a : ZMod q)

/-- Plancherel on the unit group, summed over all Dirichlet characters. -/
theorem coeff_energy (z : (ZMod q)ˣ → ℂ) :
    ∑ χ, ‖coeff z χ‖ ^ 2 = (q.totient : ℝ) * ∑ a, ‖z a‖ ^ 2 := by
  classical
  apply moment_of_gram univ (fun (a : (ZMod q)ˣ) (χ : DirichletCharacter ℂ q) =>
    χ (a : ZMod q)) z q.totient
  intro a b
  have step (χ : DirichletCharacter ℂ q) :
      χ (a : ZMod q) * conj (χ (b : ZMod q)) = χ (b : ZMod q)⁻¹ * χ (a : ZMod q) := by
    change χ _ * star (χ _) = _
    rw [MulChar.star_apply', MulChar.inv_apply, Ring.inverse_unit, ZMod.inv_coe_unit, mul_comm]
  simp_rw [step]
  rw [DirichletCharacter.sum_char_inv_mul_char_eq ℂ b.isUnit]
  simp [eq_comm, Units.val_inj]

/-- Every choice of unit phases gives the same total squared coefficient mass. -/
theorem phase_energy (z : (ZMod q)ˣ → ℂ) (hz : ∀ a, ‖z a‖ = 1) :
    ∑ χ, ‖coeff z χ‖ ^ 2 = (q.totient : ℝ) ^ 2 := by
  rw [coeff_energy]
  simp [hz, ZMod.card_units_eq_totient, sq]

private theorem nonprincipal_sum {χ : DirichletCharacter ℂ q} (h : χ ≠ 1) :
    ∑ a : (ZMod q)ˣ, χ (a : ZMod q) = 0 := by
  obtain ⟨b, hb⟩ := MulChar.ne_one_iff.mp h
  apply eq_zero_of_mul_eq_self_left hb
  simpa only [Equiv.coe_mulLeft, mul_sum, ← map_mul, ← Units.val_mul] using
    Equiv.sum_comp (Equiv.mulLeft b) (fun a : (ZMod q)ˣ => χ (a : ZMod q))

/-- Synthesis from any selected characters, including imprimitive ones. -/
theorem synthesis_energy (S : Finset (DirichletCharacter ℂ q)) (c : DirichletCharacter ℂ q → ℂ) :
    ∑ a : (ZMod q)ˣ, ‖∑ χ ∈ S, c χ * χ (a : ZMod q)‖ ^ 2 =
      (q.totient : ℝ) * ∑ χ ∈ S, ‖c χ‖ ^ 2 := by
  classical
  apply moment_of_gram S (fun (χ : DirichletCharacter ℂ q) (a : (ZMod q)ˣ) =>
    χ (a : ZMod q)) c q.totient
  intro χ ψ
  have step (a : (ZMod q)ˣ) : χ (a : ZMod q) * conj (ψ (a : ZMod q)) =
      (χ * ψ⁻¹) (a : ZMod q) := by
    rw [MulChar.mul_apply, ← MulChar.star_apply']
    rfl
  simp_rw [step]
  split_ifs with heq
  · subst ψ
    simp [MulChar.one_apply_coe, ZMod.card_units_eq_totient]
  · exact nonprincipal_sum (by simpa [mul_inv_eq_one] using heq)

/-- A bounded multiplier on any subset of the character spectrum of unit phases. -/
theorem low_amplitude_energy (z : (ZMod q)ˣ → ℂ) (hz : ∀ a, ‖z a‖ = 1)
    (S : Finset (DirichletCharacter ℂ q)) (P : DirichletCharacter ℂ q → ℂ) (V : ℝ)
    (hP : ∀ χ ∈ S, ‖P χ‖ ≤ V) :
    ∑ a : (ZMod q)ˣ, ‖∑ χ ∈ S, (coeff z χ * P χ / (q.totient : ℂ)) * χ (a : ZMod q)‖ ^ 2 ≤
      (q.totient : ℝ) * V ^ 2 := by
  classical
  have hφ : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)
  rw [synthesis_energy]
  apply mul_le_mul_of_nonneg_left _ hφ.le
  calc
    _ ≤ ∑ χ ∈ S, (‖coeff z χ‖ ^ 2 * V ^ 2 / (q.totient : ℝ) ^ 2) := by
      apply sum_le_sum
      intro χ hχ
      simp only [norm_div, norm_mul, Complex.norm_natCast, div_pow, mul_pow]
      gcongr
      exact hP χ hχ
    _ ≤ ∑ χ, (‖coeff z χ‖ ^ 2 * V ^ 2 / (q.totient : ℝ) ^ 2) :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (by intros; positivity)
    _ = V ^ 2 := by
      rw [← sum_div, ← sum_mul, phase_energy z hz]
      field_simp

end CharacterEnergy
end
end GoldbachCircleToolkit
