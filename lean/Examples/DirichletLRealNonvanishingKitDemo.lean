import GoldbachCircleToolkit.DirichletLRealNonvanishingKit

open GoldbachCircleToolkit.DirichletLRealNonvanishing

namespace Examples.DirichletLRealNonvanishingKitDemo

/-! ### Smoke Demo for `DirichletLRealNonvanishingKit` -/

theorem demo_char_partial_sum_mod {d : ℕ} [NeZero d] (χ : DirichletCharacter ℂ d)
    (hne : χ ≠ 1) (N : ℕ) :
    (∑ k ∈ Finset.Icc 1 N, χ (k : ZMod d)) = ∑ k ∈ Finset.Icc 1 (N % d), χ (k : ZMod d) :=
  char_partial_sum_mod χ hne N

theorem demo_nonprincipal_LFunction_norm_le {d : ℕ} [NeZero d] (χ : DirichletCharacter ℂ d)
    (hne : χ ≠ 1) (s : ℂ) (hs : 0 < s.re) :
    ‖χ.LFunction s‖ ≤ ‖s‖ * (d : ℝ) / s.re :=
  nonprincipal_LFunction_norm_le_of_re_pos χ hne s hs

theorem demo_LFunction_ne_zero_of_nonneg_partial_sums {d : ℕ} [NeZero d]
    (χ : DirichletCharacter ℂ d) (hne : χ ≠ 1)
    (hnonneg : ∀ N : ℕ, 0 ≤ (∑ k ∈ Finset.Icc 1 N, χ (k : ZMod d)).re)
    {σ : ℝ} (hσ : 0 < σ) :
    χ.LFunction (σ : ℂ) ≠ 0 :=
  LFunction_ne_zero_of_nonneg_partial_sums χ hne hnonneg hσ

theorem demo_no_real_primitive_mod_16 (χ : DirichletCharacter ℂ 16)
    (hquad : ∀ x : ZMod 16, χ x = 0 ∨ χ x = 1 ∨ χ x = -1) :
    ¬ χ.IsPrimitive :=
  no_real_primitive_mod_16 χ hquad

theorem demo_no_real_zero_mod_4_7_8_16 {d : ℕ} [NeZero d]
    (hd : d = 4 ∨ d = 7 ∨ d = 8 ∨ d = 16)
    (χ : DirichletCharacter ℂ d) (hprim : χ.IsPrimitive)
    (hquad : ∀ x : ZMod d, χ x = 0 ∨ χ x = 1 ∨ χ x = -1)
    {σ : ℝ} (hσ : 0 < σ) :
    χ.LFunction (σ : ℂ) ≠ 0 :=
  no_real_zero_for_real_primitive_mod_4_7_8_16 hd χ hprim hquad hσ

end Examples.DirichletLRealNonvanishingKitDemo
