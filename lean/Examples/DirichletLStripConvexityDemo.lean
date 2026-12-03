/-
Copyright (c) 2026 Goldbach Proofs Third-Party Resources Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Worked drop-in examples for `GoldbachCircleToolkit.DirichletLStripConvexityKit`:
1. Explicit upper and lower bounds for `DirichletCharacter.LFunction χ 3` for any character `χ`;
2. Existence of a zero-free strip extension `1 - δ ≤ Re(s) ≤ 2`, `|Im(s)| ≤ 10` for any
   non-principal Dirichlet character `χ`.
-/
import GoldbachCircleToolkit.DirichletLStripConvexityKit

open Complex GoldbachCircleToolkit.DirichletLStrip

namespace GoldbachCircleToolkitExamples

theorem dirichletLFunctionAtThreeDemo {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :
    (1 / 2 : ℝ) ≤ ‖DirichletCharacter.LFunction χ (3 : ℂ)‖ ∧
      ‖DirichletCharacter.LFunction χ (3 : ℂ)‖ ≤ (3 / 2 : ℝ) := by
  have hlb := LFunction_norm_ge_of_two_lt_re χ (s := (3 : ℂ)) (by norm_num)
  have hub := LFunction_norm_le_of_one_lt_re χ (s := (3 : ℂ)) (by norm_num)
  norm_num at hlb hub
  exact ⟨hlb, hub⟩

theorem dirichletZeroFreeStripExtensionDemo {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) :
    ∃ δ > 0, ∃ c > 0, ∀ s : ℂ, 1 - δ ≤ s.re → s.re ≤ 2 → |s.im| ≤ 10 →
      c ≤ ‖DirichletCharacter.LFunction χ s‖ :=
  nonprincipal_strip_extension_lower hχ 10 (by norm_num)

end GoldbachCircleToolkitExamples
