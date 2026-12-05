import GoldbachCircleToolkit.MonicQuadraticSpacingKit

namespace GoldbachCircleToolkitExamples

/-- Modulo three, a monic quadratic cannot take the same value at zero, one and two. -/
theorem monicQuadraticSpacingModThreeDemo (b c : ZMod 3) :
    let f : ℕ → ZMod 3 := fun t => (t : ZMod 3) ^ 2 + b * t + c
    ¬ (f 0 = f 1 ∧ f 1 = f 2) := by
  dsimp only
  rintro ⟨h₁, h₂⟩
  have bound := GoldbachCircleToolkit.MonicQuadraticSpacing.four_mul_modulus_le_span_cube
    (q := 3) (x := 0) (y := 1) (z := 2) b c (by decide) (by decide) h₁ h₂
  norm_num at bound

end GoldbachCircleToolkitExamples
