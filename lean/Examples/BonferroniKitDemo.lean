/-
End-to-end demo for `GoldbachCircleToolkit.BonferroniKit`.

Adapted from the public MIT-licensed formalization of Erdős problem 1002 by
Shouqiao Wang (`goldbach-proofs`, `lean/Conjectures/Erdos/P1002.lean`); the
standalone extraction and naming are ours. See `docs/attribution.d/BonferroniKit.md`.
-/
import GoldbachCircleToolkit.BonferroniKit

namespace GoldbachCircleToolkitExamples

/-- Odd Bonferroni truncations bound the singleton indicator from below, even
truncations from above. -/
theorem bonferroniKitDemo (j q x : ℕ) :
    GoldbachCircleToolkit.bonferroni j (2 * q + 1) x ≤ (if x = j then 1 else 0) ∧
      (if x = j then 1 else 0) ≤ GoldbachCircleToolkit.bonferroni j (2 * q) x :=
  ⟨GoldbachCircleToolkit.bonferroni_odd_le_indicator j q x,
   GoldbachCircleToolkit.indicator_le_bonferroni_even j q x⟩

end GoldbachCircleToolkitExamples
