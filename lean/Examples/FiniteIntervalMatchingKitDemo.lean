import GoldbachCircleToolkit.FiniteIntervalMatchingKit

namespace GoldbachCircleToolkitExamples

/-- Two disjoint closed intervals isolate two distinct
natural numbers. Their combined multiplicity bound forces both weights to one. -/
theorem twoIntervalsDemo (w : ℕ → ℕ) (ha : 0 < w 2) (hb : 0 < w 8)
    (budget : w 2 + w 8 ≤ 2) : w 2 = 1 ∧ w 8 = 1 := by
  let lo : Fin 2 → ℕ := ![2, 8]
  let hi : Fin 2 → ℕ := ![3, 9]
  obtain ⟨_, _, unit⟩ := GoldbachCircleToolkit.FiniteIntervalMatching.exists_equiv_of_separated_intervals
    {2, 8} w id lo hi (by decide)
    (by intro i; fin_cases i
        · exact ⟨2, by simp, by decide⟩
        · exact ⟨8, by simp, by decide⟩)
    (by simpa using And.intro ha hb) (by simpa using budget)
  exact ⟨unit 2 (by simp), unit 8 (by simp)⟩

end GoldbachCircleToolkitExamples
