import GoldbachCircleToolkit.FiniteCoveringPigeonholeKit

namespace GoldbachCircleToolkitExamples

open GoldbachCircleToolkit

/-- Five candidates, two bad sets of capacity two each: the total capacity is
four, so at least one candidate escapes both bad sets. -/
theorem finiteCoveringPigeonholeEscapeDemo :
    ∃ x ∈ ({0, 1, 2, 3, 4} : Finset ℕ),
      ∀ i ∈ ({0, 1} : Finset ℕ),
        x ∉ (if i = 0 then ({0, 1} : Finset ℕ) else ({1, 2} : Finset ℕ)) := by
  apply FiniteCoveringPigeonhole.exists_notMem_of_sum_card_lt
  decide

/-- Quantitative form: at least `5 - 4 = 1` candidate escapes the union of the
two bad sets. -/
theorem finiteCoveringPigeonholeCountDemo :
    ({0, 1, 2, 3, 4} : Finset ℕ).card -
        ∑ i ∈ ({0, 1} : Finset ℕ),
          (if i = 0 then ({0, 1} : Finset ℕ) else ({1, 2} : Finset ℕ)).card ≤
      (({0, 1, 2, 3, 4} : Finset ℕ) \
        ({0, 1} : Finset ℕ).biUnion
          (fun i => if i = 0 then ({0, 1} : Finset ℕ) else ({1, 2} : Finset ℕ))).card := by
  have h := FiniteCoveringPigeonhole.card_sdiff_biUnion_ge
    ({0, 1, 2, 3, 4} : Finset ℕ) ({0, 1} : Finset ℕ)
    (fun i => if i = 0 then ({0, 1} : Finset ℕ) else ({1, 2} : Finset ℕ))
  simpa using h

/-- Weighted form: weights `x ↦ x` give total weight `3` on the bad set and
`6` on the sample, so a sample point escapes. -/
theorem finiteCoveringPigeonholeWeightedDemo :
    ∃ x ∈ ({1, 2, 3} : Finset ℕ),
      ∀ i ∈ ({0} : Finset ℕ), x ∉ ({(1 : ℕ), 2} : Finset ℕ) := by
  apply FiniteCoveringPigeonhole.exists_notMem_of_sum_lt (w := fun x : ℕ => (x : ℝ))
  · intro x
    positivity
  · norm_num

end GoldbachCircleToolkitExamples
