import GoldbachCircleToolkit.FiniteFilterCardKit

namespace GoldbachCircleToolkitExamples

open GoldbachCircleToolkit

theorem finiteFilterCardPosDemo :
    0 < (({1, 2, 3} : Finset ℕ).filter (fun n => n = 2)).card ↔
      ∃ n ∈ ({1, 2, 3} : Finset ℕ), n = 2 := by
  simpa using
    (FiniteFilterCard.filter_card_pos_iff_exists
      ({1, 2, 3} : Finset ℕ) (fun n : ℕ => n = 2))

theorem finiteFilterCardLtDemo :
    (({1, 2, 3} : Finset ℕ).filter (fun n => n ≠ 2)).card <
        ({1, 2, 3} : Finset ℕ).card ↔
      ∃ n ∈ ({1, 2, 3} : Finset ℕ), ¬ n ≠ 2 := by
  simpa using
    (FiniteFilterCard.filter_card_lt_iff_exists_not
      ({1, 2, 3} : Finset ℕ) (fun n : ℕ => n ≠ 2))

end GoldbachCircleToolkitExamples
