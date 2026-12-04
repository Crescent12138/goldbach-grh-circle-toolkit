import GoldbachCircleToolkit.ComplementaryDivisorSumKit

namespace GoldbachCircleToolkitExamples

open scoped BigOperators

/-- Count factor pairs above a strict divisor cutoff by summing the number of
eligible multiples of each cofactor. This also applies when `lo = 0`. -/
theorem complementaryDivisorCountDemo (lo hi D : ℕ) :
    (∑ n ∈ Finset.Ico lo hi, (n.divisorsAntidiagonal.filter (fun dk => D < dk.1)).card) =
      ∑ k ∈ Finset.Ico 1 hi, ((Finset.Ico lo hi).filter (fun n => k ∣ n ∧ D * k < n)).card := by
  simpa using GoldbachCircleToolkit.sum_Ico_divisorsAntidiagonal_tail lo hi D (fun _ _ => (1 : ℕ))

end GoldbachCircleToolkitExamples
