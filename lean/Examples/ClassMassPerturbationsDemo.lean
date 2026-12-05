import GoldbachCircleToolkit.ClassMassPerturbations
import Mathlib.Tactic.NormNum

namespace GoldbachCircleToolkit.ClassMassPerturbations

/-- A pair of prime frequencies with opposite quarter-turn phases.
Equal initial weights give zero response. Moving one unit within the class gives
response `2I` while both weights remain positive and the class mass stays four. -/
theorem quarterTurnExchange :
    ∃ a : ℕ → ℝ, 0 < a 5 ∧ 0 < a 7 ∧
      |a 5 - 2| ≤ 1 ∧ |a 7 - 2| ≤ 1 ∧ a 5 + a 7 = 4 ∧
      (a 5 : ℂ) * Complex.I + (a 7 : ℂ) * (-Complex.I) = 2 * Complex.I := by
  have hw : ∀ k ∈ ({5, 7} : Finset ℕ), 0 < (2 : ℝ) := by intros; norm_num
  obtain ⟨a, hpos, hdiff, hmass, hresponse⟩ :=
    exists_exchange ({5, 7} : Finset ℕ) (fun _ => ()) (fun _ => 2)
      (i := 5) (j := 7) (by simp) (by simp) (by decide) rfl hw
      (ε := 1) (by norm_num) (by norm_num)
  refine ⟨a, hpos 5 (by simp), hpos 7 (by simp), hdiff 5, hdiff 7, ?_, ?_⟩
  · have h : a 5 + a 7 = (2 : ℝ) * 2 := by simpa using hmass ()
    norm_num at h
    exact h
  · have h := hresponse (fun k => if k = 5 then Complex.I else -Complex.I)
    norm_num at h
    linear_combination h

end GoldbachCircleToolkit.ClassMassPerturbations
