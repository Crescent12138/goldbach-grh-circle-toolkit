import SievedComplements
import SplitBudgetObstruction

namespace DigitalCentralBoundaries.Examples

open DigitalCentralArchive
open scoped Classical

/-- For ternary words using 0 and 2, one admissible choice is the constant modulus 1. -/
theorem ternary_scarce_clean :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ,
      let u := k / 16
      let H := 3 ^ (4 * u)
      let S := SievedComplements.digitBox 3 ({0, 2} : Finset ℕ) k
      let E := S.filter fun n => SievedComplements.lacksComplement n ∧
        ((SievedComplements.trueCandidates n).filter fun p =>
          Nat.gcd (n - p) 1 < 3 ^ (2 * u)).card ≤ H
      (E.card : ℝ) ≤ C * (S.card : ℝ) ^ (15 / 16 : ℝ) := by
  let D : Finset ℕ := {0, 2}
  obtain ⟨C, hC, hscarce⟩ :=
    SievedComplements.scarce_clean_power_saving 1 zero_lt_one 3 (by decide)
  refine ⟨C, hC, fun k => ?_⟩
  let L := SievedComplements.digitBox 3 D (4 * (k / 16))
  have hzero : 0 ∈ L := by
    simp [L, D, SievedComplements.digitBox, pow_pos]
  have hL : 1 ≤ L.card := Finset.card_pos.mpr ⟨0, hzero⟩
  have hLreal : (1 : ℝ) ≤ L.card := by exact_mod_cast hL
  exact hscarce k D (fun _ _ => 1) (by decide) (by decide)
    (fun _ _ => ⟨by decide, by simpa [L] using hLreal⟩)

open Filter in
/-- Choosing the split independently at every length is covered by the same eventual bound. -/
theorem adaptive_split_obstruction (j : ℕ → ℕ) :
    ∀ᶠ u : ℕ in atTop,
      let S := SplitBudgetObstruction.digitBox 4 (Finset.range 4) (16 * u)
      7 * (S.card : ℝ) ^ (1 - 1 / 100 : ℝ) <
        (SplitBudgetObstruction.digitWindowBudget
          4 (10 * u) (6 * u) (j u) u (by decide) (Finset.range 4) : ℝ) := by
  have h := SplitBudgetObstruction.no_power_window_split (1 / 100) 7
    (by norm_num) (by norm_num)
  filter_upwards [h] with u hu using hu (j u)

end DigitalCentralBoundaries.Examples
