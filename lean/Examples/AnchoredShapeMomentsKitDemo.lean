import GoldbachCircleToolkit.AnchoredShapeMomentsKit

namespace GoldbachCircleToolkit.AnchoredShapeMomentsKit
section
open SeparatedMomentFloor

/-- The small-signal regime can include a negative moment. -/
theorem zero_signal_floor_example :
    -(7 * (1 / 14 : ℝ) * (cutoff (7 * (1 / 14))) ^ 6) * (1 / 4) ^ 8 ≤
      -(1 / 14) * (1 / 4) ^ 8 := by
  exact (floor_and_half (x := 0) (u := 1 / 4) (A := 1 / 14) (P := -(1 / 14) * (1 / 4) ^ 8)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [Finset.sum_range_succ])).1

/-- A nonzero error at the explicit cutoff still preserves half the signal. -/
theorem positive_at_cutoff_example : (1 : ℝ) ^ 8 / 2 ≤ 15 / 16 := by
  exact half_pow_le_of_small_parameter (γ := 1) (x := 1) (u := 1 / 2) (A := 1 / 7)
    (by norm_num) le_rfl (by norm_num) (by norm_num)
    (by norm_num [cutoff, max_def]) (by norm_num [Finset.sum_range_succ])
end

section
open scoped BigOperators
open LateProgress.AnchoredShape

namespace AnchoredShapeAudit

private def shape8 : Shape (Fin 8) 4 :=
  ⟨fun i => if i = 1 then 1 else 0, ⟨0, by decide⟩⟩

private theorem span8 : span shape8 = 1 := by
  apply Nat.le_antisymm
  · apply maximum_le
    intro i
    by_cases hi : i = 1 <;> simp [shape8, hi]
  · simpa [span, shape8] using le_maximum (fun i => (shape8.val i).val) (1 : Fin 8)

private def translation8 : Fin (4 - span shape8) := ⟨2, by rw [span8]; decide⟩

/-- The eight-coordinate shape with one 1 has three translations; translation 2 round-trips. -/
theorem eight_coordinate_roundtrip :
    ((Finset.range 4).filter (fun d => d + span shape8 < 4)).card = 3 ∧
      tupleEquiv (Fin 8) 4 (reconstruct shape8 translation8) = ⟨shape8, translation8⟩ ∧
      (reconstruct shape8 translation8 0).val = 2 ∧
      (reconstruct shape8 translation8 1).val = 3 := by
  refine ⟨by rw [card_valid_translations, span8], ?_, rfl, rfl⟩
  exact (tupleEquiv (Fin 8) 4).apply_symm_apply ⟨shape8, translation8⟩

open Classical in
/-- Counting every eight-coordinate tuple by its shape recovers the cardinality of the box. -/
theorem AnchoredShapeMomentsKitDemo (m : ℕ) :
    m ^ 8 = Finset.univ.sum (fun s : Shape (Fin 8) m => m - span s) := by
  simpa [Fintype.card_fun] using sum_tuples_of_shape (I := Fin 8) (m := m) (fun _ => (1 : ℕ))

end AnchoredShapeAudit
end
end GoldbachCircleToolkit.AnchoredShapeMomentsKit
