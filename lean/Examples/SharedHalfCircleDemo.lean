import GoldbachCircleToolkit.SharedHalfCircle

open Finset
open scoped BigOperators

namespace GoldbachCircleToolkit.SharedHalfCircle

/-- The constant is already attained by one order-three pair on the finite grid. -/
theorem orderThreeSharp :
    (HalfCircleCollision.gridCollisions 3).card = 10 ∧
      (HalfCircleCollision.collisionAverage 3 : ℝ) = 5 / 9 := by
  constructor
  · decide
  · change HalfCircleCollision.collisionAverage (2 * 1 + 1) = _
    rw [HalfCircleCollision.collisionAverage_odd]
    norm_num

/-- Arbitrarily many weighted rows sharing the order-three pair admit a common cut. -/
theorem orderThreeCommonCut {R : Type*} (rows : Finset R) (w : R → ℝ)
    (hw : ∀ r ∈ rows, 0 ≤ w r) :
    ∃ c ∈ range 3 ×ˢ range 6,
      (∑ r ∈ rows.filter (fun _ => c ∈ HalfCircleCollision.gridCollisions 3), w r) ≤
        (5 / 9 : ℝ) * ∑ r ∈ rows, w r := by
  apply TableCollisionBudget.exists_uniform_choice_le _ _ w
    (fun c _ => c ∈ HalfCircleCollision.gridCollisions 3)
  · exact ⟨(0, 0), by decide⟩
  · exact hw
  · intro r hr
    have heq : ((range 3 ×ˢ range 6).filter
        (fun c => c ∈ HalfCircleCollision.gridCollisions 3)) =
        HalfCircleCollision.gridCollisions 3 := by decide
    rw [heq]
    exact HalfCircleCollision.gridCollisions_card_le 3 (by decide)

/-- The same cut and common cyclic evaluation work for an order-two and an
order-three pair, even with unrelated nonnegative weights on the two rows. -/
theorem mixedOrdersCommonCut (w : Bool → ℝ) (hw : ∀ r, 0 ≤ w r) :
    let choices := (range 6) ×ˢ (range 12)
    let kept := fun (c : ℕ × ℕ) (r : Bool) =>
      c.2 < 6 ↔ (c.2 + (if r then 4 else 6) * c.1) % 12 < 6
    ∃ c ∈ choices, (∑ r ∈ (univ : Finset Bool).filter (kept c), w r) ≤
      (5 / 9 : ℝ) * ∑ r : Bool, w r := by
  dsimp only
  apply TableCollisionBudget.exists_uniform_choice_le
  · exact ⟨(0, 0), by decide⟩
  · exact fun r _ => hw r
  · intro r _
    have hchoices : ((range 6) ×ˢ (range 12)).card = 72 := by decide
    rw [hchoices]
    cases r
    · have hc : (((range 6) ×ˢ (range 12)).filter (fun c =>
          c.2 < 6 ↔ (c.2 + 6 * c.1) % 12 < 6)).card = 36 := by decide
      simp only [Bool.false_eq_true, ite_false]
      rw [hc]
      norm_num
    · have hc : (((range 6) ×ˢ (range 12)).filter (fun c =>
          c.2 < 6 ↔ (c.2 + 4 * c.1) % 12 < 6)).card = 40 := by decide
      simp only [ite_true]
      rw [hc]
      norm_num

end GoldbachCircleToolkit.SharedHalfCircle
