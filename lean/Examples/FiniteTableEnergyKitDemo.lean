import GoldbachCircleToolkit.FiniteTableEnergyKit

namespace GoldbachCircleToolkit.FiniteTableEnergyKit
section
open scoped BigOperators

namespace BipartiteDegreeCauchyAudit

/-- The single Boolean row has degree two. Both natural-number columns have degree one. -/
theorem FiniteTableEnergyKitDemo (x : Bool → ℂ) (y : ℕ → ℂ) :
    (∑ e ∈ ({(true, 0), (true, 1)} : Finset (Bool × ℕ)), ‖x e.1‖ * ‖y e.2‖) ^ 2 ≤
      2 * ‖x true‖ ^ 2 * ∑ d ∈ Finset.range 2, ‖y d‖ ^ 2 := by
  let rows : Finset Bool := {true}
  let cols := Finset.range 2
  let edges : Finset (Bool × ℕ) := {(true, 0), (true, 1)}
  have hE (e) (he : e ∈ edges) : e.1 ∈ rows ∧ e.2 ∈ cols := by
    have he' : e = (true, 0) ∨ e = (true, 1) := by simpa [edges] using he
    rcases he' with rfl | rfl <;> decide
  have hrow (a) (ha : a ∈ rows) : ((edges.filter (fun e => e.1 = a)).card : ℝ) ≤ 2 := by
    have h : (edges.filter (fun e => e.1 = a)).card ≤ 2 := by
      have ha' : a = true := Finset.mem_singleton.mp ha
      subst a
      decide
    exact_mod_cast h
  have hcol (d) (hd : d ∈ cols) : ((edges.filter (fun e => e.2 = d)).card : ℝ) ≤ 1 := by
    have h : (edges.filter (fun e => e.2 = d)).card ≤ 1 := by
      have hlt := Finset.mem_range.mp hd
      have hd' : d = 0 ∨ d = 1 := by omega
      rcases hd' with rfl | rfl <;> decide
    exact_mod_cast h
  exact (BipartiteDegreeCauchy.sum_norm_mul_sq_le_degree_product rows cols edges x y 2 1 hE hrow hcol).trans_eq
    (by simp [rows, cols])

end BipartiteDegreeCauchyAudit
end
end GoldbachCircleToolkit.FiniteTableEnergyKit
