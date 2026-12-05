import GoldbachCircleToolkit.MobiusFactorFibersKit

namespace GoldbachCircleToolkit.MobiusFactorFibersKit
section
namespace MobiusParityExamples

open ArithmeticFunction

/-- The fiber at 12 includes a nonsquarefree first factor and a noncoprime pair. -/
theorem repeated_factor_box (w : ℕ × ℕ → ℂ) :
    ∑ z ∈ ({(4, 3), (6, 2)} : Finset (ℕ × ℕ)), (moebius z.1 : ℂ) * w z =
      (liouville 12 : ℂ) *
        ∑ z ∈ ({(4, 3), (6, 2)} : Finset (ℕ × ℕ)),
          ((moebius z.1 : ℂ)^2 * (liouville z.2 : ℂ)) * w z := by
  apply MobiusParityFiber.complex_fiber
  intro z hz
  simp only [Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz with rfl | rfl <;> decide

end MobiusParityExamples

namespace FourFactorWindowExamples

/-- The same cutoff gives a strict cube bound for every cofactor in this row. -/
theorem row_at_27 {h l : ℕ} (hh : h ≤ 27) (hlarge : 81 < h * l) :
    27 < l ^ 3 :=
  FourFactorWindow.cube_exceeds_cutoff h l 27 81 hh hlarge (by decide)

end FourFactorWindowExamples

namespace ModularProductSieveExamples

theorem at_seven (z : (ZMod 7)ˣ) :
    (∑ x : (ZMod 7)ˣ, (Finset.univ.filter (fun y : (ZMod 7)ˣ => x * y ≠ z)).card) = 30 :=
  ModularProductSieve.prime_unit_pairs_avoid 7 (by decide) z

end ModularProductSieveExamples

namespace CoprimePairExamples

theorem MobiusFactorFibersKitDemo (a b : ℕ → ℂ) :
    (∑ h ∈ Finset.range 4, (ArithmeticFunction.moebius h : ℂ) *
      (∑ m ∈ ({2, 3} : Finset ℕ), if h ∣ m then a m else 0) *
      (∑ k ∈ ({2, 3} : Finset ℕ), if h ∣ k then b k else 0)) =
      a 2 * b 3 + a 3 * b 2 := by
  rw [CoprimePairEnergy.coprime_bilinear]
  · have h22 : ¬ Nat.Coprime 2 2 := by decide
    have h23 : Nat.Coprime 2 3 := by decide
    have h32 : Nat.Coprime 3 2 := by decide
    have h33 : ¬ Nat.Coprime 3 3 := by decide
    have hmem : (2 : ℕ) ∉ ({3} : Finset ℕ) := by decide
    simp only [Finset.sum_insert hmem, Finset.sum_singleton, ite_eq_right h22,
      ite_eq_left h23, ite_eq_left h32, ite_eq_right h33, zero_add, add_zero]
  · intro m hm
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl <;> decide

end CoprimePairExamples
end
end GoldbachCircleToolkit.MobiusFactorFibersKit
