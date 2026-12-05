/-
Copyright (c) 2026 Crescent12138. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Domain-sharded worked examples migrated from `lean/Examples.lean`:
Squarefree quadratic root counts, residue second & cross moments, mixed-radix representation products, residue-capacity safe-phase matching, and p-adic orbit/tame-extension indices.

Imported toolkit modules:
- `GoldbachCircleToolkit.FiniteQuadraticFibersKit`
- `GoldbachCircleToolkit.ResidueSecondMomentKit`
- `GoldbachCircleToolkit.MixedRadixRepresentationKit`
- `GoldbachCircleToolkit.ResidueCapacityMatchingKit`
- `GoldbachCircleToolkit.PadicOrbitIndexKit`
- `GoldbachCircleToolkit.ResidueCrossMomentKit`

Pure Mathlib (zero GRH or external axioms).
-/
import GoldbachCircleToolkit.FiniteQuadraticFibersKit
import GoldbachCircleToolkit.ResidueSecondMomentKit
import GoldbachCircleToolkit.MixedRadixRepresentationKit
import GoldbachCircleToolkit.ResidueCapacityMatchingKit
import GoldbachCircleToolkit.PadicOrbitIndexKit
import GoldbachCircleToolkit.ResidueCrossMomentKit

namespace GoldbachCircleToolkitExamples

open Finset GoldbachCircleToolkit ArithmeticFunction
open scoped BigOperators Classical

/-- The second moment of ordered representations over the even target class. -/
theorem residueSecondMomentDemo (P : Finset ℤ) :
    (∑ n ∈ (ResidueGoldbachMoment.sumSupport P P).filter
      (fun (n : ℤ) => (n : ZMod 2) = 0),
      (ResidueGoldbachMoment.representationCount P P n) ^ 2) =
    ∑ d ∈ ResidueGoldbachMoment.differenceSupport P, ∑ c : ZMod 2,
      ResidueGoldbachMoment.differenceCount (m := 2) P d c *
        ResidueGoldbachMoment.differenceCount (m := 2) P (-d) (-c) := by
  simpa only [zero_sub] using ResidueGoldbachMoment.residue_second_moment P P (0 : ZMod 2)

section MixedRadixExample

open MixedRadixRepresentation

private def exampleRadices : Fin 3 → ℕ := ![10, 7, 9]
private def exampleTarget : Fin 3 → ℕ := ![2, 1, 3]
private def exampleDigits : Fin 3 → Finset ℕ :=
  ![{0, 1, 2}, {0, 1}, {0, 1, 2, 3}]

/-- There are exactly 24 ordered sums with encoded target 222 in these three digit windows. -/
theorem mixedRadixTwentyFourDemo :
    (((Fintype.piFinset exampleDigits).product (Fintype.piFinset exampleDigits)).filter
      (fun p => encode 3 exampleRadices p.1 + encode 3 exampleRadices p.2 = 222)).card = 24 := by
  classical
  have htarget : ∀ i, exampleTarget i < exampleRadices i := by decide
  have hcarry : ∀ i, ∀ x ∈ exampleDigits i, ∀ y ∈ exampleDigits i,
      x + y < exampleRadices i := by
    intro i x hx y hy
    fin_cases i <;>
      simp [exampleDigits, exampleRadices, Finset.mem_insert, Finset.mem_singleton] at hx hy ⊢ <;>
      omega
  have h := digit_representation_product (R := ℕ) 3 exampleRadices exampleTarget
    exampleDigits exampleDigits (fun _ _ => 1) (fun _ _ => 1) htarget hcarry
  have hencode : encode 3 exampleRadices exampleTarget = 222 := by decide
  rw [hencode] at h
  simp [Finset.sum_const] at h
  exact h.trans (by decide)

end MixedRadixExample

/-- Example (ResidueCapacityMatchingKit): Erdős-1145-style residue-capacity parameters
(`K = 1567`, safety threshold `T = 784`, coprime moduli `p = 32`, `q = 27`, child factors
`3` and `2`, window length `W = 13`) always admit a simultaneous safe additive phase. -/
theorem residueCapacitySafePhaseDemo (oldA oldB : Finset ℕ) (U V x y R lo : ℕ)
    (hcapA : residueCap oldA 27 1567) (hcapB : residueCap oldB 32 1567)
    (hlo : lo + 12 ≤ R) :
    ∃ i < 13,
      residueCount oldA 81 ((U + 32 * (x + 27 * (lo + i))) % 81) ≤ 784 ∧
      residueCount oldB 64 ((V + 27 * (y + 32 * (R - (lo + i)))) % 64) ≤ 784 :=
  exists_safe_additive_phase oldA oldB (p := 32) (q := 27) (p' := 64) (q' := 81)
    (dA := 3) (dB := 2) (KA := 1567) (KB := 1567) (TA := 784) (TB := 784)
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) hcapA hcapB (by decide) (by decide)
    (by omega) (by decide)

/-- Example (ResidueCapacityMatchingKit): Same-scale coprime affine grids with
`(d₁, d₂, L₁) = (3, 2, 261)` and coprime `(p, q) = (32, 27)` have at most
`3 * 2 * 261 = 1566` ordered additive representations for every target `n`. -/
theorem coprimeAffineGridReprsDemo (U V L₂ n : ℕ) :
    (natSumReprs (affineGrid 3 261 27 32 U) (affineGrid 2 L₂ 32 27 V) n).card ≤ 1566 := by
  have h := natSumReprs_coprime_affineGrids_card_le (d₁ := 3) (d₂ := 2) (L₁ := 261) (L₂ := L₂)
    (p := 32) (q := 27) (U := U) (V := V) (by decide) (by decide) n
  simpa using h

/-- Example (ResidueCapacityMatchingKit): Any bijection `e : S ≃ T` between infinite sets
of positive natural numbers with `(Nat.dist a (e a)) ^ 2 ≤ 25 * min a (e a)` forces the
increasing-enumeration ratio `Nat.nth (· ∈ S) i / Nat.nth (· ∈ T) i` to converge to `1`. -/
theorem nthEquivRatioConvergenceDemo {S T : Set ℕ} (hS : S.Infinite) (hT : T.Infinite)
    (hTpos : ∀ b ∈ T, 0 < b) (e : S ≃ T)
    (he : ∀ a : S,
      (Nat.dist a.val (e a).val) ^ 2 ≤ 25 * a.val ∧
      (Nat.dist a.val (e a).val) ^ 2 ≤ 25 * (e a).val) :
    Filter.Tendsto (fun i => (Nat.nth (· ∈ S) i : ℝ) / (Nat.nth (· ∈ T) i : ℝ))
      Filter.atTop (nhds 1) := by
  apply tendsto_ratio_one_of_dist_sq_le (C := 25)
  · intro i
    exact hTpos _ (Nat.nth_mem_of_infinite hT i)
  · exact (Nat.nth_strictMono hT).tendsto_atTop
  · intro i
    exact (nth_dist_sq_le_of_equiv_sq hS hT e he i).trans (Nat.mul_le_mul_left 25 (min_le_right _ _))

/-- Example 23: Non-archimedean tame extension, Hensel primitive root, and diagonal `ℤ_p`-lattice
index (`PadicOrbitIndexKit`): for `p = 337` and `d = 7`, constructs a primitive `7`-th root in
`ℤ_337`, a degree-`7` complete ultrametric tame ramified extension `ℚ_337(337^(1/7))`, and computes
the exact index `337 ^ (∑ m, m.val) = 337 ^ 21` of the diagonal sublattice `∏_m 337^m ℤ_337`. -/
theorem padicOrbitIndexDemo :
    letI : Fact (Nat.Prime 337) := ⟨by norm_num⟩
    (∃ z : PadicInt 337, IsPrimitiveRoot z 7) ∧
      (padicIntDiagHom 337 (fun m : Fin 7 => m.val)).range.index = 337 ^ 21 ∧
      ∃ (E : Type) (_ : NontriviallyNormedField E) (_ : NormedAlgebra (Padic 337) E)
        (_ : CompleteSpace E) (_ : IsUltrametricDist E) (_ : CharZero E),
        Module.finrank (Padic 337) E = 7 ∧
        ∃ π₀ : E, π₀ ^ 7 = (337 : E) ∧ ‖π₀‖ = (337 : ℝ) ^ (-(1 : ℝ) / (7 : ℝ)) ∧
          ∀ x : E, ‖x‖ ≤ 1 →
            ∃ a : PadicInt 337, ‖x - algebraMap (Padic 337) E (a : Padic 337)‖ ≤ ‖π₀‖ := by
  let : Fact (Nat.Prime 337) := ⟨by norm_num⟩
  refine ⟨padicInt_exists_primitiveRoot 337 (by decide : 7 ∣ 337 - 1), ?_,
    exists_tame_ramified_padic_ext 337 7 (by decide)⟩
  rw [padicInt_diagSub_index]
  rfl

/-- Example 23a: count products of two possibly different weighted representation functions
whose target integer lies in a chosen parity class. -/
theorem residueCrossMomentTwoFamilyDemo (A B : Fin 2 → Finset ℤ)
    (f g : Fin 2 → ℤ → ℕ) (a : ZMod 2) :
    (∑ n ∈ (HigherResidueMoments.support (A 0) (B 0)).filter
      (fun (n : ℤ) => (n : ZMod 2) = a),
      ∏ i : Fin 2, HigherResidueMoments.representation (A i) (B i) (f i) (g i) n) =
    ∑ d ∈ HigherResidueMoments.differenceSupport A, ∑ c : ZMod 2,
      HigherResidueMoments.correlation A f d c *
        HigherResidueMoments.correlation B g (fun i => -d i) (a - c) :=
  HigherResidueMoments.cross_moment (k := 1) A B f g a

/-- Example 23b: folding two integer supports modulo a number larger than every cross distance
does not introduce extra pairs into their inner product. -/
theorem residueCrossMomentNoAliasingDemo {m : ℕ} [NeZero m]
    (s t : Finset ℤ) (f g : ℤ → ℕ)
    (short : ∀ i ∈ s, ∀ j ∈ t, (j - i).natAbs < m) :
    (∑ a : ZMod m, ResidueAliasing.folded s f a * ResidueAliasing.folded t g a) =
      ∑ n ∈ s ∩ t, f n * g n :=
  ResidueAliasing.folded_cross_moment_eq_diagonal_of_short_support s t f g short

/-- Exactly two residues modulo 15 have the same square as 3. -/
theorem squareRootCountFifteenDemo : SquarefreeQuadraticRoots.rootCard 15 3 = 2 := by
  change SquarefreeQuadraticRoots.rootCard (3*5) 3 = 2
  rw [SquarefreeQuadraticRoots.root_card_coprime_mul (by decide : Nat.Coprime 3 5)]
  rw [SquarefreeQuadraticRoots.root_card_odd_prime (by decide : Nat.Prime 3) (by decide),
      SquarefreeQuadraticRoots.root_card_odd_prime (by decide : Nat.Prime 5) (by decide)]
  decide

end GoldbachCircleToolkitExamples
