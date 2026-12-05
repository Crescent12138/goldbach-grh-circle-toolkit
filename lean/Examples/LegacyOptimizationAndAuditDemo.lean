/-
Copyright (c) 2026 Crescent12138. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Domain-sharded worked examples migrated from `lean/Examples.lean`:
Deterministic greedy hitting sets, junk-value L² guard counterexamples, finite-dimensional LP packing duality, Kovári-Sós-Turán & Sidon incidence bounds, Cauchy-Schwarz finite coverage, and weighted covariance quadratic forms.

Imported toolkit modules:
- `GoldbachCircleToolkit.GreedyHittingSet`
- `GoldbachCircleToolkit.JunkValueKit`
- `GoldbachCircleToolkit.LinearProgramPackingDualityKit`
- `GoldbachCircleToolkit.IncidenceCollinearityKit`
- `GoldbachCircleToolkit.FiniteCoverageKit`
- `GoldbachCircleToolkit.WeightedCovarianceKit`

Pure Mathlib (zero GRH or external axioms).
-/
import GoldbachCircleToolkit.GreedyHittingSet
import GoldbachCircleToolkit.JunkValueKit
import GoldbachCircleToolkit.LinearProgramPackingDualityKit
import GoldbachCircleToolkit.IncidenceCollinearityKit
import GoldbachCircleToolkit.FiniteCoverageKit
import GoldbachCircleToolkit.WeightedCovarianceKit

namespace GoldbachCircleToolkitExamples

open Finset GoldbachCircleToolkit ArithmeticFunction
open scoped BigOperators Classical

/-- Example 3: Deterministic greedy hitting set (`greedy_hitting_set`) on `U = {0, 1, 2, 3}`
and a 3-set family of size-2 subsets: `t = 2` greedy steps guarantee a hitting set of size `≤ 2`
that intersects EVERY set in the family (`3 * (1 - 2/4)^2 = 3/4 < 1`). -/
theorem greedyHittingSetDemo :
    let U : Finset ℕ := {0, 1, 2, 3}
    let F : Finset ℕ := {0, 1, 2}
    let S : ℕ → Finset ℕ := fun n =>
      if n = 0 then {0, 1} else if n = 1 then {1, 2} else {2, 3}
    ∃ B : Finset ℕ, B ⊆ U ∧ B.card ≤ 2 ∧ ∀ n ∈ F, ¬ Disjoint B (S n) := by
  intro U F S
  have hsub : ∀ n ∈ F, S n ⊆ U := by
    intro n hn
    simp only [F, mem_insert, mem_singleton] at hn
    rcases hn with rfl | rfl | rfl <;> decide
  have hsize : ∀ n ∈ F, 2 ≤ (S n).card := by
    intro n hn
    simp only [F, mem_insert, mem_singleton] at hn
    rcases hn with rfl | rfl | rfl <;> decide
  obtain ⟨B, hBU, hBcard, hbound⟩ :=
    greedy_hitting_set (U := U) (F := F) S hsub (d := 2) (by decide) (by decide) hsize (by decide) 2
  have hUcard : (U.card : ℝ) = 4 := by
    have : U.card = 4 := by decide
    exact_mod_cast this
  have hFcard : (F.card : ℝ) = 3 := by
    have : F.card = 3 := by decide
    exact_mod_cast this
  have hlt1 : ((F.filter (fun n => Disjoint B (S n))).card : ℝ) < 1 := by
    rw [hUcard, hFcard] at hbound
    linarith [hbound]
  have hzero : (F.filter (fun n => Disjoint B (S n))).card = 0 := by
    have : (F.filter (fun n => Disjoint B (S n))).card < 1 := by exact_mod_cast hlt1
    omega
  refine ⟨B, hBU, hBcard, fun n hn hdisj => ?_⟩
  have hpos : 0 < (F.filter (fun m => Disjoint B (S m))).card :=
    Finset.card_pos.mpr ⟨n, Finset.mem_filter.mpr ⟨hn, hdisj⟩⟩
  omega

/-- Example 22: Junk values (`JunkValueKit`): an L² hypothesis without a square-integrability
guard holds for `a · spike` at every scale `a` (the integral of a non-integrable function is `0`),
while the guarded `eLpNorm` form excludes the spike. -/
theorem junkValueDemo {δ : ℝ} (hδ : 0 < δ) :
    (∀ a : ℝ, ∫ t, (a * JunkValueKit.spike δ t) ^ 2 = 0) ∧
      MeasureTheory.eLpNorm (JunkValueKit.spike δ) 2 MeasureTheory.volume = ⊤ :=
  ⟨JunkValueKit.unguarded_l2_holds_at_every_scale hδ, JunkValueKit.spike_eLpNorm_two hδ⟩

/-- Example 23: Finite-dimensional LP weak duality, 2D strict-separation circulation exclusion,
and rotated unit-square projection width bounds (`LinearProgramPackingDualityKit`). -/
theorem lpPackingDualityDemo {ι κ : Type*} (I : Finset ι) (J : Finset κ)
    (A : ι → κ → ℝ) (b : ι → ℝ) (c : κ → ℝ) (x : κ → ℝ) (y : ι → ℝ)
    (hx : ∀ j ∈ J, 0 ≤ x j) (hy : ∀ i ∈ I, 0 ≤ y i)
    (hprimal : ∀ i ∈ I, ∑ j ∈ J, A i j * x j ≤ b i)
    (hdual : ∀ j ∈ J, c j ≤ ∑ i ∈ I, y i * A i j)
    {u w : ℝ × ℝ} (hu : u.1 ^ 2 + u.2 ^ 2 = 1) (hw : w.1 ^ 2 + w.2 ^ 2 = 1) :
    ∑ j ∈ J, c j * x j ≤ ∑ i ∈ I, b i * y i ∧
      1 ≤ LinearProgramPackingDuality.projWidth u w ∧
      LinearProgramPackingDuality.projWidth u w ≤ Real.sqrt 2 :=
  ⟨LinearProgramPackingDuality.lp_weak_duality_le I J A b c x y hx hy hprimal hdual,
    LinearProgramPackingDuality.one_le_projWidth hu hw,
    LinearProgramPackingDuality.projWidth_le_sqrt_two hu hw⟩

/-- Example 23: No-three-in-line Erdos prime parabola lower bound, Hall hyperbola,
Kovari-Sos-Turan `C_4`-free incidence bound, and exact Sidon additive energy
(`IncidenceCollinearityKit`). -/
theorem incidenceCollinearityDemo {p : ℕ} (hp : p.Prime)
    {α β : Type*} [DecidableEq α] [DecidableEq β]
    (L : Finset α) (R : Finset β) (E : Finset (α × β))
    (hE : E ⊆ L ×ˢ R)
    (hc4 : ∀ u1 ∈ L, ∀ u2 ∈ L, u1 ≠ u2 →
      (R.filter (fun v => (u1, v) ∈ E ∧ (u2, v) ∈ E)).card ≤ 1)
    {A : Finset ℤ} (hSid : IncidenceCollinearity.isSidon A) :
    (∃ S ⊆ Finset.Ico (0 : ℤ) (p : ℤ) ×ˢ Finset.Ico (0 : ℤ) (p : ℤ),
        IncidenceCollinearity.noThreeCollinear S ∧ S.card = p) ∧
      (E.card : ℝ) ≤ (R.card : ℝ) + (L.card : ℝ) * Real.sqrt (R.card : ℝ) ∧
      IncidenceCollinearity.additiveEnergy A = 2 * A.card ^ 2 - A.card :=
  ⟨IncidenceCollinearity.erdos_noThreeInLine_prime_lower hp,
    IncidenceCollinearity.kovari_sos_turan_c4_free_bound L R E hE hc4,
    IncidenceCollinearity.sidon_additive_energy_eq hSid⟩

/-- Example 23: bound the number of integers with at least one representation from the first
and second moments of their natural-number representation counts. -/
theorem positiveRepresentationCoverageDemo (candidates : Finset ℤ) (count : ℤ → ℕ) :
    (∑ n ∈ candidates, (count n : ℝ)) ^ 2 ≤
      ((candidates.filter (fun n => 0 < (count n : ℝ))).card : ℝ) *
        ∑ n ∈ candidates, (count n : ℝ) ^ 2 :=
  FiniteCoverage.positive_coverage_bound candidates (fun n => (count n : ℝ))
    (fun n _ => Nat.cast_nonneg (count n))

/-- Non-trivial regression example (`WeightedCovarianceKit`): weights `(1, 2, 1)` on
`c₀ = (0,0), c₁ = (1,0), c₂ = (0,2)` give total weight `4`, weighted mean `(1/2, 1/2)`,
and covariance quadratic form `a₀² - 2 a₀ a₁ + 3 a₁²` as a lower bound for any unknown
common shift `p` and test vector `a`. -/
theorem weightedCovarianceAtlasDemo (p a : Fin 2 → ℝ) :
    let w : Fin 3 → ℝ := ![1, 2, 1]
    let c : Fin 3 → (Fin 2 → ℝ) := ![ ![0, 0], ![1, 0], ![0, 2] ]
    WeightedCovariance.totalWeight Finset.univ w = 4 ∧
      WeightedCovariance.weightedMean Finset.univ w c = ![1 / 2, 1 / 2] ∧
      a 0 ^ 2 - 2 * a 0 * a 1 + 3 * a 1 ^ 2 ≤
        ∑ i : Fin 3, w i * (∑ k : Fin 2, a k * (p k + c i k)) ^ 2 := by
  intro w c
  have hW : WeightedCovariance.totalWeight Finset.univ w = 4 := by
    simp [WeightedCovariance.totalWeight, w, Fin.sum_univ_three]
    norm_num
  have hWpos : 0 < WeightedCovariance.totalWeight Finset.univ w := by
    rw [hW]
    norm_num
  refine ⟨hW, ?_, ?_⟩
  · ext k
    fin_cases k
    · simp [WeightedCovariance.weightedMean, hW, w, c, Fin.sum_univ_three]
      norm_num
    · simp [WeightedCovariance.weightedMean, hW, w, c, Fin.sum_univ_three]
      norm_num
  · have hq := WeightedCovariance.weighted_covariance_dot_quadratic_lower 2 Finset.univ w c p a hWpos
    rw [hW] at hq
    have hlhs :
        (2 * (4 : ℝ))⁻¹ *
            ∑ i : Fin 3, ∑ j : Fin 3, w i * w j * (∑ k : Fin 2, a k * (c i k - c j k)) ^ 2 =
          a 0 ^ 2 - 2 * a 0 * a 1 + 3 * a 1 ^ 2 := by
      simp [w, c, Fin.sum_univ_three, Fin.sum_univ_two]
      ring
    linarith

/-- Boundary examples (`WeightedCovarianceKit`): singleton sets and constant vectors
both have zero weighted covariance energy. -/
theorem weightedCovarianceBoundaryDemo {ι E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (i₀ : ι) (S : Finset ι) (w : ι → ℝ) (v : E) (c : ι → E) :
    WeightedCovariance.weightedCovarianceEnergy {i₀} w c = 0 ∧
      WeightedCovariance.weightedCovarianceEnergy S w (fun _ => v) = 0 := by
  simp [WeightedCovariance.weightedCovarianceEnergy]

end GoldbachCircleToolkitExamples
