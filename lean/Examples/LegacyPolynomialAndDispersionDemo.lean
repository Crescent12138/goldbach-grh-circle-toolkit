/-
Copyright (c) 2026 Crescent12138. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Domain-sharded worked examples migrated from `lean/Examples.lean`:
Polynomial moment barriers, heavy-divisor fiber peeling, polynomial & Eisenstein energy, Weyl/Hua exponential sums, and Kloosterman/Weil bilinear dispersion.

Imported toolkit modules:
- `GoldbachCircleToolkit.PolynomialMomentBarrierKit`
- `GoldbachCircleToolkit.QuadraticStructuralDecompKit`
- `GoldbachCircleToolkit.PolynomialEnergyKit`
- `GoldbachCircleToolkit.WeylDifferencingHuaKit`
- `GoldbachCircleToolkit.KloostermanDispersionKit`
- `GoldbachCircleToolkit.WeilDispersionKit`

Pure Mathlib (zero GRH or external axioms).
-/
import GoldbachCircleToolkit.PolynomialMomentBarrierKit
import GoldbachCircleToolkit.QuadraticStructuralDecompKit
import GoldbachCircleToolkit.PolynomialEnergyKit
import GoldbachCircleToolkit.WeylDifferencingHuaKit
import GoldbachCircleToolkit.KloostermanDispersionKit
import GoldbachCircleToolkit.WeilDispersionKit

namespace GoldbachCircleToolkitExamples

open Finset GoldbachCircleToolkit ArithmeticFunction
open scoped BigOperators Classical

/-- Example 8a: Sharp 8th-moment barrier reproducing `#5624` Post 3 (`r = 4`, `α = 3 / 7`,
`η = 1 / 14`, `β = 17 / 3`, where `η + α β = 35 / 14 < 36 / 14 = 6 α`). -/
theorem quadraticThreeSeventhsBarrierDemo (C : ℝ) (hC : 0 < C) (N₀ : ℕ) :
    ∃ N : ℕ, N₀ ≤ N ∧ ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 N ∧
      C * (N : ℝ) ^ (1 / 14 : ℝ) * (A.card : ℝ) ^ (17 / 3 : ℝ) < (quadEnergy 4 A : ℝ) :=
  quadratic_moment_barrier_sharp (r := 4) (by decide) (α := 3 / 7)
    (by norm_num) (by norm_num) hC (by norm_num) N₀

/-- Example 8b: Universal 6th-moment (`r = 3`) barrier at `α = 3 / 7` (`η = 0`, `β = 11 / 3`),
showing even L⁶ black-box moment methods fail to break the quadratic `1 / 2` barrier. -/
theorem universalSixthMomentBarrierDemo (C : ℝ) (hC : 0 < C) (N₀ : ℕ) :
    ∃ N : ℕ, N₀ ≤ N ∧ ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 N ∧
      C * (N : ℝ) ^ (0 : ℝ) * (A.card : ℝ) ^ (11 / 3 : ℝ) < (quadEnergy 3 A : ℝ) :=
  universal_quadratic_moment_barrier (r := 3) (by decide) (α := 3 / 7)
    (by norm_num) (by norm_num) hC (by norm_num) N₀

/-- Example 12a: Repaired greedy heavy-divisor fiber peeling (`QuadraticStructuralDecompKit`):
any positive finite set decomposes into disjoint heavy congruence fibers (`|F_j| ≥ τ`, `d_j > D`)
plus a genuine fiber-bounded pseudorandom residue. -/
theorem heavyFiberPeelingDemo (A : Finset ℕ) (hpos : ∀ n ∈ A, 1 ≤ n) (D τ : ℕ) (hτ : 1 ≤ τ) :
    ∃ (fibers : List (ℕ × Finset ℕ)) (Apseudo : Finset ℕ),
      fibers.length * τ ≤ A.card ∧
      (∀ d : ℕ, D < d → (Apseudo.filter (fun n => d ∣ n)).card < τ) ∧
      A.card = (fibers.map (fun p => p.2.card)).sum + Apseudo.card := by
  obtain ⟨fibers, Apseudo, -, hlen, -, hpseudo, -, hsum⟩ :=
    heavy_divisor_fiber_peeling A hpos D τ hτ
  exact ⟨fibers, Apseudo, hlen, hpseudo, hsum⟩

/-- Example 12b: Shifted-AP non-resonance theorem (`QuadraticStructuralDecompKit`):
for an odd prime modulus `p ≥ 3 * L` and any nonzero residue `1 ≤ r₀ < p`, cubic (`r = 3`)
quadratic-sum collisions on `{r₀ + p * i | 0 ≤ i < L}` collapse to the 2D Vinogradov system. -/
theorem shiftedAPNoResonanceDemo {p r₀ L : ℕ} (hp : Nat.Prime p) (hp3 : 3 ≤ p)
    (hr₀1 : 1 ≤ r₀) (hr₀lt : r₀ < p) (hL : 3 * L ≤ p)
    (u v : Fin 3 → ℕ) (hu : ∀ j, u j < L) (hv : ∀ j, v j < L)
    (heq : ∑ j : Fin 3, (r₀ + p * u j) ^ 2 = ∑ j : Fin 3, (r₀ + p * v j) ^ 2) :
    (∑ j : Fin 3, u j = ∑ j : Fin 3, v j) ∧
      (∑ j : Fin 3, (u j) ^ 2 = ∑ j : Fin 3, (v j) ^ 2) := by
  have h2not : ¬ p ∣ 2 * r₀ := by
    intro hdvd
    rcases hp.dvd_mul.mp hdvd with h2 | hr
    · have : p ≤ 2 := Nat.le_of_dvd (by decide) h2
      omega
    · have : p ≤ r₀ := Nat.le_of_dvd (by omega) hr
      omega
  have hcop : Nat.Coprime (2 * r₀) p := (hp.coprime_iff_not_dvd.mpr h2not).symm
  have hres : 3 * L * Nat.gcd (2 * r₀) p ≤ p := by
    rw [hcop.gcd_eq_one, mul_one]
    exact hL
  exact shiftedAP_quadSum_inj_of_res_denom (by omega) hres u v hu hv heq

/-- Example 14a: Pure-Mathlib Eisenstein norm-divisor bound (`PolynomialEnergyKit`):
on ANY finite set `S ⊆ ℤ × ℤ`, at most `12` pairs satisfy `x² + x y + y² = 7`
(`6 * τ(7) = 6 * 2 = 12`). -/
theorem eisensteinNormSevenDemo (S : Finset (ℤ × ℤ)) :
    (S.filter (fun xy => xy.1 ^ 2 + xy.1 * xy.2 + xy.2 ^ 2 = 7)).card ≤ 12 := by
  have h := EisensteinInt.eisenstein_norm_pairs_card_le (M := 7) (by decide) S
  have h7 : 6 * (7 : ℕ).divisors.card = 12 := by decide
  simpa [h7] using h

/-- Example 14b: Universal polynomial `E₃` bound for `P(X) = X³` (`PolynomialEnergyKit`),
resolving the `#7153` `D = 0` branch with sharp `3 |A| E₂ + 4 T |A|⁴`. -/
theorem cubicEnergyBoundDemo (A : Finset ℤ) (T : ℕ)
    (hT : ∀ x₁ ∈ A, ∀ x₂ ∈ A, ∀ y₁ ∈ A, ∀ y₂ ∈ A,
      x₁ ^ 3 + x₂ ^ 3 ≠ y₁ ^ 3 + y₂ ^ 3 →
      (x₁ ^ 3 + x₂ ^ 3 - y₁ ^ 3 - y₂ ^ 3).natAbs.divisors.card ≤ T) :
    polyEnergy 3 (Polynomial.X ^ 3) A ≤
      3 * A.card * polyEnergy 2 (Polynomial.X ^ 3) A + 4 * T * A.card ^ 4 := by
  have hdeg : (Polynomial.X ^ 3 : Polynomial ℤ).natDegree = 3 := Polynomial.natDegree_X_pow 3
  have h := polyEnergy_three_le (Polynomial.X ^ 3 : Polynomial ℤ) (by omega) A T (by
    intro x₁ hx₁ x₂ hx₂ y₁ hy₁ y₂ hy₂ hne
    simp only [Polynomial.eval_pow, Polynomial.eval_X] at hne ⊢
    exact hT x₁ hx₁ x₂ hx₂ y₁ hy₁ y₂ hy₂ hne)
  rw [hdeg] at h
  exact h.trans_eq (by ring)

/-- Example 14c: Dual-regime `q_res`-cancellation (`PolynomialEnergyKit`):
combining mid-regime Engine A with Engine B cancels the resonant denominator `q_res`
IDENTICALLY, giving `F ≤ max (2 N^(1/3)) (2 N^(7/11) / d^(6/11))` uniformly for all residues `r₀`. -/
theorem dualRegimeShiftedAPDemo {F N d qres : ℝ}
    (hF : 0 ≤ F) (hN : 0 < N) (hd : 0 < d) (hq : 0 < qres)
    (hA : F ≤ N ^ (3 / 5 : ℝ) * qres ^ (2 / 5 : ℝ) / d ^ (4 / 5 : ℝ))
    (hB : F ≤ N ^ (1 / 3 : ℝ) + N ^ (2 / 3 : ℝ) / (d ^ (1 / 3 : ℝ) * qres ^ (1 / 3 : ℝ))) :
    F ≤ max (2 * N ^ (1 / 3 : ℝ)) (2 * N ^ (7 / 11 : ℝ) / d ^ (6 / 11 : ℝ)) := by
  have h := dualRegime_shiftedAP_fiber_bound_mid hF hN hd hq zero_lt_one zero_lt_one
    (by simpa using hA) (by simpa using hB)
  simpa [Real.one_rpow] using h

/-- Example 15a: Quadratic Weyl minor-arc bound for `P(X) = X²` on `[1, L]`
(`WeylDifferencingHuaKit`, zero divisor loss). -/
theorem weylQuadraticMinorArcDemo {L : ℕ} (hL : 1 ≤ L)
    {α : ℝ} {r : ℤ} {q : ℕ} (hq : 1 ≤ q) (hcop : Nat.Coprime r.natAbs q)
    (happrox : |α - (r : ℝ) / (q : ℝ)| ≤ 1 / (q : ℝ) ^ 2) :
    ‖weylSum (Polynomial.X ^ 2) 1 (L : ℤ) α‖ ^ 2 ≤
      (L : ℝ) + 4 * (2 * (q : ℝ) +
        (4 * (L : ℝ) ^ 2 / (q : ℝ)) * (1 + Real.log ((2 * L : ℕ) : ℝ)) +
        28 * (2 * ((2 * L : ℕ) : ℝ) + (q : ℝ)) * Real.log (1 + 2 * (q : ℝ))) := by
  have hdeg : (Polynomial.X ^ 2 : Polynomial ℤ).natDegree = 2 := Polynomial.natDegree_X_pow 2
  have hlc : (Polynomial.X ^ 2 : Polynomial ℤ).leadingCoeff = 1 :=
    (Polynomial.monic_X_pow 2).leadingCoeff
  have hcard : (Icc (1 : ℤ) (L : ℤ)).card ≤ L := by
    rw [Int.card_Icc]; omega
  have h := weyl_quadratic_minor_arc_bound (Polynomial.X ^ 2) hdeg hL hcard hq hcop happrox
  simp only [hlc, Int.natAbs_one, one_mul] at h
  have h4 : (2 : ℝ) * ((2 : ℕ) : ℝ) * (L : ℝ) ^ 2 / (q : ℝ) = 4 * (L : ℝ) ^ 2 / (q : ℝ) := by
    norm_num
  simpa only [h4] using h

/-- Example 15b: Cubic Hua 8th-moment bound for `P(X) = X³` on `[1, L]`
(`WeylDifferencingHuaKit`): `∫_0^1 ‖∑_{n=1}^L e(n³ α)‖^8 dα ≤ (432 + 144 T + 24 T²) * L^5`. -/
theorem huaCubicEighthMomentDemo {L T : ℕ} (hL : 1 ≤ L)
    (hT : ∀ m : ℕ, 1 ≤ m → m ≤ 4 * L ^ 3 → m.divisors.card ≤ T) :
    (∫ α in (0 : ℝ)..1, ‖weylSum (Polynomial.X ^ 3) 1 (L : ℤ) α‖ ^ 8) ≤
      (432 + 144 * (T : ℝ) + 24 * (T : ℝ) ^ 2) * (L : ℝ) ^ 5 := by
  have hdeg : (Polynomial.X ^ 3 : Polynomial ℤ).natDegree = 3 := Polynomial.natDegree_X_pow 3
  have hcard : (Icc (1 : ℤ) (L : ℤ)).card ≤ L := by
    rw [Int.card_Icc]; omega
  have hM : ∀ n ∈ Icc (1 : ℤ) (L : ℤ), ((Polynomial.X ^ 3 : Polynomial ℤ).eval n).natAbs ≤ L ^ 3 := by
    intro n hn
    simp only [mem_Icc, Polynomial.eval_pow, Polynomial.eval_X, Int.natAbs_pow] at hn ⊢
    exact Nat.pow_le_pow_left (by omega) 3
  exact hua_cubic_eighth_moment (Polynomial.X ^ 3) hdeg hL hcard hM hT

/-- Example 15c: Quartic (`deg P = 4`) Hua 16th-moment / 8-fold collision energy bound
(`WeylDifferencingHuaKit`): `(polyEnergy 8 (X^4) [1, L] : ℝ) ≤ huaConst 4 T 4 * L^12`. -/
theorem huaQuarticSixteenthEnergyDemo {L T : ℕ} (hL : 1 ≤ L)
    (hT : ∀ m : ℕ, 1 ≤ m → m ≤ 8 * L ^ 4 → m.divisors.card ≤ T) :
    (polyEnergy 8 (Polynomial.X ^ 4) (Icc (1 : ℤ) (L : ℤ)) : ℝ) ≤
      huaConst 4 T 4 * (L : ℝ) ^ 12 := by
  have hdeg : (Polynomial.X ^ 4 : Polynomial ℤ).natDegree = 4 := Polynomial.natDegree_X_pow 4
  have hcard : (Icc (1 : ℤ) (L : ℤ)).card ≤ L := by
    rw [Int.card_Icc]; omega
  have hM : ∀ n ∈ Icc (1 : ℤ) (L : ℤ), ((Polynomial.X ^ 4 : Polynomial ℤ).eval n).natAbs ≤ L ^ 4 := by
    intro n hn
    simp only [mem_Icc, Polynomial.eval_pow, Polynomial.eval_X, Int.natAbs_pow] at hn ⊢
    exact Nat.pow_le_pow_left (by omega) 4
  have h := hua_polyEnergy_all_degrees (Polynomial.X ^ 4) (by omega) hL hcard
    (j := 4) (by decide) (by omega) hM (by simpa using hT)
  rw [hdeg] at h
  simpa using h

/-- Example 16a: Explicit Pólya-Vinogradov character-sum bound for any primitive
Dirichlet character modulo `q ≥ 2` on `[M, M + L)` (`KloostermanDispersionKit`). -/
theorem polyaVinogradovPrimitiveDemo {q : ℕ} [NeZero q] (hq2 : 2 ≤ q)
    {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) (M L : ℕ) :
    ‖∑ n ∈ Ico M (M + L), χ (n : ZMod q)‖ ≤ Real.sqrt (q : ℝ) * (1 + Real.log (q : ℝ)) :=
  polya_vinogradov_primitive hq2 hχ M L

/-- Example 16b: Concrete squarefree composite-modulus Kloosterman bound at `q = 6`
(`KloostermanDispersionKit`): `‖S(1, 5; 6)‖ ≤ 4^(1/4) * 6^(3/4)` via CRT + Kloosterman 1926. -/
theorem kloostermanSquarefreeSixDemo :
    ‖kloostermanSum ((1 : ℤ) : ZMod 6) ((5 : ℤ) : ZMod 6)‖ ≤
      (4 : ℝ) ^ (1 / 4 : ℝ) * (6 : ℝ) ^ (3 / 4 : ℝ) := by
  have hsq6 : Squarefree (6 : ℕ) := by
    intro d hd
    have hle : d * d ≤ 6 := Nat.le_of_dvd (by decide) hd
    have hd_le : d ≤ 2 := by nlinarith
    have hd_cases : d = 0 ∨ d = 1 ∨ d = 2 := by omega
    rcases hd_cases with rfl | rfl | rfl
    · norm_num at hd
    · exact isUnit_one
    · norm_num at hd
  have h := kloostermanSum_norm_le_squarefree (q := 6) hsq6 (m := 1) (n := 5) (by decide) (by decide)
  have hdiv : (6 : ℕ).divisors.card = 4 := by decide
  rw [hdiv] at h
  simpa using h

/-- Example 16c: Beyond-square-root prime-modulus bilinear dispersion margin
(`KloostermanDispersionKit`): at `p ≤ X^(4/7) / L^(8/7)`, both the diagonal error `M`
and the Kloosterman off-diagonal error `M^(1/2) * p^(3/8)` beat the main-term scale
`X / p` by the factor `L` simultaneously. -/
theorem bilinearBeyondSqrtDemo {X p L : ℝ} (hX : 0 < X) (hp : 0 < p) (hL : 1 ≤ L)
    (hp_le : p ≤ X ^ (4 / 7 : ℝ) / L ^ (8 / 7 : ℝ)) :
    let M := X ^ (3 / 7 : ℝ) / L ^ (8 / 7 : ℝ)
    let N := X ^ (4 / 7 : ℝ) * L ^ (8 / 7 : ℝ)
    M * N = X ∧ M ≤ X / (p * L) ∧ M ^ (1 / 2 : ℝ) * p ^ (3 / 8 : ℝ) ≤ X / (p * L) :=
  bilinear_dispersion_beyond_sqrt_margin hX hp hL hp_le

/-- Example 20a: Global minor-arc shift-lift and small-modulus rescaling (`WeilDispersionKit`):
if `t` avoids major arcs `(Q, M)` with `q * M ≤ N` and `q * Q₁ ≤ Q`, then EVERY shifted point
`(h + t) / q` avoids major arcs `(Q, N)` AND `q * t` avoids major arcs `(Q₁, M / q)`. -/
theorem minorArcShiftLiftDemo {Q Q₁ q : ℕ} {M N t : ℝ}
    (hq : 1 ≤ q) (hM : 0 < M) (hN : 0 < N) (hqM : (q : ℝ) * M ≤ N) (hQ : q * Q₁ ≤ Q)
    (h : ℤ) (ht : ¬ inMajorArc Q M t) :
    ¬ inMajorArc Q N (((h : ℝ) + t) / (q : ℝ)) ∧
      ¬ inMajorArc Q₁ (M / (q : ℝ)) ((q : ℝ) * t) :=
  ⟨minorArc_shift_lift hq hM hN hqM h ht, small_q_minorArc_scale hq hM hQ ht⟩

/-- Example 20b: Unconditional prime-modulus twisted affine incomplete Kloosterman bound
(`WeilDispersionKit`, zero algebraic geometry): for `p = 7`, any nonzero `b, step : ZMod 7`,
any real frequency twist `γ : ℝ`, and any interval `[M₀, M₀ + L)`,
`‖twistedInvSum 7 b r₀ step γ M₀ L‖ ≤ 2^(1/4) * (2 L / 7^(1/4) + 7^(3/4) (1 + log 7))`. -/
theorem twistedKloostermanPrimeDemo {b : ZMod 7} (hb : b ≠ 0) (r₀ : ZMod 7)
    {step : ZMod 7} (hstep : step ≠ 0) (γ : ℝ) (M₀ L : ℕ) :
    ‖twistedInvSum 7 b r₀ step γ M₀ L‖ ≤
      (2 : ℝ) ^ (1 / 4 : ℝ) *
        (2 * (L : ℝ) / (7 : ℝ) ^ (1 / 4 : ℝ) +
          (7 : ℝ) ^ (3 / 4 : ℝ) * (1 + Real.log (7 : ℝ))) := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  exact twisted_incomplete_inv_sum_bound_prime hb r₀ hstep γ M₀ L

/-- Example 20c: Unconditional cross-modulus dispersion margins surpassing Bauer's `N^(7/30)`
record (`WeilDispersionKit`): elementary Kloosterman-1926 reaches `R₀ ≤ N^(2/7) / L^(4/7)`
and Weil's bound reaches `R₀ ≤ N^(1/3) / L^(2/3)` (and `N^(2/5) / L^(2/5)` for `M₁ < R₀`). -/
theorem weilDispersionOneThirdMarginDemo {N R₀ M₁ L : ℝ}
    (hN : 0 < N) (hR : 0 < R₀) (hL : 0 < L) (hM : M₁ ≤ N ^ (1 / 2 : ℝ)) :
    (R₀ ≤ N ^ (2 / 7 : ℝ) / L ^ (4 / 7 : ℝ) → M₁ * R₀ ^ (7 / 4 : ℝ) / N ≤ 1 / L) ∧
      (R₀ ≤ N ^ (1 / 3 : ℝ) / L ^ (2 / 3 : ℝ) → M₁ * R₀ ^ (3 / 2 : ℝ) / N ≤ 1 / L) :=
  ⟨fun hR27 => kloosterman1926_two_sevenths_margin hN hR hL hR27 hM,
   fun hR13 => (weil_one_third_and_two_fifths_margin hN hR hL).1 hR13 hM⟩

end GoldbachCircleToolkitExamples
