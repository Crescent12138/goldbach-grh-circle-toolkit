/-
Copyright (c) 2026 msqiqi10. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Pure-Mathlib formalization of:
  - Section 1: Binary representation uniqueness for sums of two powers of two
    and the exact diagonal quadruple count `2 * L ^ 2 - L` (Mechanism 2 diagonal
    accounting for L-goldbach-linnik-six-subpower-shift, Discussion #7134).
  - Section 2: Signed-shift Parseval identity on `[0, 1]` for arbitrary integer
    shifts `k : ℤ`, exact quartic Parseval decomposition of
    `∫_0^1 ‖S(α)‖^2 * ‖G(α)^2‖^2 dα` into diagonal `(2 * L^2 - L) * ∑ f(n)^2`
    plus strictly positive even off-diagonal shifts, and direct upper-sieve plug-in.
  - Section 3: Cubic-roots-of-unity 3-point Parseval identity and exact mod-3
    weighted fourth/sixth moment identities and lower bounds (`D₄`, `D₆` of
    `research_handoff/reports/k6_full_modulus_margin.md`).

Depends ONLY on Mathlib and GoldbachCircleToolkit.LinnikZeroDiagMajorantKit
(strictly standard foundations: [propext, Classical.choice, Quot.sound]).
Static-guard clean: no double quotes, no guillemets, no percent operator.
-/
import Mathlib
import GoldbachCircleToolkit.LinnikZeroDiagMajorantKit

section LinnikMechanism2Mod3KitSection

open Finset Real MeasureTheory Set
open scoped ComplexConjugate BigOperators

namespace GoldbachCircleToolkit

/-! ## Section 1: Binary Uniqueness & Exact Diagonal Count `2 * L ^ 2 - L` -/

private theorem two_pow_add_eq_of_le {a b c d : ℕ} (hab : a ≤ b) (hcd : c ≤ d)
    (heq : 2 ^ a + 2 ^ b = 2 ^ c + 2 ^ d) : a = c ∧ b = d := by
  have hbd : b = d := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 : 2 ^ a ≤ 2 ^ b := Nat.pow_le_pow_right (by decide) hab
      have h2 : 2 ^ (b + 1) ≤ 2 ^ d := Nat.pow_le_pow_right (by decide) hlt
      have h3 : 0 < 2 ^ c := by positivity
      have h4 : 2 ^ b + 2 ^ b = 2 ^ (b + 1) := by ring
      omega
    · have h1 : 2 ^ c ≤ 2 ^ d := Nat.pow_le_pow_right (by decide) hcd
      have h2 : 2 ^ (d + 1) ≤ 2 ^ b := Nat.pow_le_pow_right (by decide) hgt
      have h3 : 0 < 2 ^ a := by positivity
      have h4 : 2 ^ d + 2 ^ d = 2 ^ (d + 1) := by ring
      omega
  subst hbd
  have hac : 2 ^ a = 2 ^ c := by omega
  exact ⟨Nat.pow_right_injective (by decide : 2 ≤ 2) hac, rfl⟩

/-- Binary uniqueness for unordered pairs of powers of two:
`2 ^ a + 2 ^ b = 2 ^ c + 2 ^ d` iff `(a, b)` equals `(c, d)` or `(d, c)`. -/
theorem two_pow_add_eq_iff (a b c d : ℕ) :
    2 ^ a + 2 ^ b = 2 ^ c + 2 ^ d ↔ (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  constructor
  · intro heq
    rcases le_total a b with hab | hba
    · rcases le_total c d with hcd | hdc
      · exact Or.inl (two_pow_add_eq_of_le hab hcd heq)
      · have h := two_pow_add_eq_of_le hab hdc (by omega)
        exact Or.inr ⟨h.1, h.2⟩
    · rcases le_total c d with hcd | hdc
      · have h := two_pow_add_eq_of_le hba hcd (by omega)
        exact Or.inr ⟨h.2, h.1⟩
      · have h := two_pow_add_eq_of_le hba hdc (by omega)
        exact Or.inl ⟨h.2, h.1⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · ring

/-- Shifted-exponent version of binary uniqueness for pairs of powers of two. -/
theorem two_pow_shift_add_eq_iff (A a b c d : ℕ) :
    2 ^ (A + a) + 2 ^ (A + b) = 2 ^ (A + c) + 2 ^ (A + d) ↔
      (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  rw [two_pow_add_eq_iff]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact Or.inl ⟨by omega, by omega⟩
    · exact Or.inr ⟨by omega, by omega⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩

/-- The set of diagonal quadruples `((a, b), (c, d)) ∈ range L ^ 4` with `2^a + 2^b = 2^c + 2^d`. -/
def dyadicQuadDiag (L : ℕ) : Finset ((ℕ × ℕ) × (ℕ × ℕ)) :=
  ((range L ×ˢ range L) ×ˢ (range L ×ˢ range L)).filter
    (fun t => 2 ^ t.1.1 + 2 ^ t.1.2 = 2 ^ t.2.1 + 2 ^ t.2.2)

/-- Exact diagonal quadruple count `N₀(L) = 2 * L ^ 2 - L` for sums of two powers of two
in `Finset.range L`. -/
theorem dyadicQuadDiag_card (L : ℕ) : (dyadicQuadDiag L).card = 2 * L ^ 2 - L := by
  set U := (range L ×ˢ range L) ×ˢ (range L ×ˢ range L)
  set S1 := U.filter (fun t => t.1.1 = t.2.1 ∧ t.1.2 = t.2.2)
  set S2 := U.filter (fun t => t.1.1 = t.2.2 ∧ t.1.2 = t.2.1)
  have hunion : dyadicQuadDiag L = S1 ∪ S2 := by
    ext t
    simp only [dyadicQuadDiag, S1, S2, U, Finset.mem_union, Finset.mem_filter, two_pow_add_eq_iff]
    tauto
  have hS1 : S1.card = L * L := by
    have hcard : S1.card = (range L ×ˢ range L).card := by
      refine Finset.card_bij (fun t _ => t.1) ?_ ?_ ?_
      · intro t ht
        have hmem := (Finset.mem_filter.mp ht).1
        exact (Finset.mem_product.mp hmem).1
      · intro t1 ht1 t2 ht2 heq
        have h1 := (Finset.mem_filter.mp ht1).2
        have h2 := (Finset.mem_filter.mp ht2).2
        ext
        · exact congrArg Prod.fst heq
        · exact congrArg Prod.snd heq
        · rw [← h1.1, ← h2.1]; exact congrArg Prod.fst heq
        · rw [← h1.2, ← h2.2]; exact congrArg Prod.snd heq
      · intro p hp
        refine ⟨(p, p), ?_, rfl⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp, hp⟩, ⟨rfl, rfl⟩⟩
    rw [hcard, Finset.card_product, Finset.card_range]
  have hS2 : S2.card = L * L := by
    have hcard : S2.card = (range L ×ˢ range L).card := by
      refine Finset.card_bij (fun t _ => t.1) ?_ ?_ ?_
      · intro t ht
        have hmem := (Finset.mem_filter.mp ht).1
        exact (Finset.mem_product.mp hmem).1
      · intro t1 ht1 t2 ht2 heq
        have h1 := (Finset.mem_filter.mp ht1).2
        have h2 := (Finset.mem_filter.mp ht2).2
        ext
        · exact congrArg Prod.fst heq
        · exact congrArg Prod.snd heq
        · rw [← h1.2, ← h2.2]; exact congrArg Prod.snd heq
        · rw [← h1.1, ← h2.1]; exact congrArg Prod.fst heq
      · intro p hp
        refine ⟨(p, (p.2, p.1)), ?_, rfl⟩
        have hp' := Finset.mem_product.mp hp
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨hp, Finset.mem_product.mpr ⟨hp'.2, hp'.1⟩⟩, ⟨rfl, rfl⟩⟩
    rw [hcard, Finset.card_product, Finset.card_range]
  have hInter : (S1 ∩ S2).card = L := by
    have hcard : (S1 ∩ S2).card = (range L).card := by
      refine Finset.card_bij (fun t _ => t.1.1) ?_ ?_ ?_
      · intro t ht
        have hmem := (Finset.mem_filter.mp (Finset.mem_inter.mp ht).1).1
        exact (Finset.mem_product.mp (Finset.mem_product.mp hmem).1).1
      · intro t1 ht1 t2 ht2 heq
        have h1a := (Finset.mem_filter.mp (Finset.mem_inter.mp ht1).1).2
        have h1b := (Finset.mem_filter.mp (Finset.mem_inter.mp ht1).2).2
        have h2a := (Finset.mem_filter.mp (Finset.mem_inter.mp ht2).1).2
        have h2b := (Finset.mem_filter.mp (Finset.mem_inter.mp ht2).2).2
        ext <;> omega
      · intro a ha
        refine ⟨((a, a), (a, a)), ?_, rfl⟩
        have hU : ((a, a), (a, a)) ∈ U :=
          Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨ha, ha⟩, Finset.mem_product.mpr ⟨ha, ha⟩⟩
        exact Finset.mem_inter.mpr
          ⟨Finset.mem_filter.mpr ⟨hU, ⟨rfl, rfl⟩⟩, Finset.mem_filter.mpr ⟨hU, ⟨rfl, rfl⟩⟩⟩
    rw [hcard, Finset.card_range]
  have hadd := Finset.card_union_add_card_inter S1 S2
  rw [← hunion, hS1, hS2, hInter] at hadd
  have hsq : L ^ 2 = L * L := sq L
  omega

/-- Real upper bound on the diagonal quadruple count: `N₀(L) ≤ 2 * L ^ 2`. -/
theorem dyadicQuadDiag_card_le (L : ℕ) : ((dyadicQuadDiag L).card : ℝ) ≤ 2 * (L : ℝ) ^ 2 := by
  rw [dyadicQuadDiag_card]
  have h : 2 * L ^ 2 - L ≤ 2 * L ^ 2 := Nat.sub_le _ _
  exact_mod_cast h

/-! ## Section 2: Signed-Shift Parseval & Mechanism 2 Quartic `‖S * G^2‖^2` Bridge -/

/-- At zero shift, `diffCount N f 0` is the exact L² energy `∑_{n ≤ N} f(n)^2`. -/
theorem diffCount_zero (N : ℕ) (f : ℕ → ℝ) :
    diffCount N f 0 = ∑ n ∈ range (N + 1), f n ^ 2 := by
  unfold diffCount
  have hfilt : (range (N + 1)).filter (fun n => n + 0 ≤ N) = range (N + 1) := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [hfilt]
  refine Finset.sum_congr rfl fun n _ => ?_
  simp [sq]

/-- **Signed-Shift Parseval Identity**: for ANY integer shift `k : ℤ`,
`∫_0^1 ‖expPoly N f α‖^2 * e(k α) dα = (diffCount N f k.natAbs : ℂ)`. -/
theorem integral_normSq_expPoly_mul_phase_int (N : ℕ) (k : ℤ) (f : ℕ → ℝ) :
    (∫ α in (0 : ℝ)..1, ((‖expPoly N f α‖ ^ 2 : ℝ) : ℂ) * phase ((k : ℝ) * α)) =
      (diffCount N f k.natAbs : ℂ) := by
  by_cases hk : 0 ≤ k
  · have hcast : (k : ℝ) = ((k.natAbs : ℕ) : ℝ) := by
      have h1 : (k.natAbs : ℤ) = k := Int.natAbs_of_nonneg hk
      rw [← h1]
      simp
    rw [hcast]
    exact integral_normSq_expPoly_mul_phase N k.natAbs f
  · have hcast : (k : ℝ) = -((k.natAbs : ℕ) : ℝ) := by
      have hneg : k ≤ 0 := le_of_not_ge hk
      have h1 : (k.natAbs : ℤ) = -k := Int.ofNat_natAbs_of_nonpos hneg
      have h2 : k = -((k.natAbs : ℕ) : ℤ) := by omega
      rw [h2]
      simp
    have hcont : Continuous (fun α : ℝ =>
        ((‖expPoly N f α‖ ^ 2 : ℝ) : ℂ) * phase (((k.natAbs : ℕ) : ℝ) * α)) := by
      have h1 : Continuous (fun α : ℝ => ((‖expPoly N f α‖ ^ 2 : ℝ) : ℂ)) :=
        Complex.continuous_ofReal.comp ((continuous_expPoly N f).norm.pow 2)
      have h2 : Continuous (fun α : ℝ => phase (((k.natAbs : ℤ) : ℝ) * α)) :=
        continuous_phase_mul (k.natAbs : ℤ)
      exact h1.mul (by simpa using h2)
    have hconj_fn : (fun α : ℝ => ((‖expPoly N f α‖ ^ 2 : ℝ) : ℂ) * phase ((k : ℝ) * α)) =
        fun α : ℝ => Complex.conjCLE.toContinuousLinearMap
          (((‖expPoly N f α‖ ^ 2 : ℝ) : ℂ) * phase (((k.natAbs : ℕ) : ℝ) * α)) := by
      ext α
      simp only [ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, map_mul,
        Complex.conj_ofReal, ← phase_neg, hcast]
      congr 2
      ring
    rw [hconj_fn,
      Complex.conjCLE.toContinuousLinearMap.intervalIntegral_comp_comm
        (hcont.intervalIntegrable (μ := volume) 0 1),
      integral_normSq_expPoly_mul_phase N k.natAbs f]
    simp

/-- Full dyadic exponential sum `G(α) = ∑_{j < L} e(2^{A + j} α)`. -/
noncomputable def dyadicSum (A L : ℕ) (α : ℝ) : ℂ :=
  ∑ j ∈ range L, phase (((2 ^ (A + j) : ℕ) : ℝ) * α)

theorem continuous_dyadicSum (A L : ℕ) : Continuous (dyadicSum A L) := by
  unfold dyadicSum phase
  fun_prop

private theorem intervalIntegral_finset_sum_01_aux {ι E : Type*} [DecidableEq ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (s : Finset ι) (f : ι → ℝ → E) (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume 0 1) :
    (∫ α in (0 : ℝ)..1, ∑ i ∈ s, f i α) = ∑ i ∈ s, ∫ α in (0 : ℝ)..1, f i α := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hsum : (fun α => ∑ i ∈ insert a s, f i α) = fun α => f a α + ∑ i ∈ s, f i α := by
      ext α
      exact Finset.sum_insert ha
    have hs_int : IntervalIntegrable (fun α => ∑ i ∈ s, f i α) volume 0 1 := by
      have h0 : IntervalIntegrable (∑ i ∈ s, f i) volume 0 1 :=
        IntervalIntegrable.sum s fun i hi => hf i (mem_insert_of_mem hi)
      have heq : (∑ i ∈ s, f i) = fun α => ∑ i ∈ s, f i α := by
        ext α
        exact Finset.sum_apply α s f
      rwa [heq] at h0
    rw [hsum, intervalIntegral.integral_add (hf a (mem_insert_self a s)) hs_int,
      ih (fun i hi => hf i (mem_insert_of_mem hi)), Finset.sum_insert ha]

private theorem dyadicSum_sq_eq (A L : ℕ) (α : ℝ) :
    (dyadicSum A L α) ^ 2 =
      ∑ p ∈ range L ×ˢ range L,
        phase (((2 ^ (A + p.1) + 2 ^ (A + p.2) : ℕ) : ℝ) * α) := by
  unfold dyadicSum
  rw [sq, sum_mul_sum, ← sum_product']
  refine Finset.sum_congr rfl fun ⟨a, b⟩ _ => ?_
  rw [← phase_add]
  congr 1
  push_cast
  ring

private theorem normSq_dyadicSum_sq_eq (A L : ℕ) (α : ℝ) :
    ((‖(dyadicSum A L α) ^ 2‖ ^ 2 : ℝ) : ℂ) =
      ∑ t ∈ (range L ×ˢ range L) ×ˢ (range L ×ˢ range L),
        phase (((((2 ^ (A + t.1.1) + 2 ^ (A + t.1.2) : ℕ) : ℤ) -
          ((2 ^ (A + t.2.1) + 2 ^ (A + t.2.2) : ℕ) : ℤ) : ℤ) : ℝ) * α) := by
  rw [Complex.ofReal_pow, ← Complex.mul_conj', dyadicSum_sq_eq]
  rw [map_sum, sum_mul_sum, ← sum_product']
  refine Finset.sum_congr rfl fun ⟨⟨a, b⟩, ⟨c, d⟩⟩ _ => ?_
  rw [← phase_neg, ← phase_add]
  congr 1
  push_cast
  ring

/-- **Mechanism 2 Exact Quartic Parseval Identity**:
`∫_0^1 ‖S(α)‖^2 * ‖G(α)^2‖^2 dα` splits into the exact diagonal term
`(2 * L^2 - L) * ∑_{n ≤ N} f(n)^2` plus the sum of `diffCount N f |2^{A+a}+2^{A+b}-2^{A+c}-2^{A+d}|`
over all off-diagonal quadruples `2^a + 2^b ≠ 2^c + 2^d`. -/
theorem integral_normSq_expPoly_mul_normSq_dyadicSq (N A L : ℕ) (f : ℕ → ℝ) :
    (∫ α in (0 : ℝ)..1, ‖expPoly N f α‖ ^ 2 * ‖(dyadicSum A L α) ^ 2‖ ^ 2) =
      ((2 * L ^ 2 - L : ℕ) : ℝ) * (∑ n ∈ range (N + 1), f n ^ 2) +
      ∑ t ∈ ((range L ×ˢ range L) ×ˢ (range L ×ˢ range L)).filter
          (fun t => 2 ^ t.1.1 + 2 ^ t.1.2 ≠ 2 ^ t.2.1 + 2 ^ t.2.2),
        diffCount N f
          ((((2 ^ (A + t.1.1) + 2 ^ (A + t.1.2) : ℕ) : ℤ) -
            ((2 ^ (A + t.2.1) + 2 ^ (A + t.2.2) : ℕ) : ℤ)).natAbs) := by
  set U := (range L ×ˢ range L) ×ˢ (range L ×ˢ range L)
  set shiftZ : (ℕ × ℕ) × (ℕ × ℕ) → ℤ := fun t =>
    ((2 ^ (A + t.1.1) + 2 ^ (A + t.1.2) : ℕ) : ℤ) -
    ((2 ^ (A + t.2.1) + 2 ^ (A + t.2.2) : ℕ) : ℤ)
  have hcomplex :
      (∫ α in (0 : ℝ)..1,
          ((‖expPoly N f α‖ ^ 2 * ‖(dyadicSum A L α) ^ 2‖ ^ 2 : ℝ) : ℂ)) =
        ∑ t ∈ U, (diffCount N f (shiftZ t).natAbs : ℂ) := by
    have hexp : ∀ α : ℝ,
        ((‖expPoly N f α‖ ^ 2 * ‖(dyadicSum A L α) ^ 2‖ ^ 2 : ℝ) : ℂ) =
          ∑ t ∈ U, ((‖expPoly N f α‖ ^ 2 : ℝ) : ℂ) * phase (((shiftZ t : ℤ) : ℝ) * α) := by
      intro α
      rw [Complex.ofReal_mul, normSq_dyadicSum_sq_eq A L α, Finset.mul_sum]
    simp_rw [hexp]
    rw [intervalIntegral_finset_sum_01_aux]
    · refine Finset.sum_congr rfl fun t _ => ?_
      exact integral_normSq_expPoly_mul_phase_int N (shiftZ t) f
    · intro t _
      have hc1 : Continuous (fun α : ℝ => ((‖expPoly N f α‖ ^ 2 : ℝ) : ℂ)) :=
        Complex.continuous_ofReal.comp ((continuous_expPoly N f).norm.pow 2)
      have hc2 : Continuous (fun α : ℝ => phase (((shiftZ t : ℤ) : ℝ) * α)) :=
        continuous_phase_mul (shiftZ t)
      exact (hc1.mul hc2).intervalIntegrable 0 1
  have hcont_real : Continuous (fun α : ℝ =>
      ‖expPoly N f α‖ ^ 2 * ‖(dyadicSum A L α) ^ 2‖ ^ 2) :=
    ((continuous_expPoly N f).norm.pow 2).mul (((continuous_dyadicSum A L).pow 2).norm.pow 2)
  have hre : (∫ α in (0 : ℝ)..1, ‖expPoly N f α‖ ^ 2 * ‖(dyadicSum A L α) ^ 2‖ ^ 2) =
      ∑ t ∈ U, diffCount N f (shiftZ t).natAbs := by
    have h1 := congrArg Complex.re hcomplex
    have h2 : (∫ α in (0 : ℝ)..1,
        ((‖expPoly N f α‖ ^ 2 * ‖(dyadicSum A L α) ^ 2‖ ^ 2 : ℝ) : ℂ)).re =
        ∫ α in (0 : ℝ)..1, ‖expPoly N f α‖ ^ 2 * ‖(dyadicSum A L α) ^ 2‖ ^ 2 := by
      have hcomm := Complex.reCLM.intervalIntegral_comp_comm
        (f := fun α : ℝ => ((‖expPoly N f α‖ ^ 2 * ‖(dyadicSum A L α) ^ 2‖ ^ 2 : ℝ) : ℂ))
        ((Complex.continuous_ofReal.comp hcont_real).intervalIntegrable (μ := volume) 0 1)
      change Complex.reCLM (∫ α in (0 : ℝ)..1,
        ((‖expPoly N f α‖ ^ 2 * ‖(dyadicSum A L α) ^ 2‖ ^ 2 : ℝ) : ℂ)) = _
      rw [← hcomm]
      simp only [Complex.reCLM_apply, Complex.ofReal_re]
    rw [h2, Complex.re_sum] at h1
    simpa using h1
  rw [hre]
  rw [← Finset.sum_filter_add_sum_filter_not U
    (fun t => 2 ^ t.1.1 + 2 ^ t.1.2 = 2 ^ t.2.1 + 2 ^ t.2.2)]
  congr 1
  have hdiag : ∀ t ∈ U.filter (fun t => 2 ^ t.1.1 + 2 ^ t.1.2 = 2 ^ t.2.1 + 2 ^ t.2.2),
      diffCount N f (shiftZ t).natAbs = ∑ n ∈ range (N + 1), f n ^ 2 := by
    intro t ht
    have heq := (mem_filter.mp ht).2
    have hshift0 : shiftZ t = 0 := by
      dsimp only [shiftZ]
      have hnat : 2 ^ (A + t.1.1) + 2 ^ (A + t.1.2) = 2 ^ (A + t.2.1) + 2 ^ (A + t.2.2) := by
        rw [two_pow_shift_add_eq_iff, ← two_pow_add_eq_iff]
        exact heq
      omega
    rw [hshift0]
    exact diffCount_zero N f
  rw [Finset.sum_congr rfl hdiag, Finset.sum_const, nsmul_eq_mul]
  change ((dyadicQuadDiag L).card : ℝ) * (∑ n ∈ range (N + 1), f n ^ 2) = _
  rw [dyadicQuadDiag_card]

private theorem shift_natAbs_pos_and_even {A a b c d : ℕ} (hA : 1 ≤ A)
    (hne : 2 ^ a + 2 ^ b ≠ 2 ^ c + 2 ^ d) :
    1 ≤ ((((2 ^ (A + a) + 2 ^ (A + b) : ℕ) : ℤ) -
          ((2 ^ (A + c) + 2 ^ (A + d) : ℕ) : ℤ)).natAbs) ∧
    Even ((((2 ^ (A + a) + 2 ^ (A + b) : ℕ) : ℤ) -
           ((2 ^ (A + c) + 2 ^ (A + d) : ℕ) : ℤ)).natAbs) := by
  have hneA : 2 ^ (A + a) + 2 ^ (A + b) ≠ 2 ^ (A + c) + 2 ^ (A + d) := by
    intro h
    exact hne ((two_pow_add_eq_iff a b c d).mpr ((two_pow_shift_add_eq_iff A a b c d).mp h))
  set z : ℤ := ((2 ^ (A + a) + 2 ^ (A + b) : ℕ) : ℤ) -
    ((2 ^ (A + c) + 2 ^ (A + d) : ℕ) : ℤ)
  have hz0 : z ≠ 0 := by
    dsimp only [z]
    omega
  have hpos : 1 ≤ z.natAbs := Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hz0)
  have hdvd2 : ∀ k : ℕ, 2 ∣ 2 ^ (A + k) := fun k =>
    (dvd_pow_self 2 (by omega : A ≠ 0)).trans (Nat.pow_dvd_pow 2 (by omega))
  have h2z : (2 : ℤ) ∣ z := by
    dsimp only [z]
    have h1 : (2 : ℤ) ∣ ((2 ^ (A + a) + 2 ^ (A + b) : ℕ) : ℤ) := by
      exact_mod_cast dvd_add (hdvd2 a) (hdvd2 b)
    have h2 : (2 : ℤ) ∣ ((2 ^ (A + c) + 2 ^ (A + d) : ℕ) : ℤ) := by
      exact_mod_cast dvd_add (hdvd2 c) (hdvd2 d)
    exact dvd_sub h1 h2
  have hev : Even z.natAbs := by
    rw [even_iff_two_dvd]
    exact Int.natCast_dvd.mp h2z
  exact ⟨hpos, hev⟩

/-- **Mechanism 2 Upper-Sieve Bridge**:
Given any upper-sieve bound `diffCount N f h ≤ (C₁ / 2) * sing h * N` on positive even shifts `h`,
`∫_0^1 ‖S(α)‖^2 * ‖G(α)^2‖^2 dα` is bounded by the exact `O(L^2)` diagonal term
`(2 * L^2 - L) * ∑ f(n)^2` plus `(C₁ / 2) * N` times the off-diagonal singular-series sum.
In particular, normalizing by `N * L^4` makes the diagonal cost `O(log N / L^2) → 0`
for every fixed `ε > 0` (and even subpolynomial `L ≫ (log N)^(1/2 + δ)`). -/
theorem integral_normSq_expPoly_mul_normSq_dyadicSq_upper_sieve {N A L : ℕ}
    (hA : 1 ≤ A) (f : ℕ → ℝ) (C₁ : ℝ) (sing : ℕ → ℝ)
    (hsieve : ∀ h : ℕ, 1 ≤ h → Even h → diffCount N f h ≤ (C₁ / 2) * sing h * (N : ℝ)) :
    (∫ α in (0 : ℝ)..1, ‖expPoly N f α‖ ^ 2 * ‖(dyadicSum A L α) ^ 2‖ ^ 2) ≤
      ((2 * L ^ 2 - L : ℕ) : ℝ) * (∑ n ∈ range (N + 1), f n ^ 2) +
      (C₁ / 2) *
        (∑ t ∈ ((range L ×ˢ range L) ×ˢ (range L ×ˢ range L)).filter
            (fun t => 2 ^ t.1.1 + 2 ^ t.1.2 ≠ 2 ^ t.2.1 + 2 ^ t.2.2),
          sing ((((2 ^ (A + t.1.1) + 2 ^ (A + t.1.2) : ℕ) : ℤ) -
                 ((2 ^ (A + t.2.1) + 2 ^ (A + t.2.2) : ℕ) : ℤ)).natAbs)) * (N : ℝ) := by
  rw [integral_normSq_expPoly_mul_normSq_dyadicSq]
  gcongr
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun t ht => ?_
  have hne := (mem_filter.mp ht).2
  obtain ⟨hpos, hev⟩ := shift_natAbs_pos_and_even hA hne
  exact hsieve _ hpos hev

/-! ## Section 3: Mod-3 Cubic-Roots-of-Unity Moment Identities & Lower Bounds (`D₄`, `D₆`) -/

/-- Primitive third root of unity `ω = exp(2πi / 3)`. -/
noncomputable def omega3 : ℂ := phase ((1 : ℝ) / 3)

theorem omega3_cube : omega3 ^ 3 = 1 := by
  unfold omega3 phase
  rw [← Complex.exp_nat_mul]
  have h : ((3 : ℕ) : ℂ) * (((2 * Real.pi * ((1 : ℝ) / 3) : ℝ) : ℂ) * Complex.I) =
      2 * (Real.pi : ℂ) * Complex.I := by
    push_cast
    ring
  rw [h]
  exact Complex.exp_two_pi_mul_I

theorem omega3_ne_one : omega3 ≠ 1 := by
  intro h
  have him : omega3.im = 0 := by rw [h]; simp
  unfold omega3 phase at him
  rw [Complex.exp_ofReal_mul_I_im] at him
  have harg : 2 * Real.pi * ((1 : ℝ) / 3) = 2 * Real.pi / 3 := by ring
  rw [harg] at him
  have hpos : 0 < Real.sin (2 * Real.pi / 3) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  linarith

theorem omega3_sum_zero : 1 + omega3 + omega3 ^ 2 = 0 := by
  have hfac : (omega3 - 1) * (1 + omega3 + omega3 ^ 2) = 0 := by
    calc (omega3 - 1) * (1 + omega3 + omega3 ^ 2)
        = omega3 ^ 3 - 1 := by ring
      _ = 1 - 1 := by rw [omega3_cube]
      _ = 0 := sub_self 1
  exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr omega3_ne_one)

theorem norm_omega3 : ‖omega3‖ = 1 := norm_phase _

theorem conj_omega3 : conj omega3 = omega3 ^ 2 := by
  have h1 : omega3 * conj omega3 = 1 := by
    rw [Complex.mul_conj', norm_omega3]
    norm_num
  calc conj omega3 = 1 * conj omega3 := (one_mul _).symm
    _ = omega3 ^ 3 * conj omega3 := by rw [omega3_cube]
    _ = omega3 ^ 2 * (omega3 * conj omega3) := by ring
    _ = omega3 ^ 2 := by rw [h1, mul_one]

theorem conj_omega3_sq : conj (omega3 ^ 2) = omega3 := by
  have h := congrArg conj conj_omega3
  simpa using h.symm

/-- **Exact 3-Point DFT Parseval Identity**:
`‖a + b + c‖^2 + ‖a + ω b + ω^2 c‖^2 + ‖a + ω^2 b + ω c‖^2 = 3 * (‖a‖^2 + ‖b‖^2 + ‖c‖^2)`. -/
theorem sum_mod3_normSq_eq (a b c : ℂ) :
    ‖a + b + c‖ ^ 2 + ‖a + omega3 * b + omega3 ^ 2 * c‖ ^ 2 +
      ‖a + omega3 ^ 2 * b + omega3 * c‖ ^ 2 =
    3 * (‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2) := by
  have hC : (((‖a + b + c‖ ^ 2 + ‖a + omega3 * b + omega3 ^ 2 * c‖ ^ 2 +
      ‖a + omega3 ^ 2 * b + omega3 * c‖ ^ 2 : ℝ) : ℂ)) =
      (((3 * (‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2) : ℝ) : ℂ)) := by
    push_cast
    simp only [← Complex.mul_conj']
    simp only [map_add, map_mul, conj_omega3, conj_omega3_sq]
    have hw3 : omega3 ^ 3 = 1 := omega3_cube
    have hw4 : omega3 ^ 4 = omega3 := by
      calc omega3 ^ 4 = omega3 ^ 3 * omega3 := by ring
        _ = omega3 := by rw [hw3, one_mul]
    have hsum : 1 + omega3 + omega3 ^ 2 = 0 := omega3_sum_zero
    linear_combination
      (a * conj b + b * conj a + a * conj c + c * conj a + b * conj c + c * conj b) * hsum +
      (b * conj c + c * conj b) * hw4 +
      (2 * (b * conj b + c * conj c)) * hw3
  exact_mod_cast hC

/-- Weighted mod-3 translation-triple moment
`D_{2k}(x, y) = ‖x + y‖^{2k} + (1/4)‖ω x + ω^2 y‖^{2k} + (1/4)‖ω^2 x + ω y‖^{2k}`
from `research_handoff/reports/k6_full_modulus_margin.md`. -/
noncomputable def mod3Moment (k : ℕ) (x y : ℂ) : ℝ :=
  ‖x + y‖ ^ (2 * k) +
    (1 / 4 : ℝ) * ‖omega3 * x + omega3 ^ 2 * y‖ ^ (2 * k) +
    (1 / 4 : ℝ) * ‖omega3 ^ 2 * x + omega3 * y‖ ^ (2 * k)

/-- **Exact Mod-3 Fourth Moment Identity** (`D₄`):
`mod3Moment 2 x y = (3 / 4) * (‖x + y‖^4 + ‖x‖^4 + 4 ‖x‖^2 ‖y‖^2 + ‖y‖^4)`. -/
theorem mod3Moment_two_eq (x y : ℂ) :
    mod3Moment 2 x y =
      (3 / 4 : ℝ) * (‖x + y‖ ^ 4 + ‖x‖ ^ 4 + 4 * ‖x‖ ^ 2 * ‖y‖ ^ 2 + ‖y‖ ^ 4) := by
  have hw3 : omega3 ^ 3 = 1 := omega3_cube
  have hw4 : omega3 ^ 4 = omega3 := by
    calc omega3 ^ 4 = omega3 ^ 3 * omega3 := by ring
      _ = omega3 := by rw [hw3, one_mul]
  have hz0 : (x + y) ^ 2 = 2 * x * y + y ^ 2 + x ^ 2 := by ring
  have hz1 : (omega3 * x + omega3 ^ 2 * y) ^ 2 =
      2 * x * y + omega3 * y ^ 2 + omega3 ^ 2 * x ^ 2 := by
    linear_combination (2 * x * y) * hw3 + y ^ 2 * hw4
  have hz2 : (omega3 ^ 2 * x + omega3 * y) ^ 2 =
      2 * x * y + omega3 ^ 2 * y ^ 2 + omega3 * x ^ 2 := by
    linear_combination (2 * x * y) * hw3 + x ^ 2 * hw4
  have hsum := sum_mod3_normSq_eq (2 * x * y) (y ^ 2) (x ^ 2)
  rw [← hz0, ← hz1, ← hz2] at hsum
  simp only [norm_pow, norm_mul, Complex.norm_ofNat] at hsum
  unfold mod3Moment
  norm_num
  nlinarith

/-- **Exact Mod-3 Sixth Moment Identity** (`D₆`):
`mod3Moment 3 x y = (3 / 4) * (‖x + y‖^6 + ‖x^3 + y^3‖^2 + 9 ‖x‖^4 ‖y‖^2 + 9 ‖x‖^2 ‖y‖^4)`. -/
theorem mod3Moment_three_eq (x y : ℂ) :
    mod3Moment 3 x y =
      (3 / 4 : ℝ) * (‖x + y‖ ^ 6 + ‖x ^ 3 + y ^ 3‖ ^ 2 +
        9 * ‖x‖ ^ 4 * ‖y‖ ^ 2 + 9 * ‖x‖ ^ 2 * ‖y‖ ^ 4) := by
  have hw3 : omega3 ^ 3 = 1 := omega3_cube
  have hw4 : omega3 ^ 4 = omega3 := by
    calc omega3 ^ 4 = omega3 ^ 3 * omega3 := by ring
      _ = omega3 := by rw [hw3, one_mul]
  have hw5 : omega3 ^ 5 = omega3 ^ 2 := by
    calc omega3 ^ 5 = omega3 ^ 3 * omega3 ^ 2 := by ring
      _ = omega3 ^ 2 := by rw [hw3, one_mul]
  have hw6 : omega3 ^ 6 = 1 := by
    calc omega3 ^ 6 = (omega3 ^ 3) ^ 2 := by ring
      _ = 1 := by rw [hw3, one_pow]
  have hz0 : (x + y) ^ 3 = (x ^ 3 + y ^ 3) + 3 * x ^ 2 * y + 3 * x * y ^ 2 := by ring
  have hz1 : (omega3 * x + omega3 ^ 2 * y) ^ 3 =
      (x ^ 3 + y ^ 3) + omega3 * (3 * x ^ 2 * y) + omega3 ^ 2 * (3 * x * y ^ 2) := by
    linear_combination x ^ 3 * hw3 + y ^ 3 * hw6 + (3 * x ^ 2 * y) * hw4 + (3 * x * y ^ 2) * hw5
  have hz2 : (omega3 ^ 2 * x + omega3 * y) ^ 3 =
      (x ^ 3 + y ^ 3) + omega3 ^ 2 * (3 * x ^ 2 * y) + omega3 * (3 * x * y ^ 2) := by
    linear_combination x ^ 3 * hw6 + y ^ 3 * hw3 + (3 * x ^ 2 * y) * hw5 + (3 * x * y ^ 2) * hw4
  have hsum := sum_mod3_normSq_eq (x ^ 3 + y ^ 3) (3 * x ^ 2 * y) (3 * x * y ^ 2)
  rw [← hz0, ← hz1, ← hz2] at hsum
  have hn1 : ‖(x + y) ^ 3‖ ^ 2 = ‖x + y‖ ^ 6 := by rw [norm_pow]; ring
  have hn2 : ‖(omega3 * x + omega3 ^ 2 * y) ^ 3‖ ^ 2 =
      ‖omega3 * x + omega3 ^ 2 * y‖ ^ 6 := by rw [norm_pow]; ring
  have hn3 : ‖(omega3 ^ 2 * x + omega3 * y) ^ 3‖ ^ 2 =
      ‖omega3 ^ 2 * x + omega3 * y‖ ^ 6 := by rw [norm_pow]; ring
  have hm1 : ‖3 * x ^ 2 * y‖ ^ 2 = 9 * ‖x‖ ^ 4 * ‖y‖ ^ 2 := by
    simp only [norm_mul, norm_pow, Complex.norm_ofNat]
    ring
  have hm2 : ‖3 * x * y ^ 2‖ ^ 2 = 9 * ‖x‖ ^ 2 * ‖y‖ ^ 4 := by
    simp only [norm_mul, norm_pow, Complex.norm_ofNat]
    ring
  rw [hn1, hn2, hn3, hm1, hm2] at hsum
  unfold mod3Moment
  norm_num
  nlinarith

private theorem abs_sub_norm_le_norm_add (x y : ℂ) : |‖x‖ - ‖y‖| ≤ ‖x + y‖ := by
  have h := abs_norm_sub_norm_le x (-y)
  simpa using h

/-- **Mod-3 Fourth Moment Lower Bound**:
`mod3Moment 2 x y ≥ (3 / 4) * ((‖x‖ - ‖y‖)^4 + ‖x‖^4 + 4 ‖x‖^2 ‖y‖^2 + ‖y‖^4)`. -/
theorem mod3Moment_two_ge (x y : ℂ) :
    (3 / 4 : ℝ) * ((‖x‖ - ‖y‖) ^ 4 + ‖x‖ ^ 4 + 4 * ‖x‖ ^ 2 * ‖y‖ ^ 2 + ‖y‖ ^ 4) ≤
      mod3Moment 2 x y := by
  rw [mod3Moment_two_eq]
  have h1 : |‖x‖ - ‖y‖| ^ 4 ≤ ‖x + y‖ ^ 4 :=
    pow_le_pow_left₀ (abs_nonneg _) (abs_sub_norm_le_norm_add x y) 4
  have h2 : |‖x‖ - ‖y‖| ^ 4 = (‖x‖ - ‖y‖) ^ 4 := by
    have : |‖x‖ - ‖y‖| ^ 2 = (‖x‖ - ‖y‖) ^ 2 := sq_abs _
    calc |‖x‖ - ‖y‖| ^ 4 = (|‖x‖ - ‖y‖| ^ 2) ^ 2 := by ring
      _ = ((‖x‖ - ‖y‖) ^ 2) ^ 2 := by rw [this]
      _ = (‖x‖ - ‖y‖) ^ 4 := by ring
  linarith

/-- **Mod-3 Sixth Moment Lower Bound**:
`mod3Moment 3 x y ≥ (3 / 4) * ((‖x‖ - ‖y‖)^6 + (‖x‖^3 - ‖y‖^3)^2 + 9 ‖x‖^4 ‖y‖^2 + 9 ‖x‖^2 ‖y‖^4)`. -/
theorem mod3Moment_three_ge (x y : ℂ) :
    (3 / 4 : ℝ) * ((‖x‖ - ‖y‖) ^ 6 + (‖x‖ ^ 3 - ‖y‖ ^ 3) ^ 2 +
      9 * ‖x‖ ^ 4 * ‖y‖ ^ 2 + 9 * ‖x‖ ^ 2 * ‖y‖ ^ 4) ≤
      mod3Moment 3 x y := by
  rw [mod3Moment_three_eq]
  have h1 : |‖x‖ - ‖y‖| ^ 6 ≤ ‖x + y‖ ^ 6 :=
    pow_le_pow_left₀ (abs_nonneg _) (abs_sub_norm_le_norm_add x y) 6
  have h2 : |‖x‖ - ‖y‖| ^ 6 = (‖x‖ - ‖y‖) ^ 6 := by
    have : |‖x‖ - ‖y‖| ^ 2 = (‖x‖ - ‖y‖) ^ 2 := sq_abs _
    calc |‖x‖ - ‖y‖| ^ 6 = (|‖x‖ - ‖y‖| ^ 2) ^ 3 := by ring
      _ = ((‖x‖ - ‖y‖) ^ 2) ^ 3 := by rw [this]
      _ = (‖x‖ - ‖y‖) ^ 6 := by ring
  have h3 : |‖x ^ 3‖ - ‖y ^ 3‖| ^ 2 ≤ ‖x ^ 3 + y ^ 3‖ ^ 2 :=
    pow_le_pow_left₀ (abs_nonneg _) (abs_sub_norm_le_norm_add (x ^ 3) (y ^ 3)) 2
  have h4 : |‖x ^ 3‖ - ‖y ^ 3‖| ^ 2 = (‖x‖ ^ 3 - ‖y‖ ^ 3) ^ 2 := by
    rw [sq_abs, norm_pow, norm_pow]
  linarith

end GoldbachCircleToolkit

end LinnikMechanism2Mod3KitSection
