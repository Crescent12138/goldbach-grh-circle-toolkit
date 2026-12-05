/-
Copyright (c) 2026 ElixirTradingSystem. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Difference-layer fibre counting for a cubic polynomial
======================================================

For `P : ℤ[X]` with `P = α * X ^ 3 + β * X ^ 2 + γ * X + δ` and a four-tuple
`u : Fin 4 → ℕ` (read as `(a, b, c, d)`) put

  `Qdiff P u = P(a) - P(b) - P(c) + P(d)`,

the *alternating* `P`-difference.  This module counts the tuples that lie on a
fixed difference layer `a - b = c - d`, i.e. the quantity

  `Qcard P A U l = #{(a, b, c, d) ∈ A ^ 4 :
      a - b = c - d,  c - d ∈ U,  P(a) - P(b) - P(c) + P(d) = l}`,

together with the fibre structure that makes those counts small.

Main results:

* `cubic_factor` / `Qdiff_eq_factor` — the **three-factor decomposition**: when
  `a - b = c - d = s` the alternating difference factors as

    `P(a) - P(b) - P(c) + P(d) = s * (b - d) * (3 * α * (b + s + d) + 2 * β)`;

* `j_unique_on_fiber` — **fibre uniqueness**: for `l ≠ 0` and `α ≠ 0`, a pair
  `(u, v) = (c - d, b - d)` and a non-zero layer value determine at most one
  four-tuple, because the third factor is then an affine function of `d`;
* `qU_zero_le` — **the degenerate layer**: `Qcard P A U 0 ≤ 3 * |A| ^ 2`, split
  into the three degeneracies `c = d`, `b = d` and "the linear factor vanishes";
* `qU_le_tau` — **the generic layer**: for `l ≠ 0`,
  `Qcard P A U l ≤ 4 * τ(|l|) ^ 2`, where `τ` is `Nat.divisors.card`;
* `qU_le_rpow` and `qU_le_M_rpow` — **the divisor landing**: combining the
  previous bound with the classical divisor estimate `τ(m) ≤ C_δ * m ^ δ`
  gives `Qcard P A U l ≪_ε |l| ^ ε` and, for `|l| ≤ 4 * B * M ^ 3` and
  `δ = η / 6`, the smooth form `Qcard P A U l ≪_η M ^ η`.

Everything here is purely combinatorial and algebraic: the proofs construct
explicit injections into `A × A` (degenerate layer) or into
`sdivSet l × sdivSet l` (generic layer) and then count.

Reuse rather than duplication (see `docs/tooling/DROPIN_SHARDING.md`): the
classical divisor estimate `τ(m) ≤ C_δ * m ^ δ` is *not* re-proved here.  The
repository already carries it as
`GoldbachCircleToolkit.ArithmeticDivisorConstantsKit.divisor_card_le_rpow`, and
`CubicLayerDivisorKit` consumes it the same way; this module only proves the
transcription into the difference-layer count (a factor `4 * τ(|l|) ^ 2`).

Provenance: the algebraic core (the three-factor identity, the `(u, v)` fibre
uniqueness and the two counting bounds) is an adaptation of the machine-checked
files `QCore` and `QDSum2` of an internal difference-layer development; both
compiled with exit code 0.  The analysis-layer part of that development is not
included, the `E₃` interface (`D(0)` versus the `P`-sum collision count) is
dropped, and the divisor input is taken from the existing toolkit module.

Depends ONLY on Mathlib and `GoldbachCircleToolkit.ArithmeticDivisorConstantsKit`;
the kernel footprint is strictly [propext, Classical.choice, Quot.sound].
-/
import Mathlib
import GoldbachCircleToolkit.ArithmeticDivisorConstantsKit

namespace GoldbachCircleToolkit.CubicDiffLayerFiber

open Finset

noncomputable section

/-! ## §1 Definitions

The four-tuple carrier, the alternating difference, the difference-layer
count and the set of signed divisors of an integer. -/

/-- The alternating `P`-difference `P(a) - P(b) - P(c) + P(d)`, the kernel of
the layer count `Qcard`. -/
def Qdiff (P : Polynomial ℤ) (u : Fin 4 → ℕ) : ℤ :=
  Polynomial.eval ((u 0 : ℕ) : ℤ) P - Polynomial.eval ((u 1 : ℕ) : ℤ) P
    - Polynomial.eval ((u 2 : ℕ) : ℤ) P + Polynomial.eval ((u 3 : ℕ) : ℤ) P

/-- The fourth power `A ^ 4` of a finite set of naturals, as a finset of
four-tuples. -/
def quadSet (A : Finset ℕ) : Finset (Fin 4 → ℕ) := Fintype.piFinset (fun _ => A)

/-- The difference-layer counting set: `a - b = c - d ∈ U` and alternating
difference exactly `l`. -/
def Qset (P : Polynomial ℤ) (A : Finset ℕ) (U : Finset ℤ) (l : ℤ) :
    Finset (Fin 4 → ℕ) :=
  (quadSet A).filter (fun u =>
    (u 0 : ℤ) - (u 1 : ℤ) = (u 2 : ℤ) - (u 3 : ℤ)
      ∧ ((u 2 : ℤ) - (u 3 : ℤ)) ∈ U ∧ Qdiff P u = l)

/-- The difference-layer count `q_U(l) = #Qset P A U l`. -/
def Qcard (P : Polynomial ℤ) (A : Finset ℕ) (U : Finset ℤ) (l : ℤ) : ℕ :=
  (Qset P A U l).card

/-- The set of signed divisors of `l`: every integer `u` with `u ∣ l` (both
signs), for `l ≠ 0`.  This is the target of the fibre injection behind
`qU_le_tau`. -/
def sdivSet (l : ℤ) : Finset ℤ :=
  ((Nat.divisors l.natAbs).image (fun d : ℕ => (d : ℤ)))
    ∪ ((Nat.divisors l.natAbs).image (fun d : ℕ => -(d : ℤ)))

/-- Membership test for `A ^ 4`. -/
lemma mem_quadSet {A : Finset ℕ} {x : Fin 4 → ℕ} : x ∈ quadSet A ↔ ∀ i, x i ∈ A := by
  simp [quadSet]

/-! ## §2 The three-factor decomposition

When `a - b = c - d = s`, the alternating difference of a cubic factors through
`s` and `b - d`; the remaining factor is affine in the base point `d`. -/

/-- **Three-factor decomposition.**  For `P = α * X ^ 3 + β * X ^ 2 + γ * X + δ`
and integers with `a - b = c - d`,

  `P(a) - P(b) - P(c) + P(d)
      = (c - d) * (b - d) * (3 * α * (2 * d + (c - d) + (b - d)) + 2 * β)`.

The `γ` and `δ` coefficients drop out: the left-hand side is invariant under
adding an affine function to `P`. -/
theorem cubic_factor (P : Polynomial ℤ) {α β γ δ : ℤ}
    (hP : P = Polynomial.C α * Polynomial.X ^ 3 + Polynomial.C β * Polynomial.X ^ 2
      + Polynomial.C γ * Polynomial.X + Polynomial.C δ)
    (a b c d : ℤ) (hab : a - b = c - d) :
    Polynomial.eval a P - Polynomial.eval b P - Polynomial.eval c P + Polynomial.eval d P
      = (c - d) * (b - d) * (3 * α * (2 * d + (c - d) + (b - d)) + 2 * β) := by
  have ha : a = b + c - d := by linarith
  rw [ha, hP]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_C, Polynomial.eval_X]
  ring

/-- Four-tuple form of `cubic_factor`: on the difference layer `a - b = c - d`
the alternating difference is `u * v * (3 * α * (2 * j + u + v) + 2 * β)` with
`u = c - d`, `v = b - d` and `j = d`. -/
theorem Qdiff_eq_factor (P : Polynomial ℤ) {α β γ δ : ℤ}
    (hP : P = Polynomial.C α * Polynomial.X ^ 3 + Polynomial.C β * Polynomial.X ^ 2
      + Polynomial.C γ * Polynomial.X + Polynomial.C δ)
    (u : Fin 4 → ℕ) (h : (u 0 : ℤ) - (u 1 : ℤ) = (u 2 : ℤ) - (u 3 : ℤ)) :
    Qdiff P u
      = ((u 2 : ℤ) - (u 3 : ℤ)) * ((u 1 : ℤ) - (u 3 : ℤ))
        * (3 * α * (2 * (u 3 : ℤ) + ((u 2 : ℤ) - (u 3 : ℤ))
            + ((u 1 : ℤ) - (u 3 : ℤ))) + 2 * β) := by
  have := cubic_factor P hP ((u 0 : ℕ) : ℤ) ((u 1 : ℕ) : ℤ) ((u 2 : ℕ) : ℤ)
    ((u 3 : ℕ) : ℤ) h
  simpa only [Qdiff] using this

/-! ## §3 Fibre uniqueness

Once the difference layer `u = c - d`, the displacement `v = b - d` and the
layer value `l ≠ 0` are fixed, the base point `d` (hence the whole four-tuple)
is unique.  This is the only real source of the `τ(|l|) ^ 2` bound. -/

/-- **Fibre uniqueness.**  Let `P = α * X ^ 3 + …` with `α ≠ 0`.  If two tuples
lie on the difference layer, share `u = c - d` and `v = b - d`, and have the
same *non-zero* alternating difference, then they coincide. -/
theorem j_unique_on_fiber (P : Polynomial ℤ) {α β γ δ : ℤ}
    (hP : P = Polynomial.C α * Polynomial.X ^ 3 + Polynomial.C β * Polynomial.X ^ 2
      + Polynomial.C γ * Polynomial.X + Polynomial.C δ)
    (hα : α ≠ 0) (x y : Fin 4 → ℕ)
    (hx : (x 0 : ℤ) - (x 1 : ℤ) = (x 2 : ℤ) - (x 3 : ℤ))
    (hy : (y 0 : ℤ) - (y 1 : ℤ) = (y 2 : ℤ) - (y 3 : ℤ))
    (hu : (x 2 : ℤ) - (x 3 : ℤ) = (y 2 : ℤ) - (y 3 : ℤ))
    (hv : (x 1 : ℤ) - (x 3 : ℤ) = (y 1 : ℤ) - (y 3 : ℤ))
    (hl : Qdiff P x = Qdiff P y) (hl0 : Qdiff P x ≠ 0) :
    x = y := by
  have h1 : Qdiff P x = ((x 2 : ℤ) - (x 3 : ℤ)) * ((x 1 : ℤ) - (x 3 : ℤ))
      * (3 * α * (2 * (x 3 : ℤ) + ((x 2 : ℤ) - (x 3 : ℤ))
          + ((x 1 : ℤ) - (x 3 : ℤ))) + 2 * β) := Qdiff_eq_factor P hP x hx
  have h2' : Qdiff P y = ((x 2 : ℤ) - (x 3 : ℤ)) * ((x 1 : ℤ) - (x 3 : ℤ))
      * (3 * α * (2 * (y 3 : ℤ) + ((x 2 : ℤ) - (x 3 : ℤ))
          + ((x 1 : ℤ) - (x 3 : ℤ))) + 2 * β) := by
    have h2 := Qdiff_eq_factor P hP y hy
    rw [h2, ← hu, ← hv]
  have hUV : ((x 2 : ℤ) - (x 3 : ℤ)) * ((x 1 : ℤ) - (x 3 : ℤ)) ≠ 0 := by
    intro hz
    apply hl0
    rw [h1, hz]
    ring
  have hfac0 : ((x 2 : ℤ) - (x 3 : ℤ)) * ((x 1 : ℤ) - (x 3 : ℤ))
      * (6 * α * ((x 3 : ℤ) - (y 3 : ℤ))) = 0 := by
    have hh := hl
    rw [h1, h2'] at hh
    linear_combination hh
  have hj : (x 3 : ℤ) = (y 3 : ℤ) := by
    rcases mul_eq_zero.mp hfac0 with hz | hz
    · exact absurd hz hUV
    · rcases mul_eq_zero.mp hz with h1' | h2''
      · rcases mul_eq_zero.mp h1' with hA | hB
        · exact absurd hA (by norm_num)
        · exact absurd hB hα
      · linarith
  have hx3 : x 3 = y 3 := by exact_mod_cast hj
  have hx1 : x 1 = y 1 := by
    have : (x 1 : ℤ) = (y 1 : ℤ) := by linarith [hv, hj]
    exact_mod_cast this
  have hx2 : x 2 = y 2 := by
    have : (x 2 : ℤ) = (y 2 : ℤ) := by linarith [hu, hj]
    exact_mod_cast this
  have hx0 : x 0 = y 0 := by
    have : (x 0 : ℤ) = (y 0 : ℤ) := by linarith [hx, hu, hv, hj]
    exact_mod_cast this
  funext i
  fin_cases i
  · exact hx0
  · exact hx1
  · exact hx2
  · exact hx3

/-! ## §4 Signed divisors

The target set of the fibre injection: `τ(|l|)` divisors with both signs.  The
two counting lemmas below are internal to the injection argument of §6, so they
are `private` and the public reuse surface starts at `mem_sdivSet`. -/

/-- Every integer is `|u|` or `-|u|`.  Internal helper. -/
private lemma int_eq_natAbs_or_neg (u : ℤ) : u = (u.natAbs : ℤ) ∨ u = -(u.natAbs : ℤ) :=
  Int.natAbs_eq u

/-- The signed divisor set has at most twice as many elements as the divisor
set.  Internal helper: it is the fibre target of §6, not a divisor-function
statement of its own. -/
private lemma sdivSet_card_le (l : ℤ) :
    (sdivSet l).card ≤ 2 * (Nat.divisors l.natAbs).card := by
  have hun : (sdivSet l).card
      ≤ ((Nat.divisors l.natAbs).image (fun d : ℕ => (d : ℤ))).card
        + ((Nat.divisors l.natAbs).image (fun d : ℕ => -(d : ℤ))).card := by
    have := Finset.card_union_add_card_inter
      ((Nat.divisors l.natAbs).image (fun d : ℕ => (d : ℤ)))
      ((Nat.divisors l.natAbs).image (fun d : ℕ => -(d : ℤ)))
    simp only [sdivSet]
    omega
  have h1 : ((Nat.divisors l.natAbs).image (fun d : ℕ => (d : ℤ))).card
      ≤ (Nat.divisors l.natAbs).card := Finset.card_image_le
  have h2 : ((Nat.divisors l.natAbs).image (fun d : ℕ => -(d : ℤ))).card
      ≤ (Nat.divisors l.natAbs).card := Finset.card_image_le
  omega

/-- A non-zero signed divisor of a non-zero `l` belongs to `sdivSet l`. -/
lemma mem_sdivSet {l u : ℤ} (hl : l ≠ 0) (hu : u ∣ l) : u ∈ sdivSet l := by
  have hdvd : u.natAbs ∣ l.natAbs := Int.natAbs_dvd_natAbs.mpr hu
  have hl0 : l.natAbs ≠ 0 := by
    intro h
    rw [Int.natAbs_eq_zero] at h
    exact hl h
  have hmem : u.natAbs ∈ Nat.divisors l.natAbs := by
    rw [Nat.mem_divisors]
    exact ⟨hdvd, hl0⟩
  rcases int_eq_natAbs_or_neg u with h | h
  · rw [h]
    exact Finset.mem_union.mpr (Or.inl (Finset.mem_image_of_mem _ hmem))
  · rw [h]
    exact Finset.mem_union.mpr (Or.inr (Finset.mem_image_of_mem _ hmem))

/-! ## §5 The degenerate layer `l = 0`

`l = 0` carries no divisor information, so the count `3 * |A| ^ 2` is obtained by
splitting into the three ways a factor of the decomposition can vanish. -/

/-- Degeneracy one: `u = c - d = 0` (that is `c = d`). -/
def Qzero1 (P : Polynomial ℤ) (A : Finset ℕ) (U : Finset ℤ) : Finset (Fin 4 → ℕ) :=
  (Qset P A U 0).filter (fun x => x 2 = x 3)

/-- Degeneracy two: `v = b - d = 0` (that is `b = d`). -/
def Qzero2 (P : Polynomial ℤ) (A : Finset ℕ) (U : Finset ℤ) : Finset (Fin 4 → ℕ) :=
  (Qset P A U 0).filter (fun x => x 1 = x 3)

/-- Degeneracy three: `u ≠ 0` and `v ≠ 0`, so the third factor
`3 * α * (b + c) + 2 * β` has to vanish. -/
def Qzero3 (P : Polynomial ℤ) (A : Finset ℕ) (U : Finset ℤ) : Finset (Fin 4 → ℕ) :=
  (Qset P A U 0).filter (fun x => x 2 ≠ x 3 ∧ x 1 ≠ x 3)

/-- The zero layer is covered by the three degeneracies. -/
lemma Qset_zero_subset_cover (P : Polynomial ℤ) (A : Finset ℕ) (U : Finset ℤ) :
    Qset P A U 0 ⊆ Qzero1 P A U ∪ Qzero2 P A U ∪ Qzero3 P A U := by
  intro x hx
  simp only [Qzero1, Qzero2, Qzero3, Finset.mem_union, Finset.mem_filter]
  by_cases h23 : x 2 = x 3
  · exact Or.inl (Or.inl ⟨hx, h23⟩)
  · by_cases h13 : x 1 = x 3
    · exact Or.inl (Or.inr ⟨hx, h13⟩)
    · exact Or.inr ⟨hx, h23, h13⟩

/-- Bound for degeneracy one: `#{(a, a, c, c)} ≤ |A| ^ 2`. -/
lemma Qzero1_card_le (P : Polynomial ℤ) (A : Finset ℕ) (U : Finset ℤ) :
    (Qzero1 P A U).card ≤ A.card * A.card := by
  have hmaps : Set.MapsTo (fun x : Fin 4 → ℕ => (x 0, x 2))
      ↑(Qzero1 P A U) ↑(A ×ˢ A) := by
    intro x hx
    obtain ⟨hxQ, _⟩ := Finset.mem_filter.mp hx
    obtain ⟨hxq, _, _, _⟩ := Finset.mem_filter.mp hxQ
    have hmem : ∀ i, x i ∈ A := mem_quadSet.mp hxq
    exact Finset.mem_product.mpr ⟨hmem 0, hmem 2⟩
  have hinj : Set.InjOn (fun x : Fin 4 → ℕ => (x 0, x 2)) ↑(Qzero1 P A U) := by
    intro x hx y hy heq
    obtain ⟨hxQ, hx23⟩ := Finset.mem_filter.mp hx
    obtain ⟨hyQ, hy23⟩ := Finset.mem_filter.mp hy
    obtain ⟨_, hxd, _, _⟩ := Finset.mem_filter.mp hxQ
    obtain ⟨_, hyd, _, _⟩ := Finset.mem_filter.mp hyQ
    obtain ⟨h0, h2⟩ := (Prod.mk.injEq _ _ _ _).mp heq
    have hx1 : x 1 = y 1 := by
      have e1 : (x 0 : ℤ) = (x 1 : ℤ) := by
        have hh := hxd; rw [hx23, sub_self] at hh; linarith
      have e2 : (y 0 : ℤ) = (y 1 : ℤ) := by
        have hh := hyd; rw [hy23, sub_self] at hh; linarith
      have hc : (x 1 : ℤ) = (y 1 : ℤ) := by rw [← e1, h0, e2]
      exact_mod_cast hc
    have h3 : x 3 = y 3 := by rw [← hx23, ← hy23, h2]
    funext i
    fin_cases i <;> assumption
  have hres := Finset.card_le_card_of_injOn (fun x : Fin 4 → ℕ => (x 0, x 2)) hmaps hinj
  rwa [Finset.card_product] at hres

/-- Bound for degeneracy two: `#{(a, b, a, b)} ≤ |A| ^ 2`. -/
lemma Qzero2_card_le (P : Polynomial ℤ) (A : Finset ℕ) (U : Finset ℤ) :
    (Qzero2 P A U).card ≤ A.card * A.card := by
  have hmaps : Set.MapsTo (fun x : Fin 4 → ℕ => (x 0, x 1))
      ↑(Qzero2 P A U) ↑(A ×ˢ A) := by
    intro x hx
    obtain ⟨hxQ, _⟩ := Finset.mem_filter.mp hx
    obtain ⟨hxq, _, _, _⟩ := Finset.mem_filter.mp hxQ
    have hmem : ∀ i, x i ∈ A := mem_quadSet.mp hxq
    exact Finset.mem_product.mpr ⟨hmem 0, hmem 1⟩
  have hinj : Set.InjOn (fun x : Fin 4 → ℕ => (x 0, x 1)) ↑(Qzero2 P A U) := by
    intro x hx y hy heq
    obtain ⟨hxQ, hx13⟩ := Finset.mem_filter.mp hx
    obtain ⟨hyQ, hy13⟩ := Finset.mem_filter.mp hy
    obtain ⟨_, hxd, _, _⟩ := Finset.mem_filter.mp hxQ
    obtain ⟨_, hyd, _, _⟩ := Finset.mem_filter.mp hyQ
    obtain ⟨h0, h1⟩ := (Prod.mk.injEq _ _ _ _).mp heq
    have hx2 : x 2 = y 2 := by
      have e1 : (x 2 : ℤ) = (x 0 : ℤ) := by
        have hh := hxd; rw [hx13] at hh; linarith
      have e2 : (y 2 : ℤ) = (y 0 : ℤ) := by
        have hh := hyd; rw [hy13] at hh; linarith
      have hc : (x 2 : ℤ) = (y 2 : ℤ) := by rw [e1, h0, ← e2]
      exact_mod_cast hc
    have h3 : x 3 = y 3 := by rw [← hx13, ← hy13, h1]
    funext i
    fin_cases i <;> assumption
  have hres := Finset.card_le_card_of_injOn (fun x : Fin 4 → ℕ => (x 0, x 1)) hmaps hinj
  rwa [Finset.card_product] at hres

/-- The key linear relation in degeneracy three: with `u ≠ 0`, `v ≠ 0` and zero
alternating difference, the third factor forces `3 * α * (b + c) + 2 * β = 0`. -/
lemma third_linear (P : Polynomial ℤ) {α β γ δ : ℤ}
    (hP : P = Polynomial.C α * Polynomial.X ^ 3 + Polynomial.C β * Polynomial.X ^ 2
      + Polynomial.C γ * Polynomial.X + Polynomial.C δ)
    (x : Fin 4 → ℕ)
    (hd : (x 0 : ℤ) - (x 1 : ℤ) = (x 2 : ℤ) - (x 3 : ℤ))
    (hq : Qdiff P x = 0)
    (hu : (x 2 : ℤ) - (x 3 : ℤ) ≠ 0) (hv : (x 1 : ℤ) - (x 3 : ℤ) ≠ 0) :
    3 * α * ((x 1 : ℤ) + (x 2 : ℤ)) + 2 * β = 0 := by
  have hfac : ((x 2 : ℤ) - (x 3 : ℤ)) * ((x 1 : ℤ) - (x 3 : ℤ))
      * (3 * α * (2 * (x 3 : ℤ) + ((x 2 : ℤ) - (x 3 : ℤ))
          + ((x 1 : ℤ) - (x 3 : ℤ))) + 2 * β) = 0 := by
    have h := Qdiff_eq_factor P hP x hd
    rw [hq] at h
    exact h.symm
  have hUV : ((x 2 : ℤ) - (x 3 : ℤ)) * ((x 1 : ℤ) - (x 3 : ℤ)) ≠ 0 := by
    intro hz
    rcases mul_eq_zero.mp hz with h | h
    · exact hu h
    · exact hv h
  have hz : 3 * α * (2 * (x 3 : ℤ) + ((x 2 : ℤ) - (x 3 : ℤ))
      + ((x 1 : ℤ) - (x 3 : ℤ))) + 2 * β = 0 := by
    rcases mul_eq_zero.mp hfac with h | h
    · exact absurd h hUV
    · exact h
  have hkey : 2 * (x 3 : ℤ) + ((x 2 : ℤ) - (x 3 : ℤ)) + ((x 1 : ℤ) - (x 3 : ℤ))
      = (x 1 : ℤ) + (x 2 : ℤ) := by ring
  rwa [hkey] at hz

/-- Bound for degeneracy three: once `d` is fixed the sum `b + c` is fixed, so
`(d, b)` is an injection into `A × A`. -/
lemma Qzero3_card_le (P : Polynomial ℤ) {α β γ δ : ℤ}
    (hP : P = Polynomial.C α * Polynomial.X ^ 3 + Polynomial.C β * Polynomial.X ^ 2
      + Polynomial.C γ * Polynomial.X + Polynomial.C δ)
    (hα : α ≠ 0) (A : Finset ℕ) (U : Finset ℤ) :
    (Qzero3 P A U).card ≤ A.card * A.card := by
  have h3a : (3 : ℤ) * α ≠ 0 := mul_ne_zero (by norm_num) hα
  have hlin : ∀ x ∈ Qzero3 P A U, 3 * α * ((x 1 : ℤ) + (x 2 : ℤ)) + 2 * β = 0 := by
    intro x hx
    obtain ⟨hxQ, h23, h13⟩ := Finset.mem_filter.mp hx
    obtain ⟨_, hd, _, hq⟩ := Finset.mem_filter.mp hxQ
    refine third_linear P hP x hd hq ?_ ?_
    · intro h; exact h23 (by exact_mod_cast (sub_eq_zero.mp h))
    · intro h; exact h13 (by exact_mod_cast (sub_eq_zero.mp h))
  have hmaps : Set.MapsTo (fun x : Fin 4 → ℕ => (x 3, x 1))
      ↑(Qzero3 P A U) ↑(A ×ˢ A) := by
    intro x hx
    obtain ⟨hxQ, _, _⟩ := Finset.mem_filter.mp hx
    obtain ⟨hxq, _, _, _⟩ := Finset.mem_filter.mp hxQ
    have hmem : ∀ i, x i ∈ A := mem_quadSet.mp hxq
    exact Finset.mem_product.mpr ⟨hmem 3, hmem 1⟩
  have hinj : Set.InjOn (fun x : Fin 4 → ℕ => (x 3, x 1)) ↑(Qzero3 P A U) := by
    intro x hx y hy heq
    obtain ⟨hxQ, _, _⟩ := Finset.mem_filter.mp hx
    obtain ⟨hyQ, _, _⟩ := Finset.mem_filter.mp hy
    obtain ⟨_, hxd, _, _⟩ := Finset.mem_filter.mp hxQ
    obtain ⟨_, hyd, _, _⟩ := Finset.mem_filter.mp hyQ
    obtain ⟨h3, h1⟩ := (Prod.mk.injEq _ _ _ _).mp heq
    have hEq : 3 * α * ((x 1 : ℤ) + (x 2 : ℤ)) = 3 * α * ((y 1 : ℤ) + (y 2 : ℤ)) := by
      have lx := hlin x hx
      have ly := hlin y hy
      linarith
    have hsum : (x 1 : ℤ) + (x 2 : ℤ) = (y 1 : ℤ) + (y 2 : ℤ) := mul_left_cancel₀ h3a hEq
    have h1c : (x 1 : ℤ) = (y 1 : ℤ) := by rw [h1]
    have h2 : x 2 = y 2 := by
      have : (x 2 : ℤ) = (y 2 : ℤ) := by linarith
      exact_mod_cast this
    have h0 : x 0 = y 0 := by
      have e1 : (x 0 : ℤ) = (x 1 : ℤ) + ((x 2 : ℤ) - (x 3 : ℤ)) := by linarith
      have e2 : (y 0 : ℤ) = (y 1 : ℤ) + ((y 2 : ℤ) - (y 3 : ℤ)) := by linarith
      have hgoal : (x 0 : ℤ) = (y 0 : ℤ) := by rw [e1, e2, h1, h2, h3]
      exact_mod_cast hgoal
    funext i
    fin_cases i <;> assumption
  have hres := Finset.card_le_card_of_injOn (fun x : Fin 4 → ℕ => (x 3, x 1)) hmaps hinj
  rwa [Finset.card_product] at hres

/-- **Degenerate difference layer.**  `q_U(0) ≤ 3 * |A| ^ 2`. -/
theorem qU_zero_le (P : Polynomial ℤ) {α β γ δ : ℤ}
    (hP : P = Polynomial.C α * Polynomial.X ^ 3 + Polynomial.C β * Polynomial.X ^ 2
      + Polynomial.C γ * Polynomial.X + Polynomial.C δ)
    (hα : α ≠ 0) (A : Finset ℕ) (U : Finset ℤ) :
    Qcard P A U 0 ≤ 3 * A.card ^ 2 := by
  have hcover := Qset_zero_subset_cover P A U
  have h1 := Qzero1_card_le P A U
  have h2 := Qzero2_card_le P A U
  have h3 := Qzero3_card_le P hP hα A U
  have hu12 : (Qzero1 P A U ∪ Qzero2 P A U).card
      ≤ (Qzero1 P A U).card + (Qzero2 P A U).card := by
    have := Finset.card_union_add_card_inter (Qzero1 P A U) (Qzero2 P A U)
    omega
  have hU : (Qzero1 P A U ∪ Qzero2 P A U ∪ Qzero3 P A U).card
      ≤ (Qzero1 P A U).card + (Qzero2 P A U).card + (Qzero3 P A U).card := by
    have hun : (Qzero1 P A U ∪ Qzero2 P A U ∪ Qzero3 P A U).card
        ≤ (Qzero1 P A U ∪ Qzero2 P A U).card + (Qzero3 P A U).card := by
      have := Finset.card_union_add_card_inter (Qzero1 P A U ∪ Qzero2 P A U) (Qzero3 P A U)
      omega
    omega
  calc Qcard P A U 0 = (Qset P A U 0).card := rfl
    _ ≤ (Qzero1 P A U ∪ Qzero2 P A U ∪ Qzero3 P A U).card := Finset.card_le_card hcover
    _ ≤ A.card * A.card + A.card * A.card + A.card * A.card := by omega
    _ = 3 * A.card ^ 2 := by ring

/-! ## §6 The generic layer `l ≠ 0`: `4 * τ(|l|) ^ 2`

The fibre map `x ↦ (c - d, b - d)` is injective on `Qset P A U l` by
`j_unique_on_fiber`, and both coordinates are signed divisors of `l` by the
three-factor decomposition. -/

/-- **Generic difference layer.**  For `l ≠ 0`,
`q_U(l) ≤ 4 * τ(|l|) ^ 2`, where `τ(m) = m.divisors.card`. -/
theorem qU_le_tau (P : Polynomial ℤ) {α β γ δ : ℤ}
    (hP : P = Polynomial.C α * Polynomial.X ^ 3 + Polynomial.C β * Polynomial.X ^ 2
      + Polynomial.C γ * Polynomial.X + Polynomial.C δ)
    (hα : α ≠ 0) (A : Finset ℕ) (U : Finset ℤ) {l : ℤ} (hl : l ≠ 0) :
    Qcard P A U l ≤ 4 * (Nat.divisors l.natAbs).card ^ 2 := by
  have hmaps : Set.MapsTo
      (fun x : Fin 4 → ℕ => ((x 2 : ℤ) - (x 3 : ℤ), (x 1 : ℤ) - (x 3 : ℤ)))
      ↑(Qset P A U l) ↑(sdivSet l ×ˢ sdivSet l) := by
    intro x hx
    obtain ⟨_, hd, _, hq⟩ := Finset.mem_filter.mp hx
    have hfac := Qdiff_eq_factor P hP x hd
    rw [hq] at hfac
    have hu_ne : (x 2 : ℤ) - (x 3 : ℤ) ≠ 0 := by
      intro h
      apply hl
      rw [hfac, h, zero_mul, zero_mul]
    have hv_ne : (x 1 : ℤ) - (x 3 : ℤ) ≠ 0 := by
      intro h
      apply hl
      rw [hfac, h, mul_zero, zero_mul]
    have hu_dvd : ((x 2 : ℤ) - (x 3 : ℤ)) ∣ l :=
      ⟨((x 1 : ℤ) - (x 3 : ℤ)) * (3 * α * (2 * (x 3 : ℤ) + ((x 2 : ℤ) - (x 3 : ℤ))
        + ((x 1 : ℤ) - (x 3 : ℤ))) + 2 * β), by rw [hfac]; ring⟩
    have hv_dvd : ((x 1 : ℤ) - (x 3 : ℤ)) ∣ l :=
      ⟨((x 2 : ℤ) - (x 3 : ℤ)) * (3 * α * (2 * (x 3 : ℤ) + ((x 2 : ℤ) - (x 3 : ℤ))
        + ((x 1 : ℤ) - (x 3 : ℤ))) + 2 * β), by rw [hfac]; ring⟩
    exact Finset.mem_product.mpr
      ⟨mem_sdivSet hl hu_dvd, mem_sdivSet hl hv_dvd⟩
  have hinj : Set.InjOn
      (fun x : Fin 4 → ℕ => ((x 2 : ℤ) - (x 3 : ℤ), (x 1 : ℤ) - (x 3 : ℤ)))
      ↑(Qset P A U l) := by
    intro x hx y hy heq
    obtain ⟨_, hxd, _, hxq⟩ := Finset.mem_filter.mp hx
    obtain ⟨_, hyd, _, hyq⟩ := Finset.mem_filter.mp hy
    obtain ⟨hu, hv⟩ := (Prod.mk.injEq _ _ _ _).mp heq
    refine j_unique_on_fiber P hP hα x y hxd hyd hu hv ?_ ?_
    · rw [hxq, hyq]
    · rw [hxq]; exact hl
  have hres := Finset.card_le_card_of_injOn
    (fun x : Fin 4 → ℕ => ((x 2 : ℤ) - (x 3 : ℤ), (x 1 : ℤ) - (x 3 : ℤ))) hmaps hinj
  rw [Finset.card_product] at hres
  have hb := sdivSet_card_le l
  calc Qcard P A U l = (Qset P A U l).card := rfl
    _ ≤ (sdivSet l).card * (sdivSet l).card := hres
    _ ≤ (2 * (Nat.divisors l.natAbs).card) * (2 * (Nat.divisors l.natAbs).card) := by
        exact Nat.mul_le_mul hb hb
    _ = 4 * (Nat.divisors l.natAbs).card ^ 2 := by ring

/-! ## §7 Divisor landing: `q_U(l) ≪ |l| ^ ε` and `q_U(l) ≪ M ^ η`

The classical divisor estimate `τ(m) ≤ C_δ * m ^ δ` is taken from
`ArithmeticDivisorConstantsKit`; composing it with `qU_le_tau` turns the
`τ ^ 2` count into a polynomial saving in `|l|`, and hence into a smooth bound
in the box parameter `M` once the layer is known to satisfy
`|l| ≤ 4 * B * M ^ 3`. -/

/-- **Divisor landing, uniform in `ε`.**  For every `ε > 0` there is `C > 0`
such that every non-zero difference layer obeys `q_U(l) ≤ C * |l| ^ ε`.  The
constant comes from `τ(m) ≤ C_δ * m ^ δ` with `δ = ε / 2`, squared and
absorbed. -/
theorem qU_le_rpow (P : Polynomial ℤ) {α β γ δ : ℤ}
    (hP : P = Polynomial.C α * Polynomial.X ^ 3 + Polynomial.C β * Polynomial.X ^ 2
      + Polynomial.C γ * Polynomial.X + Polynomial.C δ)
    (hα : α ≠ 0) (A : Finset ℕ) (U : Finset ℤ) {l : ℤ} (hl : l ≠ 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ (Qcard P A U l : ℝ) ≤ C * (l.natAbs : ℝ) ^ ε := by
  have hε2 : 0 < ε / 2 := by linarith
  obtain ⟨C₀, hC₀pos, hC₀⟩ := divisor_card_le_rpow hε2
  have hnat : 1 ≤ l.natAbs := Int.natAbs_pos.mpr hl
  have htau : ((Nat.divisors l.natAbs).card : ℝ) ≤ C₀ * (l.natAbs : ℝ) ^ (ε / 2) :=
    hC₀ l.natAbs hnat
  have hx0 : (0 : ℝ) ≤ (l.natAbs : ℝ) := by positivity
  have hqR : (Qcard P A U l : ℝ) ≤ 4 * ((Nat.divisors l.natAbs).card : ℝ) ^ 2 := by
    have h := qU_le_tau P hP hα A U hl
    have h' : (Qcard P A U l : ℝ) ≤ ((4 * (Nat.divisors l.natAbs).card ^ 2 : ℕ) : ℝ) := by
      exact_mod_cast h
    push_cast at h'
    linarith
  have hsq : ((Nat.divisors l.natAbs).card : ℝ) ^ 2
      ≤ C₀ ^ 2 * (l.natAbs : ℝ) ^ ε := by
    have h2 : ((Nat.divisors l.natAbs).card : ℝ) ^ 2
        ≤ (C₀ * (l.natAbs : ℝ) ^ (ε / 2)) ^ 2 := by
      exact pow_le_pow_left₀ (by positivity) htau 2
    have hpow : ((l.natAbs : ℝ) ^ (ε / 2)) ^ 2 = (l.natAbs : ℝ) ^ ε := by
      rw [← Real.rpow_natCast ((l.natAbs : ℝ) ^ (ε / 2)) 2, ← Real.rpow_mul hx0]
      congr 1
      push_cast
      ring
    calc ((Nat.divisors l.natAbs).card : ℝ) ^ 2
        ≤ (C₀ * (l.natAbs : ℝ) ^ (ε / 2)) ^ 2 := h2
      _ = C₀ ^ 2 * (l.natAbs : ℝ) ^ ε := by rw [mul_pow, hpow]
  refine ⟨4 * C₀ ^ 2, by positivity, ?_⟩
  calc (Qcard P A U l : ℝ) ≤ 4 * ((Nat.divisors l.natAbs).card : ℝ) ^ 2 := hqR
    _ ≤ 4 * (C₀ ^ 2 * (l.natAbs : ℝ) ^ ε) := by
        exact mul_le_mul_of_nonneg_left hsq (by norm_num)
    _ = 4 * C₀ ^ 2 * (l.natAbs : ℝ) ^ ε := by ring

/-- **Divisor landing in the box parameter.**  If the difference layer satisfies
`|l| ≤ 4 * B * M ^ 3` (with `B, M ≥ 1`) then the count is `M ^ η`-smooth: there
is `C > 0` with `q_U(l) ≤ C * M ^ η`.  The proof runs the divisor estimate with
`δ = η / 6`, so that `2 * δ = η / 3` and
`(4 * B * M ^ 3) ^ (η / 3) = (4 * B) ^ (η / 3) * M ^ η`. -/
theorem qU_le_M_rpow (P : Polynomial ℤ) {α β γ δ : ℤ}
    (hP : P = Polynomial.C α * Polynomial.X ^ 3 + Polynomial.C β * Polynomial.X ^ 2
      + Polynomial.C γ * Polynomial.X + Polynomial.C δ)
    (hα : α ≠ 0) {η : ℝ} (hη : 0 < η) {B M : ℕ} (hB : 1 ≤ B) (hM : 1 ≤ M)
    (A : Finset ℕ) (U : Finset ℤ) {l : ℤ} (hl : l ≠ 0)
    (hlM : l.natAbs ≤ 4 * B * M ^ 3) :
    ∃ C : ℝ, 0 < C ∧ (Qcard P A U l : ℝ) ≤ C * (M : ℝ) ^ η := by
  have hδ : 0 < η / 6 := by linarith
  obtain ⟨C₀, hC₀pos, hC₀⟩ := divisor_card_le_rpow hδ
  have hnat : 1 ≤ l.natAbs := Int.natAbs_pos.mpr hl
  have htau : ((Nat.divisors l.natAbs).card : ℝ) ≤ C₀ * (l.natAbs : ℝ) ^ (η / 6) :=
    hC₀ l.natAbs hnat
  have hx0 : (0 : ℝ) ≤ (l.natAbs : ℝ) := by positivity
  have hqR : (Qcard P A U l : ℝ) ≤ 4 * ((Nat.divisors l.natAbs).card : ℝ) ^ 2 := by
    have h := qU_le_tau P hP hα A U hl
    have h' : (Qcard P A U l : ℝ) ≤ ((4 * (Nat.divisors l.natAbs).card ^ 2 : ℕ) : ℝ) := by
      exact_mod_cast h
    push_cast at h'
    linarith
  have hsq : ((Nat.divisors l.natAbs).card : ℝ) ^ 2
      ≤ C₀ ^ 2 * (l.natAbs : ℝ) ^ (η / 3) := by
    have h2 : ((Nat.divisors l.natAbs).card : ℝ) ^ 2
        ≤ (C₀ * (l.natAbs : ℝ) ^ (η / 6)) ^ 2 := by
      exact pow_le_pow_left₀ (by positivity) htau 2
    have hpow : ((l.natAbs : ℝ) ^ (η / 6)) ^ 2 = (l.natAbs : ℝ) ^ (η / 3) := by
      rw [← Real.rpow_natCast ((l.natAbs : ℝ) ^ (η / 6)) 2, ← Real.rpow_mul hx0]
      congr 1
      push_cast
      ring
    calc ((Nat.divisors l.natAbs).card : ℝ) ^ 2
        ≤ (C₀ * (l.natAbs : ℝ) ^ (η / 6)) ^ 2 := h2
      _ = C₀ ^ 2 * (l.natAbs : ℝ) ^ (η / 3) := by rw [mul_pow, hpow]
  have hBM : ((4 * B * M ^ 3 : ℕ) : ℝ) = ((4 * B : ℕ) : ℝ) * (M : ℝ) ^ 3 := by
    push_cast
    ring
  have hsplit : (((4 * B * M ^ 3 : ℕ) : ℝ)) ^ (η / 3)
      = ((4 * B : ℕ) : ℝ) ^ (η / 3) * (M : ℝ) ^ η := by
    rw [hBM, Real.mul_rpow (by positivity) (by positivity)]
    have hM3 : (((M : ℝ) ^ 3)) ^ (η / 3) = (M : ℝ) ^ η := by
      rw [← Real.rpow_natCast (M : ℝ) 3]
      rw [← Real.rpow_mul (show (0 : ℝ) ≤ (M : ℝ) by positivity)]
      congr 1
      push_cast
      ring
    rw [hM3]
  have hmono : (l.natAbs : ℝ) ^ (η / 3) ≤ (((4 * B * M ^ 3 : ℕ) : ℝ)) ^ (η / 3) := by
    refine Real.rpow_le_rpow (by positivity) ?_ (by positivity)
    calc (l.natAbs : ℝ) = ((l.natAbs : ℕ) : ℝ) := rfl
      _ ≤ ((4 * B * M ^ 3 : ℕ) : ℝ) := by exact_mod_cast hlM
  refine ⟨4 * C₀ ^ 2 * ((4 * B : ℕ) : ℝ) ^ (η / 3), by positivity, ?_⟩
  calc (Qcard P A U l : ℝ) ≤ 4 * ((Nat.divisors l.natAbs).card : ℝ) ^ 2 := hqR
    _ ≤ 4 * (C₀ ^ 2 * (l.natAbs : ℝ) ^ (η / 3)) := by
        exact mul_le_mul_of_nonneg_left hsq (by norm_num)
    _ ≤ 4 * (C₀ ^ 2 * (((4 * B * M ^ 3 : ℕ) : ℝ)) ^ (η / 3)) := by
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hmono (by positivity)) (by norm_num)
    _ = (4 * C₀ ^ 2 * ((4 * B : ℕ) : ℝ) ^ (η / 3)) * (M : ℝ) ^ η := by
        rw [hsplit]; ring

end

end GoldbachCircleToolkit.CubicDiffLayerFiber
