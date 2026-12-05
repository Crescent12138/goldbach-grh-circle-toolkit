/-
Copyright (c) 2026 ElixirTradingSystem. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Eighth-moment / collision bridge with two elementary lower bounds.

For `P : ℤ[X]` and a finite set `A ⊆ ℕ`, put
`S_{P,A}(α) = ∑_{a ∈ A} e(α P(a))` and `E₄(P, A) = ∫₀¹ ‖S_{P,A}(α)‖ ^ 8 dα`.
The module proves the exact identity (`E4_eq_card`)

  `E₄(P, A) = #{(u, v) ∈ A ^ 4 × A ^ 4 : sval u = sval v}`,

that is, the eighth moment of the exponential sum is the collision count of the `P`-sum,
and derives the two elementary lower bounds

  `E₄ ≥ n ^ 4`                                         (`E4_ge_pow_four`)
  `E₄ ≥ n ^ 8 / ((8 H + 1) M ^ 3)`  for `A ⊆ [1, M]`    (`E4_ge_cauchy`)

together with the pointwise bound `c(P) * (n ^ 4 + n ^ 8 / M ^ 3) ≤ E₄`
(`E4_pointwise_lower`) and the unconditional averaged form (`B1_lower`).

Proof route (fully elementary):
1. `‖z‖ ^ 8 = (z * conj z) ^ 4` after casting to `ℂ`;
2. `Finset.sum_pow'` expands `S ^ 4` and `(conj S) ^ 4` into sums over `A ^ 4`;
3. `efun_conj` turns the product into `∑_{u, v} e((sval u - sval v) α)`;
4. orthogonality of `e` integrates each term;
5. the double sum collapses into the cardinality of the collision set.

Reuse rather than duplication (see `docs/tooling/DROPIN_SHARDING.md`):
* orthogonality of the additive character is not re-proved here: `integral_efun` is
  transported from `GoldbachCircleToolkit.ContinuousParseval.integral_eChar_int_unit`
  along the bridge `efun_eq_eChar` of `ContinuousParsevalTrigKit`;
* the fibre-square decomposition of a collision count is
  `GoldbachCircleToolkit.collisionCount_eq_sum_fiber_sq` from `PolynomialMomentBarrierKit`,
  and the duplicate of that lemma carried by the original development was removed.

Provenance: this module merges the three machine-checked files `B1_Defs`, `B1_Integral` and
`B1_Lower` of an internal `B1` development (all three compiled with exit code 0). The two
duplicated copies of the phase infrastructure were merged into one copy, and the section
that served only a counter-direction upper bound (not part of this kit) was dropped.

Depends ONLY on Mathlib and `GoldbachCircleToolkit` modules; the kernel footprint is
strictly [propext, Classical.choice, Quot.sound].
-/
import Mathlib
import GoldbachCircleToolkit.ContinuousParsevalTrigKit
import GoldbachCircleToolkit.PolynomialMomentBarrierKit

open Finset
open scoped ComplexConjugate

noncomputable section

namespace GoldbachCircleToolkit.E4IntegralCollision

open GoldbachCircleToolkit.ContinuousParseval

/-! ## §1 The additive phase -/

/-- The additive phase `e(k α) = exp(2 π i k α)`, for `k : ℤ` and `α : ℝ`. -/
def efun (k : ℤ) (α : ℝ) : ℂ :=
  Complex.exp ((α : ℂ) * ((k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)))

@[simp]
lemma efun_zero (α : ℝ) : efun 0 α = 1 := by
  simp [efun]

@[simp]
lemma efun_at_zero (k : ℤ) : efun k 0 = 1 := by
  simp [efun]

@[simp]
lemma efun_at_one (k : ℤ) : efun k 1 = 1 := by
  have h : efun k 1 = Complex.exp ((k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)) := by simp [efun]
  rw [h]
  exact Complex.exp_int_mul_two_pi_mul_I k

/-- The exponent of the phase has zero real part. -/
lemma efun_arg_re (k : ℤ) (α : ℝ) :
    ((α : ℂ) * ((k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I))).re = 0 := by
  simp [Complex.mul_re, Complex.mul_im]

/-- The phase lies on the unit circle. -/
lemma efun_norm (k : ℤ) (α : ℝ) : ‖efun k α‖ = 1 := by
  rw [efun, Complex.norm_exp, efun_arg_re, Real.exp_zero]

/-- Normal form of the exponent: a real parameter times `I`. -/
lemma efun_arg_eq (k : ℤ) (α : ℝ) :
    (α : ℂ) * ((k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I))
      = ((α * (k : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by
  push_cast
  ring

/-- Conjugation inverts the phase. -/
lemma efun_conj (k : ℤ) (α : ℝ) : conj (efun k α) = efun (-k) α := by
  simp only [efun]
  rw [efun_arg_eq k α, efun_arg_eq (-k) α, ← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

/-- The phase is continuous in `α`. -/
lemma continuous_efun (k : ℤ) : Continuous (efun k) := by
  unfold efun
  exact Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)

/-- Additivity of the phase in the frequency. -/
lemma efun_add (k l : ℤ) (α : ℝ) : efun (k + l) α = efun k α * efun l α := by
  simp only [efun, Int.cast_add, add_mul, mul_add]
  rw [Complex.exp_add]

/-- The phase of a finite sum of frequencies is the product of the phases. -/
lemma efun_sum {n : ℕ} (f : Fin n → ℤ) (α : ℝ) :
    efun (∑ i, f i) α = ∏ i, efun (f i) α := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Fin.sum_univ_succ, Fin.prod_univ_succ, efun_add, ih]

/-- Bridge to `GoldbachCircleToolkit.ContinuousParseval.eChar`: the phase used in this
module is the additive character of `ContinuousParsevalTrigKit` at the integer frequency
`k`. This lets the orthogonality integral below be *reused* instead of re-proved. -/
theorem efun_eq_eChar (k : ℤ) (α : ℝ) : efun k α = eChar ((k : ℝ) * α) := by
  unfold efun eChar
  congr 1
  push_cast
  ring

/-- **Orthogonality**: `∫₀¹ e(k α) dα` equals `1` when `k = 0` and `0` otherwise.
The integral is not re-derived: it is transported from
`GoldbachCircleToolkit.ContinuousParseval.integral_eChar_int_unit` along the bridge
`efun_eq_eChar`. -/
theorem integral_efun (k : ℤ) :
    ∫ α in (0 : ℝ)..1, efun k α = if k = 0 then (1 : ℂ) else 0 := by
  have hcongr : (∫ α in (0 : ℝ)..1, efun k α)
      = ∫ α in (0 : ℝ)..1, eChar ((k : ℝ) * α) :=
    intervalIntegral.integral_congr (fun α _ => efun_eq_eChar k α)
  rw [hcongr]
  exact GoldbachCircleToolkit.ContinuousParseval.integral_eChar_int_unit k

/-! ## §2.0 The eighth moment and the collision set -/

/-- The `P`-sum of a quadruple. -/
abbrev sval4 (P : Polynomial ℤ) (u : Fin 4 → ℕ) : ℤ :=
  ∑ i : Fin 4, Polynomial.eval ((u i : ℕ) : ℤ) P

/-- The set `A ^ 4` of quadruples with entries in `A`. -/
abbrev tupleSet (A : Finset ℕ) : Finset (Fin 4 → ℕ) := Fintype.piFinset (fun _ : Fin 4 => A)

/-- **Collision set**: pairs in `A ^ 4 × A ^ 4` whose `P`-sums agree. -/
abbrev E4set (P : Polynomial ℤ) (A : Finset ℕ) : Finset ((Fin 4 → ℕ) × (Fin 4 → ℕ)) :=
  ((tupleSet A) ×ˢ (tupleSet A)).filter (fun z => sval4 P z.1 = sval4 P z.2)

/-- The exponential sum `S_{P,A}(α) = ∑_{a ∈ A} e(α P(a))`. -/
def Ssum (P : Polynomial ℤ) (A : Finset ℕ) (α : ℝ) : ℂ :=
  ∑ a ∈ A, efun (P.eval (a : ℤ)) α

/-- **The eighth moment `E₄`**: `∫₀¹ ‖S_{P,A}(α)‖ ^ 8 dα`. -/
def E4 (P : Polynomial ℤ) (A : Finset ℕ) : ℝ :=
  ∫ α in (0 : ℝ)..1, ‖Ssum P A α‖ ^ 8

/-! ## §2.1 The eighth power of the norm as a complex algebraic expression -/

/-- Cast to `ℂ`, `‖z‖ ^ 8` equals `(z * conj z) ^ 4`. -/
lemma ofReal_norm_pow_eight (z : ℂ) : (((‖z‖ : ℝ) ^ 8 : ℝ) : ℂ) = (z * conj z) ^ 4 := by
  have h2 : ((‖z‖ : ℝ) : ℂ) ^ 2 = z * conj z := by
    rw [← Complex.ofReal_pow, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [Complex.ofReal_pow]
  rw [show ((‖z‖ : ℝ) : ℂ) ^ 8 = (((‖z‖ : ℝ) : ℂ) ^ 2) ^ 4 from by ring]
  rw [h2]

/-! ## §2.2 Expanding the fourth powers -/

/-- `S ^ 4` expands into a sum over `tupleSet A`. -/
lemma pow_four_eq (P : Polynomial ℤ) (A : Finset ℕ) (α : ℝ) :
    (Ssum P A α) ^ 4 = ∑ u ∈ tupleSet A, efun (sval4 P u) α := by
  simp only [Ssum]
  rw [Finset.sum_pow']
  refine Finset.sum_congr rfl (fun u _ => ?_)
  rw [← efun_sum]

/-- The conjugate of `S`. -/
lemma conj_Ssum (P : Polynomial ℤ) (A : Finset ℕ) (α : ℝ) :
    conj (Ssum P A α) = ∑ a ∈ A, efun (-(P.eval (a : ℤ))) α := by
  simp only [Ssum]
  rw [map_sum]
  exact Finset.sum_congr rfl (fun a _ => efun_conj (P.eval (a : ℤ)) α)

/-- Expansion of the fourth power of the conjugate of `S`. -/
lemma conj_pow_four_eq (P : Polynomial ℤ) (A : Finset ℕ) (α : ℝ) :
    (conj (Ssum P A α)) ^ 4 = ∑ v ∈ tupleSet A, efun (-(sval4 P v)) α := by
  rw [conj_Ssum, Finset.sum_pow']
  refine Finset.sum_congr rfl (fun v _ => ?_)
  rw [← efun_sum]
  congr 1
  simp only [sval4, Finset.sum_neg_distrib]

/-- **Key expansion**: `(S * conj S) ^ 4 = ∑_{u, v} e((sval u - sval v) α)`. -/
lemma key_expansion (P : Polynomial ℤ) (A : Finset ℕ) (α : ℝ) :
    (Ssum P A α * conj (Ssum P A α)) ^ 4
      = ∑ u ∈ tupleSet A, ∑ v ∈ tupleSet A, efun (sval4 P u - sval4 P v) α := by
  rw [mul_pow, pow_four_eq, conj_pow_four_eq, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl (fun u _ => Finset.sum_congr rfl (fun v _ => ?_))
  rw [← efun_add, sub_eq_add_neg]

/-! ## §2.3 Term-by-term integration -/

/-- Single layer: the integral of a finite sum of phases, with integrability. -/
lemma integral_sum_efun_aux {ι : Type*} (a b : ℝ) (g : ι → ℤ) (s : Finset ι) :
    IntervalIntegrable (fun α => ∑ u ∈ s, efun (g u) α) MeasureTheory.volume a b ∧
      ∫ α in a..b, (∑ u ∈ s, efun (g u) α) = ∑ u ∈ s, ∫ α in a..b, efun (g u) α := by
  classical
  refine Finset.induction_on s ?_ ?_
  · constructor
    · simp
    · simp
  · intro c s hc ih
    have h1 : IntervalIntegrable (fun α => efun (g c) α) MeasureTheory.volume a b :=
      (continuous_efun (g c)).intervalIntegrable a b
    constructor
    · simpa only [Finset.sum_insert hc] using h1.add ih.1
    · simp only [Finset.sum_insert hc]
      rw [intervalIntegral.integral_add h1 ih.1, ih.2]

/-- The integral of finitely many phases is the sum of the integrals. -/
lemma integral_sum_efun {ι : Type*} (a b : ℝ) (s : Finset ι) (g : ι → ℤ) :
    ∫ α in a..b, (∑ u ∈ s, efun (g u) α) = ∑ u ∈ s, ∫ α in a..b, efun (g u) α :=
  (integral_sum_efun_aux a b g s).2

/-- Double layer: the integral of a doubly indexed finite sum of phases, with integrability. -/
lemma integral_sum_sum_efun_aux {ι κ : Type*} (a b : ℝ) (g : ι → κ → ℤ)
    (s : Finset ι) (t : Finset κ) :
    IntervalIntegrable (fun α => ∑ u ∈ s, ∑ v ∈ t, efun (g u v) α) MeasureTheory.volume a b ∧
      ∫ α in a..b, (∑ u ∈ s, ∑ v ∈ t, efun (g u v) α)
        = ∑ u ∈ s, ∑ v ∈ t, ∫ α in a..b, efun (g u v) α := by
  classical
  refine Finset.induction_on s ?_ ?_
  · constructor
    · simp
    · simp
  · intro c s hc ih
    have h1 : IntervalIntegrable (fun α => ∑ v ∈ t, efun (g c v) α) MeasureTheory.volume a b :=
      (integral_sum_efun_aux a b (g c) t).1
    constructor
    · simpa only [Finset.sum_insert hc] using h1.add ih.1
    · simp only [Finset.sum_insert hc]
      rw [intervalIntegral.integral_add h1 ih.1, ih.2, integral_sum_efun]

/-- The integral of a doubly indexed finite sum of phases is the sum of the integrals. -/
lemma integral_sum_sum_efun {ι κ : Type*} (a b : ℝ) (s : Finset ι) (t : Finset κ)
    (g : ι → κ → ℤ) :
    ∫ α in a..b, (∑ u ∈ s, ∑ v ∈ t, efun (g u v) α)
      = ∑ u ∈ s, ∑ v ∈ t, ∫ α in a..b, efun (g u v) α :=
  (integral_sum_sum_efun_aux a b g s t).2

/-- The double indicator sum equals the cardinality of the collision set (for any `AddCommMonoidWithOne`). -/
lemma card_eq_double_sum {R : Type*} [AddCommMonoidWithOne R] (P : Polynomial ℤ)
    (A : Finset ℕ) :
    ((E4set P A).card : R)
      = ∑ u ∈ tupleSet A, ∑ v ∈ tupleSet A, (if sval4 P u = sval4 P v then (1 : R) else 0) := by
  simp only [E4set]
  rw [Finset.natCast_card_filter, Finset.sum_product]

/-- **Integral identity**: `∫₀¹ (S * conj S) ^ 4 = #(E4set)`. -/
theorem integral_key (P : Polynomial ℤ) (A : Finset ℕ) :
    ∫ α in (0 : ℝ)..1, (Ssum P A α * conj (Ssum P A α)) ^ 4 = ((E4set P A).card : ℂ) := by
  have hexp : (∫ α in (0 : ℝ)..1, (Ssum P A α * conj (Ssum P A α)) ^ 4)
      = ∑ u ∈ tupleSet A, ∑ v ∈ tupleSet A,
          ∫ α in (0 : ℝ)..1, efun (sval4 P u - sval4 P v) α := by
    simp_rw [key_expansion]
    exact integral_sum_sum_efun (0 : ℝ) 1 (tupleSet A) (tupleSet A)
      (fun u v => sval4 P u - sval4 P v)
  have hsimp : (∑ u ∈ tupleSet A, ∑ v ∈ tupleSet A,
        ∫ α in (0 : ℝ)..1, efun (sval4 P u - sval4 P v) α)
      = ∑ u ∈ tupleSet A, ∑ v ∈ tupleSet A,
          (if sval4 P u = sval4 P v then (1 : ℂ) else 0) := by
    simp only [integral_efun, sub_eq_zero]
  rw [hexp, hsimp]
  exact (card_eq_double_sum (R := ℂ) (P := P) (A := A)).symm

/-- **Main theorem of §2**: the integral definition of `E₄` is the collision count. -/
theorem E4_eq_card (P : Polynomial ℤ) (A : Finset ℕ) :
    E4 P A = ((E4set P A).card : ℝ) := by
  have hpoint : ∀ α : ℝ,
      (((‖Ssum P A α‖ : ℝ) ^ 8 : ℝ) : ℂ) = (Ssum P A α * conj (Ssum P A α)) ^ 4 :=
    fun α => ofReal_norm_pow_eight (Ssum P A α)
  have hcast : (((∫ α in (0 : ℝ)..1, ‖Ssum P A α‖ ^ 8 : ℝ)) : ℂ)
      = ∫ α in (0 : ℝ)..1, (Ssum P A α * conj (Ssum P A α)) ^ 4 := by
    rw [← intervalIntegral.integral_ofReal]
    exact intervalIntegral.integral_congr (fun α _ => hpoint α)
  have hmain : (((∫ α in (0 : ℝ)..1, ‖Ssum P A α‖ ^ 8 : ℝ)) : ℂ)
      = ((E4set P A).card : ℂ) := by
    rw [hcast, integral_key P A]
  have hre := congrArg Complex.re hmain
  have hfin : (∫ α in (0 : ℝ)..1, ‖Ssum P A α‖ ^ 8 : ℝ) = ((E4set P A).card : ℝ) := by
    simpa using hre
  show (∫ α in (0 : ℝ)..1, ‖Ssum P A α‖ ^ 8 : ℝ) = ((E4set P A).card : ℝ)
  exact hfin

/-! ## §3.1 Diagonal lower bound: `n ^ 4 ≤ E4` -/

/-- `A ^ 4` has cardinality `|A| ^ 4`. -/
lemma tupleSet_card (A : Finset ℕ) : (tupleSet A).card = A.card ^ 4 := by
  rw [Fintype.card_piFinset, Finset.prod_const]
  simp

/-- The diagonal embedding `u ↦ (u, u)` lands in the collision set. -/
lemma tupleSet_image_subset (P : Polynomial ℤ) (A : Finset ℕ) :
    (tupleSet A).image (fun u => (u, u)) ⊆ E4set P A := by
  intro z hz
  simp only [Finset.mem_image] at hz
  obtain ⟨u, hu, rfl⟩ := hz
  simp only [E4set, Finset.mem_filter, Finset.mem_product]
  exact ⟨⟨hu, hu⟩, trivial⟩

/-- The diagonal embedding gives `|A| ^ 4 ≤ #(E4set P A)`. -/
lemma card_tupleSet_le (P : Polynomial ℤ) (A : Finset ℕ) :
    (tupleSet A).card ≤ (E4set P A).card := by
  calc (tupleSet A).card = ((tupleSet A).image (fun u => (u, u))).card :=
        (Finset.card_image_of_injective _ (fun a b h => congrArg Prod.fst h)).symm
    _ ≤ (E4set P A).card := Finset.card_le_card (tupleSet_image_subset P A)

/-- **Diagonal lower bound**, real form: `n ^ 4 ≤ #(E4set P A)`. -/
theorem card_pow_four_le (P : Polynomial ℤ) (A : Finset ℕ) :
    (A.card : ℝ) ^ 4 ≤ ((E4set P A).card : ℝ) := by
  have h := card_tupleSet_le P A
  rw [tupleSet_card] at h
  exact_mod_cast h


/-- **E4-level diagonal lower bound**: `n ^ 4 ≤ E4 P A`. -/
theorem E4_ge_pow_four (P : Polynomial ℤ) (A : Finset ℕ) :
    (A.card : ℝ) ^ 4 ≤ E4 P A := by
  rw [E4_eq_card]
  exact card_pow_four_le P A
/-! ## §3.2 Fibre decomposition: `#(E4set P A) = ∑_k (fibre k) ^ 2` -/

/-- The number of quadruples whose `P`-sum equals `k`. -/
def e4fiber (P : Polynomial ℤ) (A : Finset ℕ) (k : ℤ) : ℕ :=
  ((tupleSet A).filter (fun u => sval4 P u = k)).card

/-- `E4set` is the collision set whose cardinality `collisionCount` counts. -/
lemma E4set_eq_collision (P : Polynomial ℤ) (A : Finset ℕ) :
    E4set P A = ((tupleSet A) ×ˢ (tupleSet A)).filter
      (fun z => sval4 P z.1 = sval4 P z.2) := rfl

/-- **Exact decomposition**: `#(E4set P A) = ∑_k (fibre k) ^ 2`. -/
theorem E4set_card_eq_sum_fiber_sq (P : Polynomial ℤ) (A : Finset ℕ) :
    (E4set P A).card
      = ∑ k ∈ (tupleSet A).image (sval4 P), (e4fiber P A k) ^ 2 := by
  rw [E4set_eq_collision]
  exact GoldbachCircleToolkit.collisionCount_eq_sum_fiber_sq (tupleSet A) (sval4 P)

/-- The fibres sum to `|A| ^ 4`. -/
lemma sum_e4fiber (P : Polynomial ℤ) (A : Finset ℕ) :
    ∑ k ∈ (tupleSet A).image (sval4 P), e4fiber P A k = A.card ^ 4 := by
  rw [← tupleSet_card A]
  exact (Finset.card_eq_sum_card_image (sval4 P) (tupleSet A)).symm

/-! ## §3.3 Support bound: at most `(8 H + 1) M ^ 3` admissible `P`-sums -/

/-- The coefficient height `H(P) = ∑_{j < 4} |c_j|`. -/
def coeffAbsSum (P : Polynomial ℤ) : ℕ := ∑ j ∈ Finset.range 4, (P.coeff j).natAbs

/-- A cubic polynomial on `[1, M]` is bounded by `H * M ^ 3`. -/
lemma eval_abs_le (P : Polynomial ℤ) (hdeg : P.natDegree = 3) {M : ℕ} {x : ℤ}
    (hx1 : 1 ≤ x) (hxM : x ≤ (M : ℤ)) :
    |P.eval x| ≤ (coeffAbsSum P : ℤ) * (M : ℤ) ^ 3 := by
  rw [Polynomial.eval_eq_sum_range]
  rw [show P.natDegree + 1 = 4 from by omega]
  refine (Finset.abs_sum_le_sum_abs (fun i => P.coeff i * x ^ i) (Finset.range 4)).trans ?_
  have step : ∀ i ∈ Finset.range 4,
      |P.coeff i * x ^ i| ≤ ((P.coeff i).natAbs : ℤ) * (M : ℤ) ^ 3 := by
    intro i hi
    have hi3 : i ≤ 3 := by
      simp only [Finset.mem_range] at hi
      omega
    have hx0 : (0 : ℤ) ≤ x := by omega
    rw [abs_mul, abs_pow, abs_of_nonneg hx0, (Int.natCast_natAbs (P.coeff i)).symm]
    have hxi : x ^ i ≤ (M : ℤ) ^ 3 := by
      refine (pow_le_pow_left₀ hx0 hxM i).trans ?_
      exact pow_le_pow_right₀ (by omega : (1 : ℤ) ≤ (M : ℤ)) hi3
    exact mul_le_mul_of_nonneg_left hxi (by positivity)
  refine (Finset.sum_le_sum step).trans ?_
  rw [← Finset.sum_mul, ← Nat.cast_sum]
  rfl

/-- The absolute value of the `P`-sum is bounded by `4 H M ^ 3`. -/
lemma sval4_abs_le (P : Polynomial ℤ) (hdeg : P.natDegree = 3) {M : ℕ}
    {A : Finset ℕ} (hA : A ⊆ Finset.Icc 1 M) {u : Fin 4 → ℕ} (hu : u ∈ tupleSet A) :
    |sval4 P u| ≤ 4 * (coeffAbsSum P : ℤ) * (M : ℤ) ^ 3 := by
  have hmem : ∀ i : Fin 4, u i ∈ A := by
    intro i
    exact (Fintype.mem_piFinset.mp hu) i
  have hbd : ∀ i : Fin 4, |P.eval ((u i : ℕ) : ℤ)| ≤ (coeffAbsSum P : ℤ) * (M : ℤ) ^ 3 := by
    intro i
    have hi := hA (hmem i)
    simp only [Finset.mem_Icc] at hi
    exact eval_abs_le P hdeg (by exact_mod_cast hi.1) (by exact_mod_cast hi.2)
  calc |sval4 P u| = |∑ i : Fin 4, P.eval ((u i : ℕ) : ℤ)| := rfl
    _ ≤ ∑ i : Fin 4, |P.eval ((u i : ℕ) : ℤ)| :=
          Finset.abs_sum_le_sum_abs (fun i : Fin 4 => P.eval ((u i : ℕ) : ℤ)) Finset.univ
    _ ≤ ∑ _i : Fin 4, (coeffAbsSum P : ℤ) * (M : ℤ) ^ 3 :=
          Finset.sum_le_sum (fun i _ => hbd i)
    _ = 4 * ((coeffAbsSum P : ℤ) * (M : ℤ) ^ 3) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          norm_num
    _ = 4 * (coeffAbsSum P : ℤ) * (M : ℤ) ^ 3 := by ring

/-- Cardinality of a symmetric integer interval: `#[-N, N] = 2 N + 1`. -/
lemma card_Icc_neg (N : ℕ) : (Finset.Icc (-(N : ℤ)) (N : ℤ)).card = 2 * N + 1 := by
  rw [Int.card_Icc]
  have h : ((N : ℤ) + 1 - (-(N : ℤ))) = ((2 * N + 1 : ℕ) : ℤ) := by
    push_cast
    ring
  rw [h, Int.toNat_natCast]

/-- Arithmetic: `2 * (4 H M ^ 3) + 1 ≤ (8 H + 1) M ^ 3`. -/
lemma two_mul_bound (H M : ℕ) (hM : 1 ≤ M) :
    2 * (4 * H * M ^ 3) + 1 ≤ (8 * H + 1) * M ^ 3 := by
  have hM3 : (1 : ℕ) ≤ M ^ 3 := by
    calc (1 : ℕ) = 1 * 1 * 1 := by norm_num
      _ ≤ M * M * M := Nat.mul_le_mul (Nat.mul_le_mul hM hM) hM
      _ = M ^ 3 := by ring
  nlinarith [hM3]

/-- The `P`-sum takes at most `2 * (4 H M ^ 3) + 1` values. The hypothesis `1 ≤ M` is kept
for interface compatibility with the other support-bound lemmas. -/
lemma card_image_le (P : Polynomial ℤ) (hdeg : P.natDegree = 3) {M : ℕ} (_hM : 1 ≤ M)
    {A : Finset ℕ} (hA : A ⊆ Finset.Icc 1 M) :
    ((tupleSet A).image (sval4 P)).card ≤ 2 * (4 * coeffAbsSum P * M ^ 3) + 1 := by
  have hsub : (tupleSet A).image (sval4 P) ⊆
      Finset.Icc (-((4 * coeffAbsSum P * M ^ 3 : ℕ) : ℤ))
        ((4 * coeffAbsSum P * M ^ 3 : ℕ) : ℤ) := by
    intro k hk
    simp only [Finset.mem_image] at hk
    obtain ⟨u, hu, rfl⟩ := hk
    have habs := sval4_abs_le P hdeg hA hu
    have hB : ((4 * coeffAbsSum P * M ^ 3 : ℕ) : ℤ)
        = 4 * (coeffAbsSum P : ℤ) * (M : ℤ) ^ 3 := by
      push_cast
      ring
    rw [hB]
    simp only [Finset.mem_Icc]
    exact abs_le.mp habs
  calc ((tupleSet A).image (sval4 P)).card
      ≤ (Finset.Icc (-((4 * coeffAbsSum P * M ^ 3 : ℕ) : ℤ))
          ((4 * coeffAbsSum P * M ^ 3 : ℕ) : ℤ)).card := Finset.card_le_card hsub
    _ = 2 * (4 * coeffAbsSum P * M ^ 3) + 1 := card_Icc_neg _

/-! ## §3.4 Cauchy lower bound: `n ^ 8 / ((8 H + 1) M ^ 3) ≤ E4` -/

/-- **Cauchy lower bound**, real form. -/
theorem card_ge_cauchy (P : Polynomial ℤ) (hdeg : P.natDegree = 3) {M : ℕ} (hM : 1 ≤ M)
    {A : Finset ℕ} (hA : A ⊆ Finset.Icc 1 M) :
    (A.card : ℝ) ^ 8 / ((8 * (coeffAbsSum P : ℝ) + 1) * (M : ℝ) ^ 3)
      ≤ ((E4set P A).card : ℝ) := by
  set T := (tupleSet A).image (sval4 P) with hT
  have hfib : ((E4set P A).card : ℝ) = ∑ k ∈ T, ((e4fiber P A k : ℝ)) ^ 2 := by
    rw [E4set_card_eq_sum_fiber_sq P A, Nat.cast_sum]
    exact Finset.sum_congr rfl (fun k _ => by push_cast; ring)
  have hsum : ∑ k ∈ T, (e4fiber P A k : ℝ) = (A.card : ℝ) ^ 4 := by
    rw [← Nat.cast_sum, sum_e4fiber P A]
    push_cast
    ring
  have hTle_nat : T.card ≤ (8 * coeffAbsSum P + 1) * M ^ 3 :=
    (card_image_le P hdeg hM hA).trans (two_mul_bound _ _ hM)
  have hcastT : ((8 * coeffAbsSum P + 1) * M ^ 3 : ℕ)
      = (8 * (coeffAbsSum P : ℝ) + 1) * (M : ℝ) ^ 3 := by
    push_cast
    ring
  have hTle : (T.card : ℝ) ≤ (8 * (coeffAbsSum P : ℝ) + 1) * (M : ℝ) ^ 3 := by
    rw [← hcastT]
    exact_mod_cast hTle_nat
  have hcauchy : ((A.card : ℝ) ^ 4) ^ 2 ≤ (T.card : ℝ) * ((E4set P A).card : ℝ) := by
    have h := sq_sum_le_card_mul_sum_sq (s := T) (f := fun k => (e4fiber P A k : ℝ))
    rw [hsum, ← hfib] at h
    exact h
  have hpos : (0 : ℝ) < (8 * (coeffAbsSum P : ℝ) + 1) * (M : ℝ) ^ 3 := by
    have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
    have h2 : (0 : ℝ) < 8 * (coeffAbsSum P : ℝ) + 1 := by positivity
    exact mul_pos h2 (by positivity)
  rw [div_le_iff₀ hpos]
  have hstep1 : (A.card : ℝ) ^ 8 ≤ ((8 * (coeffAbsSum P : ℝ) + 1) * (M : ℝ) ^ 3)
      * ((E4set P A).card : ℝ) := by
    calc (A.card : ℝ) ^ 8 = ((A.card : ℝ) ^ 4) ^ 2 := by ring
      _ ≤ (T.card : ℝ) * ((E4set P A).card : ℝ) := hcauchy
      _ ≤ ((8 * (coeffAbsSum P : ℝ) + 1) * (M : ℝ) ^ 3) * ((E4set P A).card : ℝ) :=
            mul_le_mul_of_nonneg_right hTle (by positivity)
  calc (A.card : ℝ) ^ 8
      ≤ ((8 * (coeffAbsSum P : ℝ) + 1) * (M : ℝ) ^ 3) * ((E4set P A).card : ℝ) := hstep1
    _ = ((E4set P A).card : ℝ) * ((8 * (coeffAbsSum P : ℝ) + 1) * (M : ℝ) ^ 3) := by ring


/-- **E4-level Cauchy lower bound**: `n ^ 8 / ((8 H + 1) M ^ 3) ≤ E4 P A` for `A ⊆ [1, M]`. -/
theorem E4_ge_cauchy (P : Polynomial ℤ) (hdeg : P.natDegree = 3) {M : ℕ} (hM : 1 ≤ M)
    {A : Finset ℕ} (hA : A ⊆ Finset.Icc 1 M) :
    (A.card : ℝ) ^ 8 / ((8 * (coeffAbsSum P : ℝ) + 1) * (M : ℝ) ^ 3) ≤ E4 P A := by
  rw [E4_eq_card]
  exact card_ge_cauchy P hdeg hM hA
/-! ## §3.5 Pointwise lower bound and its average -/

/-- **Pointwise lower bound**: `c(P) * (n ^ 4 + n ^ 8 / M ^ 3) ≤ E4 P A` with `c(P) = 1 / (2 (8 H + 1))`. -/
theorem E4_pointwise_lower (P : Polynomial ℤ) (hdeg : P.natDegree = 3) {M : ℕ} (hM : 2 ≤ M)
    {A : Finset ℕ} (hA : A ⊆ Finset.Icc 1 M) :
    (1 / (2 * (8 * (coeffAbsSum P : ℝ) + 1))) *
      ((A.card : ℝ) ^ 4 + (A.card : ℝ) ^ 8 / (M : ℝ) ^ 3) ≤ E4 P A := by
  have hM1 : (1 : ℕ) ≤ M := by omega
  have h1 : (A.card : ℝ) ^ 4 ≤ E4 P A := by
    rw [E4_eq_card]
    exact card_pow_four_le P A
  have h2 : (A.card : ℝ) ^ 8 / ((8 * (coeffAbsSum P : ℝ) + 1) * (M : ℝ) ^ 3) ≤ E4 P A := by
    rw [E4_eq_card]
    exact card_ge_cauchy P hdeg hM1 hA
  set K : ℝ := 8 * (coeffAbsSum P : ℝ) + 1 with hK
  set a : ℝ := (A.card : ℝ) ^ 4 with ha
  set b : ℝ := (A.card : ℝ) ^ 8 / (M : ℝ) ^ 3 with hb
  have hKpos : (0 : ℝ) < K := by rw [hK]; positivity
  have hK1 : (1 : ℝ) ≤ K := by linarith
  have hbK : b / K ≤ E4 P A := by
    rw [hb, hK, div_div, mul_comm]
    exact h2
  have hE : (0 : ℝ) ≤ E4 P A := by
    rw [E4_eq_card]
    positivity
  have hsum2 : a + b ≤ E4 P A * (2 * K) := by
    have ha' : a ≤ E4 P A := by rw [ha]; exact h1
    have hb' : b ≤ E4 P A * K := (div_le_iff₀ hKpos).mp hbK
    have hEk : E4 P A ≤ E4 P A * K := by nlinarith [hE, hK1]
    nlinarith [ha', hb', hEk]
  have hgoal : (1 / (2 * (8 * (coeffAbsSum P : ℝ) + 1))) *
      ((A.card : ℝ) ^ 4 + (A.card : ℝ) ^ 8 / (M : ℝ) ^ 3) = (a + b) / (2 * K) := by
    rw [hK, ha, hb, one_div, div_eq_mul_inv]
    ring
  rw [hgoal, div_le_iff₀ (by positivity : (0 : ℝ) < 2 * K)]
  exact hsum2

/-- The averaging operator: the arithmetic mean over all `n`-element subsets of `[1, M]`. -/
noncomputable def B1avg (P : Polynomial ℤ) (M n : ℕ) : ℝ :=
  (∑ A ∈ (Finset.Icc 1 M).powersetCard n, E4 P A) / (M.choose n : ℝ)

/-- **B1 lower bound, averaged form (unconditional)**. -/
theorem B1_lower (P : Polynomial ℤ) (hdeg : P.natDegree = 3) (M n : ℕ)
    (hM : 2 ≤ M) (hnM : n ≤ M) :
    ∃ c : ℝ, 0 < c ∧
      c * ((n : ℝ) ^ 4 + (n : ℝ) ^ 8 / (M : ℝ) ^ 3) ≤ B1avg P M n := by
  refine ⟨1 / (2 * (8 * (coeffAbsSum P : ℝ) + 1)), by positivity, ?_⟩
  set c : ℝ := 1 / (2 * (8 * (coeffAbsSum P : ℝ) + 1)) with hc
  set X : ℝ := (n : ℝ) ^ 4 + (n : ℝ) ^ 8 / (M : ℝ) ^ 3 with hX
  have hcard : (Finset.Icc 1 M).card = M := by
    rw [Nat.card_Icc]
    omega
  have hchoose : ((Finset.Icc 1 M).powersetCard n).card = M.choose n := by
    rw [Finset.card_powersetCard, hcard]
  have hpos : (0 : ℝ) < (M.choose n : ℝ) := by
    have := Nat.choose_pos hnM
    exact_mod_cast this
  have hterm : ∀ A ∈ (Finset.Icc 1 M).powersetCard n, c * X ≤ E4 P A := by
    intro A hA
    obtain ⟨hAsub, hAcard⟩ := Finset.mem_powersetCard.mp hA
    have h := E4_pointwise_lower P hdeg hM hAsub
    rw [hAcard] at h
    exact h
  have hsum : c * X * (M.choose n : ℝ)
      ≤ ∑ A ∈ (Finset.Icc 1 M).powersetCard n, E4 P A := by
    calc c * X * (M.choose n : ℝ)
        = ∑ A ∈ (Finset.Icc 1 M).powersetCard n, c * X := by
          rw [Finset.sum_const, hchoose, nsmul_eq_mul]
          ring
      _ ≤ ∑ A ∈ (Finset.Icc 1 M).powersetCard n, E4 P A := Finset.sum_le_sum hterm
  rw [B1avg, le_div_iff₀ hpos]
  exact hsum

end GoldbachCircleToolkit.E4IntegralCollision
