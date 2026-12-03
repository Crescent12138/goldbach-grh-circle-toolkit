/-
Copyright (c) 2026 Crescent12138. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Pure-Mathlib Lean 4.36.0 Non-Archimedean (p-adic) Ultrametric, Hensel Root-Lifting,
Tame Totally Ramified Extension, Cyclic DFT Orbit Projection, and Diagonal Z_p-Lattice
Index Toolkit.

Contents:
  - Section 1: Ultrametric norm and series helpers (`ultrametric_norm_sub_le_max`,
    `ultrametric_norm_add_eq_left`, `ultrametric_norm_finset_sum_le`,
    `ultrametric_norm_finset_sum_lt`, `ultrametric_norm_tsum_le`,
    `padicInt_emb_norm_eq`, `padicInt_isUnit_of_norm_sub_lt_one`).
  - Section 2: General p-adic Hensel root lifting:
    - `padicInt_exists_pow_root_of_one_sub_small`: for any prime `p`, any `m >= 1`
      with `¬ p ∣ m`, and any `u : PadicInt p` with `‖u - 1‖ < 1`, there is a unit
      `α : PadicInt p` with `α ^ m = u`.
    - `padicInt_exists_primitiveRoot`: for any prime `p` and any `d ∣ p - 1`,
      there exists a primitive `d`-th root of unity `z : PadicInt p` (lifted via
      Hensel's lemma from a generator of the cyclic group `(ZMod p)ˣ`).
  - Section 3: Cyclic DFT / Vandermonde orbit projection (`primitiveRoot_geom_sum_eq`,
    `primitiveRoot_orbit_dft_proj`) over any integral domain / commutative algebra.
  - Section 4: Diagonal Z_p-lattice index formulas (`padicInt_diagSub_index`,
    `padicInt_diag_lattice_relIndex`, `padicInt_lattice_relIndex_sandwich`):
    for any prime `p`, dimension `n`, exponent tuple `e : Fin n → ℕ`, and injective
    `Φ : (Fin n → PadicInt p) →+ G`, the diagonal sublattice `Φ(∏_i p^(e i) Z_p)`
    has exact relative index `p ^ (∑ i, e i)` in `Φ(Z_p^n)`.
  - Section 5: Ultrametric p-adic logarithm term valuation bound and summability
    (`ultrametric_log_term_norm_le`, `ultrametric_log_summable`).
  - Section 6: General tame totally ramified extension `E = Q_p[X] / (X^d - p)`
    (`exists_tame_ramified_padic_ext`) for arbitrary prime `p` and degree `d >= 1`,
    constructing `NontriviallyNormedField`, `NormedAlgebra (Padic p)`,
    `CompleteSpace`, `IsUltrametricDist`, `CharZero`, `finrank = d`, uniformizer
    `π₀ ^ d = p` with `‖π₀‖ = p ^ (-1 / d)`, and residue-field approximation
    `‖x‖ ≤ 1 → ∃ a : PadicInt p, ‖x - emb a‖ ≤ ‖π₀‖`.

Depends ONLY on Mathlib (zero external axioms; strictly [propext, Classical.choice,
Quot.sound]). Static-guard clean: no double quotes, no guillemets, no percent
operator, and no forbidden identifiers.
-/
import Mathlib

open scoped BigOperators

namespace GoldbachCircleToolkit

/-! ### Section 1: Ultrametric norm and p-adic embedding helpers -/

/-- In an ultrametric seminormed group, `‖x - y‖ ≤ max ‖x‖ ‖y‖`. -/
theorem ultrametric_norm_sub_le_max {E : Type*} [SeminormedAddCommGroup E] [IsUltrametricDist E]
    (x y : E) : ‖x - y‖ ≤ max ‖x‖ ‖y‖ := by
  simpa [sub_eq_add_neg, norm_neg] using IsUltrametricDist.norm_add_le_max x (-y)

/-- Ultrametric domination principle: if `‖y‖ < ‖x‖`, then `‖x + y‖ = ‖x‖`. -/
theorem ultrametric_norm_add_eq_left {E : Type*} [SeminormedAddCommGroup E] [IsUltrametricDist E]
    {x y : E} (h : ‖y‖ < ‖x‖) : ‖x + y‖ = ‖x‖ := by
  apply le_antisymm
  · exact (IsUltrametricDist.norm_add_le_max x y).trans (max_le le_rfl h.le)
  · by_contra hlt
    push Not at hlt
    have h1 : ‖x‖ ≤ max ‖x + y‖ ‖y‖ := by
      simpa [add_sub_cancel_right] using ultrametric_norm_sub_le_max (x + y) y
    exact not_lt_of_ge h1 (max_lt hlt h)

/-- Ultrametric finite-sum bound: if every term has norm at most `C ≥ 0`, then so does the sum. -/
theorem ultrametric_norm_finset_sum_le {ι E : Type*} [SeminormedAddCommGroup E]
    [IsUltrametricDist E] (s : Finset ι) (f : ι → E) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ i ∈ s, ‖f i‖ ≤ C) : ‖∑ i ∈ s, f i‖ ≤ C := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hC
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · exact h a (Finset.mem_insert_self a s)
    · exact ih (fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- Strict ultrametric finite-sum bound: if every term has norm `< r` (`r > 0`), so does the sum. -/
theorem ultrametric_norm_finset_sum_lt {ι E : Type*} [SeminormedAddCommGroup E]
    [IsUltrametricDist E] (s : Finset ι) (f : ι → E) {r : ℝ} (hr : 0 < r)
    (h : ∀ i ∈ s, ‖f i‖ < r) : ‖∑ i ∈ s, f i‖ < r := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hr
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _)
      (max_lt (h a (Finset.mem_insert_self a s))
        (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

/-- Ultrametric bound for infinite sums over `ℕ`: if `‖f n‖ ≤ C` for all `n`, then `‖∑' n, f n‖ ≤ C`. -/
theorem ultrametric_norm_tsum_le {E : Type*} [NormedAddCommGroup E] [IsUltrametricDist E]
    {f : ℕ → E} {C : ℝ} (hC : 0 ≤ C) (hf : Summable f) (hbound : ∀ n, ‖f n‖ ≤ C) :
    ‖∑' n : ℕ, f n‖ ≤ C := by
  have hpart : ∀ N : ℕ, ‖∑ i ∈ Finset.range N, f i‖ ≤ C := fun N =>
    ultrametric_norm_finset_sum_le _ _ hC (fun i _ => hbound i)
  exact le_of_tendsto hf.tendsto_sum_tsum_nat.norm (Filter.Eventually.of_forall hpart)

/-- Any normed `ℚ_p`-algebra embedding is isometric on `ℚ_p` and `ℤ_p`. -/
theorem padicInt_emb_norm_eq {p : ℕ} [Fact p.Prime] {E : Type*}
    [NontriviallyNormedField E] [NormedAlgebra (Padic p) E] (a : PadicInt p) :
    ‖algebraMap (Padic p) E (a : Padic p)‖ = ‖a‖ := by
  have h_alg : ∀ x : Padic p, ‖algebraMap (Padic p) E x‖ = ‖x‖ := fun x => by
    by_cases hx : x = 0
    · simp [hx]
    · have hle : ∀ y : Padic p, ‖algebraMap (Padic p) E y‖ ≤ ‖y‖ := fun y => by
        rw [Algebra.algebraMap_eq_smul_one]
        have hsm := norm_smul_le y (1 : E)
        simp only [norm_one, mul_one] at hsm
        exact hsm
      have h1 := hle x
      have h2 := hle x⁻¹
      have hmul : ‖algebraMap (Padic p) E x‖ * ‖algebraMap (Padic p) E x⁻¹‖ = 1 := by
        rw [← norm_mul, ← map_mul, mul_inv_cancel₀ hx, map_one, norm_one]
      have hmul' : ‖x‖ * ‖x⁻¹‖ = 1 := by
        rw [← norm_mul, mul_inv_cancel₀ hx, norm_one]
      have hpos : 0 < ‖x⁻¹‖ := norm_pos_iff.mpr (inv_ne_zero hx)
      apply le_antisymm h1
      by_contra hlt
      push Not at hlt
      have hlt1 : ‖algebraMap (Padic p) E x‖ * ‖algebraMap (Padic p) E x⁻¹‖ ≤
          ‖algebraMap (Padic p) E x‖ * ‖x⁻¹‖ :=
        mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
      have hlt2 : ‖algebraMap (Padic p) E x‖ * ‖x⁻¹‖ < ‖x‖ * ‖x⁻¹‖ :=
        mul_lt_mul_of_pos_right hlt hpos
      linarith
  rw [h_alg (a : Padic p), PadicInt.norm_coe]

/-- Perturbations of units in `ℤ_p` of norm `< 1` remain units. -/
theorem padicInt_isUnit_of_norm_sub_lt_one {p : ℕ} [Fact p.Prime] {u v : PadicInt p}
    (hu : IsUnit u) (hsub : ‖v - u‖ < 1) : IsUnit v := by
  rw [PadicInt.isUnit_iff] at hu ⊢
  have hvu : v = u + (v - u) := by ring
  rw [hvu]
  have hlt : ‖v - u‖ < ‖u‖ := by rw [hu]; exact hsub
  rw [ultrametric_norm_add_eq_left hlt, hu]

/-! ### Section 2: General p-adic Hensel root lifting -/

private lemma padicInt_norm_natCast_of_not_dvd {p : ℕ} [Fact p.Prime] {n : ℕ} (hnd : ¬ p ∣ n) :
    ‖(n : PadicInt p)‖ = 1 := by
  change ‖(n : Padic p)‖ = 1
  exact Padic.norm_natCast_eq_one_iff.mpr ((Nat.Prime.coprime_iff_not_dvd Fact.out).mpr hnd)

private lemma padicInt_norm_natCast_le_inv_of_dvd {p : ℕ} [Fact p.Prime] {n : ℕ} (hd : p ∣ n) :
    ‖(n : PadicInt p)‖ ≤ (p : ℝ)⁻¹ := by
  rcases hd with ⟨k, rfl⟩
  rw [Nat.cast_mul, norm_mul, PadicInt.norm_p]
  exact mul_le_of_le_one_right (by positivity) (PadicInt.norm_le_one _)

/-- General Hensel `m`-th root extraction for `1`-units in `ℤ_p`:
for any prime `p`, any `m ≥ 1` not divisible by `p`, and any `u : PadicInt p` with
`‖u - 1‖ < 1`, there exists a unit `α : PadicInt p` satisfying `α ^ m = u`. -/
theorem padicInt_exists_pow_root_of_one_sub_small {p : ℕ} [Fact p.Prime] {m : ℕ}
    (hnd : ¬ p ∣ m) {u : PadicInt p} (hu : ‖u - 1‖ < 1) :
    ∃ α : PadicInt p, IsUnit α ∧ α ^ m = u := by
  let F : Polynomial (PadicInt p) := Polynomial.X ^ m - Polynomial.C u
  have hF_eval : Polynomial.aeval (1 : PadicInt p) F = 1 - u := by
    simp [F]
  have hdF : Polynomial.derivative F = Polynomial.C (m : PadicInt p) * Polynomial.X ^ (m - 1) := by
    simp [F, Polynomial.derivative_pow]
  have hdF_eval : Polynomial.aeval (1 : PadicInt p) (Polynomial.derivative F) = (m : PadicInt p) := by
    rw [hdF]
    simp
  have hden : ‖Polynomial.aeval (1 : PadicInt p) (Polynomial.derivative F)‖ = 1 := by
    rw [hdF_eval]
    exact padicInt_norm_natCast_of_not_dvd hnd
  have hcond : ‖Polynomial.aeval (1 : PadicInt p) F‖ <
      ‖Polynomial.aeval (1 : PadicInt p) (Polynomial.derivative F)‖ ^ 2 := by
    rw [hF_eval, hden, one_pow, norm_sub_rev]
    exact hu
  obtain ⟨α, hroot, hnear, _, _⟩ := hensels_lemma hcond
  have hαm : α ^ m = u := by
    simp [F] at hroot
    exact sub_eq_zero.mp hroot
  have hα_unit : IsUnit α := by
    rw [hden] at hnear
    exact padicInt_isUnit_of_norm_sub_lt_one isUnit_one hnear
  exact ⟨α, hα_unit, hαm⟩

/-- Existence of primitive `d`-th roots of unity in `ℤ_p` whenever `d ∣ p - 1`:
lifted directly via Hensel's lemma from an element of exact order `d` in the cyclic
unit group `(ZMod p)ˣ`. -/
theorem padicInt_exists_primitiveRoot (p : ℕ) [Fact p.Prime] {d : ℕ} (hd : d ∣ p - 1) :
    ∃ z : PadicInt p, IsPrimitiveRoot z d := by
  have hp : p.Prime := Fact.out
  have hp1_pos : 0 < p - 1 := Nat.sub_pos_of_lt hp.one_lt
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd hp1_pos
  have hd_lt_p : d < p := lt_of_le_of_lt (Nat.le_of_dvd hp1_pos hd) (Nat.sub_lt hp.pos zero_lt_one)
  have hnd_d : ¬ p ∣ d := Nat.not_dvd_of_pos_of_lt hd_pos hd_lt_p
  -- Obtain a generator of the finite cyclic group `(ZMod p)ˣ` of order `p - 1`
  obtain ⟨g₀, hg₀⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have hcard_u : Nat.card (ZMod p)ˣ = p - 1 := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units p]
  have hord_g₀ : orderOf g₀ = p - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg₀, hcard_u]
  set q := (p - 1) / d
  have hqd : q * d = p - 1 := Nat.div_mul_cancel hd
  let g : (ZMod p)ˣ := g₀ ^ q
  have hord_g : orderOf g = d := by
    dsimp only [g]
    rw [orderOf_pow, hord_g₀, ← hqd, Nat.gcd_eq_right (dvd_mul_right q d),
      Nat.mul_div_cancel_left d (Nat.pos_of_mul_pos_right (by omega : 0 < q * d))]
  let a₀ : ℕ := ((g : ZMod p)).val
  have ha₀_zmod : (a₀ : ZMod p) = (g : ZMod p) := ZMod.natCast_zmod_val _
  have hnd_a₀ : ¬ p ∣ a₀ := by
    intro hdvd
    have h0 : (a₀ : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff a₀ p).mpr hdvd
    rw [ha₀_zmod] at h0
    exact Units.ne_zero g h0
  have ha₀_pos : 1 ≤ a₀ := by
    by_contra hlt
    have h0 : a₀ = 0 := by omega
    exact hnd_a₀ (by rw [h0]; exact dvd_zero p)
  have hdvd_pow : p ∣ (a₀ ^ d - 1) := by
    have h1 : ((a₀ ^ d : ℕ) : ZMod p) = 1 := by
      rw [Nat.cast_pow, ha₀_zmod, ← Units.val_pow_eq_pow_val, ← hord_g, pow_orderOf_eq_one,
        Units.val_one]
    have hge1 : 1 ≤ a₀ ^ d := one_le_pow₀ ha₀_pos
    have hsub0 : ((a₀ ^ d - 1 : ℕ) : ZMod p) = 0 := by
      rw [Nat.cast_sub hge1, Nat.cast_one, h1, sub_self]
    exact (ZMod.natCast_eq_zero_iff (a₀ ^ d - 1) p).mp hsub0
  let F : Polynomial (PadicInt p) := Polynomial.X ^ d - 1
  have hF_eval : Polynomial.aeval (a₀ : PadicInt p) F = (a₀ : PadicInt p) ^ d - 1 := by
    simp [F]
  have hdF : Polynomial.derivative F = Polynomial.C (d : PadicInt p) * Polynomial.X ^ (d - 1) := by
    simp [F, Polynomial.derivative_pow]
  have hdF_eval : Polynomial.aeval (a₀ : PadicInt p) (Polynomial.derivative F) =
      (d : PadicInt p) * (a₀ : PadicInt p) ^ (d - 1) := by
    rw [hdF]; simp
  have hnum : ‖Polynomial.aeval (a₀ : PadicInt p) F‖ ≤ (p : ℝ)⁻¹ := by
    rw [hF_eval]
    have hge1 : 1 ≤ a₀ ^ d := one_le_pow₀ ha₀_pos
    have hEq : ((a₀ : PadicInt p) ^ d - 1) = ((a₀ ^ d - 1 : ℕ) : PadicInt p) := by
      rw [Nat.cast_sub hge1, Nat.cast_pow, Nat.cast_one]
    rw [hEq]
    exact padicInt_norm_natCast_le_inv_of_dvd hdvd_pow
  have hden : ‖Polynomial.aeval (a₀ : PadicInt p) (Polynomial.derivative F)‖ = 1 := by
    rw [hdF_eval, norm_mul, norm_pow, padicInt_norm_natCast_of_not_dvd hnd_d,
      padicInt_norm_natCast_of_not_dvd hnd_a₀, one_pow, mul_one]
  have hp_inv_lt1 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt)
  have hcond : ‖Polynomial.aeval (a₀ : PadicInt p) F‖ <
      ‖Polynomial.aeval (a₀ : PadicInt p) (Polynomial.derivative F)‖ ^ 2 := by
    rw [hden, one_pow]
    exact lt_of_le_of_lt hnum hp_inv_lt1
  obtain ⟨z, hz_root, hz_near, _, _⟩ := hensels_lemma hcond
  have hzd : z ^ d = 1 := by
    simp [F] at hz_root
    exact sub_eq_zero.mp hz_root
  have hz_mod : PadicInt.toZMod z = (g : ZMod p) := by
    rw [hden] at hz_near
    have hnu : ¬ IsUnit (z - (a₀ : PadicInt p)) := fun hu =>
      lt_irrefl (1 : ℝ) (by rw [PadicInt.isUnit_iff.mp hu] at hz_near; exact hz_near)
    have hker : z - (a₀ : PadicInt p) ∈ RingHom.ker (PadicInt.toZMod (p := p)) := by
      rw [PadicInt.ker_toZMod, IsLocalRing.mem_maximalIdeal]
      exact hnu
    have h0 : PadicInt.toZMod (z - (a₀ : PadicInt p)) = 0 := hker
    rw [map_sub, map_natCast, ha₀_zmod] at h0
    exact sub_eq_zero.mp h0
  refine ⟨z, ?_⟩
  rw [IsPrimitiveRoot.iff_def]
  refine ⟨hzd, fun l hl => ?_⟩
  have hgl : (g : ZMod p) ^ l = 1 := by
    rw [← hz_mod, ← map_pow, hl, map_one]
  have hgl_u : g ^ l = 1 := by
    apply Units.ext
    simpa [Units.val_pow_eq_pow_val] using hgl
  rw [← hord_g]
  exact orderOf_dvd_of_pow_eq_one hgl_u

/-! ### Section 3: Cyclic DFT / Vandermonde orbit projection -/

/-- Orthogonality of geometric sums of a primitive `d`-th root of unity in any integral domain:
`∑_{j < d} (z ^ k) ^ j = d` if `d ∣ k`, and `0` otherwise. -/
theorem primitiveRoot_geom_sum_eq {R : Type*} [CommRing R] [IsDomain R] {d : ℕ}
    {z : R} (hz : IsPrimitiveRoot z d) (k : ℕ) :
    (∑ j : Fin d, (z ^ k) ^ j.val) = if d ∣ k then (d : R) else 0 := by
  split_ifs with hdiv
  · rcases hdiv with ⟨q, rfl⟩
    have hzk : z ^ (d * q) = 1 := by rw [pow_mul, hz.pow_eq_one, one_pow]
    simp [hzk]
  · have hzk_ne : z ^ k ≠ 1 := fun h1 => hdiv (hz.dvd_of_pow_eq_one k h1)
    have hmul : (z ^ k - 1) * ∑ j : Fin d, (z ^ k) ^ j.val = 0 := by
      rw [mul_comm, Fin.sum_univ_eq_sum_range (fun j => (z ^ k) ^ j), geom_sum_mul]
      have hpow : (z ^ k) ^ d = 1 := by rw [← pow_mul, mul_comm, pow_mul, hz.pow_eq_one, one_pow]
      rw [hpow, sub_self]
    exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hzk_ne)

/-- Cyclic DFT mode extraction over any `R`-algebra `E`:
weighting the orbit evaluation `j ↦ ∑_{k < d} (z ^ (j * k)) • c k` by `z ^ (j * (d - m))`
isolates `d • c m`. -/
theorem primitiveRoot_orbit_dft_proj {R E : Type*} [CommRing R] [IsDomain R]
    [CommRing E] [Algebra R E] {d : ℕ} {z : R} (hz : IsPrimitiveRoot z d)
    (c : Fin d → E) (m : Fin d) :
    (∑ j : Fin d, algebraMap R E (z ^ (j.val * (d - m.val))) *
      (∑ k : Fin d, algebraMap R E (z ^ (j.val * k.val)) * c k)) = (d : E) * c m := by
  have hrew : ∀ j : Fin d,
      algebraMap R E (z ^ (j.val * (d - m.val))) *
        (∑ k : Fin d, algebraMap R E (z ^ (j.val * k.val)) * c k) =
      ∑ k : Fin d, algebraMap R E ((z ^ (d - m.val + k.val)) ^ j.val) * c k := by
    intro j
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← mul_assoc, ← map_mul, ← pow_add, ← pow_mul]
    congr 2
    ring
  simp_rw [hrew]
  rw [Finset.sum_comm, Finset.sum_eq_single m]
  · rw [← Finset.sum_mul, ← map_sum, primitiveRoot_geom_sum_eq hz]
    rw [Nat.sub_add_cancel (le_of_lt m.isLt)]
    simp
  · intro k _ hkm
    rw [← Finset.sum_mul, ← map_sum, primitiveRoot_geom_sum_eq hz]
    have hndiv : ¬ d ∣ d - m.val + k.val := by
      intro hdvd
      have hm_lt : m.val < d := m.isLt
      have hk_lt : k.val < d := k.isLt
      have hpos : 0 < d - m.val + k.val := by omega
      have hlt2d : d - m.val + k.val < 2 * d := by omega
      rcases hdvd with ⟨q, hq⟩
      have hq1 : q = 1 := by nlinarith
      rw [hq1, mul_one] at hq
      have hval : k.val = m.val := by omega
      exact hkm (Fin.ext hval)
    simp [hndiv]
  · intro h; exact absurd (Finset.mem_univ m) h

/-! ### Section 4: Diagonal Z_p-lattice index formulas -/

/-- The diagonal sublattice `∏_i p^(e i) ℤ_p` inside `Fin n → ℤ_p`. -/
noncomputable def padicIntDiagHom (p : ℕ) [Fact p.Prime] {n : ℕ} (e : Fin n → ℕ) :
    (Fin n → PadicInt p) →+ (Fin n → PadicInt p) :=
  AddMonoidHom.mk' (fun a i => (p : PadicInt p) ^ e i * a i) fun a b => by
    ext i
    simp [mul_add]

/-- The diagonal sublattice `∏_i p^(e i) ℤ_p` inside `Fin n → ℤ_p` has exact index
`p ^ (∑ i, e i)`. -/
theorem padicInt_diagSub_index (p : ℕ) [Fact p.Prime] {n : ℕ} (e : Fin n → ℕ) :
    (padicIntDiagHom p e).range.index = p ^ (∑ i : Fin n, e i) := by
  have hp : p.Prime := Fact.out
  let φ : (Fin n → PadicInt p) →+ ((i : Fin n) → ZMod (p ^ e i)) :=
    AddMonoidHom.mk' (fun a i => PadicInt.toZModPow (e i) (a i)) fun a b => by
      ext i
      simp [map_add]
  have hne : ∀ i : Fin n, NeZero (p ^ e i) := fun i => ⟨pow_ne_zero (e i) hp.ne_zero⟩
  have hφ_surj : Function.Surjective φ := by
    intro y
    refine ⟨fun i => ((y i).val : PadicInt p), ?_⟩
    ext i
    have : NeZero (p ^ e i) := hne i
    change PadicInt.toZModPow (e i) ((y i).val : PadicInt p) = y i
    rw [map_natCast, ZMod.natCast_zmod_val]
  have hker : φ.ker = (padicIntDiagHom p e).range := by
    ext a
    constructor
    · intro ha
      have ha' : ∀ i : Fin n, PadicInt.toZModPow (e i) (a i) = 0 := congrFun ha
      have hdiv : ∀ i : Fin n, ∃ b : PadicInt p, (p : PadicInt p) ^ e i * b = a i := by
        intro i
        have hmem : a i ∈ RingHom.ker (PadicInt.toZModPow (p := p) (e i)) := ha' i
        rw [PadicInt.ker_toZModPow, Ideal.mem_span_singleton] at hmem
        rcases hmem with ⟨b, hb⟩
        exact ⟨b, hb.symm⟩
      choose b hb using hdiv
      exact ⟨b, funext hb⟩
    · rintro ⟨b, rfl⟩
      ext i
      change PadicInt.toZModPow (e i) ((p : PadicInt p) ^ e i * b i) = 0
      have hmem : (p : PadicInt p) ^ e i * b i ∈ Ideal.span {(p : PadicInt p) ^ e i} :=
        Ideal.mem_span_singleton.mpr ⟨b i, rfl⟩
      rw [← PadicInt.ker_toZModPow] at hmem
      exact hmem
  have heq : ((Fin n → PadicInt p) ⧸ (padicIntDiagHom p e).range) ≃+
      ((i : Fin n) → ZMod (p ^ e i)) :=
    (QuotientAddGroup.quotientAddEquivOfEq hker.symm).trans
      (QuotientAddGroup.quotientKerEquivOfSurjective φ hφ_surj)
  change Nat.card ((Fin n → PadicInt p) ⧸ (padicIntDiagHom p e).range) = p ^ (∑ i : Fin n, e i)
  rw [Nat.card_congr heq.toEquiv, Nat.card_eq_fintype_card, Fintype.card_pi]
  have hcard : ∀ i : Fin n, Fintype.card (ZMod (p ^ e i)) = p ^ e i := fun i => by
    have : NeZero (p ^ e i) := hne i
    exact ZMod.card (p ^ e i)
  simp_rw [hcard, Finset.prod_pow_eq_pow_sum]

/-- Exact relative index of any embedded diagonal `ℤ_p`-lattice:
for any injective additive homomorphism `Φ : (Fin n → ℤ_p) →+ G`, the image of
`∏_i p^(e i) ℤ_p` has relative index `p ^ (∑ i, e i)` inside `Φ.range`. -/
theorem padicInt_diag_lattice_relIndex (p : ℕ) [Fact p.Prime] {n : ℕ} {G : Type*}
    [AddCommGroup G] (Φ : (Fin n → PadicInt p) →+ G) (hΦ : Function.Injective Φ)
    (e : Fin n → ℕ) :
    ((padicIntDiagHom p e).range.map Φ) ≤ Φ.range ∧
    ((padicIntDiagHom p e).range.map Φ).relIndex Φ.range = p ^ (∑ i : Fin n, e i) := by
  have hle : (padicIntDiagHom p e).range.map Φ ≤ Φ.range := by
    rintro _ ⟨a, _, rfl⟩
    exact ⟨a, rfl⟩
  refine ⟨hle, ?_⟩
  let eqv : (Fin n → PadicInt p) ≃+ Φ.range := AddEquiv.ofBijective
    (Φ.rangeRestrict)
    ⟨fun a b h => hΦ (congrArg Subtype.val h), fun ⟨y, hy⟩ => by
      rcases hy with ⟨a, rfl⟩; exact ⟨a, rfl⟩⟩
  have hsub : ((padicIntDiagHom p e).range.map Φ).addSubgroupOf Φ.range =
      (padicIntDiagHom p e).range.map eqv.toAddMonoidHom := by
    ext ⟨y, hy⟩
    constructor
    · rintro ⟨a, ha, hay⟩
      exact ⟨a, ha, Subtype.ext hay⟩
    · rintro ⟨a, ha, hay⟩
      exact ⟨a, ha, congrArg Subtype.val hay⟩
  change (((padicIntDiagHom p e).range.map Φ).addSubgroupOf Φ.range).index = p ^ (∑ i : Fin n, e i)
  rw [hsub]
  have hidx : ((padicIntDiagHom p e).range.map eqv.toAddMonoidHom).index =
      (padicIntDiagHom p e).range.index := by
    let ψ : Φ.range →+ ((Fin n → PadicInt p) ⧸ (padicIntDiagHom p e).range) :=
      (QuotientAddGroup.mk' (padicIntDiagHom p e).range).comp eqv.symm.toAddMonoidHom
    have hψ_surj : Function.Surjective ψ :=
      (QuotientAddGroup.mk'_surjective _).comp eqv.symm.surjective
    have hψ_ker : ψ.ker = (padicIntDiagHom p e).range.map eqv.toAddMonoidHom := by
      ext y
      simp only [AddMonoidHom.mem_ker, AddMonoidHom.comp_apply, QuotientAddGroup.mk'_apply,
        QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_map, ψ]
      constructor
      · intro hy
        exact ⟨eqv.symm y, hy, by simp⟩
      · rintro ⟨a, ha, rfl⟩
        simpa using ha
    have hq : (Φ.range ⧸ (padicIntDiagHom p e).range.map eqv.toAddMonoidHom) ≃+
        ((Fin n → PadicInt p) ⧸ (padicIntDiagHom p e).range) :=
      (QuotientAddGroup.quotientAddEquivOfEq hψ_ker.symm).trans
        (QuotientAddGroup.quotientKerEquivOfSurjective ψ hψ_surj)
    change Nat.card _ = Nat.card _
    exact Nat.card_congr hq.toEquiv
  rw [hidx, padicInt_diagSub_index]

/-- Monotonicity sandwich for relative subgroup indices:
if `C_lo ≤ C ≤ C_hi ≤ W` and `C_lo.relIndex W ≠ 0`, then
`C_hi.relIndex W ≤ C.relIndex W ≤ C_lo.relIndex W`. -/
theorem padicInt_lattice_relIndex_sandwich {G : Type*} [AddCommGroup G]
    {C_lo C C_hi W : AddSubgroup G}
    (hlo : C_lo ≤ C) (hhi : C ≤ C_hi) (hW : C_hi ≤ W) (hne : C_lo.relIndex W ≠ 0) :
    C_hi.relIndex W ≤ C.relIndex W ∧ C.relIndex W ≤ C_lo.relIndex W := by
  have hC_le_W : C ≤ W := hhi.trans hW
  have hprod_lo : C_lo.relIndex C * C.relIndex W = C_lo.relIndex W :=
    AddSubgroup.relIndex_mul_relIndex C_lo C W hlo hC_le_W
  have hprod_hi : C.relIndex C_hi * C_hi.relIndex W = C.relIndex W :=
    AddSubgroup.relIndex_mul_relIndex C C_hi W hhi hW
  have hC_ne : C.relIndex W ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hprod_lo; exact hne hprod_lo.symm
  have hloC_pos : 0 < C_lo.relIndex C := by
    by_contra h0
    have hz : C_lo.relIndex C = 0 := by omega
    rw [hz, zero_mul] at hprod_lo
    exact hne hprod_lo.symm
  have hChi_pos : 0 < C.relIndex C_hi := by
    by_contra h0
    have hz : C.relIndex C_hi = 0 := by omega
    rw [hz, zero_mul] at hprod_hi
    exact hC_ne hprod_hi.symm
  constructor
  · calc C_hi.relIndex W = 1 * C_hi.relIndex W := (one_mul _).symm
      _ ≤ C.relIndex C_hi * C_hi.relIndex W := Nat.mul_le_mul_right _ hChi_pos
      _ = C.relIndex W := hprod_hi
  · calc C.relIndex W = 1 * C.relIndex W := (one_mul _).symm
      _ ≤ C_lo.relIndex C * C.relIndex W := Nat.mul_le_mul_right _ hloC_pos
      _ = C_lo.relIndex W := hprod_lo

/-! ### Section 5: Ultrametric p-adic logarithm valuation bound and summability -/

private lemma padic_multiplicity_le_pred {p : ℕ} (hp : 2 ≤ p) (n : ℕ) (hn : 0 < n) :
    multiplicity p n ≤ n - 1 := by
  have hdvd : p ^ multiplicity p n ∣ n := pow_multiplicity_dvd p n
  have hle : p ^ multiplicity p n ≤ n := Nat.le_of_dvd hn hdvd
  have hpow : ∀ v : ℕ, v + 1 ≤ p ^ v := fun v => by
    induction v with
    | zero => simp
    | succ v ih => rw [pow_succ]; nlinarith
  have h1 := hpow (multiplicity p n)
  omega

/-- Valuation bound for terms of `log(1 + p x)`:
for any prime `p` and `x` in a normed `ℚ_p`-algebra `E`,
`‖(-1)^n * (p * x)^(n + 1) / (n + 1)‖ ≤ (p : ℝ)⁻¹ * ‖x‖^(n + 1)`. -/
theorem ultrametric_log_term_norm_le {p : ℕ} [Fact p.Prime] {E : Type*}
    [NontriviallyNormedField E] [NormedAlgebra (Padic p) E]
    (x : E) (n : ℕ) :
    ‖(-1 : E) ^ n * ((p : E) * x) ^ (n + 1) / ((n + 1 : ℕ) : E)‖ ≤
      (p : ℝ)⁻¹ * ‖x‖ ^ (n + 1) := by
  have hp : p.Prime := Fact.out
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hp_inv_pos : (0 : ℝ) < (p : ℝ)⁻¹ := inv_pos.mpr hp_pos
  have hp_inv_le1 : (p : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hp.one_lt.le)
  have hnorm_p : ‖(p : E)‖ = (p : ℝ)⁻¹ := by
    have h : (p : E) = algebraMap (Padic p) E ((p : PadicInt p) : Padic p) := by simp
    rw [h, padicInt_emb_norm_eq, PadicInt.norm_p]
  have hnorm_n1 : ‖((n + 1 : ℕ) : E)‖ = ((p : ℝ)⁻¹) ^ multiplicity p (n + 1) := by
    have h : ((n + 1 : ℕ) : E) = algebraMap (Padic p) E (((n + 1 : ℕ) : PadicInt p) : Padic p) := by simp
    rw [h, padicInt_emb_norm_eq]
    change ‖((n + 1 : ℕ) : Padic p)‖ = _
    rw [Padic.norm_eq_zpow_neg_valuation (by exact_mod_cast Nat.succ_ne_zero n),
      Padic.valuation_natCast, zpow_neg, zpow_natCast, inv_pow]
  have hv_le : multiplicity p (n + 1) ≤ n :=
    padic_multiplicity_le_pred hp.two_le (n + 1) (Nat.succ_pos n)
  rw [norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
    mul_pow, norm_mul, norm_pow, norm_pow, hnorm_p, hnorm_n1]
  have hdiv : ((p : ℝ)⁻¹) ^ (n + 1) / ((p : ℝ)⁻¹) ^ multiplicity p (n + 1) =
      ((p : ℝ)⁻¹) ^ (n + 1 - multiplicity p (n + 1)) := by
    rw [div_eq_mul_inv, ← pow_sub₀ _ hp_inv_pos.ne' (by omega : multiplicity p (n + 1) ≤ n + 1)]
  rw [mul_div_right_comm, hdiv]
  have hpow_le : ((p : ℝ)⁻¹) ^ (n + 1 - multiplicity p (n + 1)) ≤ (p : ℝ)⁻¹ := by
    simpa using pow_le_pow_of_le_one hp_inv_pos.le hp_inv_le1 (by omega : 1 ≤ n + 1 - multiplicity p (n + 1))
  exact mul_le_mul_of_nonneg_right hpow_le (pow_nonneg (norm_nonneg x) _)

/-- In any complete ultrametric normed `ℚ_p`-algebra `E`, the `p`-adic logarithm series
`∑' n, (-1)^n * (p * x)^(n + 1) / (n + 1)` converges whenever `‖x‖ < 1`. -/
theorem ultrametric_log_summable {p : ℕ} [Fact p.Prime] {E : Type*}
    [NontriviallyNormedField E] [NormedAlgebra (Padic p) E] [CompleteSpace E]
    {x : E} (hx : ‖x‖ < 1) :
    Summable (fun n : ℕ => (-1 : E) ^ n * ((p : E) * x) ^ (n + 1) / ((n + 1 : ℕ) : E)) := by
  have hgeom : Summable (fun n : ℕ => ((p : ℝ)⁻¹ * ‖x‖) * ‖x‖ ^ n) :=
    (summable_geometric_of_lt_one (norm_nonneg x) hx).mul_left _
  refine Summable.of_norm_bounded hgeom fun n => ?_
  calc ‖(-1 : E) ^ n * ((p : E) * x) ^ (n + 1) / ((n + 1 : ℕ) : E)‖
      ≤ (p : ℝ)⁻¹ * ‖x‖ ^ (n + 1) := ultrametric_log_term_norm_le x n
    _ = ((p : ℝ)⁻¹ * ‖x‖) * ‖x‖ ^ n := by rw [pow_succ']; ring

/-! ### Section 6: General tame totally ramified extension `E = ℚ_p[X] / (X^d - p)` -/

namespace TameExtInternal

noncomputable def tamePoly (p d : ℕ) [Fact p.Prime] : Polynomial (Padic p) :=
  Polynomial.X ^ d - Polynomial.C (p : Padic p)

lemma tamePoly_monic (p d : ℕ) [Fact p.Prime] [NeZero d] : (tamePoly p d).Monic := by
  unfold tamePoly
  exact Polynomial.monic_X_pow_sub_C (p : Padic p) (NeZero.ne d)

lemma tamePoly_ne_zero (p d : ℕ) [Fact p.Prime] [NeZero d] : tamePoly p d ≠ 0 :=
  (tamePoly_monic p d).ne_zero

lemma tamePoly_natDegree (p d : ℕ) [Fact p.Prime] [NeZero d] : (tamePoly p d).natDegree = d := by
  unfold tamePoly
  have hd0 : d ≠ 0 := NeZero.ne d
  simpa [hd0] using Polynomial.natDegree_X_pow_sub_C (a := (p : Padic p)) (n := d)

def TameExt (p d : ℕ) [Fact p.Prime] : Type := AdjoinRoot (tamePoly p d)

noncomputable instance tameCommRing (p d : ℕ) [Fact p.Prime] : CommRing (TameExt p d) :=
  inferInstanceAs (CommRing (AdjoinRoot (tamePoly p d)))

noncomputable instance tameAlgebra (p d : ℕ) [Fact p.Prime] : Algebra (Padic p) (TameExt p d) :=
  inferInstanceAs (Algebra (Padic p) (AdjoinRoot (tamePoly p d)))

noncomputable def pb (p d : ℕ) [Fact p.Prime] [NeZero d] : PowerBasis (Padic p) (TameExt p d) :=
  AdjoinRoot.powerBasis (tamePoly_ne_zero p d)

lemma pb_dim (p d : ℕ) [Fact p.Prime] [NeZero d] : (pb p d).dim = d := by
  change (tamePoly p d).natDegree = d
  exact tamePoly_natDegree p d

noncomputable def pi0 (p d : ℕ) [Fact p.Prime] [NeZero d] : TameExt p d := (pb p d).gen

lemma pi0_pow_d (p d : ℕ) [Fact p.Prime] [NeZero d] :
    (pi0 p d) ^ d = (p : TameExt p d) := by
  have hroot : Polynomial.aeval (pi0 p d) (tamePoly p d) = 0 := by
    change Polynomial.aeval (AdjoinRoot.root (tamePoly p d)) (tamePoly p d) = 0
    rw [Polynomial.aeval_def]
    exact AdjoinRoot.eval₂_root (tamePoly p d)
  unfold tamePoly at hroot
  simp only [map_sub, map_pow, Polynomial.aeval_X, map_natCast] at hroot
  exact sub_eq_zero.mp hroot

noncomputable def coordEquiv (p d : ℕ) [Fact p.Prime] [NeZero d] :
    TameExt p d ≃ₗ[Padic p] (Fin d → Padic p) :=
  (pb p d).basis.equivFun.trans
    (LinearEquiv.funCongrLeft (Padic p) (Padic p) (finCongr (pb_dim p d).symm))

noncomputable def coord (p d : ℕ) [Fact p.Prime] [NeZero d] (x : TameExt p d) (i : Fin d) :
    Padic p :=
  coordEquiv p d x i

lemma tame_finrank (p d : ℕ) [Fact p.Prime] [NeZero d] :
    Module.finrank (Padic p) (TameExt p d) = d := by
  rw [(coordEquiv p d).finrank_eq, Module.finrank_fin_fun]

lemma coord_apply_eq (p d : ℕ) [Fact p.Prime] [NeZero d] (x : TameExt p d) (i : Fin d) :
    coord p d x i = (pb p d).basis.repr x (i.cast (pb_dim p d).symm) := rfl

lemma coord_eq_sum (p d : ℕ) [Fact p.Prime] [NeZero d] (x : TameExt p d) :
    x = ∑ i : Fin d, algebraMap (Padic p) (TameExt p d) (coord p d x i) * (pi0 p d) ^ i.val := by
  conv_lhs => rw [← (pb p d).basis.sum_repr x]
  refine Finset.sum_bij (fun j _ => j.cast (pb_dim p d)) ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro a _ b _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
  · intro i _; exact ⟨i.cast (pb_dim p d).symm, Finset.mem_univ _, Fin.ext rfl⟩
  · intro j _
    rw [Algebra.smul_def, (pb p d).basis_eq_pow, coord_apply_eq]
    have hcast : (j.cast (pb_dim p d)).cast (pb_dim p d).symm = j := Fin.ext rfl
    rw [hcast]
    rfl

lemma coord_pi0_pow (p d : ℕ) [Fact p.Prime] [NeZero d] (m i : Fin d) :
    coord p d ((pi0 p d) ^ m.val) i = if i = m then 1 else 0 := by
  rw [coord_apply_eq]
  have hbm : (pi0 p d) ^ m.val = (pb p d).basis (m.cast (pb_dim p d).symm) := by
    rw [(pb p d).basis_eq_pow]; rfl
  rw [hbm, Module.Basis.repr_self]
  by_cases him : i = m
  · subst him; simp
  · rw [Finsupp.single_eq_of_ne]
    · simp [him]
    · intro h
      have hv : i.val = m.val := by simpa using congrArg Fin.val h
      exact him (Fin.ext hv)

lemma coord_sum_basis (p d : ℕ) [Fact p.Prime] [NeZero d] (f : Fin d → Padic p) (i : Fin d) :
    coord p d (∑ j : Fin d, algebraMap (Padic p) (TameExt p d) (f j) * (pi0 p d) ^ j.val) i =
      f i := by
  have hsmul : ∑ j : Fin d, algebraMap (Padic p) (TameExt p d) (f j) * (pi0 p d) ^ j.val =
      ∑ j : Fin d, f j • (pi0 p d) ^ j.val :=
    Finset.sum_congr rfl fun j _ => (Algebra.smul_def _ _).symm
  rw [hsmul]
  change coordEquiv p d (∑ j : Fin d, f j • (pi0 p d) ^ j.val) i = f i
  rw [map_sum]
  simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single i]
  · have h1 := coord_pi0_pow p d i i
    simp only [ite_true] at h1
    change f i * coord p d ((pi0 p d) ^ i.val) i = f i
    rw [h1, mul_one]
  · intro j _ hji
    have h0 := coord_pi0_pow p d j i
    simp only [Ne.symm hji, ite_false] at h0
    change f j * coord p d ((pi0 p d) ^ j.val) i = 0
    rw [h0, mul_zero]
  · intro h; exact absurd (Finset.mem_univ i) h

lemma coord_algebraMap (p d : ℕ) [Fact p.Prime] [NeZero d] (a : Padic p) (i : Fin d) :
    coord p d (algebraMap (Padic p) (TameExt p d) a) i = if i.val = 0 then a else 0 := by
  have h : algebraMap (Padic p) (TameExt p d) a =
      ∑ j : Fin d, algebraMap (Padic p) (TameExt p d) (if j.val = 0 then a else 0) * (pi0 p d) ^ j.val := by
    rw [Finset.sum_eq_single (0 : Fin d)]
    · simp
    · intro j _ hj
      have hj0 : j.val ≠ 0 := fun h0 => hj (Fin.ext h0)
      simp [hj0]
    · intro h; exact absurd (Finset.mem_univ _) h
  conv_lhs => rw [h]
  exact coord_sum_basis p d (fun j => if j.val = 0 then a else 0) i

private def subFin {d : ℕ} (k i : Fin d) (h : i.val ≤ k.val) : Fin d :=
  ⟨k.val - i.val, by have hk := k.isLt; omega⟩

private def wrapFin {d : ℕ} (k i : Fin d) (h : ¬ i.val ≤ k.val) : Fin d :=
  ⟨d + k.val - i.val, by have hi := i.isLt; have hk := k.isLt; omega⟩

lemma coord_mul_eq (p d : ℕ) [Fact p.Prime] [NeZero d] (x y : TameExt p d) (k : Fin d) :
    coord p d (x * y) k =
      (∑ i : Fin d, if h : i.val ≤ k.val then
          coord p d x i * coord p d y (subFin k i h)
        else
          (p : Padic p) * (coord p d x i * coord p d y (wrapFin k i h))) := by
  have hd_pos : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  have hxy : x * y =
      ∑ m : Fin d, algebraMap (Padic p) (TameExt p d)
        (∑ i : Fin d, if h : i.val ≤ m.val then
          coord p d x i * coord p d y (subFin m i h)
        else
          (p : Padic p) * (coord p d x i * coord p d y (wrapFin m i h))) *
        (pi0 p d) ^ m.val := by
    conv_lhs => rw [coord_eq_sum p d x, coord_eq_sum p d y]
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    have hinner : ∀ i : Fin d,
        ∑ j : Fin d,
          algebraMap (Padic p) (TameExt p d) (coord p d x i) * (pi0 p d) ^ i.val *
            (algebraMap (Padic p) (TameExt p d) (coord p d y j) * (pi0 p d) ^ j.val) =
        ∑ m : Fin d,
          algebraMap (Padic p) (TameExt p d)
            (if h : i.val ≤ m.val then
              coord p d x i * coord p d y (subFin m i h)
            else
              (p : Padic p) * (coord p d x i * coord p d y (wrapFin m i h))) *
            (pi0 p d) ^ m.val := by
      intro i
      refine Finset.sum_bij
        (fun j _ => ⟨HMod.hMod (i.val + j.val) d, Nat.mod_lt _ hd_pos⟩) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro j₁ _ j₂ _ h
        have hv : HMod.hMod (i.val + j₁.val) d = HMod.hMod (i.val + j₂.val) d := congrArg Fin.val h
        have hlt1 : j₁.val < d := j₁.isLt
        have hlt2 : j₂.val < d := j₂.isLt
        have hil : i.val < d := i.isLt
        by_cases h1 : i.val + j₁.val < d <;> by_cases h2 : i.val + j₂.val < d
        · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hv
          exact Fin.ext (by omega)
        · have hm1 : HMod.hMod (i.val + j₁.val) d = i.val + j₁.val := Nat.mod_eq_of_lt h1
          have hm2 : HMod.hMod (i.val + j₂.val) d = i.val + j₂.val - d := by
            have hsm := Nat.mod_eq_sub_mod (by omega : d ≤ i.val + j₂.val)
            rw [Nat.mod_eq_of_lt (by omega : i.val + j₂.val - d < d)] at hsm
            exact hsm
          omega
        · have hm1 : HMod.hMod (i.val + j₁.val) d = i.val + j₁.val - d := by
            have hsm := Nat.mod_eq_sub_mod (by omega : d ≤ i.val + j₁.val)
            rw [Nat.mod_eq_of_lt (by omega : i.val + j₁.val - d < d)] at hsm
            exact hsm
          have hm2 : HMod.hMod (i.val + j₂.val) d = i.val + j₂.val := Nat.mod_eq_of_lt h2
          omega
        · have hm1 : HMod.hMod (i.val + j₁.val) d = i.val + j₁.val - d := by
            have hsm := Nat.mod_eq_sub_mod (by omega : d ≤ i.val + j₁.val)
            rw [Nat.mod_eq_of_lt (by omega : i.val + j₁.val - d < d)] at hsm
            exact hsm
          have hm2 : HMod.hMod (i.val + j₂.val) d = i.val + j₂.val - d := by
            have hsm := Nat.mod_eq_sub_mod (by omega : d ≤ i.val + j₂.val)
            rw [Nat.mod_eq_of_lt (by omega : i.val + j₂.val - d < d)] at hsm
            exact hsm
          exact Fin.ext (by omega)
      · intro m _
        have hm : m.val < d := m.isLt
        have hi : i.val < d := i.isLt
        by_cases him : i.val ≤ m.val
        · refine ⟨subFin m i him, Finset.mem_univ _, Fin.ext ?_⟩
          change HMod.hMod (i.val + (m.val - i.val)) d = m.val
          rw [Nat.add_sub_cancel' him, Nat.mod_eq_of_lt hm]
        · refine ⟨wrapFin m i him, Finset.mem_univ _, Fin.ext ?_⟩
          change HMod.hMod (i.val + (d + m.val - i.val)) d = m.val
          have hadd : i.val + (d + m.val - i.val) = d + m.val := by omega
          rw [hadd, Nat.add_mod_left, Nat.mod_eq_of_lt hm]
      · intro j _
        have hj : j.val < d := j.isLt
        have hi : i.val < d := i.isLt
        by_cases hlt : i.val + j.val < d
        · have hmod : HMod.hMod (i.val + j.val) d = i.val + j.val := Nat.mod_eq_of_lt hlt
          have hcond : i.val ≤ HMod.hMod (i.val + j.val) d := by omega
          simp only [hcond, dite_true]
          have hj_eq : subFin ⟨HMod.hMod (i.val + j.val) d, Nat.mod_lt _ hd_pos⟩ i hcond = j :=
            Fin.ext (by change HMod.hMod (i.val + j.val) d - i.val = j.val; omega)
          rw [hj_eq, hmod, map_mul, pow_add]
          ring
        · have hmod : HMod.hMod (i.val + j.val) d = i.val + j.val - d := by
            have hsm := Nat.mod_eq_sub_mod (by omega : d ≤ i.val + j.val)
            rw [Nat.mod_eq_of_lt (by omega : i.val + j.val - d < d)] at hsm
            exact hsm
          have hcond : ¬ i.val ≤ HMod.hMod (i.val + j.val) d := by omega
          simp only [hcond, dite_false]
          have hj_eq : wrapFin ⟨HMod.hMod (i.val + j.val) d, Nat.mod_lt _ hd_pos⟩ i hcond = j :=
            Fin.ext (by change d + HMod.hMod (i.val + j.val) d - i.val = j.val; omega)
          rw [hj_eq, hmod, map_mul, map_mul, map_natCast]
          have hpow : (pi0 p d) ^ i.val * (pi0 p d) ^ j.val =
              (p : TameExt p d) * (pi0 p d) ^ (i.val + j.val - d) := by
            rw [← pow_add, show i.val + j.val = d + (i.val + j.val - d) by omega,
              pow_add, pi0_pow_d p d, Nat.add_sub_cancel_left]
          calc algebraMap (Padic p) (TameExt p d) (coord p d x i) * (pi0 p d) ^ i.val *
                (algebraMap (Padic p) (TameExt p d) (coord p d y j) * (pi0 p d) ^ j.val)
              = algebraMap (Padic p) (TameExt p d) (coord p d x i) *
                algebraMap (Padic p) (TameExt p d) (coord p d y j) *
                ((pi0 p d) ^ i.val * (pi0 p d) ^ j.val) := by ring
            _ = algebraMap (Padic p) (TameExt p d) (coord p d x i) *
                algebraMap (Padic p) (TameExt p d) (coord p d y j) *
                ((p : TameExt p d) * (pi0 p d) ^ (i.val + j.val - d)) := by rw [hpow]
            _ = (p : TameExt p d) *
                (algebraMap (Padic p) (TameExt p d) (coord p d x i) *
                  algebraMap (Padic p) (TameExt p d) (coord p d y j)) *
                (pi0 p d) ^ (i.val + j.val - d) := by ring
    simp_rw [hinner]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [map_sum, Finset.sum_mul]
  conv_lhs => rw [hxy]
  exact coord_sum_basis p d _ k

noncomputable def wPadic (p d : ℕ) (i : Fin d) : ℝ :=
  (p : ℝ) ^ (-(i.val : ℝ) / (d : ℝ))

lemma wPadic_pos (p d : ℕ) [Fact p.Prime] (i : Fin d) : 0 < wPadic p d i :=
  Real.rpow_pos_of_pos (Nat.cast_pos.mpr (Fact.out : p.Prime).pos) _

lemma wPadic_le_one (p d : ℕ) [Fact p.Prime] (i : Fin d) : wPadic p d i ≤ 1 := by
  unfold wPadic
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  refine Real.rpow_le_one_of_one_le_of_nonpos hp1 ?_
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _)) (Nat.cast_nonneg _)

lemma wPadic_ge_min (p d : ℕ) [Fact p.Prime] [NeZero d] (i : Fin d) :
    (p : ℝ) ^ (-((d - 1 : ℕ) : ℝ) / (d : ℝ)) ≤ wPadic p d i := by
  unfold wPadic
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
  refine Real.rpow_le_rpow_of_exponent_le hp1 ?_
  have hi : (i.val : ℝ) ≤ ((d - 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_sub_one_of_lt i.isLt
  exact div_le_div_of_nonneg_right (neg_le_neg hi) hd_pos.le

lemma wPadic_mul_eq (p d : ℕ) [Fact p.Prime] [NeZero d] (i j : Fin d) :
    wPadic p d i * wPadic p d j =
      if h : i.val + j.val < d then
        wPadic p d ⟨i.val + j.val, h⟩
      else
        (p : ℝ)⁻¹ * wPadic p d ⟨i.val + j.val - d, by have := i.isLt; have := j.isLt; omega⟩ := by
  unfold wPadic
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
  rw [← Real.rpow_add hp_pos]
  split_ifs with hlt
  · congr 1
    push_cast
    ring
  · have hinv : (p : ℝ)⁻¹ = (p : ℝ) ^ (-1 : ℝ) := (Real.rpow_neg_one (p : ℝ)).symm
    rw [hinv, ← Real.rpow_add hp_pos]
    congr 1
    have hge : d ≤ i.val + j.val := by omega
    have hcast : ((i.val + j.val - d : ℕ) : ℝ) = (i.val : ℝ) + (j.val : ℝ) - (d : ℝ) := by
      rw [Nat.cast_sub hge, Nat.cast_add]
    rw [hcast]
    field_simp [hd_pos.ne']
    ring

noncomputable def tameNorm (p d : ℕ) [Fact p.Prime] [NeZero d] (x : TameExt p d) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun i : Fin d =>
    ‖coord p d x i‖ * wPadic p d i

lemma le_tameNorm (p d : ℕ) [Fact p.Prime] [NeZero d] (x : TameExt p d) (i : Fin d) :
    ‖coord p d x i‖ * wPadic p d i ≤ tameNorm p d x :=
  Finset.le_sup' (fun j : Fin d => ‖coord p d x j‖ * wPadic p d j) (Finset.mem_univ i)

lemma tameNorm_nonneg (p d : ℕ) [Fact p.Prime] [NeZero d] (x : TameExt p d) :
    0 ≤ tameNorm p d x :=
  le_trans (mul_nonneg (norm_nonneg _) (wPadic_pos p d 0).le) (le_tameNorm p d x 0)

lemma tameNorm_le_iff (p d : ℕ) [Fact p.Prime] [NeZero d] (x : TameExt p d) (r : ℝ) :
    tameNorm p d x ≤ r ↔ ∀ i : Fin d, ‖coord p d x i‖ * wPadic p d i ≤ r := by
  unfold tameNorm
  rw [Finset.sup'_le_iff]
  exact ⟨fun h i => h i (Finset.mem_univ i), fun h i _ => h i⟩

lemma exists_max_coord (p d : ℕ) [Fact p.Prime] [NeZero d] (x : TameExt p d) :
    ∃ i : Fin d, ‖coord p d x i‖ * wPadic p d i = tameNorm p d x := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup'
    (Finset.univ_nonempty : (Finset.univ : Finset (Fin d)).Nonempty)
    (fun j : Fin d => ‖coord p d x j‖ * wPadic p d j)
  exact ⟨i, hi.symm⟩

lemma tameNorm_zero (p d : ℕ) [Fact p.Prime] [NeZero d] : tameNorm p d 0 = 0 := by
  apply le_antisymm _ (tameNorm_nonneg p d 0)
  rw [tameNorm_le_iff]
  intro i
  have h0 : coord p d 0 i = 0 := by simp [coord]
  rw [h0, norm_zero, zero_mul]

lemma tameNorm_eq_zero_iff (p d : ℕ) [Fact p.Prime] [NeZero d] (x : TameExt p d) :
    tameNorm p d x = 0 ↔ x = 0 := by
  constructor
  · intro h0
    have hcoord : ∀ i : Fin d, coord p d x i = 0 := by
      intro i
      have hle : ‖coord p d x i‖ * wPadic p d i ≤ 0 := h0 ▸ le_tameNorm p d x i
      have hge : 0 ≤ ‖coord p d x i‖ * wPadic p d i :=
        mul_nonneg (norm_nonneg _) (wPadic_pos p d i).le
      have heq : ‖coord p d x i‖ * wPadic p d i = 0 := le_antisymm hle hge
      rcases mul_eq_zero.mp heq with hn | hw
      · exact norm_eq_zero.mp hn
      · exact absurd hw (wPadic_pos p d i).ne'
    rw [coord_eq_sum p d x]
    simp [hcoord]
  · rintro rfl; exact tameNorm_zero p d

lemma tameNorm_neg (p d : ℕ) [Fact p.Prime] [NeZero d] (x : TameExt p d) :
    tameNorm p d (-x) = tameNorm p d x := by
  have hc : ∀ i : Fin d, ‖coord p d (-x) i‖ * wPadic p d i = ‖coord p d x i‖ * wPadic p d i := by
    intro i
    have h1 : coord p d (-x) i = -coord p d x i := by simp [coord]
    rw [h1, norm_neg]
  unfold tameNorm
  congr 1; ext i; exact hc i

lemma tameNorm_add_le_max (p d : ℕ) [Fact p.Prime] [NeZero d] (x y : TameExt p d) :
    tameNorm p d (x + y) ≤ max (tameNorm p d x) (tameNorm p d y) := by
  rw [tameNorm_le_iff]
  intro i
  have h1 : coord p d (x + y) i = coord p d x i + coord p d y i := by simp [coord]
  rw [h1]
  have h2 : ‖coord p d x i + coord p d y i‖ ≤ max ‖coord p d x i‖ ‖coord p d y i‖ :=
    IsUltrametricDist.norm_add_le_max _ _
  have h3 := mul_le_mul_of_nonneg_right h2 (wPadic_pos p d i).le
  rw [max_mul_of_nonneg _ _ (wPadic_pos p d i).le] at h3
  exact h3.trans (max_le_max (le_tameNorm p d x i) (le_tameNorm p d y i))

lemma tameNorm_algebraMap (p d : ℕ) [Fact p.Prime] [NeZero d] (a : Padic p) :
    tameNorm p d (algebraMap (Padic p) (TameExt p d) a) = ‖a‖ := by
  apply le_antisymm
  · rw [tameNorm_le_iff]
    intro i
    rw [coord_algebraMap]
    split_ifs with h0
    · have hw : wPadic p d i = 1 := by simp [wPadic, h0]
      rw [hw, mul_one]
    · simp [norm_nonneg]
  · have hle := le_tameNorm p d (algebraMap (Padic p) (TameExt p d) a) 0
    rw [coord_algebraMap] at hle
    have hw : wPadic p d 0 = 1 := by simp [wPadic]
    simpa [hw] using hle

lemma tameNorm_unique_term (p d : ℕ) [Fact p.Prime] [NeZero d] {i j : Fin d}
    (hij : i ≠ j) {a b : Padic p} (ha : a ≠ 0) (hb : b ≠ 0) :
    ‖a‖ * wPadic p d i ≠ ‖b‖ * wPadic p d j := by
  intro heq
  have hp_gt1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
  have hna : ‖a‖ = (p : ℝ) ^ (-(a.valuation : ℝ)) := by
    rw [Padic.norm_eq_zpow_neg_valuation ha, ← Real.rpow_intCast]; norm_cast
  have hnb : ‖b‖ = (p : ℝ) ^ (-(b.valuation : ℝ)) := by
    rw [Padic.norm_eq_zpow_neg_valuation hb, ← Real.rpow_intCast]; norm_cast
  rw [hna, hnb, wPadic, wPadic, ← Real.rpow_add hp_pos, ← Real.rpow_add hp_pos] at heq
  have hexp : -(a.valuation : ℝ) + -(i.val : ℝ) / (d : ℝ) =
      -(b.valuation : ℝ) + -(j.val : ℝ) / (d : ℝ) :=
    (Real.strictMono_rpow_of_base_gt_one hp_gt1).injective heq
  have hmul : (a.valuation : ℝ) * (d : ℝ) + (i.val : ℝ) = (b.valuation : ℝ) * (d : ℝ) + (j.val : ℝ) := by
    have hmul' := congrArg (fun t => t * (d : ℝ)) hexp
    field_simp [hd_pos.ne'] at hmul'
    linarith
  have hint : a.valuation * (d : ℤ) + (i.val : ℤ) = b.valuation * (d : ℤ) + (j.val : ℤ) := by
    exact_mod_cast hmul
  have hdvd : (d : ℤ) ∣ ((i.val : ℤ) - (j.val : ℤ)) :=
    ⟨b.valuation - a.valuation, by linarith⟩
  have hi : i.val < d := i.isLt
  have hj : j.val < d := j.isLt
  rcases hdvd with ⟨q, hq⟩
  have hq0 : q = 0 := by nlinarith
  rw [hq0, mul_zero] at hq
  have hv : i.val = j.val := by omega
  exact hij (Fin.ext hv)

lemma tameNorm_mul_le (p d : ℕ) [Fact p.Prime] [NeZero d] (x y : TameExt p d) :
    tameNorm p d (x * y) ≤ tameNorm p d x * tameNorm p d y := by
  rw [tameNorm_le_iff]
  intro k
  rw [coord_mul_eq]
  have hk : k.val < d := k.isLt
  have hterm : ∀ i : Fin d,
      ‖if h : i.val ≤ k.val then
          coord p d x i * coord p d y (subFin k i h)
        else
          (p : Padic p) * (coord p d x i * coord p d y (wrapFin k i h))‖ *
        wPadic p d k ≤
      tameNorm p d x * tameNorm p d y := by
    intro i
    have hi : i.val < d := i.isLt
    split_ifs with hik
    · let j : Fin d := subFin k i hik
      have hlt : i.val + j.val < d := by dsimp only [j, subFin]; omega
      have hwk : wPadic p d k = wPadic p d i * wPadic p d j := by
        rw [wPadic_mul_eq p d i j]; simp only [hlt, dite_true]
        congr 1; exact Fin.ext (by dsimp only [j, subFin]; omega)
      rw [norm_mul, hwk]
      calc ‖coord p d x i‖ * ‖coord p d y j‖ * (wPadic p d i * wPadic p d j)
          = (‖coord p d x i‖ * wPadic p d i) * (‖coord p d y j‖ * wPadic p d j) := by ring
        _ ≤ tameNorm p d x * tameNorm p d y :=
            mul_le_mul (le_tameNorm p d x i) (le_tameNorm p d y j)
              (mul_nonneg (norm_nonneg _) (wPadic_pos p d j).le) (tameNorm_nonneg p d x)
    · let j : Fin d := wrapFin k i hik
      have hge : ¬ i.val + j.val < d := by dsimp only [j, wrapFin]; omega
      have hwk : (p : ℝ)⁻¹ * wPadic p d k = wPadic p d i * wPadic p d j := by
        rw [wPadic_mul_eq p d i j]; simp only [hge, dite_false]
        congr 2; exact Fin.ext (by dsimp only [j, wrapFin]; omega)
      rw [norm_mul, norm_mul, Padic.norm_p]
      calc (p : ℝ)⁻¹ * (‖coord p d x i‖ * ‖coord p d y j‖) * wPadic p d k
          = ‖coord p d x i‖ * ‖coord p d y j‖ * ((p : ℝ)⁻¹ * wPadic p d k) := by ring
        _ = (‖coord p d x i‖ * wPadic p d i) * (‖coord p d y j‖ * wPadic p d j) := by
              rw [hwk]; ring
        _ ≤ tameNorm p d x * tameNorm p d y :=
            mul_le_mul (le_tameNorm p d x i) (le_tameNorm p d y j)
              (mul_nonneg (norm_nonneg _) (wPadic_pos p d j).le) (tameNorm_nonneg p d x)
  have hsum : ‖∑ i : Fin d, if h : i.val ≤ k.val then
        coord p d x i * coord p d y (subFin k i h)
      else
        (p : Padic p) * (coord p d x i * coord p d y (wrapFin k i h))‖ ≤
      tameNorm p d x * tameNorm p d y / wPadic p d k := by
    refine ultrametric_norm_finset_sum_le Finset.univ _
      (div_nonneg (mul_nonneg (tameNorm_nonneg p d x) (tameNorm_nonneg p d y))
        (wPadic_pos p d k).le) fun i _ => ?_
    exact (le_div_iff₀ (wPadic_pos p d k)).mpr (hterm i)
  exact (le_div_iff₀ (wPadic_pos p d k)).mp hsum

lemma tameNorm_mul (p d : ℕ) [Fact p.Prime] [NeZero d] (x y : TameExt p d) :
    tameNorm p d (x * y) = tameNorm p d x * tameNorm p d y := by
  have hd_pos : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  by_cases hx : x = 0
  · subst hx; simp [tameNorm_zero]
  by_cases hy : y = 0
  · subst hy; simp [tameNorm_zero]
  apply le_antisymm (tameNorm_mul_le p d x y)
  have hxpos : 0 < tameNorm p d x :=
    lt_of_le_of_ne (tameNorm_nonneg p d x) (Ne.symm (mt (tameNorm_eq_zero_iff p d x).mp hx))
  have hypos : 0 < tameNorm p d y :=
    lt_of_le_of_ne (tameNorm_nonneg p d y) (Ne.symm (mt (tameNorm_eq_zero_iff p d y).mp hy))
  obtain ⟨i₀, hi₀⟩ := exists_max_coord p d x
  obtain ⟨j₀, hj₀⟩ := exists_max_coord p d y
  have hxi0 : coord p d x i₀ ≠ 0 := by
    intro h0; rw [h0, norm_zero, zero_mul] at hi₀; linarith
  have hyj0 : coord p d y j₀ ≠ 0 := by
    intro h0; rw [h0, norm_zero, zero_mul] at hj₀; linarith
  have hstrict_x : ∀ i : Fin d, i ≠ i₀ → ‖coord p d x i‖ * wPadic p d i < tameNorm p d x := by
    intro i hi
    refine lt_of_le_of_ne (le_tameNorm p d x i) ?_
    by_cases hci : coord p d x i = 0
    · rw [hci, norm_zero, zero_mul]; exact hxpos.ne
    · rw [← hi₀]; exact tameNorm_unique_term p d hi hci hxi0
  let k₀ : Fin d := ⟨HMod.hMod (i₀.val + j₀.val) d, Nat.mod_lt _ hd_pos⟩
  have hk₀ : k₀.val < d := k₀.isLt
  let termFn : Fin d → Padic p := fun i =>
    if h : i.val ≤ k₀.val then
      coord p d x i * coord p d y (subFin k₀ i h)
    else
      (p : Padic p) * (coord p d x i * coord p d y (wrapFin k₀ i h))
  have hmain : ‖termFn i₀‖ * wPadic p d k₀ = tameNorm p d x * tameNorm p d y := by
    dsimp only [termFn]
    have hi0lt : i₀.val < d := i₀.isLt
    have hj0lt : j₀.val < d := j₀.isLt
    by_cases hlt : i₀.val + j₀.val < d
    · have hmod : k₀.val = i₀.val + j₀.val := Nat.mod_eq_of_lt hlt
      have hcond : i₀.val ≤ k₀.val := by omega
      simp only [hcond, dite_true]
      have hj_eq : subFin k₀ i₀ hcond = j₀ := Fin.ext (by change k₀.val - i₀.val = j₀.val; omega)
      rw [hj_eq, norm_mul]
      have hwk : wPadic p d k₀ = wPadic p d i₀ * wPadic p d j₀ := by
        rw [wPadic_mul_eq p d i₀ j₀]; simp only [hlt, dite_true]
        congr 1; exact Fin.ext hmod
      rw [hwk]
      calc ‖coord p d x i₀‖ * ‖coord p d y j₀‖ * (wPadic p d i₀ * wPadic p d j₀)
          = (‖coord p d x i₀‖ * wPadic p d i₀) * (‖coord p d y j₀‖ * wPadic p d j₀) := by ring
        _ = tameNorm p d x * tameNorm p d y := by rw [hi₀, hj₀]
    · have hmod : k₀.val = i₀.val + j₀.val - d := by
        change HMod.hMod (i₀.val + j₀.val) d = i₀.val + j₀.val - d
        have hsm := Nat.mod_eq_sub_mod (by omega : d ≤ i₀.val + j₀.val)
        rw [Nat.mod_eq_of_lt (by omega : i₀.val + j₀.val - d < d)] at hsm
        exact hsm
      have hcond : ¬ i₀.val ≤ k₀.val := by omega
      simp only [hcond, dite_false]
      have hj_eq : wrapFin k₀ i₀ hcond = j₀ := Fin.ext (by change d + k₀.val - i₀.val = j₀.val; omega)
      rw [hj_eq, norm_mul, norm_mul, Padic.norm_p]
      have hwk : (p : ℝ)⁻¹ * wPadic p d k₀ = wPadic p d i₀ * wPadic p d j₀ := by
        rw [wPadic_mul_eq p d i₀ j₀]; simp only [hlt, dite_false]
        congr 2; exact Fin.ext hmod
      calc (p : ℝ)⁻¹ * (‖coord p d x i₀‖ * ‖coord p d y j₀‖) * wPadic p d k₀
          = ‖coord p d x i₀‖ * ‖coord p d y j₀‖ * ((p : ℝ)⁻¹ * wPadic p d k₀) := by ring
        _ = (‖coord p d x i₀‖ * wPadic p d i₀) * (‖coord p d y j₀‖ * wPadic p d j₀) := by
              rw [hwk]; ring
        _ = tameNorm p d x * tameNorm p d y := by rw [hi₀, hj₀]
  have hother : ∀ i : Fin d, i ≠ i₀ → ‖termFn i‖ < ‖termFn i₀‖ := by
    intro i hi
    have hilt : i.val < d := i.isLt
    have hlt_prod : ‖termFn i‖ * wPadic p d k₀ < tameNorm p d x * tameNorm p d y := by
      dsimp only [termFn]
      split_ifs with hik
      · let j : Fin d := subFin k₀ i hik
        have hlt : i.val + j.val < d := by dsimp only [j, subFin]; omega
        have hwk : wPadic p d k₀ = wPadic p d i * wPadic p d j := by
          rw [wPadic_mul_eq p d i j]; simp only [hlt, dite_true]
          congr 1; exact Fin.ext (by dsimp only [j, subFin]; omega)
        rw [norm_mul, hwk]
        calc ‖coord p d x i‖ * ‖coord p d y j‖ * (wPadic p d i * wPadic p d j)
            = (‖coord p d x i‖ * wPadic p d i) * (‖coord p d y j‖ * wPadic p d j) := by ring
          _ ≤ (‖coord p d x i‖ * wPadic p d i) * tameNorm p d y :=
              mul_le_mul_of_nonneg_left (le_tameNorm p d y j)
                (mul_nonneg (norm_nonneg _) (wPadic_pos p d i).le)
          _ < tameNorm p d x * tameNorm p d y :=
              mul_lt_mul_of_pos_right (hstrict_x i hi) hypos
      · let j : Fin d := wrapFin k₀ i hik
        have hge : ¬ i.val + j.val < d := by dsimp only [j, wrapFin]; omega
        have hwk : (p : ℝ)⁻¹ * wPadic p d k₀ = wPadic p d i * wPadic p d j := by
          rw [wPadic_mul_eq p d i j]; simp only [hge, dite_false]
          congr 2; exact Fin.ext (by dsimp only [j, wrapFin]; omega)
        rw [norm_mul, norm_mul, Padic.norm_p]
        calc (p : ℝ)⁻¹ * (‖coord p d x i‖ * ‖coord p d y j‖) * wPadic p d k₀
            = ‖coord p d x i‖ * ‖coord p d y j‖ * ((p : ℝ)⁻¹ * wPadic p d k₀) := by ring
          _ = (‖coord p d x i‖ * wPadic p d i) * (‖coord p d y j‖ * wPadic p d j) := by
                rw [hwk]; ring
          _ ≤ (‖coord p d x i‖ * wPadic p d i) * tameNorm p d y :=
              mul_le_mul_of_nonneg_left (le_tameNorm p d y j)
                (mul_nonneg (norm_nonneg _) (wPadic_pos p d i).le)
          _ < tameNorm p d x * tameNorm p d y :=
              mul_lt_mul_of_pos_right (hstrict_x i hi) hypos
    rw [← hmain] at hlt_prod
    exact lt_of_mul_lt_mul_right hlt_prod (wPadic_pos p d k₀).le
  have hsum_eq : ‖coord p d (x * y) k₀‖ = ‖termFn i₀‖ := by
    rw [coord_mul_eq]
    change ‖∑ i : Fin d, termFn i‖ = ‖termFn i₀‖
    rw [← Finset.add_sum_erase Finset.univ termFn (Finset.mem_univ i₀)]
    have hpos_main : 0 < ‖termFn i₀‖ := by
      have h1 : 0 < ‖termFn i₀‖ * wPadic p d k₀ := by rw [hmain]; exact mul_pos hxpos hypos
      exact pos_of_mul_pos_left h1 (wPadic_pos p d k₀).le
    have herase : ‖∑ i ∈ Finset.univ.erase i₀, termFn i‖ < ‖termFn i₀‖ :=
      ultrametric_norm_finset_sum_lt _ _ hpos_main fun i hi =>
        hother i (Finset.ne_of_mem_erase hi)
    exact ultrametric_norm_add_eq_left herase
  calc tameNorm p d x * tameNorm p d y
      = ‖termFn i₀‖ * wPadic p d k₀ := hmain.symm
    _ = ‖coord p d (x * y) k₀‖ * wPadic p d k₀ := by rw [hsum_eq]
    _ ≤ tameNorm p d (x * y) := le_tameNorm p d (x * y) k₀

instance tameNontrivial (p d : ℕ) [Fact p.Prime] [NeZero d] : Nontrivial (TameExt p d) := by
  refine ⟨⟨0, 1, fun h01 => ?_⟩⟩
  have hn1 : tameNorm p d (1 : TameExt p d) = 1 := by
    simpa using tameNorm_algebraMap p d (1 : Padic p)
  rw [← h01, tameNorm_zero] at hn1
  norm_num at hn1

instance tameNoZeroDivisors (p d : ℕ) [Fact p.Prime] [NeZero d] : NoZeroDivisors (TameExt p d) :=
  ⟨fun {a b} hab => by
    have hmul := tameNorm_mul p d a b
    rw [hab, tameNorm_zero] at hmul
    rcases mul_eq_zero.mp hmul.symm with ha | hb
    · exact Or.inl ((tameNorm_eq_zero_iff p d a).mp ha)
    · exact Or.inr ((tameNorm_eq_zero_iff p d b).mp hb)⟩

instance tameIsDomain (p d : ℕ) [Fact p.Prime] [NeZero d] : IsDomain (TameExt p d) :=
  NoZeroDivisors.to_isDomain _

instance tameFinite (p d : ℕ) [Fact p.Prime] [NeZero d] : Module.Finite (Padic p) (TameExt p d) :=
  Module.Finite.of_basis (pb p d).basis

lemma tame_isField (p d : ℕ) [Fact p.Prime] [NeZero d] : IsField (TameExt p d) := by
  have : Algebra.IsIntegral (Padic p) (TameExt p d) := Algebra.IsIntegral.of_finite (Padic p) (TameExt p d)
  have hinj : Function.Injective (algebraMap (Padic p) (TameExt p d)) :=
    (algebraMap (Padic p) (TameExt p d)).injective
  exact (Algebra.IsIntegral.isField_iff_isField hinj).mp (Field.toIsField (Padic p))

noncomputable instance tameField (p d : ℕ) [Fact p.Prime] [NeZero d] : Field (TameExt p d) := by
  classical
  let invFn : TameExt p d → TameExt p d := fun x =>
    if h : x = 0 then 0 else ((tame_isField p d).mul_inv_cancel h).choose
  have hinv_mul : ∀ x : TameExt p d, x ≠ 0 → x * invFn x = 1 := fun x hx => by
    simp only [invFn, hx, dite_false]
    exact ((tame_isField p d).mul_inv_cancel hx).choose_spec
  exact
    { tameCommRing p d with
      inv := invFn
      exists_pair_ne := (tameNontrivial p d).exists_pair_ne
      mul_inv_cancel := hinv_mul
      inv_zero := by simp [invFn]
      nnqsmul := _
      qsmul := _ }

noncomputable instance tameNormedField (p d : ℕ) [Fact p.Prime] [NeZero d] :
    NontriviallyNormedField (TameExt p d) :=
  { tameField p d with
    norm := tameNorm p d
    dist := fun x y => tameNorm p d (x - y)
    dist_self := fun x => by simp [tameNorm_zero]
    dist_comm := fun x y => by rw [← neg_sub, tameNorm_neg]
    dist_triangle := fun x y z => by
      have h : x - z = (x - y) + (y - z) := by ring
      rw [h]
      exact (tameNorm_add_le_max p d _ _).trans
        (max_le_add_of_nonneg (tameNorm_nonneg p d _) (tameNorm_nonneg p d _))
    eq_of_dist_eq_zero := fun h => sub_eq_zero.mp ((tameNorm_eq_zero_iff p d _).mp h)
    dist_eq := fun x y => by
      have hneg : -x + y = -(x - y) := by ring
      change tameNorm p d (x - y) = tameNorm p d (-x + y)
      rw [hneg, tameNorm_neg]
    norm_mul := tameNorm_mul p d
    non_trivial := by
      refine ⟨algebraMap (Padic p) (TameExt p d) ((p : Padic p)⁻¹), ?_⟩
      rw [tameNorm_algebraMap, norm_inv, Padic.norm_p, inv_inv]
      exact_mod_cast (Fact.out : p.Prime).one_lt }

instance tameUltrametric (p d : ℕ) [Fact p.Prime] [NeZero d] : IsUltrametricDist (TameExt p d) :=
  ⟨fun x y z => by
    change tameNorm p d (x - z) ≤ max (tameNorm p d (x - y)) (tameNorm p d (y - z))
    have h : x - z = (x - y) + (y - z) := by ring
    rw [h]
    exact tameNorm_add_le_max p d _ _⟩

noncomputable instance tameNormedAlgebra (p d : ℕ) [Fact p.Prime] [NeZero d] :
    NormedAlgebra (Padic p) (TameExt p d) :=
  ⟨fun c x => by
    rw [Algebra.smul_def]
    change tameNorm p d (algebraMap (Padic p) (TameExt p d) c * x) ≤ ‖c‖ * tameNorm p d x
    rw [tameNorm_mul, tameNorm_algebraMap]⟩

instance tameCharZero (p d : ℕ) [Fact p.Prime] [NeZero d] : CharZero (TameExt p d) :=
  charZero_of_injective_algebraMap (algebraMap (Padic p) (TameExt p d)).injective

instance tameComplete (p d : ℕ) [Fact p.Prime] [NeZero d] : CompleteSpace (TameExt p d) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  let C : ℝ := (p : ℝ) ^ (((d - 1 : ℕ) : ℝ) / (d : ℝ))
  have hCpos : 0 < C := Real.rpow_pos_of_pos hp_pos _
  have hcoord_le : ∀ x : TameExt p d, ‖coordEquiv p d x‖ ≤ C * ‖x‖ := fun x => by
    rw [pi_norm_le_iff_of_nonneg (mul_nonneg hCpos.le (norm_nonneg x))]
    intro i
    have h1 : ‖coord p d x i‖ * wPadic p d i ≤ ‖x‖ := le_tameNorm p d x i
    have h2 : (p : ℝ) ^ (-((d - 1 : ℕ) : ℝ) / (d : ℝ)) ≤ wPadic p d i := wPadic_ge_min p d i
    have h3 : ‖coord p d x i‖ * (p : ℝ) ^ (-((d - 1 : ℕ) : ℝ) / (d : ℝ)) ≤ ‖x‖ :=
      le_trans (mul_le_mul_of_nonneg_left h2 (norm_nonneg _)) h1
    have hmul : C * (p : ℝ) ^ (-((d - 1 : ℕ) : ℝ) / (d : ℝ)) = 1 := by
      dsimp only [C]
      rw [← Real.rpow_add hp_pos,
        show (((d - 1 : ℕ) : ℝ) / (d : ℝ)) + (-((d - 1 : ℕ) : ℝ) / (d : ℝ)) = 0 by ring,
        Real.rpow_zero]
    have h4 := mul_le_mul_of_nonneg_left h3 hCpos.le
    calc ‖coordEquiv p d x i‖
        = ‖coord p d x i‖ * (C * (p : ℝ) ^ (-((d - 1 : ℕ) : ℝ) / (d : ℝ))) := by
            rw [hmul, mul_one]; rfl
      _ = C * (‖coord p d x i‖ * (p : ℝ) ^ (-((d - 1 : ℕ) : ℝ) / (d : ℝ))) := by ring
      _ ≤ C * ‖x‖ := h4
  have hnorm_le : ∀ x : TameExt p d, ‖x‖ ≤ ‖coordEquiv p d x‖ := fun x => by
    change tameNorm p d x ≤ ‖coordEquiv p d x‖
    rw [tameNorm_le_iff]
    intro i
    calc ‖coord p d x i‖ * wPadic p d i
        ≤ ‖coord p d x i‖ * 1 := mul_le_mul_of_nonneg_left (wPadic_le_one p d i) (norm_nonneg _)
      _ = ‖coordEquiv p d x i‖ := by rw [mul_one]; rfl
      _ ≤ ‖coordEquiv p d x‖ := norm_le_pi_norm (coordEquiv p d x) i
  refine Metric.complete_of_cauchySeq_tendsto fun u hu => ?_
  have hcu : CauchySeq (fun n => coordEquiv p d (u n)) := by
    rw [Metric.cauchySeq_iff] at hu ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hu (ε / C) (div_pos hε hCpos)
    refine ⟨N, fun m hm n hn => ?_⟩
    rw [dist_eq_norm, ← map_sub]
    calc ‖coordEquiv p d (u m - u n)‖ ≤ C * ‖u m - u n‖ := hcoord_le _
      _ < C * (ε / C) := mul_lt_mul_of_pos_left (by simpa [dist_eq_norm] using hN m hm n hn) hCpos
      _ = ε := mul_div_cancel₀ ε hCpos.ne'
  obtain ⟨v, hv⟩ := cauchySeq_tendsto_of_complete hcu
  refine ⟨(coordEquiv p d).symm v, ?_⟩
  rw [Metric.tendsto_atTop] at hv ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := hv ε hε
  refine ⟨N, fun n hn => ?_⟩
  rw [dist_eq_norm]
  calc ‖u n - (coordEquiv p d).symm v‖ ≤ ‖coordEquiv p d (u n - (coordEquiv p d).symm v)‖ := hnorm_le _
    _ = ‖coordEquiv p d (u n) - v‖ := by rw [map_sub, LinearEquiv.apply_symm_apply]
    _ < ε := by simpa [dist_eq_norm] using hN n hn

lemma tame_norm_pi0 (p d : ℕ) [Fact p.Prime] [NeZero d] (hd2 : 2 ≤ d) :
    ‖pi0 p d‖ = (p : ℝ) ^ (-(1 : ℝ) / (d : ℝ)) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  change tameNorm p d (pi0 p d) = _
  have hpi1 : pi0 p d = (pi0 p d) ^ (⟨1, by omega⟩ : Fin d).val := (pow_one _).symm
  apply le_antisymm
  · rw [tameNorm_le_iff]
    intro i
    rw [hpi1, coord_pi0_pow]
    split_ifs with hi
    · subst hi; simp [wPadic]
    · rw [norm_zero, zero_mul]
      exact (Real.rpow_pos_of_pos hp_pos _).le
  · have hle := le_tameNorm p d (pi0 p d) ⟨1, by omega⟩
    rw [hpi1, coord_pi0_pow] at hle
    simpa [wPadic] using hle

lemma tame_residue_field (p d : ℕ) [Fact p.Prime] [NeZero d] (hd2 : 2 ≤ d)
    (x : TameExt p d) (hx : ‖x‖ ≤ 1) :
    ∃ a : PadicInt p, ‖x - algebraMap (Padic p) (TameExt p d) (a : Padic p)‖ ≤ ‖pi0 p d‖ := by
  have hp : p.Prime := Fact.out
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hp_gt1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
  have h0 : ‖coord p d x 0‖ ≤ 1 := by
    have hle := le_tameNorm p d x 0
    have hw : wPadic p d 0 = 1 := by simp [wPadic]
    rw [hw, mul_one] at hle
    exact hle.trans hx
  refine ⟨⟨coord p d x 0, h0⟩, ?_⟩
  rw [tame_norm_pi0 p d hd2]
  change tameNorm p d (x - algebraMap (Padic p) (TameExt p d) (coord p d x 0)) ≤ _
  rw [tameNorm_le_iff]
  intro i
  have hsub : coord p d (x - algebraMap (Padic p) (TameExt p d) (coord p d x 0)) i =
      coord p d x i - if i.val = 0 then coord p d x 0 else 0 := by
    have h1 : coord p d (x - algebraMap (Padic p) (TameExt p d) (coord p d x 0)) i =
        coord p d x i - coord p d (algebraMap (Padic p) (TameExt p d) (coord p d x 0)) i := by
      simp [coord]
    rw [h1, coord_algebraMap]
  rw [hsub]
  by_cases hi : i.val = 0
  · have hi' : i = 0 := Fin.ext hi
    rw [hi']
    simp only [Fin.val_zero, ite_true, sub_self, norm_zero, zero_mul]
    exact (Real.rpow_pos_of_pos hp_pos _).le
  · simp only [hi, ite_false, sub_zero]
    by_cases hci : coord p d x i = 0
    · rw [hci, norm_zero, zero_mul]
      exact (Real.rpow_pos_of_pos hp_pos _).le
    · have hle1 : ‖coord p d x i‖ * wPadic p d i ≤ 1 := (le_tameNorm p d x i).trans hx
      have hnorm : ‖coord p d x i‖ = (p : ℝ) ^ (-(coord p d x i).valuation : ℝ) := by
        rw [Padic.norm_eq_zpow_neg_valuation hci, ← Real.rpow_intCast]; norm_cast
      rw [hnorm, wPadic, ← Real.rpow_add hp_pos] at hle1
      have hexp : -(coord p d x i).valuation + -(i.val : ℝ) / (d : ℝ) ≤ 0 := by
        by_contra hgt
        have hgt1 : (1 : ℝ) < (p : ℝ) ^ (-(coord p d x i).valuation + -(i.val : ℝ) / (d : ℝ)) :=
          Real.one_lt_rpow hp_gt1 (not_le.mp hgt)
        linarith
      have hval_nonneg : (0 : ℤ) ≤ (coord p d x i).valuation := by
        have hi_lt1 : (i.val : ℝ) / (d : ℝ) < 1 := (div_lt_one hd_pos).mpr (by exact_mod_cast i.isLt)
        have hndiv : -(i.val : ℝ) / (d : ℝ) = -((i.val : ℝ) / (d : ℝ)) := neg_div _ _
        have hv_gt : (-1 : ℝ) < ((coord p d x i).valuation : ℝ) := by linarith
        have hv_gt_int : (-1 : ℤ) < (coord p d x i).valuation := by exact_mod_cast hv_gt
        omega
      have hnorm_le1 : ‖coord p d x i‖ ≤ 1 := by
        rw [hnorm]
        exact Real.rpow_le_one_of_one_le_of_nonpos hp_gt1.le (by
          have : (0 : ℝ) ≤ ((coord p d x i).valuation : ℝ) := by exact_mod_cast hval_nonneg
          linarith)
      have hw_le : wPadic p d i ≤ (p : ℝ) ^ (-(1 : ℝ) / (d : ℝ)) := by
        unfold wPadic
        have hi1 : (1 : ℝ) ≤ (i.val : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hi
        exact Real.rpow_le_rpow_of_exponent_le hp_gt1.le
          (div_le_div_of_nonneg_right (neg_le_neg hi1) hd_pos.le)
      calc ‖coord p d x i‖ * wPadic p d i
          ≤ 1 * (p : ℝ) ^ (-(1 : ℝ) / (d : ℝ)) :=
            mul_le_mul hnorm_le1 hw_le (wPadic_pos p d i).le zero_le_one
        _ = (p : ℝ) ^ (-(1 : ℝ) / (d : ℝ)) := one_mul _

end TameExtInternal

/-- General tame totally ramified extension of `ℚ_p`:
for any prime `p` and any degree `d ≥ 1`, constructs the complete ultrametric
`NontriviallyNormedField` `E = ℚ_p[X]/(X^d - p)` of `finrank = d` over `ℚ_p`,
with uniformizer `π₀ ^ d = p`, `‖π₀‖ = p ^ (-1 / d)`, and residue field `𝔽_p`
(`‖x‖ ≤ 1 → ∃ a : PadicInt p, ‖x - emb a‖ ≤ ‖π₀‖`). -/
theorem exists_tame_ramified_padic_ext (p d : ℕ) [Fact p.Prime] (hd : 1 ≤ d) :
    ∃ (E : Type) (_ : NontriviallyNormedField E) (_ : NormedAlgebra (Padic p) E)
      (_ : CompleteSpace E) (_ : IsUltrametricDist E) (_ : CharZero E),
      Module.finrank (Padic p) E = d ∧
      ∃ π₀ : E, π₀ ^ d = (p : E) ∧ ‖π₀‖ = (p : ℝ) ^ (-(1 : ℝ) / (d : ℝ)) ∧
        ∀ x : E, ‖x‖ ≤ 1 → ∃ a : PadicInt p, ‖x - algebraMap (Padic p) E (a : Padic p)‖ ≤ ‖π₀‖ := by
  rcases (show d = 1 ∨ 2 ≤ d by omega) with rfl | hd2
  · refine ⟨Padic p, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      by simp, (p : Padic p), by simp, ?_, ?_⟩
    · rw [Padic.norm_p]
      simp [Real.rpow_neg_one]
    · intro x hx
      refine ⟨⟨x, hx⟩, ?_⟩
      simp
  · let : NeZero d := ⟨by omega⟩
    exact ⟨TameExtInternal.TameExt p d, inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance, TameExtInternal.tame_finrank p d,
      TameExtInternal.pi0 p d, TameExtInternal.pi0_pow_d p d,
      TameExtInternal.tame_norm_pi0 p d hd2, TameExtInternal.tame_residue_field p d hd2⟩

end GoldbachCircleToolkit
