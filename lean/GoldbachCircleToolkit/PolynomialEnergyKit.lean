/-
Copyright (c) 2026 Crescent12138. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Pure-Mathlib Lean 4.36.0 toolkit for universal polynomial difference-kernel
additive energies, Eisenstein-integer (Z[omega]) Euclidean norm-divisor counting,
2D Vinogradov quadratic-linear energies J_{2,2} and J_{3,2}, quantitative
shifted-interval / shifted-AP 6th-moment bounds, and the dual-regime q_res
cancellation theorem combining CongruenceVarianceCircleKit with 6th-moment collapse.

Contents:
  - Section 1: Universal polynomial root-multiplicity and difference-kernel
    bounds (deg P >= 2) plus exact E2 and inductive E3 bounds (closing the
    D = 0 degeneracy in Discussion #7153 for degree 3).
  - Section 2: EisensteinInt (Z[omega], omega^2 = omega - 1) as a pure-Mathlib
    EuclideanDomain, with a 30-line prime-power induction proving
    #{z : x^2 + x y + y^2 = M} <= 6 * tau(M) for all M >= 1.
  - Section 3: Exact 2D Vinogradov energies J_{2,2}(A) <= 2 |A|^2 and
    J_{3,2}(A) <= max(1, 6 T) |A|^3, plus quantitative E3 bounds on arbitrary
    shifted intervals and shifted arithmetic progressions.
  - Section 4: Dual-regime cancellation theorems eliminating the resonance
    denominator q_res identically across both high-modulus and mid-modulus regimes.

Depends ONLY on Mathlib and GoldbachCircleToolkit modules
(zero external axioms; strictly [propext, Classical.choice, Quot.sound]).
Static-guard clean: no double quotes, no guillemets, no percent operator.
-/
import Mathlib
import GoldbachCircleToolkit.PolynomialMomentBarrierKit
import GoldbachCircleToolkit.QuadraticStructuralDecompKit

section PolynomialEnergyKitSection

open Finset Polynomial
open scoped BigOperators Classical

namespace GoldbachCircleToolkit

/-! ## Section 1: Universal Polynomial Difference-Kernel & `E₂ / E₃` Energy Bounds -/

/-- The `r`-fold polynomial additive energy `E_r(A, P)` counting ordered pairs
`(u, v) ∈ A^r × A^r` with `∑ P(u_j) = ∑ P(v_j)`. -/
def polyEnergy (r : ℕ) (P : Polynomial ℤ) (A : Finset ℤ) : ℕ :=
  collisionCount (Fintype.piFinset (fun _ : Fin r => A)) (fun u => ∑ j : Fin r, P.eval (u j))

/-- A polynomial `P ∈ ℤ[X]` of degree `d ≥ 1` takes any fixed value `c : ℤ`
at most `d` times on any finite subset `A ⊆ ℤ`. -/
theorem poly_eval_eq_card_le (P : Polynomial ℤ) (hdeg : 1 ≤ P.natDegree) (A : Finset ℤ) (c : ℤ) :
    (A.filter (fun x => P.eval x = c)).card ≤ P.natDegree := by
  set Q : Polynomial ℤ := P - Polynomial.C c
  have hQdeg : Q.natDegree = P.natDegree := by
    dsimp only [Q]
    rw [sub_eq_add_neg, ← Polynomial.C_neg]
    exact Polynomial.natDegree_add_C
  have hQne : Q ≠ 0 := by
    intro h0
    rw [h0, Polynomial.natDegree_zero] at hQdeg
    omega
  have hsub : A.filter (fun x => P.eval x = c) ⊆ Q.roots.toFinset := by
    intro x hx
    have hev : P.eval x = c := (mem_filter.mp hx).2
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hQne, Polynomial.IsRoot.def]
    simp [Q, hev]
  calc (A.filter (fun x => P.eval x = c)).card
      ≤ Q.roots.toFinset.card := card_le_card hsub
    _ ≤ Q.roots.card := Multiset.toFinset_card_le Q.roots
    _ ≤ Q.natDegree := Polynomial.card_roots' Q
    _ = P.natDegree := hQdeg

/-- Exact diagonal / equal-value pair bound on `A × A`:
`#{(x, y) ∈ A × A : P(x) = P(y)} ≤ deg(P) * |A|` (linear in `|A|`, independent of ambient size `M`). -/
theorem poly_equal_pairs_card_le (P : Polynomial ℤ) (hdeg : 1 ≤ P.natDegree) (A : Finset ℤ) :
    ((A ×ˢ A).filter (fun xy => P.eval xy.1 = P.eval xy.2)).card ≤ P.natDegree * A.card := by
  have hfib := Finset.card_eq_sum_card_fiberwise
    (s := (A ×ˢ A).filter (fun xy => P.eval xy.1 = P.eval xy.2))
    (t := A) (f := fun xy : ℤ × ℤ => xy.1) (fun xy hxy => (mem_product.mp (mem_filter.mp hxy).1).1)
  rw [hfib]
  calc ∑ x ∈ A, (((A ×ˢ A).filter (fun xy => P.eval xy.1 = P.eval xy.2)).filter
          (fun xy => xy.1 = x)).card
      ≤ ∑ _x ∈ A, P.natDegree := by
        refine Finset.sum_le_sum fun x _ => ?_
        have hinj :
            (((A ×ˢ A).filter (fun xy => P.eval xy.1 = P.eval xy.2)).filter
              (fun xy => xy.1 = x)).card ≤
            (A.filter (fun y => P.eval y = P.eval x)).card := by
          apply Finset.card_le_card_of_injOn (fun xy => xy.2)
          · intro xy hxy
            simp only [Finset.mem_coe, mem_filter, mem_product] at hxy ⊢
            exact ⟨hxy.1.1.2, hxy.1.2.symm.trans (by rw [hxy.2])⟩
          · intro a ha b hb hab
            simp only [Finset.mem_coe, mem_filter] at ha hb
            exact Prod.ext (ha.2.trans hb.2.symm) hab
        exact hinj.trans (poly_eval_eq_card_le P hdeg A (P.eval x))
    _ = P.natDegree * A.card := by
        rw [Finset.sum_const, smul_eq_mul, mul_comm]

private theorem coeff_X_add_C_pow (e : ℤ) (i k : ℕ) :
    ((Polynomial.X + Polynomial.C e) ^ i).coeff k =
      if k ≤ i then e ^ (i - k) * (i.choose k : ℤ) else 0 := by
  rw [add_pow, ← Polynomial.lcoeff_apply, map_sum]
  simp_rw [Polynomial.lcoeff_apply]
  have hterm : ∀ j ∈ range (i + 1),
      (Polynomial.X ^ j * Polynomial.C e ^ (i - j) * (i.choose j : Polynomial ℤ)).coeff k =
        if j = k then e ^ (i - k) * (i.choose k : ℤ) else 0 := by
    intro j _
    have hC : Polynomial.C e ^ (i - j) * (i.choose j : Polynomial ℤ) =
        Polynomial.C (e ^ (i - j) * (i.choose j : ℤ)) := by
      rw [← Polynomial.C_pow, ← map_natCast Polynomial.C, ← Polynomial.C_mul]
    rw [mul_assoc, hC, mul_comm, Polynomial.coeff_C_mul_X_pow]
    by_cases hjk : j = k
    · subst hjk
      simp
    · have hkj : k ≠ j := fun h => hjk h.symm
      simp [hjk, hkj]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  by_cases hki : k ≤ i
  · have hmem : k ∈ range (i + 1) := mem_range.mpr (by omega)
    simp [hki, hmem]
  · have hnot : k ∉ range (i + 1) := by
      simp only [mem_range]
      omega
    simp [hki, hnot]

/-- For any `P ∈ ℤ[X]` with `deg P ≥ 2` and any nonzero shift `e ≠ 0`,
the difference polynomial `P(X + e) - P(X)` has exact degree `deg(P) - 1`. -/
theorem poly_diff_shift_natDegree (P : Polynomial ℤ) (hdeg : 2 ≤ P.natDegree)
    {e : ℤ} (he : e ≠ 0) :
    (P.comp (Polynomial.X + Polynomial.C e) - P).natDegree = P.natDegree - 1 := by
  set d := P.natDegree
  have hcomp : P.comp (Polynomial.X + Polynomial.C e) =
      ∑ i ∈ range (d + 1), Polynomial.C (P.coeff i) * (Polynomial.X + Polynomial.C e) ^ i := by
    conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow P]
    rw [Polynomial.sum_comp]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp]
  have hcoeff : ∀ k : ℕ,
      (P.comp (Polynomial.X + Polynomial.C e) - P).coeff k =
        (∑ i ∈ range (d + 1),
          P.coeff i * (if k ≤ i then e ^ (i - k) * (i.choose k : ℤ) else 0)) - P.coeff k := by
    intro k
    rw [Polynomial.coeff_sub, hcomp, ← Polynomial.lcoeff_apply, map_sum]
    simp_rw [Polynomial.lcoeff_apply]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Polynomial.coeff_C_mul, coeff_X_add_C_pow]
  have hlead : P.coeff d ≠ 0 := by
    have hPne : P ≠ 0 := by
      intro h0
      have : d = 0 := by simp [d, h0]
      omega
    exact Polynomial.leadingCoeff_ne_zero.mpr hPne
  have hcoeff_top :
      (P.comp (Polynomial.X + Polynomial.C e) - P).coeff (d - 1) =
        P.coeff d * (e * (d : ℤ)) := by
    rw [hcoeff (d - 1)]
    have hsplit : range (d + 1) = insert d (insert (d - 1) (range (d - 1))) := by
      have hd1 : d = (d - 1) + 1 := by omega
      calc range (d + 1)
          = insert d (range d) := Finset.range_add_one
        _ = insert d (range ((d - 1) + 1)) := by rw [← hd1]
        _ = insert d (insert (d - 1) (range (d - 1))) := by rw [Finset.range_add_one]
    have hd_not : d ∉ insert (d - 1) (range (d - 1)) := by
      simp only [mem_insert, mem_range]
      omega
    have hd1_not : d - 1 ∉ range (d - 1) := by simp
    rw [hsplit, Finset.sum_insert hd_not, Finset.sum_insert hd1_not]
    have hrest : ∑ i ∈ range (d - 1),
        P.coeff i * (if d - 1 ≤ i then e ^ (i - (d - 1)) * (i.choose (d - 1) : ℤ) else 0) = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      have hilt : i < d - 1 := mem_range.mp hi
      have hnot : ¬ (d - 1 ≤ i) := by omega
      simp [hnot]
    rw [hrest, add_zero]
    have hle1 : d - 1 ≤ d := by omega
    have hsub1 : d - (d - 1) = 1 := by omega
    have hch1 : d.choose (d - 1) = d := by
      set d1 := d - 1
      have hd1 : d = d1 + 1 := by omega
      rw [hd1, Nat.choose_succ_self_right]
    simp [hle1, hsub1, hch1]
  have hcoeff_ne : (P.comp (Polynomial.X + Polynomial.C e) - P).coeff (d - 1) ≠ 0 := by
    rw [hcoeff_top]
    have hdZ : (d : ℤ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
    exact mul_ne_zero hlead (mul_ne_zero he hdZ)
  have hle : (P.comp (Polynomial.X + Polynomial.C e) - P).natDegree ≤ d - 1 := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro k hk
    rw [hcoeff k]
    by_cases hkd : k = d
    · subst hkd
      have hsum :
          (∑ i ∈ range (d + 1), P.coeff i * (if d ≤ i then e ^ (i - d) * (i.choose d : ℤ) else 0)) =
            P.coeff d := by
        rw [Finset.range_add_one, Finset.sum_insert (by simp : d ∉ range d)]
        have hrest : ∑ i ∈ range d,
            P.coeff i * (if d ≤ i then e ^ (i - d) * (i.choose d : ℤ) else 0) = 0 := by
          refine Finset.sum_eq_zero fun i hi => ?_
          have : ¬ (d ≤ i) := by have := mem_range.mp hi; omega
          simp [this]
        rw [hrest, add_zero]
        simp
      rw [hsum, sub_self]
    · have hkgt : d < k := by omega
      have hsum :
          (∑ i ∈ range (d + 1), P.coeff i * (if k ≤ i then e ^ (i - k) * (i.choose k : ℤ) else 0)) =
            0 := by
        refine Finset.sum_eq_zero fun i hi => ?_
        have : ¬ (k ≤ i) := by have := mem_range.mp hi; omega
        simp [this]
      rw [hsum, Polynomial.coeff_eq_zero_of_natDegree_lt hkgt, sub_self]
  exact Polynomial.natDegree_eq_of_le_of_coeff_ne_zero hle hcoeff_ne

/-- **Universal Polynomial Difference-Kernel Bound**:
for ANY `P ∈ ℤ[X]` of degree `d ≥ 2`, ANY finite `A ⊆ ℤ`, and ANY nonzero difference `δ ≠ 0`,
`#{(x, y) ∈ A × A : P(x) - P(y) = δ} ≤ 2 * (d - 1) * τ(|δ|)`. -/
theorem poly_diff_kernel_card_le (P : Polynomial ℤ) (hdeg : 2 ≤ P.natDegree)
    (A : Finset ℤ) {δ : ℤ} (hδ : δ ≠ 0) :
    ((A ×ˢ A).filter (fun xy => P.eval xy.1 - P.eval xy.2 = δ)).card ≤
      2 * (P.natDegree - 1) * δ.natAbs.divisors.card := by
  set Dpos : Finset ℤ := δ.natAbs.divisors.image (fun m : ℕ => (m : ℤ))
  set Dneg : Finset ℤ := δ.natAbs.divisors.image (fun m : ℕ => -(m : ℤ))
  set D : Finset ℤ := Dpos ∪ Dneg
  have hDcard : D.card ≤ 2 * δ.natAbs.divisors.card := by
    calc D.card ≤ Dpos.card + Dneg.card := card_union_le _ _
      _ ≤ δ.natAbs.divisors.card + δ.natAbs.divisors.card := add_le_add card_image_le card_image_le
      _ = 2 * δ.natAbs.divisors.card := by ring
  have hmaps : ∀ xy ∈ (A ×ˢ A).filter (fun xy => P.eval xy.1 - P.eval xy.2 = δ),
      xy.1 - xy.2 ∈ D := by
    intro ⟨x, y⟩ hxy
    have hev : P.eval x - P.eval y = δ := (mem_filter.mp hxy).2
    have hdvd : (x - y) ∣ δ := by
      rw [← hev]
      exact Polynomial.sub_dvd_eval_sub x y P
    have hdvdNat : (x - y).natAbs ∣ δ.natAbs := Int.natAbs_dvd_natAbs.mpr hdvd
    have hmemDiv : (x - y).natAbs ∈ δ.natAbs.divisors :=
      Nat.mem_divisors.mpr ⟨hdvdNat, Int.natAbs_ne_zero.mpr hδ⟩
    simp only [D, Dpos, Dneg, mem_union, mem_image]
    rcases Int.natAbs_eq (x - y) with hpos | hneg
    · exact Or.inl ⟨(x - y).natAbs, hmemDiv, hpos.symm⟩
    · exact Or.inr ⟨(x - y).natAbs, hmemDiv, by linarith⟩
  have hfib := Finset.card_eq_sum_card_fiberwise (f := fun xy : ℤ × ℤ => xy.1 - xy.2) hmaps
  rw [hfib]
  have hfiberBound : ∀ e ∈ D,
      (((A ×ˢ A).filter (fun xy => P.eval xy.1 - P.eval xy.2 = δ)).filter
        (fun xy => xy.1 - xy.2 = e)).card ≤ P.natDegree - 1 := by
    intro e he
    have hene : e ≠ 0 := by
      intro h0
      subst h0
      simp only [D, Dpos, Dneg, mem_union, mem_image, Nat.mem_divisors] at he
      rcases he with ⟨m, ⟨hm, _⟩, hm0⟩ | ⟨m, ⟨hm, _⟩, hm0⟩
      · have : m = 0 := by omega
        subst this
        exact Int.natAbs_ne_zero.mpr hδ (zero_dvd_iff.mp hm)
      · have : m = 0 := by omega
        subst this
        exact Int.natAbs_ne_zero.mpr hδ (zero_dvd_iff.mp hm)
    set R : Polynomial ℤ := P.comp (Polynomial.X + Polynomial.C e) - P
    have hRdeg : R.natDegree = P.natDegree - 1 := poly_diff_shift_natDegree P hdeg hene
    have hRdeg1 : 1 ≤ R.natDegree := by omega
    have hinj :
        (((A ×ˢ A).filter (fun xy => P.eval xy.1 - P.eval xy.2 = δ)).filter
          (fun xy => xy.1 - xy.2 = e)).card ≤
        (A.filter (fun y => R.eval y = δ)).card := by
      apply Finset.card_le_card_of_injOn (fun xy => xy.2)
      · intro ⟨x, y⟩ hxy
        simp only [Finset.mem_coe, mem_filter, mem_product] at hxy ⊢
        refine ⟨hxy.1.1.2, ?_⟩
        have hx : x = y + e := by omega
        dsimp only [R]
        rw [Polynomial.eval_sub, Polynomial.eval_comp, Polynomial.eval_add,
          Polynomial.eval_X, Polynomial.eval_C, ← hx]
        exact hxy.1.2
      · intro a ha b hb hab
        simp only [Finset.mem_coe, mem_filter] at ha hb
        dsimp only at hab
        exact Prod.ext (by linarith [ha.2, hb.2, hab]) hab
    exact hinj.trans ((poly_eval_eq_card_le R hRdeg1 A δ).trans_eq hRdeg)
  calc ∑ e ∈ D,
        (((A ×ˢ A).filter (fun xy => P.eval xy.1 - P.eval xy.2 = δ)).filter
          (fun xy => xy.1 - xy.2 = e)).card
      ≤ ∑ _e ∈ D, (P.natDegree - 1) := Finset.sum_le_sum hfiberBound
    _ = D.card * (P.natDegree - 1) := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ (2 * δ.natAbs.divisors.card) * (P.natDegree - 1) :=
        Nat.mul_le_mul_right _ hDcard
    _ = 2 * (P.natDegree - 1) * δ.natAbs.divisors.card := by ring

/-- **Universal 4th-Moment Polynomial Energy Bound (`E₂(A, P)`)**:
for ANY `P ∈ ℤ[X]` of degree `d ≥ 2`, ANY finite `A ⊆ ℤ`, and divisor cap `T`,
`E₂(A, P) ≤ (d² + 2 (d - 1) T) · |A|²` — pure Mathlib, valid for all degrees `d ≥ 2`. -/
theorem polyEnergy_two_le (P : Polynomial ℤ) (hdeg : 2 ≤ P.natDegree) (A : Finset ℤ)
    (T : ℕ) (hT : ∀ x ∈ A, ∀ y ∈ A, P.eval x ≠ P.eval y →
      (P.eval x - P.eval y).natAbs.divisors.card ≤ T) :
    polyEnergy 2 P A ≤ (P.natDegree ^ 2 + 2 * (P.natDegree - 1) * T) * A.card ^ 2 := by
  set S := Fintype.piFinset (fun _ : Fin 2 => A)
  set Coll := (S ×ˢ S).filter (fun uv => ∑ j : Fin 2, P.eval (uv.1 j) = ∑ j : Fin 2, P.eval (uv.2 j))
  change Coll.card ≤ _
  set Coll0 := Coll.filter (fun uv => P.eval (uv.1 0) = P.eval (uv.2 0))
  set CollNe := Coll.filter (fun uv => P.eval (uv.1 0) ≠ P.eval (uv.2 0))
  have hsplit : Coll.card = Coll0.card + CollNe.card := by
    simpa [Coll0, CollNe] using
      (Finset.card_filter_add_card_filter_not (s := Coll)
        (p := fun uv => P.eval (uv.1 0) = P.eval (uv.2 0))).symm
  have h0 : Coll0.card ≤ P.natDegree ^ 2 * A.card ^ 2 := by
    set EqP := (A ×ˢ A).filter (fun xy => P.eval xy.1 = P.eval xy.2)
    have hle : Coll0.card ≤ (EqP ×ˢ EqP).card := by
      apply Finset.card_le_card_of_injOn (fun uv => ((uv.1 0, uv.2 0), (uv.1 1, uv.2 1)))
      · intro uv huv
        simp only [Finset.mem_coe, Coll0, Coll, S, EqP, mem_filter, mem_product,
          Fintype.mem_piFinset, Fin.sum_univ_two] at huv ⊢
        refine ⟨⟨⟨huv.1.1.1 0, huv.1.1.2 0⟩, huv.2⟩, ⟨⟨huv.1.1.1 1, huv.1.1.2 1⟩, ?_⟩⟩
        linarith [huv.1.2, huv.2]
      · intro a _ b _ hab
        have h00 := congrArg (fun p : (ℤ × ℤ) × (ℤ × ℤ) => p.1.1) hab
        have h01 := congrArg (fun p : (ℤ × ℤ) × (ℤ × ℤ) => p.1.2) hab
        have h10 := congrArg (fun p : (ℤ × ℤ) × (ℤ × ℤ) => p.2.1) hab
        have h11 := congrArg (fun p : (ℤ × ℤ) × (ℤ × ℤ) => p.2.2) hab
        dsimp only at h00 h01 h10 h11
        apply Prod.ext <;> (ext i; fin_cases i <;> assumption)
    have hEqP := poly_equal_pairs_card_le P (by omega) A
    calc Coll0.card ≤ EqP.card * EqP.card := hle.trans_eq (card_product _ _)
      _ ≤ (P.natDegree * A.card) * (P.natDegree * A.card) := Nat.mul_le_mul hEqP hEqP
      _ = P.natDegree ^ 2 * A.card ^ 2 := by ring
  have hNe : CollNe.card ≤ 2 * (P.natDegree - 1) * T * A.card ^ 2 := by
    have hmaps : ∀ uv ∈ CollNe, (uv.1 0, uv.2 0) ∈ A ×ˢ A := by
      intro uv huv
      simp only [CollNe, Coll, S, mem_filter, mem_product, Fintype.mem_piFinset] at huv ⊢
      exact ⟨huv.1.1.1 0, huv.1.1.2 0⟩
    rw [Finset.card_eq_sum_card_fiberwise (s := CollNe) (t := A ×ˢ A)
      (f := fun uv => (uv.1 0, uv.2 0)) hmaps]
    calc ∑ xy ∈ A ×ˢ A, (CollNe.filter (fun uv => (uv.1 0, uv.2 0) = xy)).card
        ≤ ∑ _xy ∈ A ×ˢ A, 2 * (P.natDegree - 1) * T := by
          refine Finset.sum_le_sum fun ⟨x, y⟩ hxy => ?_
          by_cases heq : P.eval x = P.eval y
          · have hempty : CollNe.filter (fun uv => (uv.1 0, uv.2 0) = (x, y)) = ∅ := by
              rw [Finset.eq_empty_iff_forall_notMem]
              intro uv huv
              simp only [CollNe, mem_filter] at huv
              have h1 : uv.1 0 = x := congrArg Prod.fst huv.2
              have h2 : uv.2 0 = y := congrArg Prod.snd huv.2
              rw [h1, h2] at huv
              exact huv.1.2 heq
            rw [hempty, card_empty]
            exact Nat.zero_le _
          · set δ : ℤ := P.eval y - P.eval x
            have hδne : δ ≠ 0 := sub_ne_zero.mpr (Ne.symm heq)
            have hinj :
                (CollNe.filter (fun uv => (uv.1 0, uv.2 0) = (x, y))).card ≤
                ((A ×ˢ A).filter (fun z => P.eval z.1 - P.eval z.2 = δ)).card := by
              apply Finset.card_le_card_of_injOn (fun uv => (uv.1 1, uv.2 1))
              · intro uv huv
                simp only [Finset.mem_coe, CollNe, Coll, S, mem_filter, mem_product,
                  Fintype.mem_piFinset, Fin.sum_univ_two] at huv ⊢
                have h1 : uv.1 0 = x := congrArg Prod.fst huv.2
                have h2 : uv.2 0 = y := congrArg Prod.snd huv.2
                refine ⟨⟨huv.1.1.1.1 1, huv.1.1.1.2 1⟩, ?_⟩
                dsimp only [δ]
                have heqEval := huv.1.1.2
                rw [h1, h2] at heqEval
                linarith
              · intro a ha b hb hab
                simp only [Finset.mem_coe, mem_filter] at ha hb
                have h00 : a.1 0 = b.1 0 := (congrArg Prod.fst ha.2).trans (congrArg Prod.fst hb.2).symm
                have h01 : a.2 0 = b.2 0 := (congrArg Prod.snd ha.2).trans (congrArg Prod.snd hb.2).symm
                have h10 : a.1 1 = b.1 1 := congrArg Prod.fst hab
                have h11 : a.2 1 = b.2 1 := congrArg Prod.snd hab
                apply Prod.ext <;> (ext i; fin_cases i <;> assumption)
            have hTxy : δ.natAbs.divisors.card ≤ T := by
              have hmem := mem_product.mp hxy
              have hsym : δ.natAbs = (P.eval x - P.eval y).natAbs := by
                dsimp only [δ]
                rw [← Int.natAbs_neg, neg_sub]
              rw [hsym]
              exact hT x hmem.1 y hmem.2 heq
            exact hinj.trans ((poly_diff_kernel_card_le P hdeg A hδne).trans
              (Nat.mul_le_mul_left _ hTxy))
      _ = (A ×ˢ A).card * (2 * (P.natDegree - 1) * T) := by rw [Finset.sum_const, smul_eq_mul]
      _ = 2 * (P.natDegree - 1) * T * A.card ^ 2 := by rw [card_product]; ring
  rw [hsplit]
  have hsum := Nat.add_le_add h0 hNe
  linarith

/-- **Universal 6th-Moment Polynomial Energy Bound (`E₃(A, P)`)**:
resolves the `D = 0` degeneracy reported in Discussion `#7153` (`L-goldbach-cut-c0f2cc84221fc539443c813e`):
when `P(u₂) = P(v₂)`, both `u₂, v₂ ∈ A` give at most `deg(P) · |A|` pairs (NOT `Θ(M)`!),
yielding `E₃(A, P) ≤ deg(P) · |A| · E₂(A, P) + 2 (deg(P) - 1) T · |A|⁴` for every `deg P ≥ 2`. -/
theorem polyEnergy_three_le (P : Polynomial ℤ) (hdeg : 2 ≤ P.natDegree) (A : Finset ℤ)
    (T : ℕ) (hT : ∀ x₁ ∈ A, ∀ x₂ ∈ A, ∀ y₁ ∈ A, ∀ y₂ ∈ A,
      P.eval x₁ + P.eval x₂ ≠ P.eval y₁ + P.eval y₂ →
      (P.eval x₁ + P.eval x₂ - P.eval y₁ - P.eval y₂).natAbs.divisors.card ≤ T) :
    polyEnergy 3 P A ≤
      P.natDegree * A.card * polyEnergy 2 P A + 2 * (P.natDegree - 1) * T * A.card ^ 4 := by
  set S3 := Fintype.piFinset (fun _ : Fin 3 => A)
  set S2 := Fintype.piFinset (fun _ : Fin 2 => A)
  set Coll := (S3 ×ˢ S3).filter (fun uv => ∑ j : Fin 3, P.eval (uv.1 j) = ∑ j : Fin 3, P.eval (uv.2 j))
  change Coll.card ≤ _
  set Coll0 := Coll.filter (fun uv => P.eval (uv.1 2) = P.eval (uv.2 2))
  set CollNe := Coll.filter (fun uv => P.eval (uv.1 2) ≠ P.eval (uv.2 2))
  have hsplit : Coll.card = Coll0.card + CollNe.card := by
    simpa [Coll0, CollNe] using
      (Finset.card_filter_add_card_filter_not (s := Coll)
        (p := fun uv => P.eval (uv.1 2) = P.eval (uv.2 2))).symm
  have h0 : Coll0.card ≤ P.natDegree * A.card * polyEnergy 2 P A := by
    set EqP := (A ×ˢ A).filter (fun xy => P.eval xy.1 = P.eval xy.2)
    set Coll2 := (S2 ×ˢ S2).filter
      (fun uv => ∑ j : Fin 2, P.eval (uv.1 j) = ∑ j : Fin 2, P.eval (uv.2 j))
    have hle : Coll0.card ≤ (EqP ×ˢ Coll2).card := by
      apply Finset.card_le_card_of_injOn
        (fun uv => ((uv.1 2, uv.2 2), (fun i : Fin 2 => uv.1 i.castSucc, fun i : Fin 2 => uv.2 i.castSucc)))
      · intro uv huv
        simp only [Finset.mem_coe, Coll0, Coll, S3, S2, EqP, Coll2, mem_filter, mem_product,
          Fintype.mem_piFinset, Fin.sum_univ_three, Fin.sum_univ_two,
          Fin.castSucc_zero, Fin.castSucc_one] at huv ⊢
        refine ⟨⟨⟨huv.1.1.1 2, huv.1.1.2 2⟩, huv.2⟩, ⟨⟨fun i => huv.1.1.1 i.castSucc,
          fun i => huv.1.1.2 i.castSucc⟩, ?_⟩⟩
        linarith [huv.1.2, huv.2]
      · intro a _ b _ hab
        have h20 : a.1 2 = b.1 2 := congrArg (fun z => z.1.1) hab
        have h21 : a.2 2 = b.2 2 := congrArg (fun z => z.1.2) hab
        have hf1 : (fun i : Fin 2 => a.1 i.castSucc) = (fun i : Fin 2 => b.1 i.castSucc) :=
          congrArg (fun z => z.2.1) hab
        have hf2 : (fun i : Fin 2 => a.2 i.castSucc) = (fun i : Fin 2 => b.2 i.castSucc) :=
          congrArg (fun z => z.2.2) hab
        apply Prod.ext
        · ext i
          fin_cases i
          · exact congrFun hf1 0
          · exact congrFun hf1 1
          · exact h20
        · ext i
          fin_cases i
          · exact congrFun hf2 0
          · exact congrFun hf2 1
          · exact h21
    have hEqP := poly_equal_pairs_card_le P (by omega) A
    calc Coll0.card ≤ EqP.card * Coll2.card := hle.trans_eq (card_product _ _)
      _ ≤ (P.natDegree * A.card) * polyEnergy 2 P A := Nat.mul_le_mul_right _ hEqP
  have hNe : CollNe.card ≤ 2 * (P.natDegree - 1) * T * A.card ^ 4 := by
    have hmaps : ∀ uv ∈ CollNe,
        ((uv.1 0, uv.1 1), (uv.2 0, uv.2 1)) ∈ (A ×ˢ A) ×ˢ (A ×ˢ A) := by
      intro uv huv
      simp only [CollNe, Coll, S3, mem_filter, mem_product, Fintype.mem_piFinset] at huv ⊢
      exact ⟨⟨huv.1.1.1 0, huv.1.1.1 1⟩, ⟨huv.1.1.2 0, huv.1.1.2 1⟩⟩
    rw [Finset.card_eq_sum_card_fiberwise (s := CollNe) (t := (A ×ˢ A) ×ˢ (A ×ˢ A))
      (f := fun uv => ((uv.1 0, uv.1 1), (uv.2 0, uv.2 1))) hmaps]
    calc ∑ q ∈ (A ×ˢ A) ×ˢ (A ×ˢ A),
          (CollNe.filter (fun uv => ((uv.1 0, uv.1 1), (uv.2 0, uv.2 1)) = q)).card
        ≤ ∑ _q ∈ (A ×ˢ A) ×ˢ (A ×ˢ A), 2 * (P.natDegree - 1) * T := by
          refine Finset.sum_le_sum fun ⟨⟨x₁, x₂⟩, ⟨y₁, y₂⟩⟩ hq => ?_
          by_cases heq : P.eval x₁ + P.eval x₂ = P.eval y₁ + P.eval y₂
          · have hempty :
                CollNe.filter (fun uv => ((uv.1 0, uv.1 1), (uv.2 0, uv.2 1)) = ((x₁, x₂), (y₁, y₂))) = ∅ := by
              rw [Finset.eq_empty_iff_forall_notMem]
              intro uv huv
              simp only [CollNe, Coll, mem_filter, Fin.sum_univ_three] at huv
              have hx1 : uv.1 0 = x₁ := congrArg (fun z => z.1.1) huv.2
              have hx2 : uv.1 1 = x₂ := congrArg (fun z => z.1.2) huv.2
              have hy1 : uv.2 0 = y₁ := congrArg (fun z => z.2.1) huv.2
              have hy2 : uv.2 1 = y₂ := congrArg (fun z => z.2.2) huv.2
              rw [hx1, hx2, hy1, hy2] at huv
              exact huv.1.2 (by linarith [huv.1.1.2, heq])
            rw [hempty, card_empty]
            exact Nat.zero_le _
          · set δ : ℤ := P.eval y₁ + P.eval y₂ - P.eval x₁ - P.eval x₂
            have hδne : δ ≠ 0 := by dsimp only [δ]; omega
            have hinj :
                (CollNe.filter (fun uv => ((uv.1 0, uv.1 1), (uv.2 0, uv.2 1)) = ((x₁, x₂), (y₁, y₂)))).card ≤
                ((A ×ˢ A).filter (fun z => P.eval z.1 - P.eval z.2 = δ)).card := by
              apply Finset.card_le_card_of_injOn (fun uv => (uv.1 2, uv.2 2))
              · intro uv huv
                simp only [Finset.mem_coe, CollNe, Coll, S3, mem_filter, mem_product,
                  Fintype.mem_piFinset, Fin.sum_univ_three] at huv ⊢
                have hx1 : uv.1 0 = x₁ := congrArg (fun z => z.1.1) huv.2
                have hx2 : uv.1 1 = x₂ := congrArg (fun z => z.1.2) huv.2
                have hy1 : uv.2 0 = y₁ := congrArg (fun z => z.2.1) huv.2
                have hy2 : uv.2 1 = y₂ := congrArg (fun z => z.2.2) huv.2
                refine ⟨⟨huv.1.1.1.1 2, huv.1.1.1.2 2⟩, ?_⟩
                dsimp only [δ]
                have heqEval := huv.1.1.2
                rw [hx1, hx2, hy1, hy2] at heqEval
                linarith
              · intro a ha b hb hab
                simp only [Finset.mem_coe, mem_filter] at ha hb
                have heq4 := ha.2.trans hb.2.symm
                apply Prod.ext
                · ext i
                  fin_cases i
                  · exact congrArg (fun z => z.1.1) heq4
                  · exact congrArg (fun z => z.1.2) heq4
                  · exact congrArg Prod.fst hab
                · ext i
                  fin_cases i
                  · exact congrArg (fun z => z.2.1) heq4
                  · exact congrArg (fun z => z.2.2) heq4
                  · exact congrArg Prod.snd hab
            have hTq : δ.natAbs.divisors.card ≤ T := by
              have hmem := mem_product.mp hq
              have hmem1 := mem_product.mp hmem.1
              have hmem2 := mem_product.mp hmem.2
              have hsym : δ.natAbs = (P.eval x₁ + P.eval x₂ - P.eval y₁ - P.eval y₂).natAbs := by
                dsimp only [δ]
                rw [← Int.natAbs_neg]
                congr 1
                ring
              rw [hsym]
              exact hT x₁ hmem1.1 x₂ hmem1.2 y₁ hmem2.1 y₂ hmem2.2 heq
            exact hinj.trans ((poly_diff_kernel_card_le P hdeg A hδne).trans
              (Nat.mul_le_mul_left _ hTq))
      _ = ((A ×ˢ A) ×ˢ (A ×ˢ A)).card * (2 * (P.natDegree - 1) * T) := by
            rw [Finset.sum_const, smul_eq_mul]
      _ = 2 * (P.natDegree - 1) * T * A.card ^ 4 := by
            rw [card_product, card_product]
            ring
  rw [hsplit]
  exact Nat.add_le_add h0 hNe

/-! ## Section 2: Eisenstein Integers `ℤ[ω]` (`ω² = ω - 1`) & Norm-Divisor Counting -/

/-- Eisenstein integers `a + b * ω` with `ω² = ω - 1`, whose multiplicative norm is
`N(a + b ω) = a² + a b + b²`. -/
structure EisensteinInt where
  re : ℤ
  im : ℤ
deriving DecidableEq

namespace EisensteinInt

/-- Extensionality for `EisensteinInt`.  The `[ext]` registration attribute is not
allowed in platform delivery files, so this lemma is declared and used explicitly. -/
theorem ext {a b : EisensteinInt} (hre : a.re = b.re) (him : a.im = b.im) : a = b := by
  cases a
  cases b
  simp_all

def normZ (z : EisensteinInt) : ℤ :=
  z.re ^ 2 + z.re * z.im + z.im ^ 2

def normN (z : EisensteinInt) : ℕ :=
  z.normZ.toNat

def conj (z : EisensteinInt) : EisensteinInt :=
  ⟨z.re + z.im, -z.im⟩

instance : Zero EisensteinInt := ⟨⟨0, 0⟩⟩
instance : One EisensteinInt := ⟨⟨1, 0⟩⟩
instance : Add EisensteinInt := ⟨fun z w => ⟨z.re + w.re, z.im + w.im⟩⟩
instance : Neg EisensteinInt := ⟨fun z => ⟨-z.re, -z.im⟩⟩
instance : Sub EisensteinInt := ⟨fun z w => ⟨z.re - w.re, z.im - w.im⟩⟩
instance : Mul EisensteinInt :=
  ⟨fun z w => ⟨z.re * w.re - z.im * w.im, z.re * w.im + z.im * w.re + z.im * w.im⟩⟩

@[simp] theorem zero_re : (0 : EisensteinInt).re = 0 := rfl
@[simp] theorem zero_im : (0 : EisensteinInt).im = 0 := rfl
@[simp] theorem one_re : (1 : EisensteinInt).re = 1 := rfl
@[simp] theorem one_im : (1 : EisensteinInt).im = 0 := rfl
@[simp] theorem add_re (z w : EisensteinInt) : (z + w).re = z.re + w.re := rfl
@[simp] theorem add_im (z w : EisensteinInt) : (z + w).im = z.im + w.im := rfl
@[simp] theorem neg_re (z : EisensteinInt) : (-z).re = -z.re := rfl
@[simp] theorem neg_im (z : EisensteinInt) : (-z).im = -z.im := rfl
@[simp] theorem sub_re (z w : EisensteinInt) : (z - w).re = z.re - w.re := rfl
@[simp] theorem sub_im (z w : EisensteinInt) : (z - w).im = z.im - w.im := rfl
@[simp] theorem mul_re (z w : EisensteinInt) : (z * w).re = z.re * w.re - z.im * w.im := rfl
@[simp] theorem mul_im (z w : EisensteinInt) :
    (z * w).im = z.re * w.im + z.im * w.re + z.im * w.im := rfl

instance : CommRing EisensteinInt :=
  { add_assoc := fun a b c => by apply EisensteinInt.ext <;> simp <;> ring, add_zero := fun a => by apply EisensteinInt.ext <;> simp, add_comm := fun a b => by apply EisensteinInt.ext <;> simp <;> ring,
    zero_add := fun a => by apply EisensteinInt.ext <;> simp,
    neg_add_cancel := fun a => by apply EisensteinInt.ext <;> simp,
    sub_eq_add_neg := fun a b => by apply EisensteinInt.ext <;> simp <;> ring,
    nsmul := nsmulRec,
    zsmul := zsmulRec,
    mul_assoc := fun a b c => by apply EisensteinInt.ext <;> simp <;> ring,
    one_mul := fun a => by apply EisensteinInt.ext <;> simp,
    mul_one := fun a => by apply EisensteinInt.ext <;> simp,
    left_distrib := fun a b c => by apply EisensteinInt.ext <;> simp <;> ring,
    right_distrib := fun a b c => by apply EisensteinInt.ext <;> simp <;> ring,
    zero_mul := fun a => by apply EisensteinInt.ext <;> simp,
    mul_zero := fun a => by apply EisensteinInt.ext <;> simp,
    mul_comm := fun a b => by apply EisensteinInt.ext <;> simp <;> ring }

instance : Nontrivial EisensteinInt :=
  ⟨⟨0, 1, fun h => by have := congrArg re h; simp at this⟩⟩

theorem natCast_eq (n : ℕ) : (n : EisensteinInt) = ⟨(n : ℤ), 0⟩ := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [Nat.cast_succ, ih]
    apply EisensteinInt.ext <;> simp

theorem normZ_nonneg (z : EisensteinInt) : 0 ≤ z.normZ := by
  unfold normZ
  have h : 4 * (z.re ^ 2 + z.re * z.im + z.im ^ 2) = (2 * z.re + z.im) ^ 2 + 3 * z.im ^ 2 := by ring
  nlinarith [sq_nonneg (2 * z.re + z.im), sq_nonneg z.im]

theorem normN_cast (z : EisensteinInt) : (z.normN : ℤ) = z.normZ :=
  Int.toNat_of_nonneg (normZ_nonneg z)

theorem normZ_mul (z w : EisensteinInt) : (z * w).normZ = z.normZ * w.normZ := by
  unfold normZ
  simp
  ring

theorem normN_mul (z w : EisensteinInt) : (z * w).normN = z.normN * w.normN := by
  have hZ : ((z * w).normN : ℤ) = (z.normN : ℤ) * (w.normN : ℤ) := by
    rw [normN_cast, normN_cast, normN_cast, normZ_mul]
  exact_mod_cast hZ

theorem normN_one : (1 : EisensteinInt).normN = 1 := by
  decide

theorem normN_zero : (0 : EisensteinInt).normN = 0 := by
  decide

theorem normN_natCast (n : ℕ) : (n : EisensteinInt).normN = n ^ 2 := by
  have hZ : ((n : EisensteinInt).normN : ℤ) = ((n ^ 2 : ℕ) : ℤ) := by
    rw [normN_cast, natCast_eq]
    unfold normZ
    simp
  exact_mod_cast hZ

theorem normN_eq_zero_iff (z : EisensteinInt) : z.normN = 0 ↔ z = 0 := by
  constructor
  · intro h
    have hZ : z.normZ = 0 := by
      have := normN_cast z
      omega
    unfold normZ at hZ
    have h4 : (2 * z.re + z.im) ^ 2 + 3 * z.im ^ 2 = 0 := by linarith
    have him : z.im = 0 := by nlinarith [sq_nonneg (2 * z.re + z.im), sq_nonneg z.im]
    have hre : z.re = 0 := by nlinarith [sq_nonneg z.re]
    apply EisensteinInt.ext <;> simp [hre, him]
  · rintro rfl
    exact normN_zero

theorem normN_pos_of_ne_zero {z : EisensteinInt} (hz : z ≠ 0) : 0 < z.normN := by
  have hne : z.normN ≠ 0 := fun h => hz ((normN_eq_zero_iff z).mp h)
  omega

theorem normZ_pos_of_ne_zero {z : EisensteinInt} (hz : z ≠ 0) : 0 < z.normZ := by
  rw [← normN_cast]
  exact_mod_cast normN_pos_of_ne_zero hz

theorem conj_conj (z : EisensteinInt) : z.conj.conj = z := by
  apply EisensteinInt.ext <;> simp [conj]

theorem conj_mul (z w : EisensteinInt) : (z * w).conj = z.conj * w.conj := by
  apply EisensteinInt.ext <;> simp [conj] <;> ring

theorem conj_natCast (n : ℕ) : (n : EisensteinInt).conj = (n : EisensteinInt) := by
  rw [natCast_eq]
  apply EisensteinInt.ext <;> simp [conj]

theorem normN_conj (z : EisensteinInt) : z.conj.normN = z.normN := by
  have hZ : z.conj.normZ = z.normZ := by
    unfold normZ conj
    simp
    ring
  unfold normN
  rw [hZ]

theorem mul_conj (z : EisensteinInt) : z * z.conj = (z.normN : EisensteinInt) := by
  rw [natCast_eq, normN_cast]
  apply EisensteinInt.ext <;> simp [conj, normZ] <;> ring

theorem conj_dvd_conj {z w : EisensteinInt} (h : z ∣ w) : z.conj ∣ w.conj := by
  obtain ⟨k, rfl⟩ := h
  exact ⟨k.conj, conj_mul z k⟩

theorem isUnit_iff_normN_eq_one (z : EisensteinInt) : IsUnit z ↔ z.normN = 1 := by
  constructor
  · rintro ⟨u, rfl⟩
    have hmul : (u : EisensteinInt).normN * ((u⁻¹ : EisensteinIntˣ) : EisensteinInt).normN = 1 := by
      rw [← normN_mul, Units.mul_inv, normN_one]
    exact Nat.eq_one_of_mul_eq_one_right hmul
  · intro h1
    refine isUnit_iff_exists_inv.mpr ⟨z.conj, ?_⟩
    rw [mul_conj, h1, Nat.cast_one]

/-- Rounded quotient `z / w` in `EisensteinInt` using integer floor division (zero reals). -/
def eisenDiv (z w : EisensteinInt) : EisensteinInt :=
  if w = 0 then 0 else
    let p := z * w.conj
    let n := w.normZ
    ⟨(2 * p.re + n) / (2 * n), (2 * p.im + n) / (2 * n)⟩

def eisenMod (z w : EisensteinInt) : EisensteinInt :=
  z - w * eisenDiv z w

private theorem eisenMod_norm_lt (z : EisensteinInt) {w : EisensteinInt} (hw : w ≠ 0) :
    (eisenMod z w).normN < w.normN := by
  set p := z * w.conj
  set n := w.normZ
  have hnPos : 0 < n := normZ_pos_of_ne_zero hw
  have h2nPos : 0 < 2 * n := by omega
  set q1 : ℤ := (2 * p.re + n) / (2 * n)
  set q2 : ℤ := (2 * p.im + n) / (2 * n)
  set q : EisensteinInt := ⟨q1, q2⟩
  have hdivEq : eisenDiv z w = q := by
    unfold eisenDiv
    simp [hw, q, q1, q2, p, n]
  have hr1_bnd : (2 * (p.re - n * q1)) ^ 2 ≤ n ^ 2 := by
    set rem := Int.emod (2 * p.re + n) (2 * n)
    have hrem0 : 0 ≤ rem := Int.emod_nonneg _ (by omega)
    have hremLt : rem < 2 * n := Int.emod_lt_of_pos _ h2nPos
    have hdiv := Int.mul_ediv_add_emod (2 * p.re + n) (2 * n)
    change 2 * n * q1 + rem = 2 * p.re + n at hdiv
    have heq : 2 * (p.re - n * q1) = rem - n := by linarith
    rw [heq]
    nlinarith
  have hr2_bnd : (2 * (p.im - n * q2)) ^ 2 ≤ n ^ 2 := by
    set rem := Int.emod (2 * p.im + n) (2 * n)
    have hrem0 : 0 ≤ rem := Int.emod_nonneg _ (by omega)
    have hremLt : rem < 2 * n := Int.emod_lt_of_pos _ h2nPos
    have hdiv := Int.mul_ediv_add_emod (2 * p.im + n) (2 * n)
    change 2 * n * q2 + rem = 2 * p.im + n at hdiv
    have heq : 2 * (p.im - n * q2) = rem - n := by linarith
    rw [heq]
    nlinarith
  set r : EisensteinInt := eisenMod z w
  have hr_conj : r * w.conj = ⟨p.re - n * q1, p.im - n * q2⟩ := by
    dsimp only [r, eisenMod]
    rw [hdivEq, sub_mul, mul_assoc, mul_left_comm w q w.conj, mul_conj, natCast_eq, normN_cast]
    apply EisensteinInt.ext <;> simp [p, q, n] <;> ring
  have hnorm_lt : (r * w.conj).normZ < n * n := by
    rw [hr_conj]
    unfold normZ
    dsimp only
    have hid :
        8 * ((p.re - n * q1) ^ 2 + (p.re - n * q1) * (p.im - n * q2) + (p.im - n * q2) ^ 2) =
        3 * (2 * (p.re - n * q1)) ^ 2 + 3 * (2 * (p.im - n * q2)) ^ 2 -
          (2 * (p.re - n * q1) - 2 * (p.im - n * q2)) ^ 2 := by ring
    nlinarith [sq_nonneg (2 * (p.re - n * q1) - 2 * (p.im - n * q2)), hr1_bnd, hr2_bnd]
  have hmulN : (r * w.conj).normZ = r.normZ * n := by
    rw [normZ_mul]
    have hwc : w.conj.normZ = n := by
      rw [← normN_cast, normN_conj, normN_cast]
    rw [hwc]
  rw [hmulN] at hnorm_lt
  have hrZ : r.normZ < n := by nlinarith
  have hrN : (r.normN : ℤ) < (w.normN : ℤ) := by
    rw [normN_cast, normN_cast]
    exact hrZ
  exact_mod_cast hrN

noncomputable instance : EuclideanDomain EisensteinInt where
  quotient := eisenDiv
  quotient_zero a := by simp [eisenDiv]
  remainder := eisenMod
  quotient_mul_add_remainder_eq a b := by
    unfold eisenMod
    ring
  r a b := a.normN < b.normN
  r_wellFounded := InvImage.wf normN wellFounded_lt
  remainder_lt a b hb := eisenMod_norm_lt a hb
  mul_left_not_lt a b hb := by
    rw [normN_mul]
    have hbp : 1 ≤ b.normN := normN_pos_of_ne_zero hb
    have hle : a.normN * 1 ≤ a.normN * b.normN := Nat.mul_le_mul_left _ hbp
    omega

/-- Finite set of all Eisenstein integers of exact norm `M` (for `M ≥ 1`). -/
def normSet (M : ℕ) : Finset EisensteinInt :=
  ((Icc (-(M : ℤ)) (M : ℤ) ×ˢ Icc (-(M : ℤ)) (M : ℤ)).image (fun p => ⟨p.1, p.2⟩)).filter
    (fun z => z.normN = M)

theorem mem_normSet {M : ℕ} (hM : 1 ≤ M) (z : EisensteinInt) :
    z ∈ normSet M ↔ z.normN = M := by
  simp only [normSet, mem_filter, mem_image, mem_product, mem_Icc, and_iff_right_iff_imp]
  intro hN
  refine ⟨(z.re, z.im), ⟨?_, ?_⟩, rfl⟩
  · have hZ : z.normZ = (M : ℤ) := by rw [← normN_cast, hN]
    unfold normZ at hZ
    have h3 : 3 * z.re ^ 2 ≤ 4 * (M : ℤ) := by
      have : 4 * (M : ℤ) = (2 * z.im + z.re) ^ 2 + 3 * z.re ^ 2 := by linarith
      nlinarith [sq_nonneg (2 * z.im + z.re)]
    have hM1 : (1 : ℤ) ≤ (M : ℤ) := by exact_mod_cast hM
    constructor <;> nlinarith
  · have hZ : z.normZ = (M : ℤ) := by rw [← normN_cast, hN]
    unfold normZ at hZ
    have h3 : 3 * z.im ^ 2 ≤ 4 * (M : ℤ) := by
      have : 4 * (M : ℤ) = (2 * z.re + z.im) ^ 2 + 3 * z.im ^ 2 := by linarith
      nlinarith [sq_nonneg (2 * z.re + z.im)]
    have hM1 : (1 : ℤ) ≤ (M : ℤ) := by exact_mod_cast hM
    constructor <;> nlinarith

theorem normSet_one_card_le : (normSet 1).card ≤ 6 := by
  let units6 : Finset EisensteinInt :=
    {⟨1, 0⟩, ⟨-1, 0⟩, ⟨0, 1⟩, ⟨-1, 1⟩, ⟨0, -1⟩, ⟨1, -1⟩}
  have hsub : normSet 1 ⊆ units6 := by
    intro z hz
    have hN : z.normN = 1 := (mem_normSet (by decide) z).mp hz
    have hZ : z.re ^ 2 + z.re * z.im + z.im ^ 2 = 1 := by
      have := normN_cast z
      rw [hN] at this
      exact this.symm
    have him : -1 ≤ z.im ∧ z.im ≤ 1 := by
      have : (2 * z.re + z.im) ^ 2 + 3 * z.im ^ 2 = 4 := by linarith
      constructor <;> nlinarith [sq_nonneg (2 * z.re + z.im)]
    have hre : -1 ≤ z.re ∧ z.re ≤ 1 := by
      have : (2 * z.im + z.re) ^ 2 + 3 * z.re ^ 2 = 4 := by linarith
      constructor <;> nlinarith [sq_nonneg (2 * z.im + z.re)]
    simp only [units6, mem_insert, mem_singleton]
    rcases z with ⟨a, b⟩
    dsimp only at hZ him hre
    have hb : b = -1 ∨ b = 0 ∨ b = 1 := by omega
    have ha : a = -1 ∨ a = 0 ∨ a = 1 := by omega
    rcases hb with rfl | rfl | rfl <;> rcases ha with rfl | rfl | rfl <;> simp_all
  exact (card_le_card hsub).trans (by decide : units6.card ≤ 6)

private theorem conj_pow_dvd_of_not_dvd {p : ℕ} (hp : Nat.Prime p) {π : EisensteinInt}
    (hπnorm : π.normN = p) (hπprime : Prime π) :
    ∀ (b : ℕ) (w : EisensteinInt), ¬ (π ∣ w) → p ^ b ∣ w.normN → π.conj ^ b ∣ w := by
  intro b
  induction b with
  | zero =>
    intro w _ _
    simp
  | succ m ih =>
    intro w hndvd hpow
    have hp_dvd : p ∣ w.normN := (dvd_pow_self p (Nat.succ_ne_zero m)).trans hpow
    have hπp : π ∣ (p : EisensteinInt) := by
      refine ⟨π.conj, ?_⟩
      rw [mul_conj, hπnorm]
    have hπ_prod : π ∣ w * w.conj := by
      rw [mul_conj]
      obtain ⟨t, ht⟩ := hp_dvd
      refine hπp.trans ⟨(t : EisensteinInt), ?_⟩
      rw [ht, Nat.cast_mul]
    have hπ_conj : π ∣ w.conj := by
      rcases hπprime.dvd_or_dvd hπ_prod with h1 | h2
      · exact absurd h1 hndvd
      · exact h2
    have hconj_dvd : π.conj ∣ w := by
      have := conj_dvd_conj hπ_conj
      rwa [conj_conj] at this
    obtain ⟨w₁, hw₁⟩ := hconj_dvd
    have hndvd₁ : ¬ (π ∣ w₁) := fun h => hndvd (by rw [hw₁]; exact dvd_mul_of_dvd_right h _)
    have hnorm₁ : w.normN = p * w₁.normN := by
      rw [hw₁, normN_mul, normN_conj, hπnorm]
    have hpow₁ : p ^ m ∣ w₁.normN := by
      rw [pow_succ', hnorm₁] at hpow
      exact (mul_dvd_mul_iff_left hp.ne_zero).mp hpow
    obtain ⟨z', hz'⟩ := ih w₁ hndvd₁ hpow₁
    refine ⟨z', ?_⟩
    rw [hw₁, hz', pow_succ', mul_assoc]

/-- **Eisenstein Norm-Divisor Counting Theorem**:
for EVERY `M ≥ 1`, the number of Eisenstein integers `z = a + b ω` with `a² + a b + b² = M`
is at most `6 * τ(M)`. -/
theorem normSet_card_le_six_mul_divisors :
    ∀ M : ℕ, 1 ≤ M → (normSet M).card ≤ 6 * M.divisors.card := by
  intro M
  induction M using Nat.strong_induction_on with
  | ind M ih =>
    intro hM1
    by_cases hMeq1 : M = 1
    · subst hMeq1
      simpa using normSet_one_card_le
    · have hMgt1 : 1 < M := by omega
      set p := M.minFac
      have hp : Nat.Prime p := Nat.minFac_prime (by omega)
      have hpM : p ∣ M := Nat.minFac_dvd M
      set k := M.factorization p
      have hkPos : 1 ≤ k := by
        have h1 : 0 < M.factorization p :=
          hp.factorization_pos_of_dvd (by omega) hpM
        omega
      have hpk_dvd : p ^ k ∣ M := Nat.ordProj_dvd M p
      set M' := M / p ^ k
      have hMsplit : p ^ k * M' = M := Nat.mul_div_cancel' hpk_dvd
      have hM'pos : 1 ≤ M' := Nat.pos_of_mul_pos_left (a := p ^ k) (by rw [hMsplit]; omega)
      have hp_ndvd_M' : ¬ p ∣ M' := by
        have hcop := Nat.coprime_ordCompl hp (by omega : M ≠ 0)
        exact (hp.coprime_iff_not_dvd.mp hcop)
      have hcop_pk : Nat.Coprime (p ^ k) M' :=
        (hp.coprime_iff_not_dvd.mpr hp_ndvd_M').pow_left k
      have hdiv_mul : M.divisors.card = (k + 1) * M'.divisors.card := by
        have hbij : ((p ^ k).divisors ×ˢ M'.divisors).card = M.divisors.card := by
          apply Finset.card_bij (fun ab _ => ab.1 * ab.2)
          · intro ⟨a, b⟩ hab
            have h1 := Nat.mem_divisors.mp (mem_product.mp hab).1
            have h2 := Nat.mem_divisors.mp (mem_product.mp hab).2
            exact Nat.mem_divisors.mpr ⟨hMsplit ▸ Nat.mul_dvd_mul h1.1 h2.1, by omega⟩
          · intro ⟨a₁, b₁⟩ h1 ⟨a₂, b₂⟩ h2 hEq
            have ha1 := (Nat.mem_divisors.mp (mem_product.mp h1).1).1
            have hb1 := (Nat.mem_divisors.mp (mem_product.mp h1).2).1
            have ha2 := (Nat.mem_divisors.mp (mem_product.mp h2).1).1
            have hb2 := (Nat.mem_divisors.mp (mem_product.mp h2).2).1
            have hc12 : Nat.Coprime a₁ b₂ := (hcop_pk.coprime_dvd_left ha1).coprime_dvd_right hb2
            have hc21 : Nat.Coprime a₂ b₁ := (hcop_pk.coprime_dvd_left ha2).coprime_dvd_right hb1
            have ha12 : a₁ ∣ a₂ := hc12.dvd_of_dvd_mul_right ⟨b₁, hEq.symm⟩
            have ha21 : a₂ ∣ a₁ := hc21.dvd_of_dvd_mul_right ⟨b₂, hEq⟩
            have haEq : a₁ = a₂ := Nat.dvd_antisymm ha12 ha21
            have ha1Pos : 0 < a₁ := Nat.pos_of_dvd_of_pos ha1 (pow_pos hp.pos k)
            have hbEq : b₁ = b₂ := Nat.eq_of_mul_eq_mul_left ha1Pos (haEq ▸ hEq)
            exact Prod.ext haEq hbEq
          · intro d hd
            have hdM : d ∣ p ^ k * M' := hMsplit.symm ▸ (Nat.mem_divisors.mp hd).1
            refine ⟨(Nat.gcd d (p ^ k), Nat.gcd d M'), ?_, ?_⟩
            · exact mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right _ _, (pow_pos hp.pos k).ne'⟩,
                Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right _ _, by omega⟩⟩
            · have h1 := hcop_pk.gcd_mul d
              rw [Nat.gcd_eq_left hdM] at h1
              exact h1.symm
        rw [← hbij, card_product, Nat.divisors_prime_pow hp, card_map, card_range]
      by_cases hirr : Irreducible (p : EisensteinInt)
      · -- Subcase A: `p` is inert (irreducible hence prime) in `Z[omega]`
        have hprime_p : Prime (p : EisensteinInt) :=
          UniqueFactorizationMonoid.irreducible_iff_prime.mp hirr
        by_cases hM_p2 : p ^ 2 ∣ M
        · set M₂ := M / p ^ 2
          have hM₂mul : p ^ 2 * M₂ = M := Nat.mul_div_cancel' hM_p2
          have hM₂pos : 1 ≤ M₂ := Nat.pos_of_mul_pos_left (a := p ^ 2) (by rw [hM₂mul]; omega)
          have hM₂lt : M₂ < M := by
            have hp2gt : 1 < p ^ 2 := by have := hp.two_le; nlinarith
            have : 1 * M₂ < p ^ 2 * M₂ := Nat.mul_lt_mul_of_pos_right hp2gt (by omega)
            omega
          have hcard_le : (normSet M).card ≤ (normSet M₂).card := by
            have hinj : ∀ z ∈ normSet M, ∃ z' ∈ normSet M₂, (p : EisensteinInt) * z' = z := by
              intro z hz
              have hN : z.normN = M := (mem_normSet hM1 z).mp hz
              have hp_prod : (p : EisensteinInt) ∣ z * z.conj := by
                rw [mul_conj, hN]
                obtain ⟨t, ht⟩ := hpM
                exact ⟨(t : EisensteinInt), by rw [ht, Nat.cast_mul]⟩
              have hp_z : (p : EisensteinInt) ∣ z := by
                rcases hprime_p.dvd_or_dvd hp_prod with h1 | h2
                · exact h1
                · have := conj_dvd_conj h2
                  rwa [conj_natCast, conj_conj] at this
              obtain ⟨z', hz'⟩ := hp_z
              refine ⟨z', (mem_normSet hM₂pos z').mpr ?_, hz'.symm⟩
              have hmul : p ^ 2 * z'.normN = p ^ 2 * M₂ := by
                rw [hM₂mul, ← hN, hz', normN_mul, normN_natCast]
              exact Nat.eq_of_mul_eq_mul_left (by have := hp.pos; positivity) hmul
            let f : EisensteinInt → EisensteinInt := fun z =>
              if h : z ∈ normSet M then Classical.choose (hinj z h) else 0
            apply Finset.card_le_card_of_injOn f
            · intro z hz
              rw [Finset.mem_coe] at hz ⊢
              dsimp only [f]
              rw [dite_eq_left hz]
              exact (Classical.choose_spec (hinj z hz)).1
            · intro z₁ hz₁ z₂ hz₂ hEq
              rw [Finset.mem_coe] at hz₁ hz₂
              dsimp only [f] at hEq
              rw [dite_eq_left hz₁, dite_eq_left hz₂] at hEq
              have h1 := (Classical.choose_spec (hinj z₁ hz₁)).2
              have h2 := (Classical.choose_spec (hinj z₂ hz₂)).2
              rw [← h1, ← h2, hEq]
          have hdiv_sub : M₂.divisors ⊆ M.divisors := by
            intro d hd
            have h1 := Nat.mem_divisors.mp hd
            exact Nat.mem_divisors.mpr ⟨h1.1.trans (Nat.div_dvd_of_dvd hM_p2), by omega⟩
          exact (hcard_le.trans (ih M₂ hM₂lt hM₂pos)).trans
            (Nat.mul_le_mul_left 6 (card_le_card hdiv_sub))
        · -- `normSet M` is empty when inert `p` divides `M` to an odd/first power
          have hempty : normSet M = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]
            intro z hz
            have hN : z.normN = M := (mem_normSet hM1 z).mp hz
            have hp_prod : (p : EisensteinInt) ∣ z * z.conj := by
              rw [mul_conj, hN]
              obtain ⟨t, ht⟩ := hpM
              exact ⟨(t : EisensteinInt), by rw [ht, Nat.cast_mul]⟩
            have hp_z : (p : EisensteinInt) ∣ z := by
              rcases hprime_p.dvd_or_dvd hp_prod with h1 | h2
              · exact h1
              · have := conj_dvd_conj h2
                rwa [conj_natCast, conj_conj] at this
            obtain ⟨z', hz'⟩ := hp_z
            have hN' : M = p ^ 2 * z'.normN := by
              rw [← hN, hz', normN_mul, normN_natCast]
            exact hM_p2 ⟨z'.normN, hN'⟩
          rw [hempty, card_empty]
          exact Nat.zero_le _
      · -- Subcase B: `p` splits/ramifies: `∃ π, π.normN = p` and `π` is prime
        have hp_notUnit : ¬ IsUnit (p : EisensteinInt) := by
          rw [isUnit_iff_normN_eq_one, normN_natCast]
          have := hp.two_le
          nlinarith
        have hfac : ∃ π : EisensteinInt, π.normN = p := by
          rw [irreducible_iff] at hirr
          push Not at hirr
          obtain ⟨π, π', hEq, hnu1, hnu2⟩ := hirr hp_notUnit
          have hnormProd : π.normN * π'.normN = p * p := by
            have := congrArg normN hEq
            rw [normN_natCast, normN_mul, sq] at this
            exact this.symm
          have hπ1 : π.normN ≠ 1 := fun h => hnu1 ((isUnit_iff_normN_eq_one π).mpr h)
          have hπ'1 : π'.normN ≠ 1 := fun h => hnu2 ((isUnit_iff_normN_eq_one π').mpr h)
          have hπdvd : π.normN ∣ p * p := ⟨π'.normN, hnormProd.symm⟩
          have hp_dvd_π : p ∣ π.normN := by
            have h1 : π.normN.minFac ∣ p * p := (Nat.minFac_dvd _).trans hπdvd
            have hmf : Nat.Prime π.normN.minFac := Nat.minFac_prime hπ1
            have h2 : π.normN.minFac ∣ p := by
              rcases hmf.dvd_mul.mp h1 with h | h <;> exact h
            have heq : π.normN.minFac = p := (Nat.prime_dvd_prime_iff_eq hmf hp).mp h2
            rw [← heq]
            exact Nat.minFac_dvd _
          obtain ⟨t, ht⟩ := hp_dvd_π
          have htp : t * π'.normN = p := by
            have hmul : p * (t * π'.normN) = p * p := by
              rw [← mul_assoc, ← ht]
              exact hnormProd
            exact Nat.eq_of_mul_eq_mul_left hp.pos hmul
          have ht1 : t = 1 := by
            rcases (Nat.dvd_prime hp).mp ⟨π'.normN, htp.symm⟩ with h | h
            · exact h
            · rw [h] at htp
              have : π'.normN = 1 := by
                have := Nat.eq_of_mul_eq_mul_left hp.pos (htp.trans (mul_one p).symm)
                exact this
              exact absurd this hπ'1
          exact ⟨π, by rw [ht, ht1, mul_one]⟩
        obtain ⟨π, hπnorm⟩ := hfac
        have hπirr : Irreducible π := by
          rw [irreducible_iff]
          refine ⟨fun hu => ?_, fun a b hab => ?_⟩
          · rw [isUnit_iff_normN_eq_one, hπnorm] at hu
            exact hp.ne_one hu
          · have hmul : a.normN * b.normN = p := by
              rw [← normN_mul, ← hab, hπnorm]
            rcases (Nat.dvd_prime hp).mp ⟨b.normN, hmul.symm⟩ with ha1 | hap
            · exact Or.inl ((isUnit_iff_normN_eq_one a).mpr ha1)
            · rw [hap] at hmul
              have hb1 : b.normN = 1 :=
                Nat.eq_of_mul_eq_mul_left hp.pos (hmul.trans (mul_one p).symm)
              exact Or.inr ((isUnit_iff_normN_eq_one b).mpr hb1)
        have hπprime : Prime π := UniqueFactorizationMonoid.irreducible_iff_prime.mp hπirr
        -- Surjection from `range (k + 1) ×ˢ normSet M'` onto `normSet M`
        have hsub : normSet M ⊆
            (range (k + 1) ×ˢ normSet M').image (fun az => π ^ az.1 * π.conj ^ (k - az.1) * az.2) := by
          intro z hz
          have hN : z.normN = M := (mem_normSet hM1 z).mp hz
          set S_a : Finset ℕ := (range (k + 1)).filter (fun a => π ^ a ∣ z)
          have hS_ne : S_a.Nonempty := ⟨0, mem_filter.mpr ⟨mem_range.mpr (by omega), by simp⟩⟩
          set a := S_a.max' hS_ne
          have haMem : a ∈ S_a := Finset.max'_mem S_a hS_ne
          have haLe : a ≤ k := Nat.lt_succ_iff.mp (mem_range.mp (mem_filter.mp haMem).1)
          have haDvd : π ^ a ∣ z := (mem_filter.mp haMem).2
          obtain ⟨w, hw⟩ := haDvd
          have hwnorm : w.normN = p ^ (k - a) * M' := by
            have hpowN : (π ^ a).normN = p ^ a := by
              induction a with
              | zero => simp [normN_one]
              | succ m ihm => rw [pow_succ, normN_mul, ihm, hπnorm, pow_succ]
            have hmul : p ^ a * w.normN = p ^ a * (p ^ (k - a) * M') := by
              rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le haLe, hMsplit, ← hN, hw, normN_mul,
                hpowN]
            exact Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos a) hmul
          have hconj_dvd : π.conj ^ (k - a) ∣ w := by
            by_cases hak : a = k
            · rw [hak, Nat.sub_self, pow_zero]
              exact one_dvd w
            · have hndvd_w : ¬ (π ∣ w) := by
                intro hπw
                obtain ⟨w', hw'⟩ := hπw
                have ha1_dvd : π ^ (a + 1) ∣ z := ⟨w', by rw [hw, hw', pow_succ, mul_assoc]⟩
                have ha1_mem : a + 1 ∈ S_a :=
                  mem_filter.mpr ⟨mem_range.mpr (by omega), ha1_dvd⟩
                have hle_max := Finset.le_max' S_a (a + 1) ha1_mem
                omega
              exact conj_pow_dvd_of_not_dvd hp hπnorm hπprime (k - a) w hndvd_w
                ⟨M', hwnorm⟩
          obtain ⟨z', hz'⟩ := hconj_dvd
          have hz'norm : z'.normN = M' := by
            have hpowNc : (π.conj ^ (k - a)).normN = p ^ (k - a) := by
              induction (k - a) with
              | zero => simp [normN_one]
              | succ m ihm => rw [pow_succ, normN_mul, ihm, normN_conj, hπnorm, pow_succ]
            have hmul : p ^ (k - a) * z'.normN = p ^ (k - a) * M' := by
              rw [← hwnorm, hz', normN_mul, hpowNc]
            exact Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos (k - a)) hmul
          rw [mem_image]
          refine ⟨(a, z'), mem_product.mpr ⟨mem_range.mpr (by omega),
            (mem_normSet hM'pos z').mpr hz'norm⟩, ?_⟩
          rw [hw, hz', mul_assoc]
        have hM'lt : M' < M := by
          have hpkgt : 1 < p ^ k := one_lt_pow₀ hp.one_lt (by omega)
          have : 1 * M' < p ^ k * M' := Nat.mul_lt_mul_of_pos_right hpkgt (by omega)
          omega
        calc (normSet M).card
            ≤ ((range (k + 1) ×ˢ normSet M').image
                (fun az => π ^ az.1 * π.conj ^ (k - az.1) * az.2)).card := card_le_card hsub
          _ ≤ (range (k + 1) ×ˢ normSet M').card := card_image_le
          _ = (k + 1) * (normSet M').card := by rw [card_product, card_range]
          _ ≤ (k + 1) * (6 * M'.divisors.card) := Nat.mul_le_mul_left _ (ih M' hM'lt hM'pos)
          _ = 6 * ((k + 1) * M'.divisors.card) := by ring
          _ = 6 * M.divisors.card := by rw [hdiv_mul]

/-- Concrete integer-pair corollary: for every `M ≥ 1` and any finite `S ⊆ ℤ × ℤ`,
`#{(x, y) ∈ S : x² + x y + y² = M} ≤ 6 * τ(M)`. -/
theorem eisenstein_norm_pairs_card_le {M : ℕ} (hM : 1 ≤ M) (S : Finset (ℤ × ℤ)) :
    (S.filter (fun xy => xy.1 ^ 2 + xy.1 * xy.2 + xy.2 ^ 2 = (M : ℤ))).card ≤
      6 * M.divisors.card := by
  have hle :
      (S.filter (fun xy => xy.1 ^ 2 + xy.1 * xy.2 + xy.2 ^ 2 = (M : ℤ))).card ≤
      (normSet M).card := by
    apply Finset.card_le_card_of_injOn (fun xy : ℤ × ℤ => (⟨xy.1, xy.2⟩ : EisensteinInt))
    · intro ⟨x, y⟩ hxy
      rw [Finset.mem_coe] at hxy ⊢
      have heq := (mem_filter.mp hxy).2
      refine (mem_normSet hM ⟨x, y⟩).mpr ?_
      have hZ : (⟨x, y⟩ : EisensteinInt).normZ = (M : ℤ) := heq
      have hN : ((⟨x, y⟩ : EisensteinInt).normN : ℤ) = (M : ℤ) := by
        rw [normN_cast, hZ]
      exact_mod_cast hN
    · intro a _ b _ hab
      exact Prod.ext (congrArg re hab) (congrArg im hab)
  exact hle.trans (normSet_card_le_six_mul_divisors M hM)

end EisensteinInt

/-! ## Section 3: 2D Vinogradov Energies `J_{2,2}, J_{3,2}` & Quantitative Shifted-AP `E₃` Bounds -/

/-- The `r`-fold 2D Vinogradov quadratic-linear energy `J_{r,2}(A)` counting ordered pairs
`(u, v) ∈ A^r × A^r` with BOTH `∑ u_j = ∑ v_j` AND `∑ u_j² = ∑ v_j²`. -/
def vinogradov2DEnergy (r : ℕ) (A : Finset ℤ) : ℕ :=
  collisionCount (Fintype.piFinset (fun _ : Fin r => A))
    (fun u => (∑ j : Fin r, u j, ∑ j : Fin r, (u j) ^ 2))

/-- Exact 2D Vinogradov energy at `r = 2`: `J_{2,2}(A) ≤ 2 · |A|²` (zero divisor loss). -/
theorem vinogradov2DEnergy_two_le (A : Finset ℤ) :
    vinogradov2DEnergy 2 A ≤ 2 * A.card ^ 2 := by
  set S := Fintype.piFinset (fun _ : Fin 2 => A)
  set Coll := (S ×ˢ S).filter (fun uv =>
    (∑ j : Fin 2, uv.1 j, ∑ j : Fin 2, (uv.1 j) ^ 2) =
    (∑ j : Fin 2, uv.2 j, ∑ j : Fin 2, (uv.2 j) ^ 2))
  change Coll.card ≤ _
  have hmaps : ∀ uv ∈ Coll, uv.1 ∈ S := fun uv huv => (mem_product.mp (mem_filter.mp huv).1).1
  rw [Finset.card_eq_sum_card_fiberwise (s := Coll) (t := S)
    (f := fun uv : (Fin 2 → ℤ) × (Fin 2 → ℤ) => uv.1) hmaps]
  have hS : S.card = A.card ^ 2 := by
    simp [S, Fintype.card_piFinset]
  calc ∑ u ∈ S, (Coll.filter (fun uv => uv.1 = u)).card
      ≤ ∑ _u ∈ S, 2 := by
        refine Finset.sum_le_sum fun u _ => ?_
        let swapU : Fin 2 → ℤ := fun i => if i = 0 then u 1 else u 0
        have hle : (Coll.filter (fun uv => uv.1 = u)).card ≤ ({u, swapU} : Finset (Fin 2 → ℤ)).card := by
          apply Finset.card_le_card_of_injOn (fun uv => uv.2)
          · intro uv huv
            simp only [Finset.mem_coe, Coll, mem_filter, Fin.sum_univ_two, Prod.mk.injEq] at huv
            rw [Finset.mem_coe, mem_insert, mem_singleton]
            have h1 : u 0 + u 1 = uv.2 0 + uv.2 1 := by rw [← huv.2]; exact huv.1.2.1
            have h2 : u 0 ^ 2 + u 1 ^ 2 = uv.2 0 ^ 2 + uv.2 1 ^ 2 := by rw [← huv.2]; exact huv.1.2.2
            have hprod2 : 2 * ((u 0 - uv.2 0) * (u 0 - uv.2 1)) =
                ((u 0 ^ 2 + u 1 ^ 2) - (uv.2 0 ^ 2 + uv.2 1 ^ 2)) -
                ((u 0 + u 1) ^ 2 - (uv.2 0 + uv.2 1) ^ 2) +
                2 * u 0 * ((u 0 + u 1) - (uv.2 0 + uv.2 1)) := by ring
            rw [h1, h2] at hprod2
            have hprod : (u 0 - uv.2 0) * (u 0 - uv.2 1) = 0 := by linarith
            rcases mul_eq_zero.mp hprod with hA | hB
            · left
              ext i
              fin_cases i
              · dsimp; linarith
              · dsimp; linarith
            · right
              ext i
              fin_cases i
              · dsimp [swapU]; linarith
              · dsimp [swapU]; linarith
          · intro a ha b hb hab
            simp only [Finset.mem_coe, mem_filter] at ha hb
            exact Prod.ext (ha.2.trans hb.2.symm) hab
        exact hle.trans (card_insert_le u {swapU})
    _ = S.card * 2 := by rw [Finset.sum_const, smul_eq_mul]
    _ = 2 * A.card ^ 2 := by rw [hS]; ring

/-- Fiber counting lemma for 3-tuples with fixed linear and quadratic sums `(S₁, S₂)`:
the number of triples `v ∈ A^3` with `∑ v_j = S₁` and `∑ v_j² = S₂` is at most
`1` if `3 S₂ = S₁²`, and at most `6 * τ((3 S₂ - S₁²) / 2)` otherwise. -/
theorem triple_fixed_lin_sq_card_le (A : Finset ℤ) (S₁ S₂ : ℤ) (T : ℕ)
    (hT : ∀ M : ℕ, 1 ≤ M → (2 * (M : ℤ) = 3 * S₂ - S₁ ^ 2) → M.divisors.card ≤ T) :
    ((Fintype.piFinset (fun _ : Fin 3 => A)).filter
      (fun v => ∑ j : Fin 3, v j = S₁ ∧ ∑ j : Fin 3, (v j) ^ 2 = S₂)).card ≤ max 1 (6 * T) := by
  set F := (Fintype.piFinset (fun _ : Fin 3 => A)).filter
    (fun v => ∑ j : Fin 3, v j = S₁ ∧ ∑ j : Fin 3, (v j) ^ 2 = S₂)
  by_cases hzero : 3 * S₂ - S₁ ^ 2 = 0
  · -- Degenerate zero-norm case: all coordinates coincide (`v 0 = v 1 = v 2`), at most 1 triple
    have hsub : F.card ≤ 1 := by
      rw [Finset.card_le_one]
      intro v hv w hw
      simp only [F, mem_filter, Fin.sum_univ_three] at hv hw
      have hv0 : (v 0 - v 1) ^ 2 + (v 1 - v 2) ^ 2 + (v 2 - v 0) ^ 2 = 0 := by
        have hid : (v 0 - v 1) ^ 2 + (v 1 - v 2) ^ 2 + (v 2 - v 0) ^ 2 =
            3 * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) - (v 0 + v 1 + v 2) ^ 2 := by ring
        rw [hid, hv.2.1, hv.2.2, hzero]
      have hw0 : (w 0 - w 1) ^ 2 + (w 1 - w 2) ^ 2 + (w 2 - w 0) ^ 2 = 0 := by
        have hid : (w 0 - w 1) ^ 2 + (w 1 - w 2) ^ 2 + (w 2 - w 0) ^ 2 =
            3 * (w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2) - (w 0 + w 1 + w 2) ^ 2 := by ring
        rw [hid, hw.2.1, hw.2.2, hzero]
      have hv_eq1 : v 0 = v 1 := by nlinarith [sq_nonneg (v 0 - v 1), sq_nonneg (v 1 - v 2), sq_nonneg (v 2 - v 0)]
      have hv_eq2 : v 1 = v 2 := by nlinarith [sq_nonneg (v 0 - v 1), sq_nonneg (v 1 - v 2), sq_nonneg (v 2 - v 0)]
      have hw_eq1 : w 0 = w 1 := by nlinarith [sq_nonneg (w 0 - w 1), sq_nonneg (w 1 - w 2), sq_nonneg (w 2 - w 0)]
      have hw_eq2 : w 1 = w 2 := by nlinarith [sq_nonneg (w 0 - w 1), sq_nonneg (w 1 - w 2), sq_nonneg (w 2 - w 0)]
      ext i
      fin_cases i <;> dsimp <;> linarith [hv.2.1, hw.2.1]
    exact hsub.trans (le_max_left 1 (6 * T))
  · by_cases hFempty : F = ∅
    · rw [hFempty, card_empty]
      exact Nat.zero_le _
    · obtain ⟨v₀, hv₀⟩ := Finset.nonempty_iff_ne_empty.mpr hFempty
      have hv₀' := (mem_filter.mp hv₀).2
      simp only [Fin.sum_univ_three] at hv₀'
      set x₀ : ℤ := v₀ 0 - v₀ 1
      set y₀ : ℤ := v₀ 1 - v₀ 2
      have hM_id : 2 * (x₀ ^ 2 + x₀ * y₀ + y₀ ^ 2) = 3 * S₂ - S₁ ^ 2 := by
        dsimp only [x₀, y₀]
        rw [← hv₀'.1, ← hv₀'.2]
        ring
      have hM_nn : 0 ≤ x₀ ^ 2 + x₀ * y₀ + y₀ ^ 2 := by
        have : 4 * (x₀ ^ 2 + x₀ * y₀ + y₀ ^ 2) = (2 * x₀ + y₀) ^ 2 + 3 * y₀ ^ 2 := by ring
        nlinarith [sq_nonneg (2 * x₀ + y₀), sq_nonneg y₀]
      have hM_posZ : 0 < x₀ ^ 2 + x₀ * y₀ + y₀ ^ 2 := by omega
      set M : ℕ := (x₀ ^ 2 + x₀ * y₀ + y₀ ^ 2).toNat
      have hM_cast : (M : ℤ) = x₀ ^ 2 + x₀ * y₀ + y₀ ^ 2 := Int.toNat_of_nonneg hM_nn
      have hM1 : 1 ≤ M := by omega
      have h2M : 2 * (M : ℤ) = 3 * S₂ - S₁ ^ 2 := by rw [hM_cast]; exact hM_id
      set Im : Finset (ℤ × ℤ) := F.image (fun v => (v 0 - v 1, v 1 - v 2))
      have hinj : F.card ≤ (Im.filter (fun xy => xy.1 ^ 2 + xy.1 * xy.2 + xy.2 ^ 2 = (M : ℤ))).card := by
        apply Finset.card_le_card_of_injOn (fun v => (v 0 - v 1, v 1 - v 2))
        · intro v hv
          rw [Finset.mem_coe] at hv ⊢
          refine mem_filter.mpr ⟨mem_image.mpr ⟨v, hv, rfl⟩, ?_⟩
          have hv' := (mem_filter.mp hv).2
          simp only [Fin.sum_univ_three] at hv'
          have h2 : 2 * ((v 0 - v 1) ^ 2 + (v 0 - v 1) * (v 1 - v 2) + (v 1 - v 2) ^ 2) =
              3 * S₂ - S₁ ^ 2 := by
            rw [← hv'.1, ← hv'.2]
            ring
          linarith
        · intro v hv w hw hEq
          simp only [Finset.mem_coe, F, mem_filter, Fin.sum_univ_three] at hv hw
          have hx : v 0 - v 1 = w 0 - w 1 := congrArg Prod.fst hEq
          have hy : v 1 - v 2 = w 1 - w 2 := congrArg Prod.snd hEq
          have hv1 : 3 * v 1 = S₁ - (v 0 - v 1) + (v 1 - v 2) := by linarith [hv.2.1]
          have hw1 : 3 * w 1 = S₁ - (w 0 - w 1) + (w 1 - w 2) := by linarith [hw.2.1]
          ext i
          fin_cases i <;> dsimp <;> linarith
      have heis := EisensteinInt.eisenstein_norm_pairs_card_le hM1 Im
      have hTM := hT M hM1 h2M
      exact (hinj.trans (heis.trans (Nat.mul_le_mul_left 6 hTM))).trans (le_max_right 1 (6 * T))

/-- **Exact 2D Vinogradov Energy Bound at `r = 3` (`J_{3,2}(A)`)**:
for ANY finite `A ⊆ ℤ` and divisor cap `T` on norms `(3 ∑ u_j² - (∑ u_j)²) / 2`,
`J_{3,2}(A) ≤ max(1, 6 T) · |A|³`. -/
theorem vinogradov2DEnergy_three_le (A : Finset ℤ) (T : ℕ)
    (hT : ∀ u ∈ Fintype.piFinset (fun _ : Fin 3 => A), ∀ M : ℕ, 1 ≤ M →
      2 * (M : ℤ) = 3 * (∑ j : Fin 3, (u j) ^ 2) - (∑ j : Fin 3, u j) ^ 2 →
      M.divisors.card ≤ T) :
    vinogradov2DEnergy 3 A ≤ max 1 (6 * T) * A.card ^ 3 := by
  set S := Fintype.piFinset (fun _ : Fin 3 => A)
  set Coll := (S ×ˢ S).filter (fun uv =>
    (∑ j : Fin 3, uv.1 j, ∑ j : Fin 3, (uv.1 j) ^ 2) =
    (∑ j : Fin 3, uv.2 j, ∑ j : Fin 3, (uv.2 j) ^ 2))
  change Coll.card ≤ _
  have hmaps : ∀ uv ∈ Coll, uv.1 ∈ S := fun uv huv => (mem_product.mp (mem_filter.mp huv).1).1
  rw [Finset.card_eq_sum_card_fiberwise (s := Coll) (t := S)
    (f := fun uv : (Fin 3 → ℤ) × (Fin 3 → ℤ) => uv.1) hmaps]
  have hS : S.card = A.card ^ 3 := by
    simp [S, Fintype.card_piFinset]
  calc ∑ u ∈ S, (Coll.filter (fun uv => uv.1 = u)).card
      ≤ ∑ _u ∈ S, max 1 (6 * T) := by
        refine Finset.sum_le_sum fun u hu => ?_
        have hinj :
            (Coll.filter (fun uv => uv.1 = u)).card ≤
            (S.filter (fun v => ∑ j : Fin 3, v j = ∑ j : Fin 3, u j ∧
              ∑ j : Fin 3, (v j) ^ 2 = ∑ j : Fin 3, (u j) ^ 2)).card := by
          apply Finset.card_le_card_of_injOn (fun uv => uv.2)
          · intro uv huv
            simp only [Finset.mem_coe, Coll, mem_filter, mem_product, Prod.mk.injEq] at huv ⊢
            exact ⟨huv.1.1.2, (huv.2 ▸ huv.1.2.1).symm, (huv.2 ▸ huv.1.2.2).symm⟩
          · intro a ha b hb hab
            simp only [Finset.mem_coe, mem_filter] at ha hb
            exact Prod.ext (ha.2.trans hb.2.symm) hab
        exact hinj.trans (triple_fixed_lin_sq_card_le A _ _ T (hT u hu))
    _ = S.card * max 1 (6 * T) := by rw [Finset.sum_const, smul_eq_mul]
    _ = max 1 (6 * T) * A.card ^ 3 := by rw [hS]; ring

/-- **Quantitative 6th-Moment Energy Bound on ANY Shifted Interval** (no gap assumption!):
for any subset `B ⊆ [N₀, N₀ + L)` (`N₀ ≥ 1`) with divisor cap `T` on norms `≤ 3 L²`,
`E₃(B) ≤ (2 * (3 * L² / (2 * N₀)) + 1) * max(1, 6 T) * |B|³`. -/
theorem shiftedInterval_quadEnergy_three_le {N₀ L : ℕ} (hN₀ : 1 ≤ N₀)
    (B : Finset ℕ) (hB : ∀ n ∈ B, N₀ ≤ n ∧ n < N₀ + L)
    (T : ℕ) (hT : ∀ M : ℕ, 1 ≤ M → M ≤ 3 * L ^ 2 → M.divisors.card ≤ T) :
    quadEnergy 3 B ≤ (2 * (3 * L ^ 2 / (2 * N₀)) + 1) * max 1 (6 * T) * B.card ^ 3 := by
  set A : Finset ℤ := B.image (fun n : ℕ => ((n - N₀ : ℕ) : ℤ))
  set SB := Fintype.piFinset (fun _ : Fin 3 => B)
  set Coll := (SB ×ˢ SB).filter (fun uv => ∑ j : Fin 3, (uv.1 j) ^ 2 = ∑ j : Fin 3, (uv.2 j) ^ 2)
  change Coll.card ≤ _
  have hmaps : ∀ uv ∈ Coll, uv.1 ∈ SB := fun uv huv => (mem_product.mp (mem_filter.mp huv).1).1
  rw [Finset.card_eq_sum_card_fiberwise (s := Coll) (t := SB)
    (f := fun uv : (Fin 3 → ℕ) × (Fin 3 → ℕ) => uv.1) hmaps]
  have hSB : SB.card = B.card ^ 3 := by
    simp [SB, Fintype.card_piFinset]
  set K : ℕ := 3 * L ^ 2 / (2 * N₀)
  calc ∑ u ∈ SB, (Coll.filter (fun uv => uv.1 = u)).card
      ≤ ∑ _u ∈ SB, (2 * K + 1) * max 1 (6 * T) := by
        refine Finset.sum_le_sum fun u hu => ?_
        set S1u : ℤ := ∑ j : Fin 3, ((u j - N₀ : ℕ) : ℤ)
        set S2u : ℤ := ∑ j : Fin 3, ((u j - N₀ : ℕ) : ℤ) ^ 2
        have hDeltaMaps : ∀ uv ∈ Coll.filter (fun uv => uv.1 = u),
            S1u - (∑ j : Fin 3, ((uv.2 j - N₀ : ℕ) : ℤ)) ∈ Icc (-(K : ℤ)) (K : ℤ) := by
          intro uv huv
          simp only [Coll, SB, mem_filter, mem_product, Fintype.mem_piFinset] at huv
          have heq := huv.1.2
          rw [huv.2] at heq
          have hexp : ∀ w : Fin 3 → ℕ, (∀ j, N₀ ≤ w j) →
              (∑ j : Fin 3, (w j : ℤ) ^ 2) =
                3 * (N₀ : ℤ) ^ 2 + 2 * (N₀ : ℤ) * (∑ j : Fin 3, ((w j - N₀ : ℕ) : ℤ)) +
                  (∑ j : Fin 3, ((w j - N₀ : ℕ) : ℤ) ^ 2) := by
            intro w hw
            have ht : ∀ j : Fin 3, (w j : ℤ) ^ 2 =
                (N₀ : ℤ) ^ 2 + 2 * (N₀ : ℤ) * ((w j - N₀ : ℕ) : ℤ) + ((w j - N₀ : ℕ) : ℤ) ^ 2 := by
              intro j
              have h1 : (w j : ℤ) = (N₀ : ℤ) + ((w j - N₀ : ℕ) : ℤ) := by
                have := hw j; omega
              rw [h1]; ring
            simp only [Fin.sum_univ_three, ht]
            ring
          have heqZ : (∑ j : Fin 3, (u j : ℤ) ^ 2) = ∑ j : Fin 3, (uv.2 j : ℤ) ^ 2 := by
            exact_mod_cast heq
          rw [hexp u (fun j => (hB (u j) (Fintype.mem_piFinset.mp hu j)).1),
            hexp uv.2 (fun j => (hB (uv.2 j) (huv.1.1.2 j)).1)] at heqZ
          have hS2u_le : 0 ≤ S2u ∧ S2u ≤ 3 * (L : ℤ) ^ 2 := by
            constructor
            · exact Finset.sum_nonneg fun j _ => sq_nonneg _
            · calc S2u ≤ ∑ _j : Fin 3, (L : ℤ) ^ 2 := Finset.sum_le_sum fun j _ => by
                      have hj := (hB (u j) (Fintype.mem_piFinset.mp hu j)).2
                      have hlt : ((u j - N₀ : ℕ) : ℤ) ≤ (L : ℤ) := by omega
                      have hnn : (0 : ℤ) ≤ ((u j - N₀ : ℕ) : ℤ) := Nat.cast_nonneg _
                      nlinarith
                _ = 3 * (L : ℤ) ^ 2 := by simp
          set S2v : ℤ := ∑ j : Fin 3, ((uv.2 j - N₀ : ℕ) : ℤ) ^ 2
          have hS2v_le : 0 ≤ S2v ∧ S2v ≤ 3 * (L : ℤ) ^ 2 := by
            constructor
            · exact Finset.sum_nonneg fun j _ => sq_nonneg _
            · calc S2v ≤ ∑ _j : Fin 3, (L : ℤ) ^ 2 := Finset.sum_le_sum fun j _ => by
                      have hj := (hB (uv.2 j) (huv.1.1.2 j)).2
                      have hlt : ((uv.2 j - N₀ : ℕ) : ℤ) ≤ (L : ℤ) := by omega
                      have hnn : (0 : ℤ) ≤ ((uv.2 j - N₀ : ℕ) : ℤ) := Nat.cast_nonneg _
                      nlinarith
                _ = 3 * (L : ℤ) ^ 2 := by simp
          set Δ : ℤ := S1u - ∑ j : Fin 3, ((uv.2 j - N₀ : ℕ) : ℤ)
          have hlin : 2 * (N₀ : ℤ) * Δ = S2v - S2u := by
            dsimp only [Δ, S1u, S2u, S2v]
            linarith
          have habs : (2 * (N₀ : ℤ)) * Δ.natAbs ≤ 3 * (L : ℤ) ^ 2 := by
            have h1 : |2 * (N₀ : ℤ) * Δ| ≤ 3 * (L : ℤ) ^ 2 := by
              rw [hlin, abs_le]
              constructor <;> linarith
            rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ 2 * (N₀ : ℤ)), Int.abs_eq_natAbs] at h1
            exact h1
          have habsNat : Δ.natAbs ≤ K := by
            have h1 : 2 * N₀ * Δ.natAbs ≤ 3 * L ^ 2 := by exact_mod_cast habs
            exact (Nat.le_div_iff_mul_le (by omega : 0 < 2 * N₀)).mpr (by linarith)
          rw [mem_Icc]
          have h1 : -(Δ.natAbs : ℤ) ≤ Δ ∧ Δ ≤ (Δ.natAbs : ℤ) := abs_le.mp (by rw [Int.abs_eq_natAbs])
          constructor <;> omega
        rw [Finset.card_eq_sum_card_fiberwise
          (s := Coll.filter (fun uv => uv.1 = u)) (t := Icc (-(K : ℤ)) (K : ℤ))
          (f := fun uv : (Fin 3 → ℕ) × (Fin 3 → ℕ) => S1u - ∑ j : Fin 3, ((uv.2 j - N₀ : ℕ) : ℤ))
          hDeltaMaps]
        calc ∑ Δ ∈ Icc (-(K : ℤ)) (K : ℤ),
              ((Coll.filter (fun uv => uv.1 = u)).filter
                (fun uv => S1u - ∑ j : Fin 3, ((uv.2 j - N₀ : ℕ) : ℤ) = Δ)).card
            ≤ ∑ _Δ ∈ Icc (-(K : ℤ)) (K : ℤ), max 1 (6 * T) := by
              refine Finset.sum_le_sum fun Δ _ => ?_
              set S1v : ℤ := S1u - Δ
              set S2v : ℤ := S2u + 2 * (N₀ : ℤ) * Δ
              set Fib := (Fintype.piFinset (fun _ : Fin 3 => A)).filter
                (fun w => ∑ j : Fin 3, w j = S1v ∧ ∑ j : Fin 3, (w j) ^ 2 = S2v)
              have hinj :
                  ((Coll.filter (fun uv => uv.1 = u)).filter
                    (fun uv => S1u - ∑ j : Fin 3, ((uv.2 j - N₀ : ℕ) : ℤ) = Δ)).card ≤
                  Fib.card := by
                apply Finset.card_le_card_of_injOn (fun uv => fun j : Fin 3 => ((uv.2 j - N₀ : ℕ) : ℤ))
                · intro uv huv
                  simp only [Finset.mem_coe, Coll, SB, Fib, mem_filter, mem_product,
                    Fintype.mem_piFinset] at huv ⊢
                  have hmemA : ∀ j : Fin 3, ((uv.2 j - N₀ : ℕ) : ℤ) ∈ A := fun j =>
                    mem_image.mpr ⟨uv.2 j, huv.1.1.1.2 j, rfl⟩
                  have heq := huv.1.1.2
                  rw [huv.1.2] at heq
                  have hexp : ∀ w : Fin 3 → ℕ, (∀ j, N₀ ≤ w j) →
                      (∑ j : Fin 3, (w j : ℤ) ^ 2) =
                        3 * (N₀ : ℤ) ^ 2 + 2 * (N₀ : ℤ) * (∑ j : Fin 3, ((w j - N₀ : ℕ) : ℤ)) +
                          (∑ j : Fin 3, ((w j - N₀ : ℕ) : ℤ) ^ 2) := by
                    intro w hw
                    have ht : ∀ j : Fin 3, (w j : ℤ) ^ 2 =
                        (N₀ : ℤ) ^ 2 + 2 * (N₀ : ℤ) * ((w j - N₀ : ℕ) : ℤ) + ((w j - N₀ : ℕ) : ℤ) ^ 2 := by
                      intro j; have := hw j; have h1 : (w j : ℤ) = (N₀ : ℤ) + ((w j - N₀ : ℕ) : ℤ) := by omega
                      rw [h1]; ring
                    simp only [Fin.sum_univ_three, ht]; ring
                  have heqZ : (∑ j : Fin 3, (u j : ℤ) ^ 2) = ∑ j : Fin 3, (uv.2 j : ℤ) ^ 2 := by
                    exact_mod_cast heq
                  rw [hexp u (fun j => (hB (u j) (Fintype.mem_piFinset.mp hu j)).1),
                    hexp uv.2 (fun j => (hB (uv.2 j) (huv.1.1.1.2 j)).1)] at heqZ
                  refine ⟨hmemA, by dsimp only [S1v]; linarith [huv.2], ?_⟩
                  dsimp only [S2v, S1u, S2u] at huv ⊢
                  have h2N : 2 * (N₀ : ℤ) * Δ =
                      2 * (N₀ : ℤ) * (∑ j : Fin 3, ((u j - N₀ : ℕ) : ℤ)) -
                        2 * (N₀ : ℤ) * (∑ j : Fin 3, ((uv.2 j - N₀ : ℕ) : ℤ)) := by
                    rw [← huv.2]; ring
                  linarith [h2N, heqZ]
                · intro a ha b hb hEq
                  simp only [Finset.mem_coe, Coll, SB, mem_filter, mem_product,
                    Fintype.mem_piFinset] at ha hb
                  apply Prod.ext (ha.1.2.trans hb.1.2.symm)
                  ext j
                  have h1 := congrFun hEq j
                  dsimp only at h1
                  have hnat : a.2 j - N₀ = b.2 j - N₀ := by exact_mod_cast h1
                  have hja := (hB (a.2 j) (ha.1.1.1.2 j)).1
                  have hjb := (hB (b.2 j) (hb.1.1.1.2 j)).1
                  omega
              by_cases hFemp : Fib = ∅
              · rw [hFemp, card_empty] at hinj
                exact hinj.trans (Nat.zero_le _)
              · obtain ⟨w, hw⟩ := Finset.nonempty_iff_ne_empty.mpr hFemp
                refine hinj.trans (triple_fixed_lin_sq_card_le A S1v S2v T fun M hM1 h2M => ?_)
                have hw' := mem_filter.mp hw
                have hwB : ∀ j : Fin 3, 0 ≤ w j ∧ w j ≤ (L : ℤ) := by
                  intro j
                  obtain ⟨n, hnB, hnEq⟩ := mem_image.mp (Fintype.mem_piFinset.mp hw'.1 j)
                  have := hB n hnB
                  omega
                have hid : 2 * (M : ℤ) = (w 0 - w 1) ^ 2 + (w 1 - w 2) ^ 2 + (w 2 - w 0) ^ 2 := by
                  rw [h2M, ← hw'.2.1, ← hw'.2.2]
                  simp only [Fin.sum_univ_three]
                  ring
                have h01 : (w 0 - w 1) ^ 2 ≤ (L : ℤ) ^ 2 := by
                  have := hwB 0; have := hwB 1; nlinarith
                have h12 : (w 1 - w 2) ^ 2 ≤ (L : ℤ) ^ 2 := by
                  have := hwB 1; have := hwB 2; nlinarith
                have h20 : (w 2 - w 0) ^ 2 ≤ (L : ℤ) ^ 2 := by
                  have := hwB 2; have := hwB 0; nlinarith
                have hMle : M ≤ 3 * L ^ 2 := by
                  have hMleZ : (M : ℤ) ≤ 3 * (L : ℤ) ^ 2 := by linarith
                  exact_mod_cast hMleZ
                exact hT M hM1 hMle
          _ = (Icc (-(K : ℤ)) (K : ℤ)).card * max 1 (6 * T) := by rw [Finset.sum_const, smul_eq_mul]
          _ = (2 * K + 1) * max 1 (6 * T) := by
              rw [Int.card_Icc]
              have : ((K : ℤ) + 1 - -(K : ℤ)).toNat = 2 * K + 1 := by omega
              rw [this]
    _ = SB.card * ((2 * K + 1) * max 1 (6 * T)) := by rw [Finset.sum_const, smul_eq_mul]
    _ = (2 * K + 1) * max 1 (6 * T) * B.card ^ 3 := by rw [hSB]; ring

/-- **Quantitative 6th-Moment Energy Bound on ANY Shifted Arithmetic Progression**:
for ANY subset `B ⊆ {r₀ + d * i | 0 ≤ i < L}` (`d ≥ 1`) with reduced resonance denominator
`q_res = d / gcd(2 * r₀, d)` and divisor cap `T` on norms `≤ 3 L²`,
`E₃(B) ≤ (2 * (3 * L / q_res) + 1) * max(1, 6 T) * |B|³`.
When `3 * L < q_res`, `3 * L / q_res = 0` and this recovers pure 2D Vinogradov collapse! -/
theorem shiftedAP_quadEnergy_three_le {d r₀ L : ℕ} (hd : 1 ≤ d)
    (B : Finset ℕ) (hB : ∀ n ∈ B, ∃ i < L, n = r₀ + d * i)
    (T : ℕ) (hT : ∀ M : ℕ, 1 ≤ M → M ≤ 3 * L ^ 2 → M.divisors.card ≤ T) :
    let qres := d / Nat.gcd (2 * r₀) d
    quadEnergy 3 B ≤ (2 * (3 * L / qres) + 1) * max 1 (6 * T) * B.card ^ 3 := by
  intro qres
  set g := Nat.gcd (2 * r₀) d
  have hgPos : 0 < g := Nat.gcd_pos_of_pos_right (2 * r₀) (by omega)
  have hgd : g * qres = d := Nat.mul_div_cancel' (Nat.gcd_dvd_right (2 * r₀) d)
  set ares := (2 * r₀) / g
  have hga : g * ares = 2 * r₀ := Nat.mul_div_cancel' (Nat.gcd_dvd_left (2 * r₀) d)
  have hqresPos : 0 < qres := Nat.pos_of_mul_pos_left (a := g) (by rw [hgd]; omega)
  have hcop : Nat.Coprime qres ares := (Nat.coprime_div_gcd_div_gcd hgPos).symm
  have hidx : ∀ n ∈ B, (n - r₀) / d < L ∧ n = r₀ + d * ((n - r₀) / d) := by
    intro n hn
    obtain ⟨i, hi, rfl⟩ := hB n hn
    have hdiv : (r₀ + d * i - r₀) / d = i := by
      rw [Nat.add_sub_cancel_left, Nat.mul_div_cancel_left i (by omega)]
    rw [hdiv]
    exact ⟨hi, rfl⟩
  set A : Finset ℤ := B.image (fun n : ℕ => (((n - r₀) / d : ℕ) : ℤ))
  set SB := Fintype.piFinset (fun _ : Fin 3 => B)
  set Coll := (SB ×ˢ SB).filter (fun uv => ∑ j : Fin 3, (uv.1 j) ^ 2 = ∑ j : Fin 3, (uv.2 j) ^ 2)
  change Coll.card ≤ _
  have hmaps : ∀ uv ∈ Coll, uv.1 ∈ SB := fun uv huv => (mem_product.mp (mem_filter.mp huv).1).1
  rw [Finset.card_eq_sum_card_fiberwise (s := Coll) (t := SB)
    (f := fun uv : (Fin 3 → ℕ) × (Fin 3 → ℕ) => uv.1) hmaps]
  have hSB : SB.card = B.card ^ 3 := by simp [SB, Fintype.card_piFinset]
  set K : ℕ := 3 * L / qres
  calc ∑ u ∈ SB, (Coll.filter (fun uv => uv.1 = u)).card
      ≤ ∑ _u ∈ SB, (2 * K + 1) * max 1 (6 * T) := by
        refine Finset.sum_le_sum fun u hu => ?_
        let idx : ℕ → ℤ := fun n => (((n - r₀) / d : ℕ) : ℤ)
        set S1u : ℤ := ∑ j : Fin 3, idx (u j)
        set S2u : ℤ := ∑ j : Fin 3, (idx (u j)) ^ 2
        have hRel : ∀ v ∈ SB, (∑ j : Fin 3, (u j) ^ 2 = ∑ j : Fin 3, (v j) ^ 2) →
            (ares : ℤ) * (S1u - ∑ j : Fin 3, idx (v j)) =
              (qres : ℤ) * ((∑ j : Fin 3, (idx (v j)) ^ 2) - S2u) := by
          intro v hv heq
          have hexp : ∀ w ∈ SB,
              (∑ j : Fin 3, (w j : ℤ) ^ 2) =
                3 * (r₀ : ℤ) ^ 2 + (d : ℤ) * (2 * (r₀ : ℤ) * (∑ j : Fin 3, idx (w j)) +
                  (d : ℤ) * (∑ j : Fin 3, (idx (w j)) ^ 2)) := by
            intro w hw
            have ht : ∀ j : Fin 3, (w j : ℤ) ^ 2 =
                (r₀ : ℤ) ^ 2 + ((d : ℤ) * (2 * (r₀ : ℤ)) * idx (w j) +
                  ((d : ℤ) * (d : ℤ)) * (idx (w j)) ^ 2) := by
              intro j
              have h1 : (w j : ℤ) = (r₀ : ℤ) + (d : ℤ) * idx (w j) := by
                have := (hidx (w j) (Fintype.mem_piFinset.mp hw j)).2
                dsimp only [idx]
                exact_mod_cast this
              rw [h1]; ring
            simp only [Fin.sum_univ_three, ht]; ring
          have heqZ : (∑ j : Fin 3, (u j : ℤ) ^ 2) = ∑ j : Fin 3, (v j : ℤ) ^ 2 := by
            exact_mod_cast heq
          rw [hexp u hu, hexp v hv] at heqZ
          have hcancel : 2 * (r₀ : ℤ) * (S1u - ∑ j : Fin 3, idx (v j)) =
              (d : ℤ) * ((∑ j : Fin 3, (idx (v j)) ^ 2) - S2u) := by
            have h1 : (d : ℤ) * (2 * (r₀ : ℤ) * S1u + (d : ℤ) * S2u) =
                (d : ℤ) * (2 * (r₀ : ℤ) * (∑ j : Fin 3, idx (v j)) +
                  (d : ℤ) * (∑ j : Fin 3, (idx (v j)) ^ 2)) := by
              dsimp only [S1u, S2u]; linarith
            have h2 := mul_left_cancel₀ (by exact_mod_cast (by omega : d ≠ 0) : (d : ℤ) ≠ 0) h1
            linarith
          have hdZ : (g : ℤ) * (qres : ℤ) = (d : ℤ) := by exact_mod_cast hgd
          have haZ : (g : ℤ) * (ares : ℤ) = 2 * (r₀ : ℤ) := by exact_mod_cast hga
          have hmul : (g : ℤ) * ((ares : ℤ) * (S1u - ∑ j : Fin 3, idx (v j))) =
              (g : ℤ) * ((qres : ℤ) * ((∑ j : Fin 3, (idx (v j)) ^ 2) - S2u)) := by
            rw [← mul_assoc, haZ, ← mul_assoc, hdZ]
            exact hcancel
          exact mul_left_cancel₀ (by exact_mod_cast hgPos.ne' : (g : ℤ) ≠ 0) hmul
        have hKmaps : ∀ uv ∈ Coll.filter (fun uv => uv.1 = u),
            (S1u - ∑ j : Fin 3, idx (uv.2 j)) / (qres : ℤ) ∈ Icc (-(K : ℤ)) (K : ℤ) := by
          intro uv huv
          simp only [Coll, SB, mem_filter, mem_product, Fintype.mem_piFinset] at huv
          have hrel := hRel uv.2 (Fintype.mem_piFinset.mpr huv.1.1.2) (huv.2 ▸ huv.1.2)
          have hdiv : (qres : ℤ) ∣ (S1u - ∑ j : Fin 3, idx (uv.2 j)) := by
            have h1 : (qres : ℤ) ∣ (ares : ℤ) * (S1u - ∑ j : Fin 3, idx (uv.2 j)) :=
              ⟨_, hrel⟩
            exact (Nat.isCoprime_iff_coprime.mpr hcop).dvd_of_dvd_mul_left h1
          obtain ⟨k, hk⟩ := hdiv
          have hkEq : (S1u - ∑ j : Fin 3, idx (uv.2 j)) / (qres : ℤ) = k := by
            rw [hk, Int.mul_ediv_cancel_left k (by exact_mod_cast hqresPos.ne')]
          rw [hkEq, mem_Icc]
          have hS1u_bnd : 0 ≤ S1u ∧ S1u ≤ 3 * (L : ℤ) := by
            constructor
            · exact Finset.sum_nonneg fun j _ => Nat.cast_nonneg _
            · calc S1u ≤ ∑ _j : Fin 3, (L : ℤ) := Finset.sum_le_sum fun j _ => by
                      have := (hidx (u j) (Fintype.mem_piFinset.mp hu j)).1
                      dsimp only [idx]; omega
                _ = 3 * (L : ℤ) := by simp
          have hS1v_bnd : 0 ≤ (∑ j : Fin 3, idx (uv.2 j)) ∧
              (∑ j : Fin 3, idx (uv.2 j)) ≤ 3 * (L : ℤ) := by
            constructor
            · exact Finset.sum_nonneg fun j _ => Nat.cast_nonneg _
            · calc (∑ j : Fin 3, idx (uv.2 j)) ≤ ∑ _j : Fin 3, (L : ℤ) :=
                    Finset.sum_le_sum fun j _ => by
                      have := (hidx (uv.2 j) (huv.1.1.2 j)).1
                      dsimp only [idx]; omega
                _ = 3 * (L : ℤ) := by simp
          have habs : (qres : ℤ) * (k.natAbs : ℤ) ≤ 3 * (L : ℤ) := by
            have h1 : |(qres : ℤ) * k| ≤ 3 * (L : ℤ) := by
              rw [← hk, abs_le]
              constructor <;> linarith
            rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg qres), Int.abs_eq_natAbs] at h1
            exact h1
          have hkNat : k.natAbs ≤ K := by
            have h1 : qres * k.natAbs ≤ 3 * L := by exact_mod_cast habs
            exact (Nat.le_div_iff_mul_le hqresPos).mpr (by linarith)
          have h2 : -(k.natAbs : ℤ) ≤ k ∧ k ≤ (k.natAbs : ℤ) := abs_le.mp (by rw [Int.abs_eq_natAbs])
          constructor <;> omega
        rw [Finset.card_eq_sum_card_fiberwise
          (s := Coll.filter (fun uv => uv.1 = u)) (t := Icc (-(K : ℤ)) (K : ℤ))
          (f := fun uv : (Fin 3 → ℕ) × (Fin 3 → ℕ) => (S1u - ∑ j : Fin 3, idx (uv.2 j)) / (qres : ℤ))
          hKmaps]
        calc ∑ k ∈ Icc (-(K : ℤ)) (K : ℤ),
              ((Coll.filter (fun uv => uv.1 = u)).filter
                (fun uv => (S1u - ∑ j : Fin 3, idx (uv.2 j)) / (qres : ℤ) = k)).card
            ≤ ∑ _k ∈ Icc (-(K : ℤ)) (K : ℤ), max 1 (6 * T) := by
              refine Finset.sum_le_sum fun k _ => ?_
              set S1v : ℤ := S1u - (qres : ℤ) * k
              set S2v : ℤ := S2u + (ares : ℤ) * k
              set Fib := (Fintype.piFinset (fun _ : Fin 3 => A)).filter
                (fun w => ∑ j : Fin 3, w j = S1v ∧ ∑ j : Fin 3, (w j) ^ 2 = S2v)
              have hinj :
                  ((Coll.filter (fun uv => uv.1 = u)).filter
                    (fun uv => (S1u - ∑ j : Fin 3, idx (uv.2 j)) / (qres : ℤ) = k)).card ≤
                  Fib.card := by
                apply Finset.card_le_card_of_injOn (fun uv => fun j : Fin 3 => idx (uv.2 j))
                · intro uv huv
                  simp only [Finset.mem_coe, Coll, SB, Fib, mem_filter, mem_product,
                    Fintype.mem_piFinset] at huv ⊢
                  have hrel := hRel uv.2 (Fintype.mem_piFinset.mpr huv.1.1.1.2) (huv.1.2 ▸ huv.1.1.2)
                  have hdiv : (qres : ℤ) ∣ (S1u - ∑ j : Fin 3, idx (uv.2 j)) :=
                    (Nat.isCoprime_iff_coprime.mpr hcop).dvd_of_dvd_mul_left ⟨_, hrel⟩
                  have hqk : (qres : ℤ) * k = S1u - ∑ j : Fin 3, idx (uv.2 j) := by
                    rw [← huv.2]
                    exact Int.mul_ediv_cancel' hdiv
                  have hS2 : (∑ j : Fin 3, (idx (uv.2 j)) ^ 2) - S2u = (ares : ℤ) * k := by
                    have h1 : (qres : ℤ) * ((∑ j : Fin 3, (idx (uv.2 j)) ^ 2) - S2u) =
                        (qres : ℤ) * ((ares : ℤ) * k) := by
                      rw [← hrel, ← hqk]; ring
                    exact mul_left_cancel₀ (by exact_mod_cast hqresPos.ne') h1
                  refine ⟨fun j => mem_image.mpr ⟨uv.2 j, huv.1.1.1.2 j, rfl⟩, ?_, ?_⟩
                  · dsimp only [S1v]; linarith
                  · dsimp only [S2v]; linarith
                · intro a ha b hb hEq
                  simp only [Finset.mem_coe, Coll, SB, mem_filter, mem_product,
                    Fintype.mem_piFinset] at ha hb
                  apply Prod.ext (ha.1.2.trans hb.1.2.symm)
                  ext j
                  have h1 := congrFun hEq j
                  have hja := (hidx (a.2 j) (ha.1.1.1.2 j)).2
                  have hjb := (hidx (b.2 j) (hb.1.1.1.2 j)).2
                  dsimp only [idx] at h1
                  have hnat : (a.2 j - r₀) / d = (b.2 j - r₀) / d := by exact_mod_cast h1
                  rw [hja, hjb, hnat]
              by_cases hFemp : Fib = ∅
              · rw [hFemp, card_empty] at hinj
                exact hinj.trans (Nat.zero_le _)
              · obtain ⟨w, hw⟩ := Finset.nonempty_iff_ne_empty.mpr hFemp
                refine hinj.trans (triple_fixed_lin_sq_card_le A S1v S2v T fun M hM1 h2M => ?_)
                have hw' := mem_filter.mp hw
                have hwL : ∀ j : Fin 3, 0 ≤ w j ∧ w j ≤ (L : ℤ) := by
                  intro j
                  obtain ⟨n, hnB, hnEq⟩ := mem_image.mp (Fintype.mem_piFinset.mp hw'.1 j)
                  have hlt := (hidx n hnB).1
                  rw [← hnEq]
                  exact ⟨Nat.cast_nonneg _, by exact_mod_cast (by omega : (n - r₀) / d ≤ L)⟩
                have hid : 2 * (M : ℤ) = (w 0 - w 1) ^ 2 + (w 1 - w 2) ^ 2 + (w 2 - w 0) ^ 2 := by
                  rw [h2M, ← hw'.2.1, ← hw'.2.2]
                  simp only [Fin.sum_univ_three]; ring
                have h01 : (w 0 - w 1) ^ 2 ≤ (L : ℤ) ^ 2 := by have := hwL 0; have := hwL 1; nlinarith
                have h12 : (w 1 - w 2) ^ 2 ≤ (L : ℤ) ^ 2 := by have := hwL 1; have := hwL 2; nlinarith
                have h20 : (w 2 - w 0) ^ 2 ≤ (L : ℤ) ^ 2 := by have := hwL 2; have := hwL 0; nlinarith
                have hMle : M ≤ 3 * L ^ 2 := by
                  have : (M : ℤ) ≤ 3 * (L : ℤ) ^ 2 := by linarith
                  exact_mod_cast this
                exact hT M hM1 hMle
          _ = (Icc (-(K : ℤ)) (K : ℤ)).card * max 1 (6 * T) := by rw [Finset.sum_const, smul_eq_mul]
          _ = (2 * K + 1) * max 1 (6 * T) := by
              rw [Int.card_Icc]
              have : ((K : ℤ) + 1 - -(K : ℤ)).toNat = 2 * K + 1 := by omega
              rw [this]
    _ = SB.card * ((2 * K + 1) * max 1 (6 * T)) := by rw [Finset.sum_const, smul_eq_mul]
    _ = (2 * K + 1) * max 1 (6 * T) * B.card ^ 3 := by rw [hSB]; ring

/-! ## Section 4: Dual-Regime Cancellation Theorems (Eliminating `q_res` Identically) -/

/-- **Dual-Regime Cancellation Theorem (High Regime, `q ≥ X^(1/3)`)**:
combining Engine A (`F ≤ CA * N^(1/2) * qres^(1/4) / d^(1/2)`, best at resonant small `qres`)
with Engine B (`F ≤ CB * (N^(1/3) + N^(2/3) / (d^(1/3) * qres^(1/3)))`, best at non-resonant
large `qres`) cancels `qres` IDENTICALLY via weights `(4/7, 3/7)`:
`F ≤ max (2 * CB * N^(1/3)) (2 * CA^(4/7) * CB^(3/7) * N^(4/7) / d^(3/7))`.
At `d = N^(4/7)`, this gives `N^(16/49) < N^(1/3) ≪ N^(3/7)` uniformly for ALL residues `r₀`. -/
theorem dualRegime_shiftedAP_fiber_bound_high {F N d qres CA CB : ℝ}
    (hF : 0 ≤ F) (hN : 0 < N) (hd : 0 < d) (hq : 0 < qres) (hCA : 0 < CA) (hCB : 0 < CB)
    (hA : F ≤ CA * N ^ (1 / 2 : ℝ) * qres ^ (1 / 4 : ℝ) / d ^ (1 / 2 : ℝ))
    (hB : F ≤ CB * (N ^ (1 / 3 : ℝ) + N ^ (2 / 3 : ℝ) / (d ^ (1 / 3 : ℝ) * qres ^ (1 / 3 : ℝ)))) :
    F ≤ max (2 * CB * N ^ (1 / 3 : ℝ))
      (2 * CA ^ (4 / 7 : ℝ) * CB ^ (3 / 7 : ℝ) * N ^ (4 / 7 : ℝ) / d ^ (3 / 7 : ℝ)) := by
  by_cases hsmall : N ^ (2 / 3 : ℝ) / (d ^ (1 / 3 : ℝ) * qres ^ (1 / 3 : ℝ)) ≤ N ^ (1 / 3 : ℝ)
  · refine (hB.trans ?_).trans (le_max_left _ _)
    nlinarith
  · push Not at hsmall
    have hB2 : F ≤ (2 * CB) * N ^ (2 / 3 : ℝ) / (d ^ (1 / 3 : ℝ) * qres ^ (1 / 3 : ℝ)) := by
      have h1 : N ^ (1 / 3 : ℝ) + N ^ (2 / 3 : ℝ) / (d ^ (1 / 3 : ℝ) * qres ^ (1 / 3 : ℝ)) ≤
          2 * (N ^ (2 / 3 : ℝ) / (d ^ (1 / 3 : ℝ) * qres ^ (1 / 3 : ℝ))) := by linarith
      have hmul := hB.trans (mul_le_mul_of_nonneg_left h1 hCB.le)
      exact hmul.trans_eq (by ring)
    have h1 := Real.rpow_le_rpow hF hA (by norm_num : (0 : ℝ) ≤ 4 / 7)
    have h2 := Real.rpow_le_rpow hF hB2 (by norm_num : (0 : ℝ) ≤ 3 / 7)
    have hprod := mul_le_mul h1 h2 (Real.rpow_nonneg hF _) (by positivity)
    have hL : F ^ (4 / 7 : ℝ) * F ^ (3 / 7 : ℝ) = F := by
      by_cases hF0 : F = 0
      · subst hF0
        rw [Real.zero_rpow (by norm_num), zero_mul]
      · have hFp : 0 < F := lt_of_le_of_ne hF (Ne.symm hF0)
        rw [← Real.rpow_add hFp]
        norm_num
    rw [hL] at hprod
    have hR :
        (CA * N ^ (1 / 2 : ℝ) * qres ^ (1 / 4 : ℝ) / d ^ (1 / 2 : ℝ)) ^ (4 / 7 : ℝ) *
        (2 * CB * N ^ (2 / 3 : ℝ) / (d ^ (1 / 3 : ℝ) * qres ^ (1 / 3 : ℝ))) ^ (3 / 7 : ℝ) ≤
        2 * CA ^ (4 / 7 : ℝ) * CB ^ (3 / 7 : ℝ) * N ^ (4 / 7 : ℝ) / d ^ (3 / 7 : ℝ) := by
      rw [Real.div_rpow (by positivity) (by positivity),
        Real.div_rpow (by positivity) (by positivity),
        Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow hCA.le (by positivity),
        Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hCB.le,
        Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_mul hN.le, ← Real.rpow_mul hq.le, ← Real.rpow_mul hd.le,
        ← Real.rpow_mul hN.le, ← Real.rpow_mul hd.le, ← Real.rpow_mul hq.le]
      norm_num
      have hqne : qres ^ (1 / 7 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hq _).ne'
      have hNsum : N ^ (2 / 7 : ℝ) * N ^ (2 / 7 : ℝ) = N ^ (4 / 7 : ℝ) := by
        rw [← Real.rpow_add hN]; norm_num
      have hdsum : d ^ (2 / 7 : ℝ) * d ^ (1 / 7 : ℝ) = d ^ (3 / 7 : ℝ) := by
        rw [← Real.rpow_add hd]; norm_num
      have h2le : (2 : ℝ) ^ (3 / 7 : ℝ) ≤ 2 := by
        have := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (3 / 7 : ℝ) ≤ 1)
        simpa using this
      have hsimp :
          CA ^ (4 / 7 : ℝ) * N ^ (2 / 7 : ℝ) * qres ^ (1 / 7 : ℝ) / d ^ (2 / 7 : ℝ) *
            ((2 : ℝ) ^ (3 / 7 : ℝ) * CB ^ (3 / 7 : ℝ) * N ^ (2 / 7 : ℝ) /
              (d ^ (1 / 7 : ℝ) * qres ^ (1 / 7 : ℝ))) =
          (2 : ℝ) ^ (3 / 7 : ℝ) *
            (CA ^ (4 / 7 : ℝ) * CB ^ (3 / 7 : ℝ) * N ^ (4 / 7 : ℝ) / d ^ (3 / 7 : ℝ)) := by
        rw [div_mul_div_comm]
        have hnum : CA ^ (4 / 7 : ℝ) * N ^ (2 / 7 : ℝ) * qres ^ (1 / 7 : ℝ) *
            ((2 : ℝ) ^ (3 / 7 : ℝ) * CB ^ (3 / 7 : ℝ) * N ^ (2 / 7 : ℝ)) =
            ((2 : ℝ) ^ (3 / 7 : ℝ) * CA ^ (4 / 7 : ℝ) * CB ^ (3 / 7 : ℝ) * N ^ (4 / 7 : ℝ)) *
              qres ^ (1 / 7 : ℝ) := by
          rw [← hNsum]; ring
        have hden : d ^ (2 / 7 : ℝ) * (d ^ (1 / 7 : ℝ) * qres ^ (1 / 7 : ℝ)) =
            d ^ (3 / 7 : ℝ) * qres ^ (1 / 7 : ℝ) := by
          rw [← mul_assoc, hdsum]
        rw [hnum, hden, mul_div_mul_right _ _ hqne]
        ring
      rw [hsimp]
      have hnn : 0 ≤ CA ^ (4 / 7 : ℝ) * CB ^ (3 / 7 : ℝ) * N ^ (4 / 7 : ℝ) / d ^ (3 / 7 : ℝ) := by
        positivity
      have hmul := mul_le_mul_of_nonneg_right h2le hnn
      exact hmul.trans_eq (by ring)
    exact (hprod.trans hR).trans (le_max_right _ _)

/-- **Dual-Regime Cancellation Theorem (Mid Regime, `X^(1/8) ≤ q ≤ X^(1/3)`)**:
combining mid-regime Engine A (`F ≤ CA * N^(3/5) * qres^(2/5) / d^(4/5)`) with Engine B
(`F ≤ CB * (N^(1/3) + N^(2/3) / (d^(1/3) * qres^(1/3)))`) via weights `(5/11, 6/11)` cancels
`qres` IDENTICALLY:
`F ≤ max (2 * CB * N^(1/3)) (2 * CA^(5/11) * CB^(6/11) * N^(7/11) / d^(6/11))`.
Strictly beats `N^(3/7)` for ALL moduli `d > N^(8/21)` (`≈ N^(0.381)`) and ALL residues `r₀`! -/
theorem dualRegime_shiftedAP_fiber_bound_mid {F N d qres CA CB : ℝ}
    (hF : 0 ≤ F) (hN : 0 < N) (hd : 0 < d) (hq : 0 < qres) (hCA : 0 < CA) (hCB : 0 < CB)
    (hA : F ≤ CA * N ^ (3 / 5 : ℝ) * qres ^ (2 / 5 : ℝ) / d ^ (4 / 5 : ℝ))
    (hB : F ≤ CB * (N ^ (1 / 3 : ℝ) + N ^ (2 / 3 : ℝ) / (d ^ (1 / 3 : ℝ) * qres ^ (1 / 3 : ℝ)))) :
    F ≤ max (2 * CB * N ^ (1 / 3 : ℝ))
      (2 * CA ^ (5 / 11 : ℝ) * CB ^ (6 / 11 : ℝ) * N ^ (7 / 11 : ℝ) / d ^ (6 / 11 : ℝ)) := by
  by_cases hsmall : N ^ (2 / 3 : ℝ) / (d ^ (1 / 3 : ℝ) * qres ^ (1 / 3 : ℝ)) ≤ N ^ (1 / 3 : ℝ)
  · refine (hB.trans ?_).trans (le_max_left _ _)
    nlinarith
  · push Not at hsmall
    have hB2 : F ≤ (2 * CB) * N ^ (2 / 3 : ℝ) / (d ^ (1 / 3 : ℝ) * qres ^ (1 / 3 : ℝ)) := by
      have h1 : N ^ (1 / 3 : ℝ) + N ^ (2 / 3 : ℝ) / (d ^ (1 / 3 : ℝ) * qres ^ (1 / 3 : ℝ)) ≤
          2 * (N ^ (2 / 3 : ℝ) / (d ^ (1 / 3 : ℝ) * qres ^ (1 / 3 : ℝ))) := by linarith
      have hmul := hB.trans (mul_le_mul_of_nonneg_left h1 hCB.le)
      exact hmul.trans_eq (by ring)
    have h1 := Real.rpow_le_rpow hF hA (by norm_num : (0 : ℝ) ≤ 5 / 11)
    have h2 := Real.rpow_le_rpow hF hB2 (by norm_num : (0 : ℝ) ≤ 6 / 11)
    have hprod := mul_le_mul h1 h2 (Real.rpow_nonneg hF _) (by positivity)
    have hL : F ^ (5 / 11 : ℝ) * F ^ (6 / 11 : ℝ) = F := by
      by_cases hF0 : F = 0
      · subst hF0
        rw [Real.zero_rpow (by norm_num), zero_mul]
      · have hFp : 0 < F := lt_of_le_of_ne hF (Ne.symm hF0)
        rw [← Real.rpow_add hFp]
        norm_num
    rw [hL] at hprod
    have hR :
        (CA * N ^ (3 / 5 : ℝ) * qres ^ (2 / 5 : ℝ) / d ^ (4 / 5 : ℝ)) ^ (5 / 11 : ℝ) *
        (2 * CB * N ^ (2 / 3 : ℝ) / (d ^ (1 / 3 : ℝ) * qres ^ (1 / 3 : ℝ))) ^ (6 / 11 : ℝ) ≤
        2 * CA ^ (5 / 11 : ℝ) * CB ^ (6 / 11 : ℝ) * N ^ (7 / 11 : ℝ) / d ^ (6 / 11 : ℝ) := by
      rw [Real.div_rpow (by positivity) (by positivity),
        Real.div_rpow (by positivity) (by positivity),
        Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow hCA.le (by positivity),
        Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hCB.le,
        Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_mul hN.le, ← Real.rpow_mul hq.le, ← Real.rpow_mul hd.le,
        ← Real.rpow_mul hN.le, ← Real.rpow_mul hd.le, ← Real.rpow_mul hq.le]
      norm_num
      have hqne : qres ^ (2 / 11 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hq _).ne'
      have hNsum : N ^ (3 / 11 : ℝ) * N ^ (4 / 11 : ℝ) = N ^ (7 / 11 : ℝ) := by
        rw [← Real.rpow_add hN]; norm_num
      have hdsum : d ^ (4 / 11 : ℝ) * d ^ (2 / 11 : ℝ) = d ^ (6 / 11 : ℝ) := by
        rw [← Real.rpow_add hd]; norm_num
      have h2le : (2 : ℝ) ^ (6 / 11 : ℝ) ≤ 2 := by
        have := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (6 / 11 : ℝ) ≤ 1)
        simpa using this
      have hsimp :
          CA ^ (5 / 11 : ℝ) * N ^ (3 / 11 : ℝ) * qres ^ (2 / 11 : ℝ) / d ^ (4 / 11 : ℝ) *
            ((2 : ℝ) ^ (6 / 11 : ℝ) * CB ^ (6 / 11 : ℝ) * N ^ (4 / 11 : ℝ) /
              (d ^ (2 / 11 : ℝ) * qres ^ (2 / 11 : ℝ))) =
          (2 : ℝ) ^ (6 / 11 : ℝ) *
            (CA ^ (5 / 11 : ℝ) * CB ^ (6 / 11 : ℝ) * N ^ (7 / 11 : ℝ) / d ^ (6 / 11 : ℝ)) := by
        rw [div_mul_div_comm]
        have hnum : CA ^ (5 / 11 : ℝ) * N ^ (3 / 11 : ℝ) * qres ^ (2 / 11 : ℝ) *
            ((2 : ℝ) ^ (6 / 11 : ℝ) * CB ^ (6 / 11 : ℝ) * N ^ (4 / 11 : ℝ)) =
            ((2 : ℝ) ^ (6 / 11 : ℝ) * CA ^ (5 / 11 : ℝ) * CB ^ (6 / 11 : ℝ) * N ^ (7 / 11 : ℝ)) *
              qres ^ (2 / 11 : ℝ) := by
          rw [← hNsum]; ring
        have hden : d ^ (4 / 11 : ℝ) * (d ^ (2 / 11 : ℝ) * qres ^ (2 / 11 : ℝ)) =
            d ^ (6 / 11 : ℝ) * qres ^ (2 / 11 : ℝ) := by
          rw [← mul_assoc, hdsum]
        rw [hnum, hden, mul_div_mul_right _ _ hqne]
        ring
      rw [hsimp]
      have hnn : 0 ≤ CA ^ (5 / 11 : ℝ) * CB ^ (6 / 11 : ℝ) * N ^ (7 / 11 : ℝ) / d ^ (6 / 11 : ℝ) := by
        positivity
      have hmul := mul_le_mul_of_nonneg_right h2le hnn
      exact hmul.trans_eq (by ring)
    exact (hprod.trans hR).trans (le_max_right _ _)

end GoldbachCircleToolkit

end PolynomialEnergyKitSection
