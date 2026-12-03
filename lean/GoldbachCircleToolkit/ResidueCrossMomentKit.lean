/-
Copyright (c) 2026 Tsuihanxx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Arbitrary-order weighted representation cross moments and exact accounting
for additional pairs introduced by folding a finite integer support modulo m.
-/
import Mathlib

open scoped BigOperators

namespace GoldbachCircleToolkit.HigherResidueMoments

def support (A B : Finset ℤ) : Finset ℤ :=
  (A.product B).image (fun p => p.1 + p.2)

def representation {R : Type*} [CommSemiring R] (A B : Finset ℤ)
    (f g : ℤ → R) (n : ℤ) : R :=
  ∑ p ∈ (A.product B).filter (fun p => p.1 + p.2 = n), f p.1 * g p.2

def delta {k : ℕ} (x : Fin (k+1) → ℤ) : Fin k → ℤ :=
  fun i => x i.succ - x 0

def differenceSupport {k : ℕ} (A : Fin (k+1) → Finset ℤ) : Finset (Fin k → ℤ) :=
  (Fintype.piFinset A).image delta

noncomputable def correlation {R : Type*} [CommSemiring R] {k m : ℕ} [NeZero m]
    (A : Fin (k+1) → Finset ℤ) (f : Fin (k+1) → ℤ → R)
    (d : Fin k → ℤ) (a : ZMod m) : R :=
  ∑ x ∈ (Fintype.piFinset A).filter (fun x => delta x = d ∧ (x 0 : ZMod m) = a),
    ∏ i : Fin (k+1), f i (x i)

private theorem mem_product_aux {α β : Type*} {s : Finset α} {t : Finset β} {p : α × β} :
    p ∈ s.product t ↔ p.1 ∈ s ∧ p.2 ∈ t :=
  Finset.mem_product

private theorem sum_product_weights {α β R : Type*} [CommSemiring R]
    (s : Finset α) (t : Finset β) (u : α → R) (v : β → R) :
    (∑ x ∈ s, u x) * (∑ y ∈ t, v y) =
      ∑ z ∈ s.product t, u z.1 * v z.2 := by
  calc
    (∑ x ∈ s, u x) * (∑ y ∈ t, v y) = ∑ x ∈ s, ∑ y ∈ t, u x * v y := by
      rw [Finset.sum_mul]
      simp only [Finset.mul_sum]
    _ = _ := (Finset.sum_product s t (fun p : α × β => u p.1 * v p.2)).symm

private theorem sum_reindex {α β R : Type*} [AddCommMonoid R]
    (s : Finset α) (t : Finset β) (e : α → β) (j : β → α)
    (u : α → R) (v : β → R)
    (he : ∀ x ∈ s, e x ∈ t) (hj : ∀ y ∈ t, j y ∈ s)
    (hleft : ∀ x ∈ s, j (e x) = x) (hright : ∀ y ∈ t, e (j y) = y)
    (hw : ∀ x ∈ s, u x = v (e x)) :
    (∑ x ∈ s, u x) = ∑ y ∈ t, v y := by
  classical
  refine Finset.sum_bij (fun x _ => e x) he ?_ ?_ hw
  · intro x hx y hy hxy
    calc
      x = j (e x) := (hleft x hx).symm
      _ = j (e y) := congrArg j hxy
      _ = y := hleft y hy
  · intro y hy
    exact ⟨j y, hj y hy, hright y hy⟩

-- Expand a product of sums as a sum over tuples of coordinate choices.
private theorem prod_sum_tuples {α R : Type*} [CommSemiring R] :
    ∀ (r : ℕ) (S : Fin r → Finset α) (w : Fin r → α → R),
      (∏ i : Fin r, ∑ x ∈ S i, w i x) =
        ∑ p ∈ Fintype.piFinset S, ∏ i : Fin r, w i (p i) := by
  intro r S w
  exact Finset.prod_univ_sum S w

private theorem sum_over_fibers {α β R : Type*} [DecidableEq β] [AddCommMonoid R]
    (s : Finset α) (t : Finset β) (q : α → β) (w : α → R)
    (h : ∀ x ∈ s, q x ∈ t) :
    (∑ b ∈ t, ∑ x ∈ s.filter (fun x => q x = b), w x) =
      ∑ x ∈ s, w x := by
  exact Finset.sum_fiberwise_of_maps_to h w

private theorem all_sums_iff {k : ℕ} (x y : Fin (k + 1) → ℤ) :
    (∀ i : Fin (k + 1), x i + y i = x 0 + y 0) ↔
      delta y = (fun i => -delta x i) := by
  constructor
  · intro h
    funext i
    have hi := h i.succ
    change y i.succ - y 0 = -(x i.succ - x 0)
    omega
  · intro h
    refine Fin.cases (motive := fun i => x i + y i = x 0 + y 0) rfl ?_
    intro i
    have hi := congrFun h i
    change y i.succ - y 0 = -(x i.succ - x 0) at hi
    omega

theorem cross_moment {R : Type*} [CommSemiring R] {k m : ℕ} [NeZero m]
    (A B : Fin (k+1) → Finset ℤ) (f g : Fin (k+1) → ℤ → R) (a : ZMod m) :
    (∑ n ∈ (support (A 0) (B 0)).filter (fun (n : ℤ) => (n : ZMod m) = a),
      ∏ i : Fin (k+1), representation (A i) (B i) (f i) (g i) n) =
    ∑ d ∈ differenceSupport A, ∑ c : ZMod m,
      correlation A f d c * correlation B g (fun i => -d i) (a - c) := by
  let X := Fin (k + 1) → ℤ
  let anchor : X × X → ℤ := fun z => z.1 0 + z.2 0
  let weight : X × X → R := fun z =>
    (∏ i : Fin (k + 1), f i (z.1 i)) * (∏ i : Fin (k + 1), g i (z.2 i))
  let T : Finset (X × X) := by
    classical
    exact ((Fintype.piFinset A).product (Fintype.piFinset B)).filter
      (fun z => (∀ i : Fin (k + 1), z.1 i + z.2 i = anchor z) ∧
        (anchor z : ZMod m) = a)

  -- Group the common sum by the anchored integer sum.
  let N := (support (A 0) (B 0)).filter (fun n : ℤ => (n : ZMod m) = a)
  have maps_anchor : ∀ z ∈ T, anchor z ∈ N := by
    intro z hz
    simp only [T, Finset.mem_filter, mem_product_aux, Fintype.mem_piFinset] at hz
    simp only [N, Finset.mem_filter]
    refine ⟨?_, hz.2.2⟩
    change anchor z ∈ ((A 0).product (B 0)).image (fun p => p.1 + p.2)
    exact Finset.mem_image.mpr
      ⟨(z.1 0, z.2 0), Finset.mem_product.mpr ⟨hz.1.1 0, hz.1.2 0⟩, rfl⟩
  have fiber_anchor (n : ℤ) (hn : n ∈ N) :
      (∏ i : Fin (k + 1), representation (A i) (B i) (f i) (g i) n) =
        ∑ z ∈ T.filter (fun z => anchor z = n), weight z := by
    have ha : (n : ZMod m) = a := by
      simp only [N, Finset.mem_filter] at hn
      exact hn.2
    let P (i : Fin (k + 1)) :=
      ((A i).product (B i)).filter (fun p => p.1 + p.2 = n)
    let unzipTuple : (Fin (k + 1) → ℤ × ℤ) → X × X :=
      fun p => (fun i => (p i).1, fun i => (p i).2)
    let zipTuple : X × X → (Fin (k + 1) → ℤ × ℤ) :=
      fun z i => (z.1 i, z.2 i)
    change (∏ i : Fin (k + 1), ∑ p ∈ P i, f i p.1 * g i p.2) = _
    rw [prod_sum_tuples (k + 1) P (fun i p => f i p.1 * g i p.2)]
    refine sum_reindex _ _ unzipTuple zipTuple _ _ ?_ ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Fintype.mem_piFinset, P, Finset.mem_filter, mem_product_aux] at hp
      simp only [T, Finset.mem_filter, mem_product_aux, Fintype.mem_piFinset]
      have h0 : anchor (unzipTuple p) = n := (hp 0).2
      refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, h0⟩
      · exact fun i => (hp i).1.1
      · exact fun i => (hp i).1.2
      · exact fun i => (hp i).2.trans h0.symm
      · exact (congrArg (fun b : ℤ => (b : ZMod m)) h0).trans ha
    · intro z hz
      simp only [T, Finset.mem_filter, mem_product_aux, Fintype.mem_piFinset] at hz
      rcases hz with ⟨⟨⟨hx, hy⟩, hs, _⟩, h0⟩
      simp only [Fintype.mem_piFinset, P, Finset.mem_filter, mem_product_aux]
      exact fun i => ⟨⟨hx i, hy i⟩, (hs i).trans h0⟩
    · intro p _
      funext i
      change ((p i).1, (p i).2) = p i
      cases (p i); rfl
    · intro z _
      cases z
      rfl
    · intro p _
      change (∏ i : Fin (k + 1), f i ((p i).1) * g i ((p i).2)) =
        (∏ i : Fin (k + 1), f i ((p i).1)) * (∏ i : Fin (k + 1), g i ((p i).2))
      simp only [Finset.prod_mul_distrib]
  have hfirst :
      (∑ n ∈ N, ∏ i : Fin (k + 1), representation (A i) (B i) (f i) (g i) n) =
        ∑ z ∈ T, weight z := by
    refine Eq.trans ?_ (sum_over_fibers T N anchor weight maps_anchor)
    exact Finset.sum_congr rfl fiber_anchor

  -- Group the same sum by the first tuple's differences and anchor residue.
  let residueKey : X × X → (Fin k → ℤ) × ZMod m :=
    fun z => (delta z.1, (z.1 0 : ZMod m))
  let D := (differenceSupport A).product (Finset.univ : Finset (ZMod m))
  have maps_key : ∀ z ∈ T, residueKey z ∈ D := by
    intro z hz
    simp only [T, Finset.mem_filter, mem_product_aux] at hz
    change residueKey z ∈ (differenceSupport A).product (Finset.univ : Finset (ZMod m))
    refine Finset.mem_product.mpr ⟨?_, Finset.mem_univ _⟩
    change delta z.1 ∈ (Fintype.piFinset A).image delta
    exact Finset.mem_image.mpr ⟨z.1, hz.1.1, rfl⟩
  have residue_iff (z : X × X) (c : ZMod m) (hc : (z.1 0 : ZMod m) = c) :
      (anchor z : ZMod m) = a ↔ (z.2 0 : ZMod m) = a - c := by
    change ((z.1 0 + z.2 0 : ℤ) : ZMod m) = a ↔ (z.2 0 : ZMod m) = a - c
    rw [Int.cast_add, hc, add_comm c (z.2 0 : ZMod m), eq_sub_iff_add_eq]
  let L (d : Fin k → ℤ) (c : ZMod m) :=
    (Fintype.piFinset A).filter (fun x => delta x = d ∧ (x 0 : ZMod m) = c)
  let M (d : Fin k → ℤ) (c : ZMod m) :=
    (Fintype.piFinset B).filter (fun y => delta y = d ∧ (y 0 : ZMod m) = c)
  have fiber_key (d : Fin k → ℤ) (c : ZMod m) :
      T.filter (fun z => residueKey z = (d, c)) =
        (L d c).product (M (fun i => -d i) (a - c)) := by
    apply Finset.ext
    intro z
    simp only [T, L, M, residueKey, Finset.mem_filter, mem_product_aux, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨⟨hx, hy⟩, hs, ha⟩, hd, hc⟩
      refine ⟨⟨hx, hd, hc⟩, ⟨hy, ?_, (residue_iff z c hc).mp ha⟩⟩
      rw [← hd]
      exact (all_sums_iff z.1 z.2).mp hs
    · rintro ⟨⟨hx, hd, hc⟩, ⟨hy, hd', hc'⟩⟩
      refine ⟨⟨⟨hx, hy⟩, ?_, (residue_iff z c hc).mpr hc'⟩, hd, hc⟩
      apply (all_sums_iff z.1 z.2).mpr
      rw [hd]
      exact hd'
  have hsecond :
      (∑ d ∈ differenceSupport A, ∑ c : ZMod m,
        correlation A f d c * correlation B g (fun i => -d i) (a - c)) =
        ∑ z ∈ T, weight z := by
    refine Eq.trans ?_ (sum_over_fibers T D residueKey weight maps_key)
    change _ = ∑ b ∈ (differenceSupport A).product (Finset.univ : Finset (ZMod m)),
      ∑ z ∈ T.filter (fun z => residueKey z = b), weight z
    rw [show (∑ b ∈ (differenceSupport A).product (Finset.univ : Finset (ZMod m)),
        ∑ z ∈ T.filter (fun z => residueKey z = b), weight z) =
        ∑ d ∈ differenceSupport A, ∑ c : ZMod m,
          ∑ z ∈ T.filter (fun z => residueKey z = (d, c)), weight z from
      Finset.sum_product (differenceSupport A) Finset.univ
        (fun b => ∑ z ∈ T.filter (fun z => residueKey z = b), weight z)]
    refine Finset.sum_congr rfl ?_
    intro d hd
    refine Finset.sum_congr rfl ?_
    intro c hc
    rw [fiber_key d c]
    exact sum_product_weights (L d c) (M (fun i => -d i) (a - c))
      (fun x => ∏ i : Fin (k + 1), f i (x i))
      (fun y => ∏ i : Fin (k + 1), g i (y i))
  exact hfirst.trans hsecond.symm

end GoldbachCircleToolkit.HigherResidueMoments

namespace GoldbachCircleToolkit.ResidueAliasing

def folded {R : Type*} [CommSemiring R] {m : ℕ} [NeZero m]
    (s : Finset ℤ) (f : ℤ → R) (a : ZMod m) : R :=
  ∑ n ∈ s.filter (fun (n : ℤ) => (n : ZMod m) = a), f n

def lags (s t : Finset ℤ) : Finset ℤ :=
  (s.product t).image (fun p => p.2 - p.1)

def lagCorrelation {R : Type*} [CommSemiring R]
    (s t : Finset ℤ) (f g : ℤ → R) (k : ℤ) : R :=
  ∑ p ∈ (s.product t).filter (fun p => p.2 - p.1 = k), f p.1 * g p.2

private theorem mem_int_product {s t : Finset ℤ} {p : ℤ × ℤ} :
    p ∈ s.product t ↔ p.1 ∈ s ∧ p.2 ∈ t := by
  exact Finset.mem_product

private theorem sum_fibers {α β M : Type*} [DecidableEq β] [AddCommMonoid M]
    (u : Finset α) (v : Finset β) (h : α → β) (w : α → M)
    (hv : ∀ x ∈ u, h x ∈ v) :
    (∑ y ∈ v, ∑ x ∈ u.filter (fun x => h x = y), w x) = ∑ x ∈ u, w x := by
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro x hx
  calc
    (∑ y ∈ v, if h x = y then w x else 0) =
        (if h x = h x then w x else 0) := by
      refine Finset.sum_eq_single (h x) ?_ ?_
      · intro y _ hy
        exact ite_eq_right (Ne.symm hy)
      · intro hy
        exact (hy (hv x hx)).elim
    _ = w x := ite_eq_left rfl

theorem folded_cross_moment_eq_lag_sum {R : Type*} [CommSemiring R]
    {m : ℕ} [NeZero m] (s t : Finset ℤ) (f g : ℤ → R) :
    (∑ a : ZMod m, folded s f a * folded t g a) =
    ∑ k ∈ (lags s t).filter (fun (k : ℤ) => (k : ZMod m) = 0),
      lagCorrelation s t f g k := by
  let Q : Finset (ℤ × ℤ) :=
    (s.product t).filter (fun p => (p.1 : ZMod m) = (p.2 : ZMod m))
  let W : ℤ × ℤ → R := fun p => f p.1 * g p.2
  let K : Finset ℤ := (lags s t).filter (fun k : ℤ => (k : ZMod m) = 0)
  have hcast (p : ℤ × ℤ) :
      ((p.2 - p.1 : ℤ) : ZMod m) = 0 ↔ (p.1 : ZMod m) = (p.2 : ZMod m) := by
    rw [Int.cast_sub, sub_eq_zero]
    exact ⟨fun h => h.symm, fun h => h.symm⟩
  have hres (a : ZMod m) :
      folded s f a * folded t g a =
        ∑ p ∈ Q.filter (fun p => (p.1 : ZMod m) = a), W p := by
    have hf :
        (s.filter (fun n : ℤ => (n : ZMod m) = a)).product
          (t.filter (fun n : ℤ => (n : ZMod m) = a)) =
        Q.filter (fun p => (p.1 : ZMod m) = a) := by
      apply Finset.ext
      intro p
      simp only [Q, Finset.mem_filter, mem_int_product]
      constructor
      · rintro ⟨⟨hs, ha⟩, ⟨ht, hb⟩⟩
        exact ⟨⟨⟨hs, ht⟩, ha.trans hb.symm⟩, ha⟩
      · rintro ⟨⟨⟨hs, ht⟩, hab⟩, ha⟩
        exact ⟨⟨hs, ha⟩, ⟨ht, hab.symm.trans ha⟩⟩
    rw [← hf]
    unfold folded
    rw [Finset.sum_mul]
    simp only [Finset.mul_sum]
    symm
    exact Finset.sum_product ..
  have hmaps : ∀ p ∈ Q, p.2 - p.1 ∈ K := by
    intro p hp
    simp only [Q, Finset.mem_filter] at hp
    simp only [K, Finset.mem_filter, lags, Finset.mem_image]
    exact ⟨⟨p, hp.1, rfl⟩, (hcast p).mpr hp.2⟩
  have hlag (k : ℤ) (hk : k ∈ K) :
      Q.filter (fun p => p.2 - p.1 = k) =
        (s.product t).filter (fun p => p.2 - p.1 = k) := by
    simp only [K, Finset.mem_filter] at hk
    apply Finset.ext
    intro p
    simp only [Q, Finset.mem_filter]
    constructor
    · rintro ⟨⟨hp, _⟩, hd⟩
      exact ⟨hp, hd⟩
    · rintro ⟨hp, hd⟩
      have h0 : ((p.2 - p.1 : ℤ) : ZMod m) = 0 := by
        rw [hd]
        exact hk.2
      exact ⟨⟨hp, (hcast p).mp h0⟩, hd⟩
  calc
    (∑ a : ZMod m, folded s f a * folded t g a) =
        ∑ a : ZMod m, ∑ p ∈ Q.filter (fun p => (p.1 : ZMod m) = a), W p :=
      Finset.sum_congr rfl (fun a _ => hres a)
    _ = ∑ p ∈ Q, W p :=
      sum_fibers Q Finset.univ (fun p => (p.1 : ZMod m)) W
        (fun _ _ => Finset.mem_univ _)
    _ = ∑ k ∈ K, ∑ p ∈ Q.filter (fun p => p.2 - p.1 = k), W p :=
      (sum_fibers Q K (fun p => p.2 - p.1) W hmaps).symm
    _ = ∑ k ∈ K, lagCorrelation s t f g k := by
      refine Finset.sum_congr rfl ?_
      intro k hk
      exact congrArg (fun u : Finset (ℤ × ℤ) => ∑ p ∈ u, W p) (hlag k hk)

theorem lagCorrelation_zero {R : Type*} [CommSemiring R]
    (s t : Finset ℤ) (f g : ℤ → R) :
    lagCorrelation s t f g 0 = ∑ n ∈ s ∩ t, f n * g n := by
  let e : ℤ ↪ (ℤ × ℤ) :=
    ⟨fun n => (n, n), by
      intro a b h
      exact congrArg Prod.fst h⟩
  have hdiag :
      (s.product t).filter (fun p => p.2 - p.1 = 0) = (s ∩ t).map e := by
    apply Finset.ext
    intro p
    simp only [Finset.mem_filter, mem_int_product, Finset.mem_map, Finset.mem_inter,
      sub_eq_zero]
    constructor
    · rintro ⟨⟨hs, ht⟩, he⟩
      refine ⟨p.1, ⟨hs, ?_⟩, ?_⟩
      · simpa only [he] using ht
      · change (p.1, p.1) = p
        exact Prod.ext rfl he.symm
    · rintro ⟨n, ⟨hs, ht⟩, hp⟩
      change (n, n) = p at hp
      subst p
      exact ⟨⟨hs, ht⟩, rfl⟩
  unfold lagCorrelation
  rw [hdiag, Finset.sum_map]; rfl

theorem folded_cross_moment_eq_diagonal_add_alias {R : Type*} [CommSemiring R]
    {m : ℕ} [NeZero m] (s t : Finset ℤ) (f g : ℤ → R) :
    (∑ a : ZMod m, folded s f a * folded t g a) =
      (∑ n ∈ s ∩ t, f n * g n) +
      ∑ k ∈ (lags s t).filter (fun (k : ℤ) => (k : ZMod m) = 0 ∧ k ≠ 0),
        lagCorrelation s t f g k := by
  rw [folded_cross_moment_eq_lag_sum (m := m) s t f g, ← lagCorrelation_zero s t f g]
  let K : Finset ℤ := (lags s t).filter (fun k : ℤ => (k : ZMod m) = 0)
  let A : Finset ℤ := (lags s t).filter (fun k : ℤ => (k : ZMod m) = 0 ∧ k ≠ 0)
  let C : ℤ → R := lagCorrelation s t f g
  change (∑ k ∈ K, C k) = C 0 + ∑ k ∈ A, C k
  have hA : K.erase 0 = A := by
    apply Finset.ext
    intro k
    simp only [Finset.mem_erase, K, A, Finset.mem_filter]
    constructor
    · rintro ⟨hk0, hk, hc⟩
      exact ⟨hk, hc, hk0⟩
    · rintro ⟨hk, hc, hk0⟩
      exact ⟨hk0, hk, hc⟩
  by_cases h0 : (0 : ℤ) ∈ K
  · calc
      (∑ k ∈ K, C k) = (∑ k ∈ K.erase 0, C k) + C 0 := by
        symm
        exact Finset.sum_erase_add K C h0
      _ = C 0 + ∑ k ∈ A, C k := by rw [hA, add_comm]
  · have he : K.erase 0 = K := by
      apply Finset.ext
      intro k
      simp only [Finset.mem_erase]
      constructor
      · exact fun h => h.2
      · intro hk
        refine ⟨?_, hk⟩
        intro h
        subst k
        exact h0 hk
    have hE : (s.product t).filter (fun p => p.2 - p.1 = 0) = ∅ := by
      apply Finset.ext
      intro p
      constructor
      · intro hp
        rcases Finset.mem_filter.mp hp with ⟨hp', hd⟩
        have hl : (0 : ℤ) ∈ lags s t := by
          unfold lags
          exact Finset.mem_image.mpr ⟨p, hp', hd⟩
        have hz : (0 : ℤ) ∈ K := by simp [K, hl]
        exact (h0 hz).elim
      · intro hp
        simp at hp
    have hz : C 0 = 0 := by
      simp only [C, lagCorrelation, hE, Finset.sum_empty]
    rw [← hA, he, hz, zero_add]

/-- No two distinct cross-support points can fold together if their distance is smaller than
the modulus. Hence the modular and integer cross moments agree exactly. -/
theorem folded_cross_moment_eq_diagonal_of_short_support {R : Type*} [CommSemiring R]
    {m : ℕ} [NeZero m] (s t : Finset ℤ) (f g : ℤ → R)
    (short : ∀ i ∈ s, ∀ j ∈ t, (j - i).natAbs < m) :
    (∑ a : ZMod m, folded s f a * folded t g a) = ∑ n ∈ s ∩ t, f n * g n := by
  rw [folded_cross_moment_eq_diagonal_add_alias]
  have noAlias :
      (lags s t).filter (fun (k : ℤ) => (k : ZMod m) = 0 ∧ k ≠ 0) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro k hk
    rcases Finset.mem_filter.mp hk with ⟨hklag, hmod, hne⟩
    rcases Finset.mem_image.mp hklag with ⟨⟨i, j⟩, hij, hdiff⟩
    have ⟨hi, hj⟩ := Finset.mem_product.mp hij
    have hsmall : k.natAbs < m := hdiff ▸ short i hi j hj
    have hdiv : m ∣ k.natAbs := by
      simpa only [Int.natAbs_natCast] using
        Int.natAbs_dvd_natAbs.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd k m).mp hmod)
    exact (Nat.not_le_of_lt hsmall) (Nat.le_of_dvd (Int.natAbs_pos.mpr hne) hdiv)
  rw [noAlias, Finset.sum_empty, add_zero]

end GoldbachCircleToolkit.ResidueAliasing
