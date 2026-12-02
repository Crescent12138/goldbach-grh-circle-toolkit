/-
Copyright (c) 2026 Tsuihanxx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

An exact second moment of ordered sum representations on one residue class.
The theorem `residue_second_moment` counts equal-sum quadruples by their signed
pair differences and their first-coordinate residue. Independent contribution.
-/
import Mathlib

open scoped BigOperators

namespace GoldbachCircleToolkit.ResidueGoldbachMoment

private theorem memProduct {α β : Type*} {s : Finset α} {t : Finset β} {p : α × β} :
    p ∈ s.product t ↔ p.1 ∈ s ∧ p.2 ∈ t :=
  Finset.mem_product

private theorem cardProduct {α β : Type*} (s : Finset α) (t : Finset β) :
    (s.product t).card = s.card * t.card :=
  Finset.card_product s t

def sumSupport (A B : Finset ℤ) : Finset ℤ :=
  (A.product B).image (fun p => p.1 + p.2)

def differenceSupport (A : Finset ℤ) : Finset ℤ :=
  (A.product A).image (fun p => p.1 - p.2)

private def sumFiber (A B : Finset ℤ) (n : ℤ) : Finset (ℤ × ℤ) :=
  (A.product B).filter (fun p => p.1 + p.2 = n)

def representationCount (A B : Finset ℤ) (n : ℤ) : ℕ :=
  (sumFiber A B n).card

private noncomputable def diffFiber {m : ℕ} [NeZero m]
    (A : Finset ℤ) (d : ℤ) (c : ZMod m) : Finset (ℤ × ℤ) :=
  (A.product A).filter (fun p => p.1 - p.2 = d ∧ (p.1 : ZMod m) = c)

noncomputable def differenceCount {m : ℕ} [NeZero m]
    (A : Finset ℤ) (d : ℤ) (c : ZMod m) : ℕ :=
  (diffFiber (m := m) A d c).card

private abbrev Quad := (ℤ × ℤ) × (ℤ × ℤ)

private def switchQ (q : Quad) : Quad :=
  ((q.1.1, q.2.1), (q.1.2, q.2.2))

private def switchEquiv : Quad ≃ Quad where
  toFun := switchQ
  invFun := switchQ
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

private theorem card_of_switch (s t : Finset Quad)
    (h : ∀ q : Quad, q ∈ s ↔ switchQ q ∈ t) : s.card = t.card := by
  have he : s.map switchEquiv.toEmbedding = t := by
    ext q
    constructor
    · intro hq
      obtain ⟨p, hp, rfl⟩ := Finset.mem_map.mp hq
      exact (h p).1 hp
    · intro hq
      exact Finset.mem_map.mpr ⟨switchQ q, (h (switchQ q)).2 hq, rfl⟩
  rw [← he, Finset.card_map]

theorem residue_second_moment {m : ℕ} [NeZero m]
    (A B : Finset ℤ) (a : ZMod m) :
    (∑ n ∈ (sumSupport A B).filter (fun (n : ℤ) => (n : ZMod m) = a),
      (representationCount A B n) ^ 2) =
    ∑ d ∈ differenceSupport A, ∑ c : ZMod m,
      differenceCount (m := m) A d c * differenceCount (m := m) B (-d) (a - c) := by
  classical
  let P := A.product B
  let W : Finset Quad := (P.product P).filter (fun q =>
    q.1.1 + q.1.2 = q.2.1 + q.2.2 ∧
      ((q.1.1 + q.1.2 : ℤ) : ZMod m) = a)
  let S : Finset ℤ := (sumSupport A B).filter (fun (n : ℤ) => (n : ZMod m) = a)
  let T : Finset (ℤ × ZMod m) := (differenceSupport A).product Finset.univ
  let k : Quad → ℤ := fun q => q.1.1 + q.1.2
  let key : Quad → ℤ × ZMod m := fun q => (q.1.1 - q.2.1, (q.1.1 : ZMod m))

  have memW (x y u v : ℤ) :
      ((x, y), (u, v)) ∈ W ↔
        ((x ∈ A ∧ y ∈ B) ∧ (u ∈ A ∧ v ∈ B)) ∧
          x + y = u + v ∧ ((x + y : ℤ) : ZMod m) = a := by
    simp only [W, P, Finset.mem_filter, memProduct]

  have hk : (W : Set Quad).MapsTo k S := by
    intro q hq
    rcases q with ⟨⟨x, y⟩, ⟨u, v⟩⟩
    rcases (memW x y u v).1 hq with ⟨⟨⟨hx, hy⟩, _⟩, _, ha⟩
    change x + y ∈ (sumSupport A B).filter (fun (n : ℤ) => (n : ZMod m) = a)
    refine Finset.mem_filter.mpr ⟨?_, ha⟩
    unfold sumSupport
    exact Finset.mem_image.mpr ⟨(x, y), Finset.mem_product.mpr ⟨hx, hy⟩, rfl⟩

  have hkey : (W : Set Quad).MapsTo key T := by
    intro q hq
    rcases q with ⟨⟨x, y⟩, ⟨u, v⟩⟩
    rcases (memW x y u v).1 hq with ⟨⟨⟨hx, _⟩, ⟨hu, _⟩⟩, _, _⟩
    change (x - u, (x : ZMod m)) ∈ (differenceSupport A).product Finset.univ
    refine Finset.mem_product.mpr ⟨?_, Finset.mem_univ _⟩
    unfold differenceSupport
    exact Finset.mem_image.mpr ⟨(x, u), Finset.mem_product.mpr ⟨hx, hu⟩, rfl⟩

  -- At fixed sum, the two representations can be chosen independently.
  have sum_card (n : ℤ) (hn : n ∈ S) :
      (W.filter (fun q => k q = n)).card = (representationCount A B n) ^ 2 := by
    have ha : (n : ZMod m) = a := (Finset.mem_filter.mp hn).2
    have hs : W.filter (fun q => k q = n) =
        (sumFiber A B n).product (sumFiber A B n) := by
      ext q
      rcases q with ⟨⟨x, y⟩, ⟨u, v⟩⟩
      simp only [W, P, k, sumFiber, Finset.mem_filter, memProduct]
      constructor
      · rintro ⟨⟨⟨hxy, huv⟩, he, _⟩, h1⟩
        exact ⟨⟨hxy, h1⟩, ⟨huv, he.symm.trans h1⟩⟩
      · rintro ⟨⟨hxy, h1⟩, ⟨huv, h2⟩⟩
        refine ⟨⟨⟨hxy, huv⟩, h1.trans h2.symm, ?_⟩, h1⟩
        simpa only [h1] using ha
    change _ = (sumFiber A B n).card ^ 2
    rw [hs, cardProduct, pow_two]

  -- Switching the middle coordinates turns a key fiber into two difference fibers.
  have key_card (d : ℤ) (c : ZMod m) :
      (W.filter (fun q => key q = (d, c))).card =
        differenceCount (m := m) A d c * differenceCount (m := m) B (-d) (a - c) := by
    change _ = (diffFiber A d c).card * (diffFiber B (-d) (a - c)).card
    rw [← cardProduct]
    apply card_of_switch
    rintro ⟨⟨x, y⟩, ⟨u, v⟩⟩
    simp only [W, P, key, switchQ, diffFiber, Finset.mem_filter, memProduct,
      Prod.ext_iff]
    constructor
    · rintro ⟨⟨⟨⟨hx, hy⟩, ⟨hu, hv⟩⟩, hs, ha⟩, hd, hc⟩
      refine ⟨⟨⟨hx, hu⟩, hd, hc⟩, ⟨⟨hy, hv⟩, ?_, ?_⟩⟩
      · omega
      · apply eq_sub_iff_add_eq.mpr
        calc
          (y : ZMod m) + c = (y : ZMod m) + (x : ZMod m) := by rw [hc]
          _ = (x : ZMod m) + (y : ZMod m) := add_comm _ _
          _ = a := by simpa only [Int.cast_add] using ha
    · rintro ⟨⟨⟨hx, hu⟩, hd, hc⟩, ⟨⟨hy, hv⟩, hd', hc'⟩⟩
      refine ⟨⟨⟨⟨hx, hy⟩, ⟨hu, hv⟩⟩, ?_, ?_⟩, hd, hc⟩
      · omega
      · rw [Int.cast_add, hc, hc']
        abel

  calc
    (∑ n ∈ S, (representationCount A B n) ^ 2) =
        ∑ n ∈ S, (W.filter (fun q => k q = n)).card := by
      apply Finset.sum_congr rfl
      intro n hn
      exact (sum_card n hn).symm
    _ = W.card := by
      symm
      apply Finset.card_eq_sum_card_fiberwise
      exact hk
    _ = ∑ b ∈ T, (W.filter (fun q => key q = b)).card := by
      apply Finset.card_eq_sum_card_fiberwise
      exact hkey
    _ = ∑ b ∈ T, differenceCount (m := m) A b.1 b.2 *
        differenceCount (m := m) B (-b.1) (a - b.2) := by
      apply Finset.sum_congr rfl
      rintro ⟨d, c⟩ _
      exact key_card d c
    _ = _ := Finset.sum_product _ _ _

end GoldbachCircleToolkit.ResidueGoldbachMoment
