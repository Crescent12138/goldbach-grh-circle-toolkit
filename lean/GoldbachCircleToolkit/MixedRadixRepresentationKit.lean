/-
Copyright (c) 2026 Tsuihanxx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib

open scoped BigOperators

namespace MixedRadixRepresentation

def encode : (n : ℕ) → (Fin n → ℕ) → (Fin n → ℕ) → ℕ
  | 0, _, _ => 0
  | n + 1, b, x =>
      x 0 + b 0 * encode n (fun i => b i.succ) (fun i => x i.succ)

theorem encode_add (n : ℕ) (b x y : Fin n → ℕ) :
    encode n b (fun i => x i + y i) = encode n b x + encode n b y := by
  revert b x y
  induction n with
  | zero =>
      intro b x y
      simp [encode]
  | succ n ih =>
      intro b x y
      simp only [encode]
      rw [ih (fun i => b i.succ) (fun i => x i.succ) (fun i => y i.succ)]
      ring

private theorem block_lt {d r t u : ℕ} (hd : d < r) (ht : t < u) :
    d + r * t < r * u := by
  calc
    d + r * t < r + r * t := by omega
    _ = r * (t + 1) := by ring
    _ ≤ r * u := Nat.mul_le_mul_left r ht

theorem encode_lt_radix_product (n : ℕ) (b x : Fin n → ℕ)
    (hx : ∀ i, x i < b i) :
    encode n b x < ∏ i, b i := by
  revert b x hx
  induction n with
  | zero =>
      intro b x hx
      simp [encode]
  | succ n ih =>
      intro b x hx
      simp only [encode, Fin.prod_univ_succ]
      exact block_lt (hx 0)
        (ih (fun i => b i.succ) (fun i => x i.succ) (fun i => hx i.succ))

theorem encode_inj_of_lt (n : ℕ) (b x y : Fin n → ℕ)
    (hx : ∀ i, x i < b i) (hy : ∀ i, y i < b i)
    (h : encode n b x = encode n b y) : x = y := by
  revert b x y hx hy h
  induction n with
  | zero =>
      intro b x y hx hy h
      funext i
      exact Fin.elim0 i
  | succ n ih =>
      intro b x y hx hy h
      let b' : Fin n → ℕ := fun i => b i.succ
      let x' : Fin n → ℕ := fun i => x i.succ
      let y' : Fin n → ℕ := fun i => y i.succ
      let a := encode n b' x'
      let c := encode n b' y'
      have he : x 0 + b 0 * a = y 0 + b 0 * c := by
        simpa only [encode] using h
      have hac : a = c := by
        rcases lt_trichotomy a c with hlt | heq | hgt
        · have hh : x 0 + b 0 * a < b 0 * c := block_lt (hx 0) hlt
          omega
        · exact heq
        · have hh : y 0 + b 0 * c < b 0 * a := block_lt (hy 0) hgt
          omega
      have h0 : x 0 = y 0 := by
        rw [hac] at he
        omega
      have htails : x' = y' :=
        ih b' x' y' (fun i => hx i.succ) (fun i => hy i.succ) hac
      funext i
      exact Fin.cases (motive := fun j => x j = y j) h0 (fun j => congrFun htails j) i

def digitRepresentation {R : Type*} [CommSemiring R]
    (A B : Finset ℕ) (f g : ℕ → R) (z : ℕ) : R :=
  ∑ p ∈ (A.product B).filter (fun p => p.1 + p.2 = z), f p.1 * g p.2

private theorem mem_product_aux {α β : Type*} {s : Finset α} {t : Finset β}
    {p : α × β} : p ∈ s.product t ↔ p.1 ∈ s ∧ p.2 ∈ t := by
  classical
  rcases p with ⟨a, c⟩
  apply Finset.mem_product

theorem digit_representation_product {R : Type*} [CommSemiring R]
    (n : ℕ) (b z : Fin n → ℕ) (A B : Fin n → Finset ℕ)
    (f g : Fin n → ℕ → R)
    (hz : ∀ i, z i < b i)
    (noCarry : ∀ i, ∀ x ∈ A i, ∀ y ∈ B i, x + y < b i) :
    (∑ p ∈ ((Fintype.piFinset A).product (Fintype.piFinset B)).filter
        (fun p => encode n b p.1 + encode n b p.2 = encode n b z),
      (∏ i, f i (p.1 i)) * (∏ i, g i (p.2 i))) =
      ∏ i, digitRepresentation (A i) (B i) (f i) (g i) (z i) := by
  let S : Finset ((Fin n → ℕ) × (Fin n → ℕ)) :=
    ((Fintype.piFinset A).product (Fintype.piFinset B)).filter
      (fun p => encode n b p.1 + encode n b p.2 = encode n b z)
  let D (i : Fin n) : Finset (ℕ × ℕ) :=
    ((A i).product (B i)).filter (fun p => p.1 + p.2 = z i)
  classical
  have hS (p : (Fin n → ℕ) × (Fin n → ℕ)) :
      p ∈ S ↔ ∀ i, (p.1 i, p.2 i) ∈ D i := by
    simp only [S, D, Finset.mem_filter, mem_product_aux, Fintype.mem_piFinset]
    constructor
    · rintro ⟨⟨ha, hb⟩, he⟩
      have hs : (fun i => p.1 i + p.2 i) = z :=
        encode_inj_of_lt n b (fun i => p.1 i + p.2 i) z
          (fun i => noCarry i (p.1 i) (ha i) (p.2 i) (hb i)) hz
          ((encode_add n b p.1 p.2).trans he)
      exact fun i => ⟨⟨ha i, hb i⟩, congrFun hs i⟩
    · intro hp
      have hs : (fun i => p.1 i + p.2 i) = z :=
        funext (fun i => (hp i).2)
      refine ⟨⟨fun i => (hp i).1.1, fun i => (hp i).1.2⟩, ?_⟩
      rw [← encode_add n b p.1 p.2, hs]
  let zip (p : (Fin n → ℕ) × (Fin n → ℕ)) : Fin n → ℕ × ℕ :=
    fun i => (p.1 i, p.2 i)
  let unzip (q : Fin n → ℕ × ℕ) : (Fin n → ℕ) × (Fin n → ℕ) :=
    ((fun i => (q i).1), (fun i => (q i).2))
  let wt (i : Fin n) (p : ℕ × ℕ) : R := f i p.1 * g i p.2
  change (∑ p ∈ S, (∏ i, f i (p.1 i)) * (∏ i, g i (p.2 i))) =
    ∏ i, ∑ q ∈ D i, wt i q
  rw [Finset.prod_univ_sum]
  refine Finset.sum_bij (fun p _ => zip p) ?_ ?_ ?_ ?_
  · intro p hp
    rw [Fintype.mem_piFinset]
    exact (hS p).1 hp
  · intro p hp r hr he
    exact congrArg unzip he
  · intro q hq
    rw [Fintype.mem_piFinset] at hq
    exact ⟨unzip q, (hS (unzip q)).2 hq, rfl⟩
  · intro p hp
    change (∏ i, f i (p.1 i)) * (∏ i, g i (p.2 i)) =
      ∏ i, f i (p.1 i) * g i (p.2 i)
    rw [Finset.prod_mul_distrib]

end MixedRadixRepresentation

namespace MixedRadixPrefix

open scoped BigOperators

def lowDigits (n m : ℕ) (x : Fin (n + m) → ℕ) : Fin n → ℕ :=
  fun i => x (i.castAdd m)

def suffix (n m : ℕ) (x : Fin (n + m) → ℕ) : Fin m → ℕ :=
  fun j => x (j.natAdd n)

-- Using sequences on ℕ lets us rewrite the length independently of the digits.
private def seqEncode (k : ℕ) (b x : ℕ → ℕ) : ℕ :=
  MixedRadixRepresentation.encode k (fun i => b i.val) (fun i => x i.val)

private theorem seqEncode_zero (b x : ℕ → ℕ) : seqEncode 0 b x = 0 := rfl

private theorem seqEncode_succ (k : ℕ) (b x : ℕ → ℕ) :
    seqEncode k.succ b x =
      x 0 + b 0 * seqEncode k (fun j => b j.succ) (fun j => x j.succ) := by
  simp [seqEncode, MixedRadixRepresentation.encode]

private theorem seqEncode_split (n m : ℕ) (b x : ℕ → ℕ) :
    seqEncode (n + m) b x =
      seqEncode n b x + (∏ i : Fin n, b i.val) *
        seqEncode m (fun j => b (n + j)) (fun j => x (n + j)) := by
  induction n generalizing b x with
  | zero =>
      simp [seqEncode_zero]
  | succ n ih =>
      have hp : (∏ i : Fin (Nat.succ n), b i.val) =
          b 0 * (∏ i : Fin n, b i.val.succ) := by
        simp [Fin.prod_univ_succ]
      simp only [Nat.succ_add, seqEncode_succ, hp]
      rw [ih]
      ring

private def digitAt {k : ℕ} (z : Fin k → ℕ) (j : ℕ) : ℕ :=
  if h : j < k then z ⟨j, h⟩ else 0

private theorem digitAt_val {k : ℕ} (z : Fin k → ℕ) (i : Fin k) :
    digitAt z i.val = z i := by
  simp [digitAt, i.isLt]

theorem encode_split (n m : ℕ) (b x : Fin (n + m) → ℕ) :
    MixedRadixRepresentation.encode (n + m) b x =
      MixedRadixRepresentation.encode n (lowDigits n m b) (lowDigits n m x) +
      (∏ i : Fin n, lowDigits n m b i) *
        MixedRadixRepresentation.encode m (suffix n m b) (suffix n m x) := by
  have hlo (z : Fin (n + m) → ℕ) (i : Fin n) :
      digitAt z i.val = lowDigits n m z i := by
    simpa [lowDigits] using (digitAt_val z (i.castAdd m))
  have hhi (z : Fin (n + m) → ℕ) (j : Fin m) :
      digitAt z (n + j.val) = suffix n m z j := by
    simpa [suffix] using (digitAt_val z (j.natAdd n))
  simpa only [seqEncode, digitAt_val, hlo, hhi] using
    (seqEncode_split n m (digitAt b) (digitAt x))

theorem mod_radix_product_eq_prefix (n m : ℕ) (b x : Fin (n + m) → ℕ)
    (hx : ∀ i, lowDigits n m x i < lowDigits n m b i) :
    MixedRadixRepresentation.encode (n + m) b x % (∏ i : Fin n, lowDigits n m b i) =
      MixedRadixRepresentation.encode n (lowDigits n m b) (lowDigits n m x) := by
  have hlt := MixedRadixRepresentation.encode_lt_radix_product n
    (lowDigits n m b) (lowDigits n m x) hx
  rw [encode_split n m b x, Nat.add_mod, Nat.mul_mod]
  simp [Nat.mod_eq_of_lt hlt]

theorem same_low_residue_iff (n m : ℕ) (b x y : Fin (n + m) → ℕ)
    (hx : ∀ i, lowDigits n m x i < lowDigits n m b i)
    (hy : ∀ i, lowDigits n m y i < lowDigits n m b i) :
    MixedRadixRepresentation.encode (n + m) b x % (∏ i : Fin n, lowDigits n m b i) =
        MixedRadixRepresentation.encode (n + m) b y % (∏ i : Fin n, lowDigits n m b i) ↔
      lowDigits n m x = lowDigits n m y := by
  rw [mod_radix_product_eq_prefix n m b x hx, mod_radix_product_eq_prefix n m b y hy]
  constructor
  · exact MixedRadixRepresentation.encode_inj_of_lt n (lowDigits n m b)
      (lowDigits n m x) (lowDigits n m y) hx hy
  · intro h
    rw [h]

end MixedRadixPrefix

open scoped BigOperators

namespace MixedRadixEnergy

open MixedRadixRepresentation

def sumDigits (A B : Finset ℕ) : Finset ℕ :=
  (A.product B).image (fun p => p.1 + p.2)

def encodedTargets (n : ℕ) (b : Fin n → ℕ) (A B : Fin n → Finset ℕ) : Finset ℕ :=
  (Fintype.piFinset (fun i => sumDigits (A i) (B i))).image (encode n b)

def encodedRepresentation {R : Type*} [CommSemiring R]
    (n : ℕ) (b : Fin n → ℕ) (A B : Fin n → Finset ℕ)
    (f g : Fin n → ℕ → R) (z : ℕ) : R :=
  ∑ p ∈ ((Fintype.piFinset A).product (Fintype.piFinset B)).filter
    (fun p => encode n b p.1 + encode n b p.2 = z),
    (∏ i, f i (p.1 i)) * (∏ i, g i (p.2 i))

private theorem mem_sumDigits_iff {A B : Finset ℕ} {t : ℕ} :
    t ∈ sumDigits A B ↔
      ∃ p : ℕ × ℕ, (p.1 ∈ A ∧ p.2 ∈ B) ∧ p.1 + p.2 = t := by
  unfold sumDigits
  constructor
  · intro ht
    rcases Finset.mem_image.mp ht with ⟨⟨x, y⟩, hp, he⟩
    exact ⟨(x, y), Finset.mem_product.mp hp, he⟩
  · rintro ⟨⟨x, y⟩, hp, he⟩
    exact Finset.mem_image.mpr ⟨(x, y), Finset.mem_product.mpr hp, he⟩

theorem encoded_targets_eq_sum_image (n : ℕ) (b : Fin n → ℕ) (A B : Fin n → Finset ℕ) :
    encodedTargets n b A B =
      (((Fintype.piFinset A).image (encode n b)).product
        ((Fintype.piFinset B).image (encode n b))).image
          (fun p => p.1 + p.2) := by
  classical
  unfold encodedTargets
  apply Finset.ext
  intro z
  constructor
  · intro hz
    rcases Finset.mem_image.mp hz with ⟨s, hs, hsz⟩
    rw [Fintype.mem_piFinset] at hs
    have hp (i : Fin n) :
        ∃ p : ℕ × ℕ, (p.1 ∈ A i ∧ p.2 ∈ B i) ∧ p.1 + p.2 = s i :=
      mem_sumDigits_iff.mp (hs i)
    let q : Fin n → ℕ × ℕ := fun i => Classical.choose (hp i)
    have hq (i : Fin n) :
        ((q i).1 ∈ A i ∧ (q i).2 ∈ B i) ∧ (q i).1 + (q i).2 = s i :=
      Classical.choose_spec (hp i)
    let x : Fin n → ℕ := fun i => (q i).1
    let y : Fin n → ℕ := fun i => (q i).2
    have hx : x ∈ Fintype.piFinset A := by
      rw [Fintype.mem_piFinset]
      exact fun i => (hq i).1.1
    have hy : y ∈ Fintype.piFinset B := by
      rw [Fintype.mem_piFinset]
      exact fun i => (hq i).1.2
    have hsum : (fun i => x i + y i) = s :=
      funext (fun i => (hq i).2)
    refine Finset.mem_image.mpr ⟨(encode n b x, encode n b y), ?_, ?_⟩
    · exact Finset.mem_product.mpr
        ⟨Finset.mem_image.mpr ⟨x, hx, rfl⟩, Finset.mem_image.mpr ⟨y, hy, rfl⟩⟩
    · exact (encode_add n b x y).symm.trans
        ((congrArg (encode n b) hsum).trans hsz)
  · intro hz
    rcases Finset.mem_image.mp hz with ⟨⟨u, v⟩, huv, he⟩
    rcases Finset.mem_product.mp huv with ⟨hu, hv⟩
    rcases Finset.mem_image.mp hu with ⟨x, hx, hxu⟩
    rcases Finset.mem_image.mp hv with ⟨y, hy, hyv⟩
    rw [Fintype.mem_piFinset] at hx hy
    refine Finset.mem_image.mpr ⟨(fun i => x i + y i), ?_, ?_⟩
    · rw [Fintype.mem_piFinset]
      intro i
      exact mem_sumDigits_iff.mpr ⟨(x i, y i), ⟨hx i, hy i⟩, rfl⟩
    · calc
        encode n b (fun i => x i + y i) = encode n b x + encode n b y :=
          encode_add n b x y
        _ = u + v := by rw [hxu, hyv]
        _ = z := he

theorem encoded_moments_factor {R : Type*} [CommSemiring R]
    (n k : ℕ) (b : Fin n → ℕ) (A B : Fin n → Finset ℕ)
    (f g : Fin n → ℕ → R)
    (noCarry : ∀ i, ∀ x ∈ A i, ∀ y ∈ B i, x + y < b i) :
    (∑ z ∈ encodedTargets n b A B, (encodedRepresentation n b A B f g z) ^ k) =
      ∏ i : Fin n, ∑ t ∈ sumDigits (A i) (B i),
        (digitRepresentation (A i) (B i) (f i) (g i) t) ^ k := by
  classical
  have hlt (s : Fin n → ℕ)
      (hs : s ∈ Fintype.piFinset (fun i => sumDigits (A i) (B i))) :
      ∀ i, s i < b i := by
    rw [Fintype.mem_piFinset] at hs
    intro i
    rcases mem_sumDigits_iff.mp (hs i) with ⟨⟨x, y⟩, ⟨hx, hy⟩, hxy⟩
    calc
      s i = x + y := hxy.symm
      _ < b i := noCarry i x hx y hy
  unfold encodedTargets
  rw [Finset.sum_image]
  · rw [Finset.prod_univ_sum]
    refine Finset.sum_congr rfl ?_
    intro s hs
    change (encodedRepresentation n b A B f g (encode n b s)) ^ k =
      ∏ i : Fin n, (digitRepresentation (A i) (B i) (f i) (g i) (s i)) ^ k
    have hrep : encodedRepresentation n b A B f g (encode n b s) =
        ∏ i : Fin n, digitRepresentation (A i) (B i) (f i) (g i) (s i) :=
      digit_representation_product n b s A B f g (hlt s hs) noCarry
    simp only [hrep, Finset.prod_pow]
  · intro s hs t ht he
    exact encode_inj_of_lt n b s t (hlt s hs) (hlt t ht) he

end MixedRadixEnergy

namespace MixedRadixWeightedResidue

open scoped BigOperators Classical

theorem weighted_sum_at_low_digits {R : Type*} [CommSemiring R]
    (n m : ℕ) (b : Fin (n + m) → ℕ) (s : Fin (n + m) → Finset ℕ)
    (u : Fin (n + m) → ℕ → R) (r : Fin n → ℕ)
    (hrad : ∀ i : Fin n, r i < MixedRadixPrefix.lowDigits n m b i)
    (hs : ∀ i : Fin n, ∀ d ∈ s (i.castAdd m), d < b (i.castAdd m)) :
    (∑ x ∈ (Fintype.piFinset s).filter (fun x =>
        MixedRadixRepresentation.encode (n + m) b x %
          (∏ i : Fin n, MixedRadixPrefix.lowDigits n m b i) =
        MixedRadixRepresentation.encode n (MixedRadixPrefix.lowDigits n m b) r),
      ∏ i : Fin (n + m), u i (x i)) =
      (∏ i : Fin n, if r i ∈ s (i.castAdd m) then u (i.castAdd m) (r i) else 0) *
        ∏ j : Fin m, ∑ d ∈ s (j.natAdd n), u (j.natAdd n) d := by
  let t : Fin (n + m) → Finset ℕ :=
    Fin.addCases (motive := fun _ => Finset ℕ)
      (fun i : Fin n => (s (i.castAdd m)).filter (fun d => d = r i))
      (fun j : Fin m => s (j.natAdd n))
  have htlow (i : Fin n) :
      t (i.castAdd m) = (s (i.castAdd m)).filter (fun d => d = r i) := by
    simp [t]
  have hthigh (j : Fin m) : t (j.natAdd n) = s (j.natAdd n) := by
    simp [t]
  have hres (x : Fin (n + m) → ℕ) (hx : ∀ i, x i ∈ s i) :
      (MixedRadixRepresentation.encode (n + m) b x %
          (∏ i : Fin n, MixedRadixPrefix.lowDigits n m b i) =
        MixedRadixRepresentation.encode n (MixedRadixPrefix.lowDigits n m b) r) ↔
      (∀ i : Fin n, x (i.castAdd m) = r i) := by
    have hxlt : ∀ i, MixedRadixPrefix.lowDigits n m x i <
        MixedRadixPrefix.lowDigits n m b i :=
      fun i => hs i (x (i.castAdd m)) (hx (i.castAdd m))
    rw [MixedRadixPrefix.mod_radix_product_eq_prefix n m b x hxlt]
    constructor
    · intro he
      have heq := MixedRadixRepresentation.encode_inj_of_lt n
        (MixedRadixPrefix.lowDigits n m b) (MixedRadixPrefix.lowDigits n m x)
        r hxlt hrad he
      exact fun i => congrFun heq i
    · intro he
      have heq : MixedRadixPrefix.lowDigits n m x = r := funext he
      rw [heq]
  have hfilter :
      (Fintype.piFinset s).filter (fun x =>
        MixedRadixRepresentation.encode (n + m) b x %
          (∏ i : Fin n, MixedRadixPrefix.lowDigits n m b i) =
        MixedRadixRepresentation.encode n (MixedRadixPrefix.lowDigits n m b) r) =
      Fintype.piFinset t := by
    ext x
    simp only [Finset.mem_filter, Fintype.mem_piFinset]
    constructor
    · rintro ⟨hx, he⟩
      have hlo := (hres x hx).mp he
      refine Fin.addCases (motive := fun i => x i ∈ t i) ?_ ?_
      · intro i
        rw [htlow i, Finset.mem_filter]
        exact ⟨hx (i.castAdd m), hlo i⟩
      · intro j
        rw [hthigh j]
        exact hx (j.natAdd n)
    · intro hx
      have hlo (i : Fin n) :
          x (i.castAdd m) ∈ s (i.castAdd m) ∧ x (i.castAdd m) = r i := by
        simpa only [htlow i, Finset.mem_filter] using hx (i.castAdd m)
      have hall : ∀ i, x i ∈ s i := by
        refine Fin.addCases (motive := fun i => x i ∈ s i) ?_ ?_
        · intro i
          exact (hlo i).1
        · intro j
          simpa only [hthigh j] using hx (j.natAdd n)
      exact ⟨hall, (hres x hall).mpr (fun i => (hlo i).2)⟩
  have hlowSum (i : Fin n) :
      (∑ d ∈ t (i.castAdd m), u (i.castAdd m) d) =
        if r i ∈ s (i.castAdd m) then u (i.castAdd m) (r i) else 0 := by
    have ht : t (i.castAdd m) =
        (if r i ∈ s (i.castAdd m) then ({r i} : Finset ℕ) else ∅) := by
      rw [htlow i]
      ext d
      by_cases hd : d = r i <;>
        by_cases hi : r i ∈ s (i.castAdd m) <;>
        simp [Finset.mem_filter, hd, hi]
    rw [ht]
    by_cases hi : r i ∈ s (i.castAdd m) <;> simp [hi]
  -- A block of length zero contributes the empty product, for either block.
  have prodBlock (k : ℕ) :
      ∀ (f g : Fin k → R), (∀ i, f i = g i) → (∏ i, f i) = (∏ i, g i) := by
    cases k with
    | zero =>
        intro f g _
        simp
    | succ k =>
        intro f g h
        exact Finset.prod_congr rfl (fun i _ => h i)
  rw [hfilter]
  calc
    (∑ x ∈ Fintype.piFinset t, ∏ i : Fin (n + m), u i (x i)) =
        ∏ i : Fin (n + m), ∑ d ∈ t i, u i d := by
      rw [Finset.prod_univ_sum]
    _ = (∏ i : Fin n, ∑ d ∈ t (i.castAdd m), u (i.castAdd m) d) *
        (∏ j : Fin m, ∑ d ∈ t (j.natAdd n), u (j.natAdd n) d) := by
      rw [Fin.prod_univ_add]
    _ = _ := by
      refine congrArg₂ (fun a c : R => a * c) ?_ ?_
      · exact prodBlock n _ _ hlowSum
      · refine prodBlock m _ _ ?_
        intro j
        rw [hthigh j]

end MixedRadixWeightedResidue
