import Mathlib

/-!
# Balanced binary-tree chunk packing for large natural numbers

Split a natural number `n` into a balanced binary tree of height `h` with
base-`2^width` chunk positions. Reassembly (`assemble_split`) is exact and
unconditional for all `width`, `h`, and `n`; when `n ≥ 2^(width * 2^h)`, the
overflow remains in the highest leaf. When `n < 2^(width * 2^h)`, every leaf is
strictly below `2^width` (`allLeaves_lt_split`), and additionally assuming
`0 < B` and `width ≤ 7 * B` ensures every leaf fits in at most `B` base-128
varint bytes (`allLeaves_varintBytes_le_split`). Also provides canonical
uniqueness on bounded height-`h` trees and `O(h)` indexed chunk lookup matching
radix-`2^width` sums.

Contributed by @Nagi-ovo under Apache-2.0.
-/

namespace GoldbachCircleToolkit.BinaryChunkNatPacking

open Finset

/-- Balanced binary tree storing base-`2^width` chunks at its leaves. -/
inductive ChunkTree where
  | leaf (val : ℕ) : ChunkTree
  | fork (lo hi : ChunkTree) : ChunkTree
  deriving DecidableEq

/-- Recursively split `n` into a height-`h` binary tree of base-`2^width` chunks.
    Reassembly is exact for every `n`; every leaf is `< 2^width` provided
    `n < 2^(width * 2^h)` (otherwise the highest leaf absorbs the overflow). -/
def split (width : ℕ) : ℕ → ℕ → ChunkTree
  | 0, n => .leaf n
  | h + 1, n =>
      let bits := width * 2 ^ h
      .fork (split width h (n &&& ((1 <<< bits) - 1))) (split width h (n >>> bits))

/-- Reassemble a height-`h` chunk tree back into a single natural number. -/
def assemble (width : ℕ) : ℕ → ChunkTree → ℕ
  | 0, .leaf n => n
  | h + 1, .fork lo hi => assemble width h lo + (assemble width h hi <<< (width * 2 ^ h))
  | _, _ => 0

/-- A chunk tree is a complete binary tree of exact height `h`. -/
def HasHeight : ℕ → ChunkTree → Prop
  | 0, .leaf _ => True
  | h + 1, .fork lo hi => HasHeight h lo ∧ HasHeight h hi
  | _, _ => False

/-- Predicate lifted to every leaf of a chunk tree. -/
def AllLeaves (P : ℕ → Prop) : ChunkTree → Prop
  | .leaf n => P n
  | .fork lo hi => AllLeaves P lo ∧ AllLeaves P hi

/-- Number of leaves in a chunk tree. -/
def leafCount : ChunkTree → ℕ
  | .leaf _ => 1
  | .fork lo hi => leafCount lo + leafCount hi

/-- Maximum natural number stored at any leaf of a chunk tree. -/
def maxLeaf : ChunkTree → ℕ
  | .leaf n => n
  | .fork lo hi => max (maxLeaf lo) (maxLeaf hi)

/-- Exact base-128 LEB128 varint byte count of a natural number (`1` for `0`). -/
def varintBytes (n : ℕ) : ℕ :=
  n.log2 / 7 + 1

/-- Retrieve the `i`-th chunk of a height-`h` tree in `O(h)` steps without reassembly. -/
def chunkAt : ℕ → ChunkTree → ℕ → ℕ
  | 0, .leaf n, 0 => n
  | 0, .leaf _, _ + 1 => 0
  | h + 1, .fork lo hi, i =>
      if i < 2 ^ h then chunkAt h lo i else chunkAt h hi (i - 2 ^ h)
  | _, _, _ => 0

/-- Split a pair of natural numbers into a pair of height-`h` chunk trees. -/
def splitPair (width h : ℕ) (p : ℕ × ℕ) : ChunkTree × ChunkTree :=
  (split width h p.1, split width h p.2)

/-- Reassemble a pair of height-`h` chunk trees into a pair of natural numbers. -/
def assemblePair (width h : ℕ) (t : ChunkTree × ChunkTree) : ℕ × ℕ :=
  (assemble width h t.1, assemble width h t.2)

private theorem land_mask_eq_mod (n bits : ℕ) :
    n &&& ((1 <<< bits) - 1) = Nat.mod n (2 ^ bits) := by
  rw [Nat.one_shiftLeft, Nat.and_two_pow_sub_one_eq_mod]
  rfl

private theorem width_mul_two_pow_succ (width h : ℕ) :
    width * 2 ^ (h + 1) = width * 2 ^ h + width * 2 ^ h := by
  rw [pow_succ, mul_two, mul_add]

/-- Splitting always produces a complete binary tree of exact height `h`. -/
theorem hasHeight_split (width h n : ℕ) : HasHeight h (split width h n) := by
  induction h generalizing n with
  | zero => trivial
  | succ h ih => exact ⟨ih _, ih _⟩

/-- A height-`h` split tree contains exactly `2^h` leaves. -/
theorem leafCount_split (width h n : ℕ) : leafCount (split width h n) = 2 ^ h := by
  induction h generalizing n with
  | zero => rfl
  | succ h ih =>
      simp only [split, leafCount, ih]
      rw [pow_succ, mul_two]

/-- Every leaf satisfies `v ≤ M` iff `maxLeaf t ≤ M`. -/
theorem allLeaves_le_iff_maxLeaf_le (t : ChunkTree) (M : ℕ) :
    AllLeaves (fun v => v ≤ M) t ↔ maxLeaf t ≤ M := by
  induction t with
  | leaf n => rfl
  | fork lo hi ihlo ihhi =>
      simp only [AllLeaves, maxLeaf, max_le_iff, ihlo, ihhi]

/-- Every leaf satisfies `v < M` iff `maxLeaf t < M`. -/
theorem allLeaves_lt_iff_maxLeaf_lt (t : ChunkTree) (M : ℕ) :
    AllLeaves (fun v => v < M) t ↔ maxLeaf t < M := by
  induction t with
  | leaf n => rfl
  | fork lo hi ihlo ihhi =>
      simp only [AllLeaves, maxLeaf, max_lt_iff, ihlo, ihhi]

/-- Reassembling a split tree recovers the original natural number unconditionally. -/
theorem assemble_split (width h n : ℕ) : assemble width h (split width h n) = n := by
  induction h generalizing n with
  | zero => rfl
  | succ h ih =>
      simp only [split, assemble, ih, land_mask_eq_mod]
      simp only [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
      rw [Nat.mul_comm (n / _)]
      exact Nat.mod_add_div n (2 ^ (width * 2 ^ h))

/-- Reassembling a split pair recovers the original pair unconditionally. -/
theorem assemblePair_splitPair (width h : ℕ) (p : ℕ × ℕ) :
    assemblePair width h (splitPair width h p) = p := by
  cases p
  simp only [assemblePair, splitPair, assemble_split]

/-- If `n < 2^(width * 2^h)`, then every leaf of `split width h n` is strictly below `2^width`. -/
theorem allLeaves_lt_split (width h n : ℕ) (hn : n < 2 ^ (width * 2 ^ h)) :
    AllLeaves (fun v => v < 2 ^ width) (split width h n) := by
  induction h generalizing n with
  | zero =>
      simpa only [split, AllLeaves, pow_zero, mul_one] using hn
  | succ h ih =>
      simp only [split, AllLeaves, land_mask_eq_mod, Nat.shiftRight_eq_div_pow]
      have hpos : 0 < 2 ^ (width * 2 ^ h) := Nat.two_pow_pos _
      refine ⟨ih _ (Nat.mod_lt n hpos), ih _ ?_⟩
      rw [Nat.div_lt_iff_lt_mul hpos, ← pow_add, ← width_mul_two_pow_succ]
      exact hn

/-- Every natural number below `2^(7 * B)` (for `B > 0`) fits in at most `B` varint bytes. -/
theorem varintBytes_le_of_lt_two_pow {n B : ℕ} (hB : 0 < B) (hn : n < 2 ^ (7 * B)) :
    varintBytes n ≤ B := by
  unfold varintBytes
  by_cases h0 : n = 0
  · subst h0
    simp only [Nat.log2_zero, Nat.zero_div, zero_add]
    exact hB
  · have hlog : n.log2 < 7 * B := (Nat.log2_lt h0).mpr hn
    omega

/-- Choosing `width ≤ 7 * B` guarantees every leaf of `split width h n` uses at most `B` varint bytes. -/
theorem allLeaves_varintBytes_le_split {width h n B : ℕ}
    (hB : 0 < B) (hw : width ≤ 7 * B) (hn : n < 2 ^ (width * 2 ^ h)) :
    AllLeaves (fun v => varintBytes v ≤ B) (split width h n) := by
  have hlt := allLeaves_lt_split width h n hn
  have hpow : 2 ^ width ≤ 2 ^ (7 * B) := Nat.pow_le_pow_right (by decide) hw
  have hmono : ∀ t : ChunkTree, AllLeaves (fun v => v < 2 ^ width) t →
      AllLeaves (fun v => varintBytes v ≤ B) t := by
    intro t ht
    induction t with
    | leaf v =>
        exact varintBytes_le_of_lt_two_pow hB (lt_of_lt_of_le ht hpow)
    | fork lo hi ihlo ihhi =>
        exact ⟨ihlo ht.1, ihhi ht.2⟩
  exact hmono _ hlt

/-- Any height-`h` chunk tree with leaves below `2^width` assembles below `2^(width * 2^h)`. -/
theorem assemble_lt_of_allLeaves_lt (width h : ℕ) (t : ChunkTree)
    (hs : HasHeight h t) (hl : AllLeaves (fun v => v < 2 ^ width) t) :
    assemble width h t < 2 ^ (width * 2 ^ h) := by
  induction h generalizing t with
  | zero =>
      cases t with
      | leaf n => simpa only [assemble, AllLeaves, pow_zero, mul_one] using hl
      | fork _ _ => cases hs
  | succ h ih =>
      cases t with
      | leaf _ => cases hs
      | fork lo hi =>
          simp only [assemble, Nat.shiftLeft_eq]
          have hlo : assemble width h lo < 2 ^ (width * 2 ^ h) := ih lo hs.1 hl.1
          have hhi : assemble width h hi < 2 ^ (width * 2 ^ h) := ih hi hs.2 hl.2
          have hhi_le : assemble width h hi + 1 ≤ 2 ^ (width * 2 ^ h) := hhi
          rw [width_mul_two_pow_succ, pow_add]
          calc
            assemble width h lo + assemble width h hi * 2 ^ (width * 2 ^ h)
                < 2 ^ (width * 2 ^ h) + assemble width h hi * 2 ^ (width * 2 ^ h) :=
                  Nat.add_lt_add_right hlo _
            _ = (assemble width h hi + 1) * 2 ^ (width * 2 ^ h) := by ring
            _ ≤ 2 ^ (width * 2 ^ h) * 2 ^ (width * 2 ^ h) :=
                  Nat.mul_le_mul_right _ hhi_le

/-- `split` is a left inverse to `assemble` on canonical height-`h` trees with leaves below `2^width`. -/
theorem split_assemble_of_allLeaves_lt (width h : ℕ) (t : ChunkTree)
    (hs : HasHeight h t) (hl : AllLeaves (fun v => v < 2 ^ width) t) :
    split width h (assemble width h t) = t := by
  induction h generalizing t with
  | zero =>
      cases t with
      | leaf n => rfl
      | fork _ _ => cases hs
  | succ h ih =>
      cases t with
      | leaf _ => cases hs
      | fork lo hi =>
          simp only [assemble, split, land_mask_eq_mod]
          simp only [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
          have hlo : assemble width h lo < 2 ^ (width * 2 ^ h) :=
            assemble_lt_of_allLeaves_lt width h lo hs.1 hl.1
          have hpos : 0 < 2 ^ (width * 2 ^ h) := Nat.two_pow_pos _
          have hmod : Nat.mod (assemble width h lo + assemble width h hi * 2 ^ (width * 2 ^ h))
              (2 ^ (width * 2 ^ h)) = assemble width h lo :=
            (Nat.add_mul_mod_self_right _ _ _).trans (Nat.mod_eq_of_lt hlo)
          have hdiv : (assemble width h lo + assemble width h hi * 2 ^ (width * 2 ^ h)) /
              (2 ^ (width * 2 ^ h)) = assemble width h hi := by
            rw [Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hlo, zero_add]
          rw [hmod, hdiv, ih lo hs.1 hl.1, ih hi hs.2 hl.2]

/-- `assemble` is injective on canonical height-`h` chunk trees with leaves below `2^width`. -/
theorem assemble_inj_of_allLeaves_lt (width h : ℕ) {t₁ t₂ : ChunkTree}
    (hs₁ : HasHeight h t₁) (hl₁ : AllLeaves (fun v => v < 2 ^ width) t₁)
    (hs₂ : HasHeight h t₂) (hl₂ : AllLeaves (fun v => v < 2 ^ width) t₂)
    (heq : assemble width h t₁ = assemble width h t₂) : t₁ = t₂ := by
  rw [← split_assemble_of_allLeaves_lt width h t₁ hs₁ hl₁, heq,
    split_assemble_of_allLeaves_lt width h t₂ hs₂ hl₂]

/-- Reassembly equals the radix-`2^width` weighted sum of indexed chunks. -/
theorem assemble_eq_sum_chunkAt (width h : ℕ) (t : ChunkTree) (hs : HasHeight h t) :
    assemble width h t = ∑ i ∈ range (2 ^ h), chunkAt h t i * 2 ^ (width * i) := by
  induction h generalizing t with
  | zero =>
      cases t with
      | leaf n => simp [assemble, chunkAt]
      | fork _ _ => cases hs
  | succ h ih =>
      cases t with
      | leaf _ => cases hs
      | fork lo hi =>
          simp only [assemble, Nat.shiftLeft_eq]
          rw [pow_succ, mul_two, sum_range_add]
          have hlo : ∑ i ∈ range (2 ^ h),
              chunkAt (h + 1) (.fork lo hi) i * 2 ^ (width * i) = assemble width h lo := by
            rw [ih lo hs.1]
            refine sum_congr rfl fun i hi' => ?_
            simp [chunkAt, mem_range.mp hi']
          have hhi : ∑ j ∈ range (2 ^ h),
              chunkAt (h + 1) (.fork lo hi) (2 ^ h + j) * 2 ^ (width * (2 ^ h + j)) =
                assemble width h hi * 2 ^ (width * 2 ^ h) := by
            rw [ih hi hs.2, sum_mul]
            refine sum_congr rfl fun j _ => ?_
            have hnot : ¬(2 ^ h + j < 2 ^ h) := by omega
            simp only [chunkAt, hnot, ↓reduceIte, Nat.add_sub_cancel_left]
            rw [mul_add, pow_add, mul_assoc, mul_comm (2 ^ (width * 2 ^ h)) (2 ^ (width * j))]
          rw [hlo, hhi]

/-- Indexed lookup in a split tree extracts the exact `i`-th base-`2^width` digit. -/
theorem chunkAt_split (width h n i : ℕ)
    (hn : n < 2 ^ (width * 2 ^ h)) (hi : i < 2 ^ h) :
    chunkAt h (split width h n) i = Nat.mod (n / 2 ^ (width * i)) (2 ^ width) := by
  induction h generalizing n i with
  | zero =>
      have hi0 : i = 0 := by omega
      subst hi0
      simp only [split, chunkAt, mul_zero, pow_zero, Nat.div_one]
      have hn' : n < 2 ^ width := by simpa using hn
      exact (Nat.mod_eq_of_lt hn').symm
  | succ h ih =>
      simp only [split, chunkAt, land_mask_eq_mod, Nat.shiftRight_eq_div_pow]
      set bits := width * 2 ^ h
      have hposBits : 0 < 2 ^ bits := Nat.two_pow_pos bits
      by_cases hilt : i < 2 ^ h
      · simp only [hilt, ↓reduceIte]
        rw [ih (Nat.mod n (2 ^ bits)) i (Nat.mod_lt n hposBits) hilt]
        have hle : width * i + width ≤ bits := by
          have : i + 1 ≤ 2 ^ h := hilt
          calc
            width * i + width = width * (i + 1) := by ring
            _ ≤ width * 2 ^ h := Nat.mul_le_mul_left width this
        obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hle
        have hdecomp : n = Nat.mod n (2 ^ bits) +
            2 ^ (width * i) * (2 ^ width * (2 ^ r * (n / 2 ^ bits))) := by
          have hpow : 2 ^ bits = 2 ^ (width * i) * (2 ^ width * 2 ^ r) := by
            rw [hr, pow_add, pow_add, mul_assoc]
          have hmd := (Nat.mod_add_div n (2 ^ bits)).symm
          calc
            n = Nat.mod n (2 ^ bits) + 2 ^ bits * (n / 2 ^ bits) := hmd
            _ = Nat.mod n (2 ^ bits) +
                2 ^ (width * i) * (2 ^ width * (2 ^ r * (n / 2 ^ bits))) := by
                  rw [hpow]; ring
        conv_rhs => rw [hdecomp]
        rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos (width * i))]
        exact (Nat.add_mul_mod_self_left _ _ _).symm
      · simp only [hilt, ↓reduceIte]
        have hi2 : i - 2 ^ h < 2 ^ h := by
          rw [pow_succ, mul_two] at hi
          omega
        have hdiv_lt : n / 2 ^ bits < 2 ^ bits := by
          rw [Nat.div_lt_iff_lt_mul hposBits, ← pow_add, ← width_mul_two_pow_succ]
          exact hn
        rw [ih (n / 2 ^ bits) (i - 2 ^ h) hdiv_lt hi2]
        rw [Nat.div_div_eq_div_mul, ← pow_add]
        have hexp : bits + width * (i - 2 ^ h) = width * i := by
          have hge : 2 ^ h ≤ i := Nat.le_of_not_lt hilt
          calc
            width * 2 ^ h + width * (i - 2 ^ h) = width * (2 ^ h + (i - 2 ^ h)) := by rw [← mul_add]
            _ = width * i := by rw [Nat.add_sub_of_le hge]
        rw [hexp]

end GoldbachCircleToolkit.BinaryChunkNatPacking
