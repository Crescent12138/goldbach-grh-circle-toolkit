/-
Copyright (c) 2026 Goldbach Circle Toolkit Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Packed base-2^w radix arithmetic, constant-op kernel-accelerated parallel lane
upper-bound checking (`word32AllLe`, a constant number of `Nat` operations,
GMP-accelerated in the kernel), parity-split 64-bit paired multiplication
summation (`sumPaired32` / `sumFast32`), block-profile convolution envelopes
(`BlockProfile`, `checkChunksTree32`, `boundConv_le`), and truncated ZMod
signed-folding multi-channel convolution recovery (`signedLow`, `evalWordZ_mul`,
`mod_mul_recover`, `walshMod8_packed_recover`, `crtMod10_packed_recover`).

Standalone pure-Mathlib module (Mathlib only, standard kernel foundations,
no axioms or escape hatches).

Attribution:
  Independently extracted, generalized, and proved from scratch in pure Mathlib
  (v4.36.0) by `@xiyveyveyve`. The 2^32 radix packing, `signedLow` truncated
  ZMod recovery, and 4-channel mod-8/mod-10 linear convolution reconstruction
  techniques were distilled and generalized from closed, merged upstream work in
  `CGandGameEngineLearner/goldbach-proofs` `main`:
  - `Task210bb614adf36e462009f5f5` (`@bfvx`, commit
    https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/5123536b1a812728746fb6f761c936762f5b1506,
    namespaces `ModFourByteSpread`, `ModFourPackedRank`,
    `ModFourBlockConvolution` inside `lean/Conjectures/Cuts/Task210bb614adf36e462009f5f5.lean`)
  - `Task53fc5fe67fa7bf4961ca015c` (`@haor`, commit
    https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/33a96042ebdf20af3cadb90e20046b6cdd8c7920)
  replacing deep recursive summation trees with a constant number of `Nat`
  operations (GMP-accelerated in the kernel) parity-split 64-bit BigInt
  multiply-sum operator (`sumPaired32` / `sumFast32`).
-/
import Mathlib

noncomputable section

namespace GoldbachCircleToolkit.PackedConv32

open Finset

/-! ## Section 1: Base-B Packed Words & Bit-Slice Extraction -/

def word (B N : ℕ) (f : ℕ → ℕ) : ℕ :=
  ∑ i ∈ range N, f i * B ^ i

def repWord (p cnt val : ℕ) : ℕ :=
  ((1 <<< (p * cnt)) - 1) / ((1 <<< p) - 1) * val

theorem word_congr {B N : ℕ} (f g : ℕ → ℕ) (h : ∀ i < N, f i = g i) :
    word B N f = word B N g :=
  Finset.sum_congr rfl fun i hi => by rw [h i (mem_range.mp hi)]

theorem word_bound (B N : ℕ) (f : ℕ → ℕ) (_hB : 0 < B) (hf : ∀ i < N, f i < B) :
    word B N f < B ^ N := by
  induction N with
  | zero => simp [word]
  | succ n ih =>
    unfold word
    rw [Finset.sum_range_succ, pow_succ]
    have hlt : word B n f < B ^ n := ih fun i hi => hf i (by omega)
    have hfn : f n + 1 ≤ B := hf n (Nat.lt_succ_self n)
    calc
      (∑ i ∈ range n, f i * B ^ i) + f n * B ^ n
          < B ^ n + f n * B ^ n := Nat.add_lt_add_right hlt _
      _ = (f n + 1) * B ^ n := by ring
      _ ≤ B * B ^ n := Nat.mul_le_mul_right _ hfn
      _ = B ^ n * B := mul_comm _ _

theorem word_add {B N : ℕ} (f g : ℕ → ℕ) :
    word B N f + word B N g = word B N (fun i => f i + g i) := by
  unfold word
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun _ _ => by ring

theorem word_double {w m : ℕ} (g : ℕ → ℕ) :
    word (2 ^ w) (m + m) g =
      word (2 ^ w) m g + word (2 ^ w) m (fun i => g (m + i)) * 2 ^ (w * m) := by
  unfold word
  rw [Finset.sum_range_add, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pow_add, mul_assoc]
  congr 1
  rw [← pow_mul, ← pow_mul, ← pow_add]
  ring

theorem word_mask_eq {w M N : ℕ} (hMN : M ≤ N) (g : ℕ → ℕ)
    (hg : ∀ i < N, g i < 2 ^ w) :
    word (2 ^ w) N g &&& ((1 <<< (w * M)) - 1) = word (2 ^ w) M g := by
  unfold word
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hMN
  rw [Finset.sum_range_add]
  have hlo : (∑ x ∈ range M, g x * (2 ^ w) ^ x) < 2 ^ (w * M) := by
    have hb := word_bound (2 ^ w) M g (Nat.two_pow_pos w) fun i hi => hg i (by omega)
    rwa [← pow_mul] at hb
  have hdvd : 2 ^ (w * M) ∣ ∑ x ∈ range r, g (M + x) * (2 ^ w) ^ (M + x) := by
    apply Finset.dvd_sum; intro x _
    exact ⟨g (M + x) * (2 ^ w) ^ x, by rw [pow_add, ← pow_mul]; ring⟩
  obtain ⟨q, hq⟩ := hdvd
  rw [hq, Nat.one_shiftLeft, Nat.and_two_pow_sub_one_eq_mod,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlo]

theorem word_mask_of_zero_above {w M N : ℕ} (g : ℕ → ℕ)
    (hg : ∀ i < N, g i < 2 ^ w) (hzero : ∀ i, N ≤ i → g i = 0) :
    word (2 ^ w) N g &&& ((1 <<< (w * M)) - 1) = word (2 ^ w) M g := by
  by_cases hMN : M ≤ N
  · exact word_mask_eq hMN g hg
  · have hNM : N ≤ M := by omega
    have hgM : ∀ i < M, g i < 2 ^ w := fun i _ => by
      by_cases hi : i < N
      · exact hg i hi
      · rw [hzero i (by omega)]; exact Nat.two_pow_pos w
    have hlo : word (2 ^ w) N g < 2 ^ (w * M) := by
      have hb := word_bound (2 ^ w) N g (Nat.two_pow_pos w) hg
      rw [← pow_mul] at hb
      exact lt_of_lt_of_le hb (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left w hNM))
    have hpad : word (2 ^ w) N g = word (2 ^ w) M g := by
      unfold word
      obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hNM
      rw [Finset.sum_range_add]
      have hz : ∑ x ∈ range r, g (N + x) * (2 ^ w) ^ (N + x) = 0 := by
        apply Finset.sum_eq_zero; intro x _; simp [hzero (N + x) (by omega)]
      rw [hz, add_zero]
    rw [Nat.one_shiftLeft, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hlo, hpad]

theorem repWord_eq_word {p cnt val : ℕ} (hp : 0 < p) :
    repWord p cnt val = word (2 ^ p) cnt (fun _ => val) := by
  unfold repWord word
  have hpow : 1 < 2 ^ p := Nat.one_lt_two_pow hp.ne'
  have hgeom : ∀ k, (∑ j ∈ range k, (2 ^ p) ^ j) * (2 ^ p - 1) = (2 ^ p) ^ k - 1 := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
      have hk1 : 1 ≤ (2 ^ p) ^ k := Nat.one_le_pow _ _ (Nat.two_pow_pos p)
      have hle : (2 ^ p) ^ k ≤ (2 ^ p) ^ k * 2 ^ p :=
        Nat.le_mul_of_pos_right _ (Nat.two_pow_pos p)
      rw [Finset.sum_range_succ, add_mul, ih, pow_succ, Nat.mul_sub_left_distrib, mul_one]
      omega
  have heq : ((1 <<< (p * cnt)) - 1) / ((1 <<< p) - 1) = ∑ j ∈ range cnt, (2 ^ p) ^ j := by
    rw [Nat.one_shiftLeft, Nat.one_shiftLeft, pow_mul, ← hgeom cnt, Nat.mul_div_cancel _ (by omega)]
  rw [heq, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

private theorem lane_word_eq {p cnt i : ℕ} (_hp : 0 < p) (f : ℕ → ℕ)
    (hf : ∀ j < cnt, f j < 2 ^ p) (hi : i < cnt) :
    (word (2 ^ p) cnt f >>> (p * i)) &&& ((1 <<< p) - 1) = f i := by
  unfold word
  have hsum :
      ∑ j ∈ range cnt, f j * (2 ^ p) ^ j =
        (∑ j ∈ range i, f j * (2 ^ p) ^ j) +
          (f i + (∑ j ∈ range (cnt - (i + 1)), f (i + 1 + j) * (2 ^ p) ^ (j + 1))) *
            (2 ^ p) ^ i := by
    obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hi)
    have hcnt : cnt = i + 1 + r := by omega
    rw [hcnt, Nat.add_sub_cancel_left]
    rw [Finset.sum_range_add, Finset.sum_range_add, Finset.sum_range_one, add_zero]
    have hshift :
        ∑ x ∈ range r, f (i + 1 + x) * (2 ^ p) ^ (i + 1 + x) =
          (∑ x ∈ range r, f (i + 1 + x) * (2 ^ p) ^ (x + 1)) * (2 ^ p) ^ i := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [show i + 1 + x = i + (x + 1) by omega, pow_add]; ring
    rw [hshift]; ring
  have hlo : (∑ j ∈ range i, f j * (2 ^ p) ^ j) < (2 ^ p) ^ i :=
    word_bound (2 ^ p) i f (Nat.two_pow_pos p) fun j hj => hf j (by omega)
  rw [hsum, Nat.shiftRight_eq_div_pow, pow_mul 2 p i,
    Nat.add_mul_div_right _ _ (Nat.pow_pos (Nat.two_pow_pos p)),
    Nat.div_eq_of_lt hlo, zero_add, Nat.one_shiftLeft, Nat.and_two_pow_sub_one_eq_mod]
  have hdvd : 2 ^ p ∣ ∑ j ∈ range (cnt - (i + 1)), f (i + 1 + j) * (2 ^ p) ^ (j + 1) := by
    apply Finset.dvd_sum; intro j _
    exact ⟨f (i + 1 + j) * (2 ^ p) ^ j, by rw [pow_succ]; ring⟩
  obtain ⟨q, hq⟩ := hdvd
  rw [hq, mul_comm (2 ^ p) q, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (hf i hi)]

theorem word_bit_eq {p cnt t : ℕ} (hp : 0 < p) (f : ℕ → ℕ)
    (hf : ∀ i < cnt, f i < 2 ^ p) :
    (word (2 ^ p) cnt f).testBit t =
      if t / p < cnt then (f (t / p)).testBit (t % p) else false := by
  by_cases hhi : t / p < cnt
  · simp only [hhi, ↓reduceIte]
    have ht : p * (t / p) + t % p = t := Nat.div_add_mod t p
    have hltp : t % p < p := Nat.mod_lt t hp
    have hlw := lane_word_eq hp f hf hhi
    have hb := congrArg (fun z : ℕ => z.testBit (t % p)) hlw
    rw [Nat.testBit_and, Nat.one_shiftLeft, Nat.testBit_two_pow_sub_one,
      decide_eq_true hltp, Bool.and_true, Nat.testBit_shiftRight, ht] at hb
    exact hb
  · simp only [hhi, ↓reduceIte]
    have hge : p * cnt ≤ t :=
      (Nat.mul_le_mul_left p (Nat.le_of_not_lt hhi)).trans (Nat.mul_div_le t p)
    have hbd := word_bound (2 ^ p) cnt f (Nat.two_pow_pos p) hf
    rw [← pow_mul] at hbd
    exact Nat.testBit_lt_two_pow (hbd.trans_le (Nat.pow_le_pow_right (by decide) hge))

theorem repWord_bit {p cnt val t : ℕ} (hv : val < 2 ^ p) (hp : 0 < p) :
    (repWord p cnt val).testBit t = (decide (t / p < cnt) && val.testBit (t % p)) := by
  rw [repWord_eq_word hp, word_bit_eq hp (fun _ => val) fun _ _ => hv]
  by_cases hhi : t / p < cnt <;> simp [hhi]

theorem extractSliceWord_eq {w L shift width : ℕ} (hw : 0 < w) (hsw : shift + width ≤ w)
    (f : ℕ → ℕ) (hf : ∀ i < L, f i < 2 ^ w) :
    (word (2 ^ w) L f >>> shift) &&& repWord w L ((1 <<< width) - 1) =
      word (2 ^ w) L (fun i => (f i >>> shift) &&& ((1 <<< width) - 1)) := by
  apply Nat.eq_of_testBit_eq
  intro t
  have h1w : 1 ≤ 2 ^ width := Nat.one_le_two_pow
  have hmask_lt : (1 <<< width) - 1 < 2 ^ w := by
    rw [Nat.one_shiftLeft]
    have hle : 2 ^ width ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hg : ∀ i < L, ((f i >>> shift) &&& ((1 <<< width) - 1)) < 2 ^ w := fun _ _ =>
    lt_of_le_of_lt Nat.and_le_right hmask_lt
  rw [Nat.testBit_and, Nat.testBit_shiftRight, word_bit_eq hw f hf,
    repWord_bit hmask_lt hw, word_bit_eq hw _ hg]
  by_cases hhi : t / w < L
  · by_cases hltw : t % w < width
    · have htm : t % w < w := Nat.mod_lt t hw
      have ht : shift + t = w * (t / w) + (shift + t % w) := by
        have hdm := Nat.div_add_mod t w
        omega
      have hdiv1 : (shift + t) / w = t / w := by
        rw [ht, Nat.add_comm (w * (t / w)), Nat.add_mul_div_left _ _ hw,
          Nat.div_eq_of_lt (by omega), zero_add]
      have hmod1 : (shift + t) % w = shift + t % w := by
        rw [ht, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt (by omega)]
      have hbit : ((1 <<< width) - 1).testBit (t % w) = true := by
        rw [Nat.one_shiftLeft, Nat.testBit_two_pow_sub_one, decide_eq_true hltw]
      simp only [hhi, ↓reduceIte, decide_true, hbit, Bool.and_true,
        hdiv1, hmod1, Nat.testBit_and, Nat.testBit_shiftRight]
    · have hbit : ((1 <<< width) - 1).testBit (t % w) = false := by
        rw [Nat.one_shiftLeft, Nat.testBit_two_pow_sub_one, decide_eq_false hltw]
      simp [hhi, hbit]
  · simp [hhi]

/-! ## Section 2: Parallel 32-Bit Lane Upper-Bound Check & Parity-Split Sum -/

def word32AllLe (L M w : ℕ) : Bool :=
  let topMask := repWord 32 L (((1 <<< 8) - 1) <<< 24)
  let pad := repWord 32 L ((1 <<< 24) - 1 - M)
  ((w &&& topMask) == 0) && (((w + pad) &&& topMask) == 0)

theorem word32AllLe_sound {L M : ℕ} (hM : M < 2 ^ 24) (f : ℕ → ℕ)
    (hf : ∀ i < L, f i < 2 ^ 32) (hok : word32AllLe L M (word (2 ^ 32) L f) = true) :
    ∀ i < L, f i ≤ M := by
  simp only [word32AllLe, Bool.and_eq_true, beq_iff_eq] at hok
  have htop_val : (((1 <<< 8 : ℕ) - 1) <<< 24) < 2 ^ 32 := by decide
  have hlane_top : ∀ g : ℕ → ℕ, (∀ i < L, g i < 2 ^ 32) →
      (word (2 ^ 32) L g &&& repWord 32 L (((1 <<< 8) - 1) <<< 24) = 0) →
      ∀ i < L, g i < 2 ^ 24 := by
    intro g hg hz i hi
    have hbit : ∀ b, 24 ≤ b → b < 32 → (g i).testBit b = false := by
      intro b hb1 hb2
      have h0 := congrArg (fun x : ℕ => x.testBit (32 * i + b)) hz
      rw [Nat.zero_testBit, Nat.testBit_and] at h0
      have hgw : (word (2 ^ 32) L g).testBit (32 * i + b) = (g i).testBit b := by
        rw [word_bit_eq (by decide : 0 < 32) g hg]
        have hd : (32 * i + b) / 32 = i := by omega
        have hm : (32 * i + b) % 32 = b := by omega
        simp [hd, hm, hi]
      have htm : (repWord 32 L (((1 <<< 8) - 1) <<< 24)).testBit (32 * i + b) = true := by
        rw [repWord_bit htop_val (by decide : 0 < 32)]
        have hd : (32 * i + b) / 32 = i := by omega
        have hm : (32 * i + b) % 32 = b := by omega
        rw [hd, hm, decide_eq_true hi, Bool.true_and, Nat.testBit_shiftLeft]
        have hb8 : b - 24 < 8 := by omega
        rw [Nat.one_shiftLeft, Nat.testBit_two_pow_sub_one]
        simp [hb1, hb8]
      rw [hgw, htm, Bool.and_true] at h0
      exact h0
    have hdiv0 : g i / 2 ^ 24 = 0 := by
      apply Nat.eq_of_testBit_eq; intro b
      rw [Nat.zero_testBit]
      by_cases hb : b < 8
      · rw [← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight]
        exact hbit (24 + b) (by omega) (by omega)
      · have hlt8 : g i / 2 ^ 24 < 2 ^ 8 :=
          (Nat.div_lt_iff_lt_mul (by decide : 0 < 2 ^ 24)).mpr
            ((hg i hi).trans_le (by decide : 2 ^ 32 ≤ 2 ^ 8 * 2 ^ 24))
        exact Nat.testBit_lt_two_pow
          (hlt8.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
    rcases Nat.div_eq_zero_iff.mp hdiv0 with h0 | hlt
    · exact absurd h0 (by decide)
    · exact hlt
  have hf24 := hlane_top f hf hok.1
  have hsum_bd : ∀ i < L, f i + ((1 <<< 24 : ℕ) - 1 - M) < 2 ^ 32 := fun i hi => by
    have := hf24 i hi; omega
  have hwa :
      word (2 ^ 32) L f + repWord 32 L ((1 <<< 24) - 1 - M) =
        word (2 ^ 32) L (fun i => f i + ((1 <<< 24) - 1 - M)) := by
    rw [repWord_eq_word (by decide : 0 < 32), word_add]
  intro i hi
  rw [hwa] at hok
  have hle24 := hlane_top (fun j => f j + ((1 <<< 24) - 1 - M)) hsum_bd hok.2 i hi
  omega

private def top8Mask32768 : ℕ := repWord 32 32768 (((1 <<< 8) - 1) <<< 24)
private def ones32768 : ℕ := repWord 32 32768 1
private def evenMask64_16384 : ℕ := repWord 64 16384 0xffffffff
private def ones64_16384 : ℕ := repWord 64 16384 1

def word32AllLe32768 (M w : ℕ) : Bool :=
  let pad := ones32768 * ((1 <<< 24) - 1 - M)
  ((w &&& top8Mask32768) == 0) && (((w + pad) &&& top8Mask32768) == 0)

theorem word32AllLe32768_eq (M w : ℕ) :
    word32AllLe32768 M w = word32AllLe 32768 M w := by
  unfold word32AllLe32768 word32AllLe top8Mask32768 ones32768 repWord
  rw [Nat.mul_one]

theorem word32AllLe32768_sound {M : ℕ} (hM : M < 2 ^ 24) (f : ℕ → ℕ)
    (hf : ∀ i < 32768, f i < 2 ^ 32)
    (hok : word32AllLe32768 M (word (2 ^ 32) 32768 f) = true) :
    ∀ i < 32768, f i ≤ M :=
  word32AllLe_sound hM f hf (by rwa [← word32AllLe32768_eq])

private theorem testBit_add_shift32 {a b k : ℕ} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    (a + 2 ^ 32 * b).testBit k =
      if k < 32 then a.testBit k else b.testBit (k - 32) := by
  let g : ℕ → ℕ := fun i => if i = 0 then a else b
  have hg : ∀ i < 2, g i < 2 ^ 32 := fun i _ => by dsimp only [g]; split_ifs <;> assumption
  have hw : word (2 ^ 32) 2 g = a + 2 ^ 32 * b := by
    unfold word
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
      mul_one, g, ite_true, show (1 : ℕ) ≠ 0 by decide, ite_false]
    ring
  rw [← hw]
  by_cases hk64 : k < 64
  · rw [word_bit_eq (by decide : 0 < 32) g hg]
    have hk2 : k / 32 < 2 := by omega
    simp only [hk2, ↓reduceIte]
    by_cases h32 : k < 32
    · have hd : k / 32 = 0 := by omega
      have hm : k % 32 = k := by omega
      simp [g, hd, hm, h32]
    · have hd : k / 32 = 1 := by omega
      have hm : k % 32 = k - 32 := by omega
      simp [g, hd, hm, h32]
  · rw [Nat.testBit_lt_two_pow]
    · by_cases h32 : k < 32
      · omega
      · simp only [h32, ↓reduceIte]
        exact (Nat.testBit_lt_two_pow (hb.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))).symm
    · rw [hw]
      have hbd : a + 2 ^ 32 * b < 2 ^ 64 := by
        calc
          a + 2 ^ 32 * b < 2 ^ 32 + 2 ^ 32 * b := Nat.add_lt_add_right ha _
          _ = 2 ^ 32 * (b + 1) := by ring
          _ ≤ 2 ^ 32 * 2 ^ 32 := Nat.mul_le_mul_left _ hb
          _ = 2 ^ 64 := by decide
      exact hbd.trans_le (Nat.pow_le_pow_right (by decide) (by omega))

private theorem sum_range_two_mul (n : ℕ) (g : ℕ → ℕ) :
    ∑ i ∈ range (2 * n), g i = ∑ j ∈ range n, (g (2 * j) + g (2 * j + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 2 by ring, Finset.sum_range_add, ih,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_zero, zero_add]
    ring

private theorem paired_mul_ones_extract (X M B : ℕ) (p : ℕ → ℕ)
    (hX : 0 < X) (hp_bd : ∀ j ≤ M, p j ≤ B) (hcard : (M + 1) * (M + 1) * B < X)
    (hsum_bd : ∑ j ∈ range (M + 1), p j < X) :
    ((word X (M + 1) p * word X (M + 1) (fun _ => 1)) / X ^ M) % X =
      ∑ j ∈ range (M + 1), p j := by
  have hmul_expand :
      word X (M + 1) p * word X (M + 1) (fun _ => 1) =
        ∑ u ∈ range (M + 1) ×ˢ range (M + 1), p u.1 * X ^ (u.1 + u.2) := by
    unfold word
    rw [Finset.sum_mul, Finset.sum_product]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [one_mul, pow_add]; ring
  let S := range (M + 1) ×ˢ range (M + 1)
  let S_lt := S.filter (fun u => u.1 + u.2 < M)
  let S_ge := S.filter (fun u => M ≤ u.1 + u.2)
  let S_eq := S_ge.filter (fun u => u.1 + u.2 = M)
  let S_gt := S_ge.filter (fun u => u.1 + u.2 ≠ M)
  have hsplit1 :
      ∑ u ∈ S, p u.1 * X ^ (u.1 + u.2) =
        (∑ u ∈ S_lt, p u.1 * X ^ (u.1 + u.2)) + ∑ u ∈ S_ge, p u.1 * X ^ (u.1 + u.2) := by
    simpa [S_lt, S_ge, not_lt] using
      (Finset.sum_filter_add_sum_filter_not S (fun u => u.1 + u.2 < M)
        (fun u => p u.1 * X ^ (u.1 + u.2))).symm
  have hsplit2 :
      ∑ u ∈ S_ge, p u.1 * X ^ (u.1 + u.2) =
        (∑ u ∈ S_eq, p u.1 * X ^ (u.1 + u.2)) + ∑ u ∈ S_gt, p u.1 * X ^ (u.1 + u.2) :=
    (Finset.sum_filter_add_sum_filter_not S_ge (fun u => u.1 + u.2 = M)
      (fun u => p u.1 * X ^ (u.1 + u.2))).symm
  have hL_lt : ∑ u ∈ S_lt, p u.1 * X ^ (u.1 + u.2) < X ^ M := by
    by_cases hM0 : M = 0
    · subst hM0
      have hEmp : S_lt = ∅ := by ext u; simp [S_lt]
      simp [hEmp]
    · have hMpos : 1 ≤ M := Nat.pos_of_ne_zero hM0
      have hterm_le : ∀ u ∈ S_lt, p u.1 * X ^ (u.1 + u.2) ≤ B * X ^ (M - 1) := fun u hu => by
        rw [mem_filter, mem_product, mem_range, mem_range] at hu
        exact Nat.mul_le_mul (hp_bd u.1 (by omega)) (Nat.pow_le_pow_right hX (by omega))
      have hsc : S_lt.card ≤ (M + 1) * (M + 1) := by
        calc
          S_lt.card ≤ S.card := Finset.card_filter_le _ _
          _ = (M + 1) * (M + 1) := by simp [S]
      calc
        ∑ u ∈ S_lt, p u.1 * X ^ (u.1 + u.2)
            ≤ ∑ _u ∈ S_lt, B * X ^ (M - 1) := Finset.sum_le_sum hterm_le
        _ = S_lt.card * (B * X ^ (M - 1)) := by simp
        _ ≤ ((M + 1) * (M + 1)) * (B * X ^ (M - 1)) := Nat.mul_le_mul_right _ hsc
        _ = ((M + 1) * (M + 1) * B) * X ^ (M - 1) := by ring
        _ < X * X ^ (M - 1) := Nat.mul_lt_mul_of_pos_right hcard (Nat.pow_pos hX)
        _ = X ^ M := by rw [← pow_succ', show M - 1 + 1 = M by omega]
  have hEq_sum : ∑ u ∈ S_eq, p u.1 * X ^ (u.1 + u.2) = (∑ j ∈ range (M + 1), p j) * X ^ M := by
    rw [Finset.sum_mul]
    symm
    apply Finset.sum_bij (fun j _ => (j, M - j))
    · intro j hj; rw [mem_range] at hj
      exact mem_filter.mpr
        ⟨mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr hj, mem_range.mpr (by omega)⟩, by omega⟩,
          by omega⟩
    · intro _ _ _ _ h; exact (Prod.mk.inj h).1
    · rintro ⟨j, k⟩ hjk
      rw [mem_filter, mem_filter, mem_product, mem_range, mem_range] at hjk
      exact ⟨j, mem_range.mpr hjk.1.1.1, Prod.ext rfl (by omega)⟩
    · intro j hj; rw [mem_range] at hj; rw [Nat.add_sub_of_le (by omega)]
  have hGt_dvd : X ^ (M + 1) ∣ ∑ u ∈ S_gt, p u.1 * X ^ (u.1 + u.2) := by
    apply Finset.dvd_sum; intro u hu
    rw [mem_filter, mem_filter] at hu
    have hgt : M + 1 ≤ u.1 + u.2 := by omega
    obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hgt
    exact ⟨p u.1 * X ^ r, by rw [hr, pow_add]; ring⟩
  obtain ⟨H, hH⟩ := hGt_dvd
  rw [hmul_expand, hsplit1, hsplit2, hEq_sum, hH]
  set L := ∑ u ∈ S_lt, p u.1 * X ^ (u.1 + u.2)
  set A := ∑ j ∈ range (M + 1), p j
  have hfull : L + (A * X ^ M + X ^ (M + 1) * H) = L + (A + H * X) * X ^ M := by
    rw [pow_succ]; ring
  rw [hfull, Nat.add_mul_div_right _ _ (Nat.pow_pos hX), Nat.div_eq_of_lt hL_lt, zero_add,
    Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hsum_bd]

def sumPaired32 (n w : ℕ) : ℕ :=
  let evenMask := repWord 64 n 0xffffffff
  let ones := repWord 64 n 1
  let even := w &&& evenMask
  let odd := (w >>> 32) &&& evenMask
  let paired := even + odd
  ((paired * ones) >>> (64 * (n - 1))) &&& ((1 <<< 64) - 1)

theorem sumPaired32_eq (n : ℕ) (hn : 0 < n) (hn2 : n * n * 2 ^ 25 < 2 ^ 64)
    (f : ℕ → ℕ) (hf : ∀ i < 2 * n, f i < 2 ^ 24) :
    sumPaired32 n (word (2 ^ 32) (2 * n) f) = ∑ i ∈ range (2 * n), f i := by
  dsimp only [sumPaired32]
  let q : ℕ → ℕ := fun j => f (2 * j) + 2 ^ 32 * f (2 * j + 1)
  let p : ℕ → ℕ := fun j => f (2 * j) + f (2 * j + 1)
  have hf32 : ∀ i < 2 * n, f i < 2 ^ 32 := fun i hi => (hf i hi).trans (by decide)
  have hw64 : word (2 ^ 32) (2 * n) f = word (2 ^ 64) n q := by
    unfold word
    rw [sum_range_two_mul n]
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp only [q]
    have hp1 : (2 ^ 32 : ℕ) ^ (2 * j + 1) = (2 ^ 32) ^ (2 * j) * 2 ^ 32 := by rw [pow_add, pow_one]
    have hp2 : (2 ^ 32 : ℕ) ^ (2 * j) = (2 ^ 64) ^ j := by
      rw [← pow_mul, ← pow_mul]; congr 1; ring
    rw [hp1, hp2]; ring
  have hq_bd : ∀ j < n, q j < 2 ^ 64 := fun j hj => by
    have h1 := hf32 (2 * j) (by omega)
    have h2 := hf32 (2 * j + 1) (by omega)
    dsimp only [q]; omega
  have heven_bd : ∀ j < n, f (2 * j) < 2 ^ 64 := fun j hj =>
    (hf32 (2 * j) (by omega)).trans (by decide)
  have hodd_bd : ∀ j < n, f (2 * j + 1) < 2 ^ 64 := fun j hj =>
    (hf32 (2 * j + 1) (by omega)).trans (by decide)
  have heven :
      word (2 ^ 32) (2 * n) f &&& repWord 64 n 0xffffffff =
        word (2 ^ 64) n (fun j => f (2 * j)) := by
    apply Nat.eq_of_testBit_eq; intro t
    rw [Nat.testBit_and, hw64, word_bit_eq (by decide : 0 < 64) q hq_bd,
      word_bit_eq (by decide : 0 < 64) (fun j => f (2 * j)) heven_bd,
      repWord_bit (by decide : 0xffffffff < 2 ^ 64) (by decide : 0 < 64)]
    by_cases hj : t / 64 < n
    · simp only [hj, ↓reduceIte, decide_true, Bool.true_and]
      rw [testBit_add_shift32 (hf32 _ (by omega)) (hf32 _ (by omega))]
      rw [show (0xffffffff : ℕ) = (1 <<< 32) - 1 by decide, Nat.one_shiftLeft,
        Nat.testBit_two_pow_sub_one]
      by_cases h32 : t % 64 < 32
      · simp [h32]
      · simp only [h32, ite_false, decide_false, Bool.and_false]
        exact (Nat.testBit_lt_two_pow
          ((hf32 (2 * (t / 64)) (by omega)).trans_le
            (Nat.pow_le_pow_right (by decide) (by omega)))).symm
    · simp [hj]
  have hodd :
      (word (2 ^ 32) (2 * n) f >>> 32) &&& repWord 64 n 0xffffffff =
        word (2 ^ 64) n (fun j => f (2 * j + 1)) := by
    apply Nat.eq_of_testBit_eq; intro t
    rw [Nat.testBit_and, Nat.testBit_shiftRight, hw64, word_bit_eq (by decide : 0 < 64) q hq_bd,
      word_bit_eq (by decide : 0 < 64) (fun j => f (2 * j + 1)) hodd_bd,
      repWord_bit (by decide : 0xffffffff < 2 ^ 64) (by decide : 0 < 64)]
    by_cases hj : t / 64 < n
    · simp only [hj, ↓reduceIte]
      rw [show (0xffffffff : ℕ) = (1 <<< 32) - 1 by decide, Nat.one_shiftLeft,
        Nat.testBit_two_pow_sub_one]
      by_cases h32 : t % 64 < 32
      · have hd1 : (32 + t) / 64 = t / 64 := by omega
        have hm1 : (32 + t) % 64 = t % 64 + 32 := by omega
        rw [hd1, hm1]; simp only [hj, ↓reduceIte]
        rw [testBit_add_shift32 (hf32 _ (by omega)) (hf32 _ (by omega))]
        simp [show ¬ (t % 64 + 32 < 32) by omega, h32]
      · simp only [decide_eq_false h32, Bool.and_false]
        exact (Nat.testBit_lt_two_pow
          ((hf32 (2 * (t / 64) + 1) (by omega)).trans_le
            (Nat.pow_le_pow_right (by decide) (by omega)))).symm
    · simp [hj]
  have hpaired :
      (word (2 ^ 32) (2 * n) f &&& repWord 64 n 0xffffffff) +
        ((word (2 ^ 32) (2 * n) f >>> 32) &&& repWord 64 n 0xffffffff) =
        word (2 ^ 64) n p := by
    rw [heven, hodd, word_add]
  rw [hpaired, repWord_eq_word (by decide : 0 < 64)]
  have hn_succ : n - 1 + 1 = n := by omega
  have hp_bd : ∀ j ≤ n - 1, p j ≤ 2 ^ 25 := fun j hj => by
    have h1 := hf (2 * j) (by omega)
    have h2 := hf (2 * j + 1) (by omega)
    dsimp only [p]; omega
  have hsum_eq : ∑ j ∈ range n, p j = ∑ i ∈ range (2 * n), f i := by
    rw [sum_range_two_mul n]
  have hsum_bd : ∑ j ∈ range (n - 1 + 1), p j < 2 ^ 64 := by
    rw [hn_succ]
    calc
      ∑ j ∈ range n, p j ≤ ∑ _j ∈ range n, 2 ^ 25 :=
        Finset.sum_le_sum fun j hj => hp_bd j (by have := mem_range.mp hj; omega)
      _ = n * 2 ^ 25 := by simp
      _ ≤ n * n * 2 ^ 25 := by
        refine Nat.mul_le_mul_right _ ?_
        exact Nat.le_mul_of_pos_right n hn
      _ < 2 ^ 64 := hn2
  have hcard : (n - 1 + 1) * (n - 1 + 1) * 2 ^ 25 < 2 ^ 64 := by
    rw [hn_succ]; exact hn2
  rw [show (1 <<< 64 : ℕ) - 1 = 2 ^ 64 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod,
    Nat.shiftRight_eq_div_pow, pow_mul 2 64 (n - 1)]
  calc
    (word (2 ^ 64) n p * word (2 ^ 64) n (fun _ => 1)) / (2 ^ 64) ^ (n - 1) % 2 ^ 64
        = (word (2 ^ 64) (n - 1 + 1) p * word (2 ^ 64) (n - 1 + 1) (fun _ => 1)) /
            (2 ^ 64) ^ (n - 1) % 2 ^ 64 := by rw [hn_succ]
    _ = ∑ j ∈ range (n - 1 + 1), p j :=
        paired_mul_ones_extract (2 ^ 64) (n - 1) (2 ^ 25) p (by decide) hp_bd hcard hsum_bd
    _ = ∑ i ∈ range (2 * n), f i := by rw [hn_succ, hsum_eq]

def sumFast32 (w : ℕ) : ℕ :=
  let even := w &&& evenMask64_16384
  let odd := (w >>> 32) &&& evenMask64_16384
  let paired := even + odd
  ((paired * ones64_16384) >>> (64 * 16383)) &&& ((1 <<< 64) - 1)

theorem sumFast32_eq (f : ℕ → ℕ) (hf : ∀ i < 32768, f i < 2 ^ 24) :
    sumFast32 (word (2 ^ 32) 32768 f) = ∑ i ∈ range 32768, f i := by
  have heq : sumFast32 (word (2 ^ 32) 32768 f) = sumPaired32 16384 (word (2 ^ 32) (2 * 16384) f) := by
    unfold sumFast32 sumPaired32 evenMask64_16384 ones64_16384
    rfl
  rw [heq]
  exact sumPaired32_eq 16384 (by decide) (by decide) f hf

/-! ## Section 3: Block Profiles, Binary-Tree Check, & Convolution Envelopes -/

def BlockProfile (L : ℕ) (f s m : ℕ → ℕ) : Prop :=
  (∀ p, (∑ r ∈ range L, f (L * p + r)) ≤ s p) ∧ (∀ i, f i ≤ m (i / L))

def cut (N : ℕ) (f : ℕ → ℕ) (i : ℕ) : ℕ :=
  if i < N then f i else 0

def checkChunksTree32 (nChunks : ℕ) (s m : ℕ → ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, c, w =>
    if nChunks ≤ c then true
    else word32AllLe32768 (m c) w && Nat.ble (sumFast32 w) (s c)
  | d + 1, base, w =>
    let half := 32 * 32768 * 2 ^ d
    let mask := (1 <<< half) - 1
    checkChunksTree32 nChunks s m d base (w &&& mask) &&
      checkChunksTree32 nChunks s m d (base + 2 ^ d) (w >>> half)

theorem checkChunksTree32_sound (dMax nChunks : ℕ) (s m : ℕ → ℕ)
    (hnC : nChunks ≤ 2 ^ dMax) (hm : ∀ c < nChunks, m c < 2 ^ 24)
    (f : ℕ → ℕ) (N : ℕ) (hN : N ≤ nChunks * 32768) (hf : ∀ i < N, f i < 2 ^ 32)
    (hw : ∀ w, w = word (2 ^ 32) N f → checkChunksTree32 nChunks s m dMax 0 w = true) :
    BlockProfile 32768 (cut N f) s m := by
  have hgen :
      ∀ d base (g : ℕ → ℕ), (∀ i < 32768 * 2 ^ d, g i < 2 ^ 32) →
        checkChunksTree32 nChunks s m d base (word (2 ^ 32) (32768 * 2 ^ d) g) = true →
        ∀ c, base ≤ c → c < base + 2 ^ d → c < nChunks →
          (∑ i ∈ range 32768, g (32768 * (c - base) + i)) ≤ s c ∧
            ∀ i < 32768, g (32768 * (c - base) + i) ≤ m c := by
    intro d; induction d with
    | zero =>
      intro base g hg hok c hc1 hc2 hcn
      have hcb : c = base := by omega
      subst hcb
      simp only [checkChunksTree32, show ¬ nChunks ≤ c by omega, ite_false,
        Bool.and_eq_true, Nat.ble_eq, pow_zero, mul_one] at hok
      simp only [Nat.sub_self, Nat.mul_zero, Nat.zero_add]
      have hle_m := word32AllLe32768_sound (hm c hcn) g (fun i hi => hg i (by omega)) hok.1
      have h24 : ∀ i < 32768, g i < 2 ^ 24 := fun i hi => (hle_m i hi).trans_lt (hm c hcn)
      refine ⟨?_, hle_m⟩
      rw [← sumFast32_eq g h24]
      exact hok.2
    | succ d ih =>
      intro base g hg hok c hc1 hc2 hcn
      simp only [checkChunksTree32, Bool.and_eq_true] at hok
      set half := 32 * 32768 * 2 ^ d
      have hsplit :
          word (2 ^ 32) (32768 * 2 ^ (d + 1)) g =
            word (2 ^ 32) (32768 * 2 ^ d) g +
              word (2 ^ 32) (32768 * 2 ^ d) (fun i => g (32768 * 2 ^ d + i)) * 2 ^ half := by
        rw [show 32768 * 2 ^ (d + 1) = 32768 * 2 ^ d + 32768 * 2 ^ d by ring]
        simpa only [half, mul_assoc] using word_double (w := 32) (m := 32768 * 2 ^ d) g
      have hlo_bd : word (2 ^ 32) (32768 * 2 ^ d) g < 2 ^ half := by
        have hb := word_bound (2 ^ 32) (32768 * 2 ^ d) g (by decide) fun i hi => hg i (by omega)
        rw [← pow_mul, ← mul_assoc] at hb
        exact hb
      rw [hsplit, Nat.one_shiftLeft, Nat.and_two_pow_sub_one_eq_mod,
        Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlo_bd,
        Nat.shiftRight_eq_div_pow, Nat.add_mul_div_right _ _ (Nat.two_pow_pos half),
        Nat.div_eq_of_lt hlo_bd, zero_add] at hok
      by_cases hlt : c < base + 2 ^ d
      · exact ih base g (fun i hi => hg i (by omega)) hok.1 c hc1 hlt hcn
      · have ihR := ih (base + 2 ^ d) (fun i => g (32768 * 2 ^ d + i))
          (fun i hi => hg _ (by omega)) hok.2 c (by omega) (by omega) hcn
        have hidx : ∀ i, 32768 * 2 ^ d + (32768 * (c - (base + 2 ^ d)) + i) = 32768 * (c - base) + i := by
          intro i
          have hge : base + 2 ^ d ≤ c := by omega
          calc
            32768 * 2 ^ d + (32768 * (c - (base + 2 ^ d)) + i)
                = 32768 * (2 ^ d + (c - (base + 2 ^ d))) + i := by ring
            _ = 32768 * (c - base) + i := by
                rw [show 2 ^ d + (c - (base + 2 ^ d)) = c - base by omega]
        simpa only [hidx] using ihR
  have hn_bd : N ≤ 32768 * 2 ^ dMax := by
    calc
      N ≤ nChunks * 32768 := hN
      _ ≤ 2 ^ dMax * 32768 := Nat.mul_le_mul_right 32768 hnC
      _ = 32768 * 2 ^ dMax := mul_comm _ _
  have hcut_word : word (2 ^ 32) N f = word (2 ^ 32) (32768 * 2 ^ dMax) (cut N f) := by
    unfold word
    obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hn_bd
    rw [hr, Finset.sum_range_add]
    have hz : ∑ x ∈ range r, cut N f (N + x) * (2 ^ 32) ^ (N + x) = 0 := by
      apply Finset.sum_eq_zero; intro x _; simp [cut, show ¬ N + x < N by omega]
    rw [hz, add_zero]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [mem_range] at hi; simp [cut, hi]
  have hcut_bd : ∀ i < 32768 * 2 ^ dMax, cut N f i < 2 ^ 32 := fun i _ => by
    by_cases hi : i < N
    · simpa [cut, hi] using hf i hi
    · simp [cut, hi]
  have hok0 := hw (word (2 ^ 32) N f) rfl
  rw [hcut_word] at hok0
  have hall := hgen dMax 0 (cut N f) hcut_bd hok0
  constructor
  · intro p
    by_cases hpc : p < nChunks
    · simpa using (hall p (Nat.zero_le _) (by omega) hpc).1
    · apply le_of_eq_of_le _ (Nat.zero_le _)
      apply Finset.sum_eq_zero; intro i hi; rw [mem_range] at hi
      simp [cut, show ¬ 32768 * p + i < N by omega]
  · intro i
    by_cases hpc : i / 32768 < nChunks
    · simpa only [Nat.sub_zero, Nat.div_add_mod] using
        (hall (i / 32768) (Nat.zero_le _) (by omega) hpc).2 (i % 32768)
          (Nat.mod_lt _ (by decide))
    · have hle : 32768 * nChunks ≤ i :=
        (Nat.mul_le_mul_left 32768 (Nat.le_of_not_lt hpc)).trans (Nat.mul_div_le i 32768)
      have hzero : cut N f i = 0 := by simp [cut, show ¬ i < N by omega]
      rw [hzero]; exact Nat.zero_le _

def boundConv (s1 m1 s2 m2 : ℕ → ℕ) (t : ℕ) : ℕ :=
  let b1 := ∑ p ∈ range (t + 1), s1 p * (m2 (t - p) + (if 1 ≤ t - p then m2 (t - p - 1) else 0))
  let b2 := ∑ q ∈ range (t + 1), s2 q * (m1 (t - q) + (if 1 ≤ t - q then m1 (t - q - 1) else 0))
  min b1 b2

def boundSumConv (s1 s2 : ℕ → ℕ) (t : ℕ) : ℕ :=
  ∑ p ∈ range (t + 1), s1 p * (s2 (t - p) + (if 1 ≤ t - p then s2 (t - p - 1) else 0))

theorem boundConv_le {L : ℕ} (hL : 0 < L) {f1 f2 s1 m1 s2 m2 : ℕ → ℕ}
    (hp1 : BlockProfile L f1 s1 m1) (hp2 : BlockProfile L f2 s2 m2) (i : ℕ) :
    (∑ v ∈ antidiagonal i, f1 v.1 * f2 v.2) ≤ boundConv s1 m1 s2 m2 (i / L) := by
  set t := i / L
  have hbound_dir :
      ∀ (fa fb sa ma sb mb : ℕ → ℕ),
        BlockProfile L fa sa ma → BlockProfile L fb sb mb →
        (∑ v ∈ antidiagonal i, fa v.1 * fb v.2) ≤
          ∑ p ∈ range (t + 1), sa p * (mb (t - p) + (if 1 ≤ t - p then mb (t - p - 1) else 0)) := by
    intro fa fb sa ma sb mb hpa hpb
    have hsplit : (∑ v ∈ antidiagonal i, fa v.1 * fb v.2) = ∑ a ∈ range (i + 1), fa a * fb (i - a) :=
      Nat.sum_antidiagonal_eq_sum_range_succ (fun x y => fa x * fb y) i
    have hilt : i < L * (t + 1) := by
      simpa [t, Nat.succ_eq_add_one] using Nat.lt_mul_div_succ i hL
    have hsub :
        (∑ a ∈ range (i + 1), fa a * fb (i - a)) ≤
          ∑ a ∈ range (L * (t + 1)), fa a * fb (i - a) := by
      apply Finset.sum_le_sum_of_subset
      intro a ha; rw [mem_range] at ha ⊢; omega
    have hgrp :
        (∑ a ∈ range (L * (t + 1)), fa a * fb (i - a)) =
          ∑ p ∈ range (t + 1), ∑ r ∈ range L, fa (L * p + r) * fb (i - (L * p + r)) := by
      clear hsub hsplit
      induction (t + 1) with
      | zero => simp
      | succ n ih => rw [Finset.sum_range_succ, ← ih, Nat.mul_succ, Finset.sum_range_add]
    rw [hsplit]
    refine hsub.trans (hgrp.le.trans ?_)
    apply Finset.sum_le_sum
    intro p hp; rw [mem_range] at hp
    have hpt : p ≤ t := by omega
    have hterm :
        ∀ r ∈ range L, fa (L * p + r) * fb (i - (L * p + r)) ≤
          fa (L * p + r) * (mb (t - p) + (if 1 ≤ t - p then mb (t - p - 1) else 0)) := by
      intro r hr; rw [mem_range] at hr
      apply Nat.mul_le_mul_left
      have hit_lo : L * t ≤ i := Nat.mul_div_le i L
      have hsplit_t : L * p + L * (t - p) = L * t := by
        rw [← Nat.mul_add, Nat.add_sub_of_le hpt]
      by_cases ha_le : L * p + r ≤ i
      · set b := i - (L * p + r)
        have hb_hi : b < L * (t - p + 1) := by
          have : L * p + L * (t - p + 1) = L * (t + 1) := by
            rw [← Nat.mul_add]; congr 1; omega
          omega
        have hb_div_le : b / L ≤ t - p :=
          Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hL).mpr (by rw [mul_comm] at hb_hi; exact hb_hi))
        have hq : b / L = t - p ∨ (1 ≤ t - p ∧ b / L = t - p - 1) := by
          by_cases h1 : b / L = t - p
          · exact Or.inl h1
          · have hlt_tp : b / L < t - p := lt_of_le_of_ne hb_div_le h1
            have h1tp : 1 ≤ t - p := Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le _) hlt_tp)
            right; refine ⟨h1tp, ?_⟩
            have hL1 : L * (t - p - 1) + L = L * (t - p) := by
              rw [← Nat.mul_add_one, Nat.sub_add_cancel h1tp]
            have hb_lo : (t - p - 1) * L ≤ b := by
              rw [mul_comm (t - p - 1) L]
              omega
            have hlow_div : t - p - 1 ≤ b / L := (Nat.le_div_iff_mul_le hL).mpr hb_lo
            omega
        rcases hq with hb | ⟨hle1, hb⟩
        · have hle := hpb.2 b
          rw [hb] at hle
          exact hle.trans (Nat.le_add_right _ _)
        · have hle := hpb.2 b
          rw [hb] at hle
          simp only [hle1, ↓reduceIte]
          exact hle.trans (Nat.le_add_left _ _)
      · have hzero : i - (L * p + r) = 0 := Nat.sub_eq_zero_of_le (by omega)
        have hb0 := hpb.2 0
        rw [Nat.zero_div] at hb0
        have hp_eq : p = t := by
          have hilt_p : i < L * (p + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
          have hdiv_p : i / L < p + 1 := (Nat.div_lt_iff_lt_mul hL).mpr (by rw [mul_comm]; exact hilt_p)
          change t < p + 1 at hdiv_p
          omega
        rw [hzero, hp_eq, Nat.sub_self]
        exact hb0.trans (Nat.le_add_right _ _)
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [← Finset.sum_mul]
    exact Nat.mul_le_mul_right _ (hpa.1 p)
  apply le_min
  · exact hbound_dir f1 f2 s1 m1 s2 m2 hp1 hp2
  · have hsym : (∑ v ∈ antidiagonal i, f1 v.1 * f2 v.2) = ∑ v ∈ antidiagonal i, f2 v.1 * f1 v.2 := by
      refine Finset.sum_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
      · rintro ⟨a, b⟩ hab; simp only [HasAntidiagonal.mem_antidiagonal] at hab ⊢; omega
      · rintro ⟨a1, b1⟩ _ ⟨a2, b2⟩ _ h; simp_all
      · rintro ⟨a, b⟩ hab
        exact ⟨(b, a), by simp only [HasAntidiagonal.mem_antidiagonal] at hab ⊢; omega, rfl⟩
      · rintro ⟨a, b⟩ _; ring
    rw [hsym]
    exact hbound_dir f2 f1 s2 m2 s1 m1 hp2 hp1

theorem boundSumConv_le {L : ℕ} (hL : 0 < L) {f1 f2 s1 m1 s2 m2 : ℕ → ℕ}
    (hp1 : BlockProfile L f1 s1 m1) (hp2 : BlockProfile L f2 s2 m2) (t : ℕ) :
    (∑ j ∈ range L, ∑ v ∈ antidiagonal (L * t + j), f1 v.1 * f2 v.2) ≤ boundSumConv s1 s2 t := by
  have h1 :
      ∀ j ∈ range L,
        (∑ v ∈ antidiagonal (L * t + j), f1 v.1 * f2 v.2) =
          ∑ a ∈ range (L * (t + 1)), if a ≤ L * t + j then f1 a * f2 (L * t + j - a) else 0 := by
    intro j hj; rw [mem_range] at hj
    rw [Nat.sum_antidiagonal_eq_sum_range_succ (fun x y => f1 x * f2 y)]
    conv_rhs => rw [← Finset.sum_filter]
    symm
    apply Finset.sum_bij (fun x _ => x)
    · intro x hx; rw [mem_filter, mem_range] at hx; rw [mem_range]; omega
    · intro _ _ _ _ h; exact h
    · intro x hx; rw [mem_range] at hx
      exact ⟨x, mem_filter.mpr ⟨mem_range.mpr (by nlinarith), by omega⟩, rfl⟩
    · intro _ _; rfl
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  have hgrp :
      ∀ g : ℕ → ℕ, (∑ a ∈ range (L * (t + 1)), g a) =
        ∑ p ∈ range (t + 1), ∑ r ∈ range L, g (L * p + r) := by
    intro g; induction (t + 1) with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, ← ih, Nat.mul_succ, Finset.sum_range_add]
  rw [hgrp]
  apply Finset.sum_le_sum
  intro p hp; rw [mem_range] at hp
  have hpt : p ≤ t := by omega
  have hinner :
      ∀ r ∈ range L,
        (∑ j ∈ range L, if L * p + r ≤ L * t + j then f1 (L * p + r) * f2 (L * t + j - (L * p + r)) else 0) ≤
          f1 (L * p + r) * (s2 (t - p) + (if 1 ≤ t - p then s2 (t - p - 1) else 0)) := by
    intro r hr; rw [mem_range] at hr
    have hite :
        ∀ j ∈ range L,
          (if L * p + r ≤ L * t + j then f1 (L * p + r) * f2 (L * t + j - (L * p + r)) else 0) =
            f1 (L * p + r) * (if L * p + r ≤ L * t + j then f2 (L * t + j - (L * p + r)) else 0) := by
      intro j _; split_ifs <;> ring
    rw [Finset.sum_congr rfl hite, ← Finset.mul_sum]
    apply Nat.mul_le_mul_left
    let S1 := (range L).image (fun u => L * (t - p) + u)
    let S2 := if 1 ≤ t - p then (range L).image (fun u => L * (t - p - 1) + u) else ∅
    have hleS :
        (∑ j ∈ range L, if L * p + r ≤ L * t + j then f2 (L * t + j - (L * p + r)) else 0) ≤
          ∑ b ∈ S1 ∪ S2, f2 b := by
      rw [← Finset.sum_filter]
      have hinj :
          Set.InjOn (fun j => L * t + j - (L * p + r))
            ↑((range L).filter (fun j => L * p + r ≤ L * t + j)) := by
        intro j1 hj1 j2 hj2 heq
        rw [Finset.mem_coe, mem_filter] at hj1 hj2
        dsimp only at heq
        omega
      rw [← Finset.sum_image hinj]
      apply Finset.sum_le_sum_of_subset
      intro b hb
      rcases mem_image.mp hb with ⟨j, hj, rfl⟩
      rw [mem_filter, mem_range] at hj
      set b0 := L * t + j - (L * p + r)
      have hq : b0 / L = t - p ∨ (1 ≤ t - p ∧ b0 / L = t - p - 1) := by
        have hsplit_t : L * p + L * (t - p) = L * t := by rw [← Nat.mul_add, Nat.add_sub_of_le hpt]
        have hb0_hi : b0 < L * (t - p + 1) := by
          rw [Nat.mul_add, Nat.mul_one]
          omega
        have hb0_div_le : b0 / L ≤ t - p :=
          Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hL).mpr (by rw [mul_comm] at hb0_hi; exact hb0_hi))
        by_cases h1 : b0 / L = t - p
        · exact Or.inl h1
        · have hlt_tp : b0 / L < t - p := lt_of_le_of_ne hb0_div_le h1
          have h1tp : 1 ≤ t - p := Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le _) hlt_tp)
          right; refine ⟨h1tp, ?_⟩
          have hb0_lo : (t - p - 1) * L ≤ b0 := by
            have hsub1 : (t - p - 1) * L + L = (t - p) * L := by
              rw [← Nat.add_one_mul, Nat.sub_add_cancel h1tp]
            have hmul_tp : L * p + (t - p) * L = L * t := by
              rw [mul_comm (t - p) L]; exact hsplit_t
            omega
          have hdiv_ge : t - p - 1 ≤ b0 / L := (Nat.le_div_iff_mul_le hL).mpr hb0_lo
          omega
      rcases hq with hdiv | ⟨hle1, hdiv⟩
      · exact mem_union_left _
          (mem_image.mpr ⟨b0 % L, mem_range.mpr (Nat.mod_lt _ hL), by rw [← hdiv, Nat.div_add_mod]⟩)
      · exact mem_union_right _ (by
          dsimp only [S2]; simp only [hle1, ↓reduceIte]
          exact mem_image.mpr ⟨b0 % L, mem_range.mpr (Nat.mod_lt _ hL), by rw [← hdiv, Nat.div_add_mod]⟩)
    have hunion : ∑ b ∈ S1 ∪ S2, f2 b ≤ ∑ b ∈ S1, f2 b + ∑ b ∈ S2, f2 b :=
      (Nat.le_add_right _ (∑ b ∈ S1 ∩ S2, f2 b)).trans (Finset.sum_union_inter (f := f2)).le
    refine hleS.trans (hunion.trans (Nat.add_le_add ?_ ?_))
    · rw [Finset.sum_image (by intro a _ b _ h; dsimp only at h; omega)]
      exact hp2.1 (t - p)
    · dsimp only [S2]; split_ifs with hle1
      · rw [Finset.sum_image (by intro a _ b _ h; dsimp only at h; omega)]
        exact hp2.1 (t - p - 1)
      · simp
  refine (Finset.sum_le_sum hinner).trans ?_
  rw [← Finset.sum_mul]
  exact Nat.mul_le_mul_right _ (hp1.1 p)

/-! ## Section 4: Truncated ZMod Convolution & Signed-Folding Multi-Channel Recovery -/

def signedLow (mask : ℕ) : ℤ → ℕ
  | .ofNat x => x &&& mask
  | .negSucc x => mask - (x &&& mask)

theorem signedLow_eq_emod (W : ℕ) (z : ℤ) :
    (signedLow (2 ^ W - 1) z : ℤ) = z % ((2 ^ W : ℕ) : ℤ) := by
  cases z with
  | ofNat n =>
    simp only [signedLow, Int.ofNat_eq_natCast, Nat.and_two_pow_sub_one_eq_mod]
    norm_cast
  | negSucc n =>
    simp only [signedLow, Nat.and_two_pow_sub_one_eq_mod]
    have hlt : n % 2 ^ W < 2 ^ W := Nat.mod_lt _ (Nat.two_pow_pos W)
    have hle : n % 2 ^ W ≤ 2 ^ W - 1 := by omega
    rw [Int.natCast_sub hle, Int.negSucc_eq]
    have hm : -(n + 1 : ℤ) % (2 ^ W : ℕ) = (2 ^ W - 1 : ℕ) - (n % 2 ^ W : ℕ) := by
      have hdiv := Nat.div_add_mod n (2 ^ W)
      have hq :
          -(n + 1 : ℤ) = -((n / 2 ^ W : ℕ) + 1 : ℤ) * (2 ^ W : ℕ) + ((2 ^ W - 1 : ℕ) - (n % 2 ^ W : ℕ)) := by
        push_cast [Nat.one_le_two_pow]
        linarith [show ((2 ^ W : ℕ) : ℤ) * (n / 2 ^ W : ℕ) + (n % 2 ^ W : ℕ) = n by exact_mod_cast hdiv]
      rw [hq, add_comm _ (((2 ^ W - 1 : ℕ) : ℤ) - (n % 2 ^ W : ℕ)),
        Int.add_mul_emod_self_right, Int.emod_eq_of_lt]
      · omega
      · rw [Int.natCast_sub Nat.one_le_two_pow, Nat.cast_one]
        have h0 : (0 : ℤ) ≤ (n % 2 ^ W : ℕ) := Int.natCast_nonneg _
        linarith
    simpa [Nat.cast_sub Nat.one_le_two_pow] using hm.symm

def evalWordZ (w n : ℕ) (f : ℕ → ℤ) : ℤ :=
  ∑ i ∈ range n, f i * (2 ^ w : ℤ) ^ i

theorem evalWordZ_mul (w n : ℕ) (f g : ℕ → ℤ) :
    evalWordZ w n f * evalWordZ w n g ≡
      evalWordZ w n (fun k => ∑ v ∈ antidiagonal k, f v.1 * g v.2) [ZMOD (2 ^ (w * n) : ℕ)] := by
  classical
  set R : ℤ := 2 ^ w
  have hRn : ((2 ^ (w * n) : ℕ) : ℤ) = R ^ n := by push_cast; rw [← pow_mul]
  rw [hRn]
  have hexp :
      evalWordZ w n f * evalWordZ w n g =
        ∑ i ∈ range n, ∑ j ∈ range n, (f i * g j) * R ^ (i + j) := by
    simp only [evalWordZ, show (2 ^ w : ℤ) = R from rfl]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [pow_add]; ring
  rw [Int.modEq_iff_dvd]
  have hdiff :
      evalWordZ w n (fun k => ∑ v ∈ antidiagonal k, f v.1 * g v.2) - evalWordZ w n f * evalWordZ w n g =
        ∑ p ∈ (range n ×ˢ range n).filter (fun ij => n ≤ ij.1 + ij.2), -(f p.1 * g p.2 * R ^ (p.1 + p.2)) := by
    rw [hexp, ← Finset.sum_product']
    have hlow :
        evalWordZ w n (fun k => ∑ v ∈ antidiagonal k, f v.1 * g v.2) =
          ∑ p ∈ (range n ×ˢ range n).filter (fun ij => ij.1 + ij.2 < n), (f p.1 * g p.2) * R ^ (p.1 + p.2) := by
      unfold evalWordZ
      simp_rw [show (2 ^ w : ℤ) = R from rfl, Finset.sum_mul]
      trans ∑ x ∈ (range n).sigma (fun k => antidiagonal k), (f x.2.1 * g x.2.2) * R ^ x.1
      · rw [Finset.sum_sigma']
      apply Finset.sum_bij (fun x _ => x.2)
      · rintro ⟨k, v1, v2⟩ hkv
        have hkv' := hkv
        simp only [mem_sigma, mem_range, HasAntidiagonal.mem_antidiagonal] at hkv'
        dsimp only
        exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr (by omega), mem_range.mpr (by omega)⟩, by omega⟩
      · rintro ⟨k1, a1, b1⟩ h1 ⟨k2, a2, b2⟩ h2 heq
        have h1' := h1; have h2' := h2
        simp only [mem_sigma, HasAntidiagonal.mem_antidiagonal] at h1' h2'
        simp only [Prod.mk.injEq] at heq
        rcases heq with ⟨rfl, rfl⟩
        obtain rfl : k1 = k2 := by omega
        rfl
      · rintro ⟨a, b⟩ hab
        have hab' := hab
        simp only [mem_filter, mem_product, mem_range] at hab'
        exact ⟨⟨a + b, (a, b)⟩, mem_sigma.mpr ⟨mem_range.mpr hab'.2, HasAntidiagonal.mem_antidiagonal.mpr rfl⟩, rfl⟩
      · rintro ⟨k, a, b⟩ hkv
        have hkv' := hkv
        simp only [mem_sigma, HasAntidiagonal.mem_antidiagonal] at hkv'
        dsimp only; rw [hkv'.2]
    have hpart := Finset.sum_filter_add_sum_filter_not (range n ×ˢ range n) (fun ij => ij.1 + ij.2 < n)
      (fun p => f p.1 * g p.2 * R ^ (p.1 + p.2))
    simp only [not_lt] at hpart
    rw [hlow, ← hpart]
    simp [Finset.sum_neg_distrib]
  rw [hdiff]
  apply Finset.dvd_sum
  rintro ⟨a, b⟩ hab
  have hle : n ≤ a + b := (mem_filter.mp hab).2
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
  rw [hd, pow_add]
  exact ⟨-(f a * g b * R ^ d), by ring⟩

theorem mod_mul_recover (w n m : ℕ) (r : ℕ → ℕ) (hr : ∀ i < n, m * r i < 2 ^ w)
    (hm : 0 < m) (Z : ℤ)
    (hcon : Z ≡ ∑ i ∈ range n, ((m * r i : ℕ) : ℤ) * (2 ^ w : ℤ) ^ i [ZMOD (2 ^ (w * n) : ℕ)]) :
    signedLow ((1 <<< (w * n)) - 1) Z / m = word (2 ^ w) n r := by
  have hsum_nonneg : 0 ≤ ∑ i ∈ range n, ((m * r i : ℕ) : ℤ) * (2 ^ w : ℤ) ^ i :=
    Finset.sum_nonneg fun _ _ => by positivity
  have hsum_lt : (∑ i ∈ range n, ((m * r i : ℕ) : ℤ) * (2 ^ w : ℤ) ^ i) < (2 ^ (w * n) : ℕ) := by
    have hb := word_bound (2 ^ w) n (fun i => m * r i) (Nat.two_pow_pos w) hr
    rw [← pow_mul] at hb
    exact_mod_cast hb
  rw [Nat.one_shiftLeft] at *
  have heq : Z % ((2 ^ (w * n) : ℕ) : ℤ) = ∑ i ∈ range n, ((m * r i : ℕ) : ℤ) * (2 ^ w : ℤ) ^ i := by
    rw [hcon, Int.emod_eq_of_lt hsum_nonneg hsum_lt]
  have hnat : signedLow (2 ^ (w * n) - 1) Z = ∑ i ∈ range n, (m * r i) * (2 ^ w) ^ i := by
    have hL :
        ((signedLow (2 ^ (w * n) - 1) Z : ℕ) : ℤ) =
          ((∑ i ∈ range n, (m * r i) * (2 ^ w) ^ i : ℕ) : ℤ) := by
      rw [signedLow_eq_emod, heq]; push_cast; rfl
    exact_mod_cast hL
  rw [hnat]
  have hm_sum : (∑ i ∈ range n, (m * r i) * (2 ^ w) ^ i) = m * word (2 ^ w) n r := by
    unfold word; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [hm_sum, Nat.mul_div_right _ hm]

theorem walshMod8_algebra (s1 s2 s3 e1 e3 e5 e7 b1 b3 b5 b7 : ℤ) :
    (e1 + e3 + e5 + e7) * (b1 + b3 + b5 + b7) +
      s1 * ((2 * (e1 + e5) - (e1 + e3 + e5 + e7)) * (2 * (b1 + b5) - (b1 + b3 + b5 + b7))) +
      s2 * (((e1 + e3 + e5 + e7) - 2 * (e3 + e5)) * ((b1 + b3 + b5 + b7) - 2 * (b3 + b5))) +
      s3 * ((2 * (e1 + e3) - (e1 + e3 + e5 + e7)) * (2 * (b1 + b3) - (b1 + b3 + b5 + b7))) =
      s1 * (e1 + e5 - e3 - e7) * (b1 + b5 - b3 - b7) +
      s2 * (e1 + e7 - e3 - e5) * (b1 + b7 - b3 - b5) +
      s3 * (e1 + e3 - e5 - e7) * (b1 + b3 - b5 - b7) +
      (e1 + e3 + e5 + e7) * (b1 + b3 + b5 + b7) := by
  ring

theorem crtMod10_algebra (sn crr css v1 v3 v7 v9 u1 u3 u7 u9 : ℤ) :
    (v1 + v3 + v7 + v9) * (u1 + u3 + u7 + u9) +
      sn * (((v1 + v3 + v7 + v9) - 2 * (v3 + v7)) * ((u1 + u3 + u7 + u9) - 2 * (u3 + u7))) +
      crr * ((2 * v1 + v3 + v7 - (v1 + v3 + v7 + v9)) * (2 * u1 + u3 + u7 - (u1 + u3 + u7 + u9)) -
             (v3 - v7) * (u3 - u7)) +
      css * ((2 * v1 + 2 * v3 - (v1 + v3 + v7 + v9)) * (2 * u1 + 2 * u3 - (u1 + u3 + u7 + u9)) -
             (2 * v1 + v3 + v7 - (v1 + v3 + v7 + v9)) * (2 * u1 + u3 + u7 - (u1 + u3 + u7 + u9)) -
             (v3 - v7) * (u3 - u7)) =
      (v1 + v3 + v7 + v9) * (u1 + u3 + u7 + u9) +
      sn * (v1 + v9 - v3 - v7) * (u1 + u9 - u3 - u7) +
      crr * ((v1 - v9) * (u1 - u9) - (v3 - v7) * (u3 - u7)) +
      css * ((v1 + v3 - v7 - v9) * (u1 + u3 - u7 - u9) - (v1 - v9) * (u1 - u9) - (v3 - v7) * (u3 - u7)) := by
  ring

private theorem evalWordZ_linear (w M : ℕ) (α β : ℤ) (f g : ℕ → ℤ) :
    α * evalWordZ w M f + β * evalWordZ w M g = evalWordZ w M (fun i => α * f i + β * g i) := by
  unfold evalWordZ
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun _ _ => by ring

private theorem word_cast_eval (w M : ℕ) (g : ℕ → ℕ) :
    (word (2 ^ w) M g : ℤ) = evalWordZ w M (fun i => (g i : ℤ)) := by
  unfold word evalWordZ; push_cast; rfl

theorem walshMod8_packed_recover {w M : ℕ}
    (e1 e3 e5 e7 b1 b3 b5 b7 : ℕ → ℕ)
    (eall ball : ℕ → ℕ)
    (he : ∀ i, eall i = e1 i + e3 i + e5 i + e7 i)
    (hb : ∀ i, ball i = b1 i + b3 i + b5 i + b7 i)
    (hc_bd : ∀ i < M, 4 * (∑ v ∈ antidiagonal i, eall v.1 * ball v.2) < 2 ^ w) :
    let wa := word (2 ^ w) M ball
    let wc := word (2 ^ w) M eall
    let wb1 := word (2 ^ w) M b1
    let wb3 := word (2 ^ w) M b3
    let wb5 := word (2 ^ w) M b5
    let we1 := word (2 ^ w) M e1
    let we3 := word (2 ^ w) M e3
    let we5 := word (2 ^ w) M e5
    let mask := (1 <<< (w * M)) - 1
    let ti : ℤ := ((wc * wa : ℕ) : ℤ)
    let d1 : ℤ := (2 * ((we1 : ℤ) + (we5 : ℤ)) - (wc : ℤ)) * (2 * ((wb1 : ℤ) + (wb5 : ℤ)) - (wa : ℤ))
    let d2 : ℤ := ((wc : ℤ) - 2 * ((we3 : ℤ) + (we5 : ℤ))) * ((wa : ℤ) - 2 * ((wb3 : ℤ) + (wb5 : ℤ)))
    let d3 : ℤ := (2 * ((we1 : ℤ) + (we3 : ℤ)) - (wc : ℤ)) * (2 * ((wb1 : ℤ) + (wb3 : ℤ)) - (wa : ℤ))
    (wc * wa &&& mask = word (2 ^ w) M (fun i => Finset.sum (antidiagonal i) fun (v : ℕ × ℕ) => eall v.1 * ball v.2)) ∧
      (signedLow mask (ti + d1 + d2 + d3) >>> 2 =
        word (2 ^ w) M (fun i => Finset.sum (antidiagonal i) fun (v : ℕ × ℕ) =>
          e1 v.1 * b1 v.2 + e3 v.1 * b3 v.2 + e5 v.1 * b5 v.2 + e7 v.1 * b7 v.2)) ∧
      (signedLow mask (ti - d1 - d2 + d3) >>> 2 =
        word (2 ^ w) M (fun i => Finset.sum (antidiagonal i) fun (v : ℕ × ℕ) =>
          e1 v.1 * b3 v.2 + e3 v.1 * b1 v.2 + e5 v.1 * b7 v.2 + e7 v.1 * b5 v.2)) ∧
      (signedLow mask (ti + d1 - d2 - d3) >>> 2 =
        word (2 ^ w) M (fun i => Finset.sum (antidiagonal i) fun (v : ℕ × ℕ) =>
          e1 v.1 * b5 v.2 + e5 v.1 * b1 v.2 + e3 v.1 * b7 v.2 + e7 v.1 * b3 v.2)) := by
  dsimp only
  have hall_word :
      (word (2 ^ w) M eall * word (2 ^ w) M ball &&& ((1 <<< (w * M)) - 1)) =
        word (2 ^ w) M (fun i => Finset.sum (antidiagonal i) fun (v : ℕ × ℕ) => eall v.1 * ball v.2) := by
    have hz :
        ((word (2 ^ w) M eall * word (2 ^ w) M ball : ℕ) : ℤ) ≡
          ∑ i ∈ range M, ((1 * (Finset.sum (antidiagonal i) fun (v : ℕ × ℕ) => eall v.1 * ball v.2) : ℕ) : ℤ) * (2 ^ w : ℤ) ^ i
            [ZMOD (2 ^ (w * M) : ℕ)] := by
      rw [Nat.cast_mul, word_cast_eval, word_cast_eval]
      refine (evalWordZ_mul w M _ _).trans ?_
      congr 1; unfold evalWordZ
      refine Finset.sum_congr rfl fun i _ => ?_
      simp
    have hrec := mod_mul_recover w M 1 (fun i => Finset.sum (antidiagonal i) fun (v : ℕ × ℕ) => eall v.1 * ball v.2)
      (fun i hi => by have := hc_bd i hi; omega) (by decide) _ hz
    simpa [signedLow] using hrec
  have hconv_step :
      ∀ (s1 s2 s3 : ℤ) (r : ℕ → ℕ),
        (∀ i < M, 4 * r i < 2 ^ w) →
        (∀ i, (4 * r i : ℤ) = Finset.sum (antidiagonal i) fun (v : ℕ × ℕ) =>
          ((e1 v.1 : ℤ) + e3 v.1 + e5 v.1 + e7 v.1) * (b1 v.2 + b3 v.2 + b5 v.2 + b7 v.2) +
          s1 * ((2 * ((e1 v.1 : ℤ) + e5 v.1) - (e1 v.1 + e3 v.1 + e5 v.1 + e7 v.1)) *
                (2 * ((b1 v.2 : ℤ) + b5 v.2) - (b1 v.2 + b3 v.2 + b5 v.2 + b7 v.2))) +
          s2 * (((e1 v.1 : ℤ) + e3 v.1 + e5 v.1 + e7 v.1 - 2 * (e3 v.1 + e5 v.1)) *
                (b1 v.2 + b3 v.2 + b5 v.2 + b7 v.2 - 2 * (b3 v.2 + b5 v.2))) +
          s3 * ((2 * ((e1 v.1 : ℤ) + e3 v.1) - (e1 v.1 + e3 v.1 + e5 v.1 + e7 v.1)) *
                (2 * ((b1 v.2 : ℤ) + b3 v.2) - (b1 v.2 + b3 v.2 + b5 v.2 + b7 v.2)))) →
        signedLow ((1 <<< (w * M)) - 1)
          (((word (2 ^ w) M eall * word (2 ^ w) M ball : ℕ) : ℤ) +
            s1 * ((2 * ((word (2 ^ w) M e1 : ℤ) + word (2 ^ w) M e5) - word (2 ^ w) M eall) *
                  (2 * ((word (2 ^ w) M b1 : ℤ) + word (2 ^ w) M b5) - word (2 ^ w) M ball)) +
            s2 * (((word (2 ^ w) M eall : ℤ) - 2 * ((word (2 ^ w) M e3 : ℤ) + word (2 ^ w) M e5)) *
                  ((word (2 ^ w) M ball : ℤ) - 2 * ((word (2 ^ w) M b3 : ℤ) + word (2 ^ w) M b5))) +
            s3 * ((2 * ((word (2 ^ w) M e1 : ℤ) + word (2 ^ w) M e3) - word (2 ^ w) M eall) *
                  (2 * ((word (2 ^ w) M b1 : ℤ) + word (2 ^ w) M b3) - word (2 ^ w) M ball))) >>> 2 =
          word (2 ^ w) M r := by
    intro s1 s2 s3 r hr_bd hring
    rw [Nat.shiftRight_eq_div_pow, show (2 ^ 2 : ℕ) = 4 by decide]
    apply mod_mul_recover w M 4 r hr_bd (by decide)
    rw [Nat.cast_mul]; simp_rw [word_cast_eval]
    have h0 := evalWordZ_mul w M (fun i => (eall i : ℤ)) (fun i => (ball i : ℤ))
    have h1 := evalWordZ_mul w M (fun i => 2 * ((e1 i : ℤ) + e5 i) - eall i)
      (fun i => 2 * ((b1 i : ℤ) + b5 i) - ball i)
    have h2 := evalWordZ_mul w M (fun i => (eall i : ℤ) - 2 * (e3 i + e5 i))
      (fun i => (ball i : ℤ) - 2 * (b3 i + b5 i))
    have h3 := evalWordZ_mul w M (fun i => 2 * ((e1 i : ℤ) + e3 i) - eall i)
      (fun i => 2 * ((b1 i : ℤ) + b3 i) - ball i)
    have hlin8 :
        ∀ g1 g3 ga : ℕ → ℤ,
          (2 * (evalWordZ w M g1 + evalWordZ w M g3) - evalWordZ w M ga =
            evalWordZ w M (fun i => 2 * (g1 i + g3 i) - ga i)) ∧
          (evalWordZ w M ga - 2 * (evalWordZ w M g1 + evalWordZ w M g3) =
            evalWordZ w M (fun i => ga i - 2 * (g1 i + g3 i))) := by
      intro g1 g3 ga; unfold evalWordZ
      constructor <;>
        [simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib];
         simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]] <;>
        refine Finset.sum_congr rfl fun _ _ => by ring
    rw [(hlin8 _ _ _).1, (hlin8 _ _ _).1, (hlin8 _ _ _).2, (hlin8 _ _ _).2,
      (hlin8 _ _ _).1, (hlin8 _ _ _).1]
    refine ((h0.add (h1.mul_left s1)).add (h2.mul_left s2) |>.add (h3.mul_left s3)).trans ?_
    congr 1; unfold evalWordZ
    simp_rw [Finset.mul_sum]; simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [← mul_assoc, ← add_mul]; congr 1
    push_cast; rw [hring i]
    simp_rw [Finset.mul_sum]; simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun (v : ℕ × ℕ) _ => ?_
    have he1 := he v.1; have hb2 := hb v.2
    have hez : (eall v.1 : ℤ) = e1 v.1 + e3 v.1 + e5 v.1 + e7 v.1 := by exact_mod_cast he1
    have hbz : (ball v.2 : ℤ) = b1 v.2 + b3 v.2 + b5 v.2 + b7 v.2 := by exact_mod_cast hb2
    rw [hez, hbz]
  have hle_sum :
      ∀ (r : ℕ × ℕ → ℕ), (∀ v : ℕ × ℕ, r v ≤ eall v.1 * ball v.2) →
        ∀ i < M, 4 * (Finset.sum (antidiagonal i) fun (v : ℕ × ℕ) => r v) < 2 ^ w := fun r hr i hi => by
    have hs : (Finset.sum (antidiagonal i) fun (v : ℕ × ℕ) => r v) ≤
        Finset.sum (antidiagonal i) fun (v : ℕ × ℕ) => eall v.1 * ball v.2 :=
      Finset.sum_le_sum fun v _ => hr v
    have hc := hc_bd i hi
    omega
  refine ⟨hall_word, ?_, ?_, ?_⟩
  · simpa only [one_mul] using
      hconv_step 1 1 1 (fun i => Finset.sum (antidiagonal i) fun (v : ℕ × ℕ) => e1 v.1 * b1 v.2 + e3 v.1 * b3 v.2 + e5 v.1 * b5 v.2 + e7 v.1 * b7 v.2)
        (hle_sum (fun v : ℕ × ℕ => e1 v.1 * b1 v.2 + e3 v.1 * b3 v.2 + e5 v.1 * b5 v.2 + e7 v.1 * b7 v.2)
          fun v => by have := he v.1; have := hb v.2; nlinarith)
        fun i => by push_cast; simp only [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
  · have hsub : ∀ A B C D : ℤ, A - B - C + D = A + (-1) * B + (-1) * C + 1 * D := fun _ _ _ _ => by ring
    rw [hsub]
    exact hconv_step (-1) (-1) 1 (fun i => Finset.sum (antidiagonal i) fun (v : ℕ × ℕ) => e1 v.1 * b3 v.2 + e3 v.1 * b1 v.2 + e5 v.1 * b7 v.2 + e7 v.1 * b5 v.2)
      (hle_sum (fun v : ℕ × ℕ => e1 v.1 * b3 v.2 + e3 v.1 * b1 v.2 + e5 v.1 * b7 v.2 + e7 v.1 * b5 v.2)
        fun v => by have := he v.1; have := hb v.2; nlinarith)
      fun i => by push_cast; simp only [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
  · have hsub : ∀ A B C D : ℤ, A + B - C - D = A + 1 * B + (-1) * C + (-1) * D := fun _ _ _ _ => by ring
    rw [hsub]
    exact hconv_step 1 (-1) (-1) (fun i => Finset.sum (antidiagonal i) fun (v : ℕ × ℕ) => e1 v.1 * b5 v.2 + e5 v.1 * b1 v.2 + e3 v.1 * b7 v.2 + e7 v.1 * b3 v.2)
      (hle_sum (fun v : ℕ × ℕ => e1 v.1 * b5 v.2 + e5 v.1 * b1 v.2 + e3 v.1 * b7 v.2 + e7 v.1 * b3 v.2)
        fun v => by have := he v.1; have := hb v.2; nlinarith)
      fun i => by push_cast; simp only [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring

theorem crtMod10_packed_recover {w M : ℕ}
    (v1 v3 v7 v9 u1 u3 u7 u9 : ℕ → ℕ)
    (vall uall : ℕ → ℕ)
    (hv : ∀ i, vall i = v1 i + v3 i + v7 i + v9 i)
    (hu : ∀ i, uall i = u1 i + u3 i + u7 i + u9 i)
    (hc_bd : ∀ i < M, 4 * (∑ x ∈ antidiagonal i, vall x.1 * uall x.2) < 2 ^ w) :
    let wa := word (2 ^ w) M uall
    let wc := word (2 ^ w) M vall
    let wu1 := word (2 ^ w) M u1
    let wu3 := word (2 ^ w) M u3
    let wu7 := word (2 ^ w) M u7
    let wv1 := word (2 ^ w) M v1
    let wv3 := word (2 ^ w) M v3
    let wv7 := word (2 ^ w) M v7
    let mask := (1 <<< (w * M)) - 1
    let ti : ℤ := ((wc * wa : ℕ) : ℤ)
    let n1 : ℤ := ((wc : ℤ) - 2 * ((wv3 : ℤ) + (wv7 : ℤ))) * ((wa : ℤ) - 2 * ((wu3 : ℤ) + (wu7 : ℤ)))
    let rr : ℤ := (2 * (wv1 : ℤ) + (wv3 : ℤ) + (wv7 : ℤ) - (wc : ℤ)) * (2 * (wu1 : ℤ) + (wu3 : ℤ) + (wu7 : ℤ) - (wa : ℤ))
    let ii : ℤ := ((wv3 : ℤ) - (wv7 : ℤ)) * ((wu3 : ℤ) - (wu7 : ℤ))
    let ss : ℤ := (2 * (wv1 : ℤ) + 2 * (wv3 : ℤ) - (wc : ℤ)) * (2 * (wu1 : ℤ) + 2 * (wu3 : ℤ) - (wa : ℤ))
    (signedLow mask (ti + n1 + 2 * (rr - ii)) >>> 2 =
      word (2 ^ w) M (fun i => Finset.sum (antidiagonal i) fun (x : ℕ × ℕ) =>
        v1 x.1 * u1 x.2 + v3 x.1 * u7 x.2 + v7 x.1 * u3 x.2 + v9 x.1 * u9 x.2)) ∧
      (signedLow mask (ti - n1 + 2 * (ss - rr - ii)) >>> 2 =
        word (2 ^ w) M (fun i => Finset.sum (antidiagonal i) fun (x : ℕ × ℕ) =>
          v1 x.1 * u3 x.2 + v3 x.1 * u1 x.2 + v7 x.1 * u9 x.2 + v9 x.1 * u7 x.2)) ∧
      (signedLow mask (ti - n1 - 2 * (ss - rr - ii)) >>> 2 =
        word (2 ^ w) M (fun i => Finset.sum (antidiagonal i) fun (x : ℕ × ℕ) =>
          v1 x.1 * u7 x.2 + v7 x.1 * u1 x.2 + v3 x.1 * u9 x.2 + v9 x.1 * u3 x.2)) := by
  dsimp only
  have hconv_step :
      ∀ (sn crr css : ℤ) (r : ℕ → ℕ),
        (∀ i < M, 4 * r i < 2 ^ w) →
        (∀ i, (4 * r i : ℤ) = Finset.sum (antidiagonal i) fun (x : ℕ × ℕ) =>
          ((v1 x.1 : ℤ) + v3 x.1 + v7 x.1 + v9 x.1) * (u1 x.2 + u3 x.2 + u7 x.2 + u9 x.2) +
          sn * (((v1 x.1 : ℤ) + v3 x.1 + v7 x.1 + v9 x.1 - 2 * (v3 x.1 + v7 x.1)) *
                (u1 x.2 + u3 x.2 + u7 x.2 + u9 x.2 - 2 * (u3 x.2 + u7 x.2))) +
          crr * ((2 * (v1 x.1 : ℤ) + v3 x.1 + v7 x.1 - (v1 x.1 + v3 x.1 + v7 x.1 + v9 x.1)) *
                 (2 * (u1 x.2 : ℤ) + u3 x.2 + u7 x.2 - (u1 x.2 + u3 x.2 + u7 x.2 + u9 x.2)) -
                 (v3 x.1 - v7 x.1) * (u3 x.2 - u7 x.2)) +
          css * ((2 * (v1 x.1 : ℤ) + 2 * v3 x.1 - (v1 x.1 + v3 x.1 + v7 x.1 + v9 x.1)) *
                 (2 * (u1 x.2 : ℤ) + 2 * u3 x.2 - (u1 x.2 + u3 x.2 + u7 x.2 + u9 x.2)) -
                 (2 * (v1 x.1 : ℤ) + v3 x.1 + v7 x.1 - (v1 x.1 + v3 x.1 + v7 x.1 + v9 x.1)) *
                 (2 * (u1 x.2 : ℤ) + u3 x.2 + u7 x.2 - (u1 x.2 + u3 x.2 + u7 x.2 + u9 x.2)) -
                 (v3 x.1 - v7 x.1) * (u3 x.2 - u7 x.2))) →
        signedLow ((1 <<< (w * M)) - 1)
          (((word (2 ^ w) M vall * word (2 ^ w) M uall : ℕ) : ℤ) +
            sn * (((word (2 ^ w) M vall : ℤ) - 2 * ((word (2 ^ w) M v3 : ℤ) + word (2 ^ w) M v7)) *
                  ((word (2 ^ w) M uall : ℤ) - 2 * ((word (2 ^ w) M u3 : ℤ) + word (2 ^ w) M u7))) +
            crr * ((2 * (word (2 ^ w) M v1 : ℤ) + word (2 ^ w) M v3 + word (2 ^ w) M v7 - word (2 ^ w) M vall) *
                   (2 * (word (2 ^ w) M u1 : ℤ) + word (2 ^ w) M u3 + word (2 ^ w) M u7 - word (2 ^ w) M uall) -
                   ((word (2 ^ w) M v3 : ℤ) - word (2 ^ w) M v7) *
                   ((word (2 ^ w) M u3 : ℤ) - word (2 ^ w) M u7)) +
            css * ((2 * (word (2 ^ w) M v1 : ℤ) + 2 * word (2 ^ w) M v3 - word (2 ^ w) M vall) *
                   (2 * (word (2 ^ w) M u1 : ℤ) + 2 * word (2 ^ w) M u3 - word (2 ^ w) M uall) -
                   (2 * (word (2 ^ w) M v1 : ℤ) + word (2 ^ w) M v3 + word (2 ^ w) M v7 - word (2 ^ w) M vall) *
                   (2 * (word (2 ^ w) M u1 : ℤ) + word (2 ^ w) M u3 + word (2 ^ w) M u7 - word (2 ^ w) M uall) -
                   ((word (2 ^ w) M v3 : ℤ) - word (2 ^ w) M v7) *
                   ((word (2 ^ w) M u3 : ℤ) - word (2 ^ w) M u7))) >>> 2 =
          word (2 ^ w) M r := by
    intro sn crr css r hr_bd hring
    rw [Nat.shiftRight_eq_div_pow, show (2 ^ 2 : ℕ) = 4 by decide]
    apply mod_mul_recover w M 4 r hr_bd (by decide)
    rw [Nat.cast_mul]; simp_rw [word_cast_eval]
    have h0 := evalWordZ_mul w M (fun i => (vall i : ℤ)) (fun i => (uall i : ℤ))
    have hn1 := evalWordZ_mul w M (fun i => (vall i : ℤ) - 2 * (v3 i + v7 i))
      (fun i => (uall i : ℤ) - 2 * (u3 i + u7 i))
    have hrr := evalWordZ_mul w M (fun i => 2 * (v1 i : ℤ) + v3 i + v7 i - vall i)
      (fun i => 2 * (u1 i : ℤ) + u3 i + u7 i - uall i)
    have hii := evalWordZ_mul w M (fun i => (v3 i : ℤ) - v7 i) (fun i => (u3 i : ℤ) - u7 i)
    have hss := evalWordZ_mul w M (fun i => 2 * (v1 i : ℤ) + 2 * v3 i - vall i)
      (fun i => 2 * (u1 i : ℤ) + 2 * u3 i - uall i)
    have hlin10_1 : ∀ g3 g7 ga : ℕ → ℤ,
        evalWordZ w M ga - 2 * (evalWordZ w M g3 + evalWordZ w M g7) =
          evalWordZ w M (fun i => ga i - 2 * (g3 i + g7 i)) := by
      intro g3 g7 ga; unfold evalWordZ
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun _ _ => by ring
    have hlin10_2 : ∀ g1 g3 g7 ga : ℕ → ℤ,
        2 * evalWordZ w M g1 + evalWordZ w M g3 + evalWordZ w M g7 - evalWordZ w M ga =
          evalWordZ w M (fun i => 2 * g1 i + g3 i + g7 i - ga i) := by
      intro g1 g3 g7 ga; unfold evalWordZ
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun _ _ => by ring
    have hlin10_3 : ∀ g3 g7 : ℕ → ℤ,
        evalWordZ w M g3 - evalWordZ w M g7 = evalWordZ w M (fun i => g3 i - g7 i) := by
      intro g3 g7; unfold evalWordZ
      simp only [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun _ _ => by ring
    have hlin10_4 : ∀ g1 g3 ga : ℕ → ℤ,
        2 * evalWordZ w M g1 + 2 * evalWordZ w M g3 - evalWordZ w M ga =
          evalWordZ w M (fun i => 2 * g1 i + 2 * g3 i - ga i) := by
      intro g1 g3 ga; unfold evalWordZ
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun _ _ => by ring
    rw [hlin10_1 _ _ _, hlin10_2 _ _ _ _, hlin10_3 _ _, hlin10_4 _ _ _,
      hlin10_1 _ _ _, hlin10_2 _ _ _ _, hlin10_3 _ _, hlin10_4 _ _ _]
    have hc_rr := hrr.sub hii
    have hc_ss := (hss.sub hrr).sub hii
    refine ((h0.add (hn1.mul_left sn)).add (hc_rr.mul_left crr) |>.add (hc_ss.mul_left css)).trans ?_
    congr 1; unfold evalWordZ
    simp_rw [← Finset.sum_sub_distrib, Finset.mul_sum]; simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [mul_sub, ← mul_assoc, ← sub_mul, ← add_mul]
    congr 1
    push_cast; rw [hring i]
    simp_rw [Finset.mul_sum]; simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun (x : ℕ × ℕ) _ => ?_
    have hvz : (vall x.1 : ℤ) = v1 x.1 + v3 x.1 + v7 x.1 + v9 x.1 := by exact_mod_cast hv x.1
    have huz : (uall x.2 : ℤ) = u1 x.2 + u3 x.2 + u7 x.2 + u9 x.2 := by exact_mod_cast hu x.2
    rw [hvz, huz]; ring
  have hle_sum :
      ∀ (r : ℕ × ℕ → ℕ), (∀ x : ℕ × ℕ, r x ≤ vall x.1 * uall x.2) →
        ∀ i < M, 4 * (Finset.sum (antidiagonal i) fun (x : ℕ × ℕ) => r x) < 2 ^ w := fun r hr i hi => by
    have hs : (Finset.sum (antidiagonal i) fun (x : ℕ × ℕ) => r x) ≤
        Finset.sum (antidiagonal i) fun (x : ℕ × ℕ) => vall x.1 * uall x.2 :=
      Finset.sum_le_sum fun x _ => hr x
    have hc := hc_bd i hi
    omega
  refine ⟨?_, ?_, ?_⟩
  · have hsub : ∀ T N R S : ℤ, T + N + 2 * R = T + 1 * N + 2 * R + 0 * S := fun _ _ _ _ => by ring
    rw [hsub]
    exact hconv_step 1 2 0 (fun i => Finset.sum (antidiagonal i) fun (x : ℕ × ℕ) => v1 x.1 * u1 x.2 + v3 x.1 * u7 x.2 + v7 x.1 * u3 x.2 + v9 x.1 * u9 x.2)
      (hle_sum (fun x : ℕ × ℕ => v1 x.1 * u1 x.2 + v3 x.1 * u7 x.2 + v7 x.1 * u3 x.2 + v9 x.1 * u9 x.2)
        fun x => by have := hv x.1; have := hu x.2; nlinarith)
      fun i => by push_cast; simp only [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
  · have hsub : ∀ T N R S : ℤ, T - N + 2 * S = T + (-1) * N + 0 * R + 2 * S := fun _ _ _ _ => by ring
    rw [hsub]
    exact hconv_step (-1) 0 2 (fun i => Finset.sum (antidiagonal i) fun (x : ℕ × ℕ) => v1 x.1 * u3 x.2 + v3 x.1 * u1 x.2 + v7 x.1 * u9 x.2 + v9 x.1 * u7 x.2)
      (hle_sum (fun x : ℕ × ℕ => v1 x.1 * u3 x.2 + v3 x.1 * u1 x.2 + v7 x.1 * u9 x.2 + v9 x.1 * u7 x.2)
        fun x => by have := hv x.1; have := hu x.2; nlinarith)
      fun i => by push_cast; simp only [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
  · have hsub : ∀ T N R S : ℤ, T - N - 2 * S = T + (-1) * N + 0 * R + (-2) * S := fun _ _ _ _ => by ring
    rw [hsub]
    exact hconv_step (-1) 0 (-2) (fun i => Finset.sum (antidiagonal i) fun (x : ℕ × ℕ) => v1 x.1 * u7 x.2 + v7 x.1 * u1 x.2 + v3 x.1 * u9 x.2 + v9 x.1 * u3 x.2)
      (hle_sum (fun x : ℕ × ℕ => v1 x.1 * u7 x.2 + v7 x.1 * u1 x.2 + v3 x.1 * u9 x.2 + v9 x.1 * u3 x.2)
        fun x => by have := hv x.1; have := hu x.2; nlinarith)
      fun i => by push_cast; simp only [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring

end GoldbachCircleToolkit.PackedConv32
