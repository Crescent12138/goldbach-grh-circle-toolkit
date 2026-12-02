/-
Copyright (c) 2026 Goldbach Circle Toolkit Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Kernel-verified Chebyshev psi/theta sieve, 15-digit binary-bucket log grid,
256-bit Moment-SWAR popcount, base-2^64 polynomial convolution & O(1)
(cnt, wt) extraction, zero-loss CTree page slicer, exact-integer quadratic
room guard, and rough-number / fiber-sum bridges.

Standalone pure-Mathlib module (Mathlib only, standard kernel foundations,
complete placeholder-free proofs).

Authorship:
  Independently authored from scratch by `@xiyveyveyve` (pure Mathlib, v4.36.0).
  Directly addresses the structural bottlenecks documented in
  `docs/MIDSEG_EXTENSION_NOTES.md`:
  1. Section 1 (15-digit LogGrid): 64-step certified `log 2` (`7e-15` gap) and
     32-bucket packed tables proving `rawBounds` width `<= 10^-12` and
     `tagOK n = true` for all 64-bit naturals `2049 <= n < 2^64` (over 19,000x
     tighter than the `1.961e-8` gap at `10^12`).
  2. Section 2 (Mod-30 wheel sieve & structural primality): `repK` bit-doubling,
     8-of-30 wheel sieve (`seed30`, `pat30Fast`, `groupAllows`), and structural
     `isPrimeFast` / `allPrimesCoveredRec` range coverage.
  3. Section 3 (Generic SWAR & 256-bit Moment-SWAR): arbitrary-depth `SWAR`
     popcount (`swarStep_masked_inv`, `swarStep_fast_inv`), 256-bit Moment-SWAR
     tracking `(count, first-moment)` across 16,384 wheel slots per 4,194,304-bit
     word (`momStep256_inv`), and parameterized tangent upper bound
     `momStripUpper256_sound`.
  4. Section 4 (Base-2^64 polynomial arithmetic & CTree): `polySum`, `binPoly`,
     exact slicing (`loSlice_polySum`, `hiSlice_polySum`), exact `O(1)` `(cnt, wt)`
     extraction via `mod (2^64 - 1)^2` (`polySum_cnt_wt_exact`), running-sum
     convolution (`digit64_mul_repOnes64`) & Abel identity (`abel_sum_identity`),
     `Piece.merge`, and zero-loss binary-tree page lookup (`seek_mkPageTree`,
     `digit64_seek_page512`) eliminating 24-bit count overflow.
  5. Section 5 (Parameterized exact guards & rough/fiber bridges): rational-threshold
     exact-integer quadratic guard (`roomCheckExact_sound`), cell tangent bound
     (`cellLogHi_sound`), non-rough prime-power bound (`sum_vonMangoldt_not_rough_le`),
     and unrestricted-cardinality tag-to-log fiber bound (`fiberSum_lower_of_tag`).
-/
import Mathlib

namespace GoldbachCircleToolkit

namespace ChebyshevKernelSieve

open Real Finset

noncomputable section

/-! ## Section 1: 15-Digit Certified Binary-Bucket Log Grid (`2049 <= n < 2^64`) -/

/-- Fixed-point scaling denominator `D = 10^30` for certified logarithm brackets. -/
def D_const : ℕ := 1000000000000000000000000000000

/-- Certified lower bound for `D_const * log 2` (accurate to `7e-15`). -/
def loTwo : ℕ := 693147180559939000000000000000

/-- Certified upper bound for `D_const * log 2` (accurate to `7e-15`). -/
def hiTwo : ℕ := 693147180559946000000000000000

/-- Default tag grid scale `2^22 = 4,194,304` for quantized log tags. -/
def gridScale : ℕ := 4194304

lemma D_pos : (0 : ℝ) < (D_const : ℝ) := by norm_num [D_const]

lemma floor_div_le (n m : ℕ) : ((n / m : ℕ) : ℝ) ≤ (n : ℝ) / m := Nat.cast_div_le

lemma le_floor_div_add_one (n m : ℕ) (hm : 0 < m) : (n : ℝ) / m ≤ ((n / m : ℕ) : ℝ) + 1 := by
  have h2 := Nat.lt_div_mul_add (a := n) hm
  have hq : (0 : ℝ) < m := by exact_mod_cast hm
  have : (n : ℝ) < ((n / m : ℕ) : ℝ) * m + m := by exact_mod_cast h2
  rw [div_le_iff₀ hq]; linarith

lemma log_term_nonneg {a : ℝ} (ha : 0 < a) (k : ℕ) :
    0 ≤ (2 : ℝ) * (1 / (2 * k + 1)) * (1 / (2 * a + 1)) ^ (2 * k + 1) := by positivity

/-- Truncated arctanh series lower and upper bounds for `log (1 + a⁻¹)` with geometric tail. -/
theorem log_one_add_inv_bounds {a : ℝ} (ha : 0 < a) (K : ℕ) :
    ∑ k ∈ range K, (2 : ℝ) * (1 / (2 * k + 1)) * (1 / (2 * a + 1)) ^ (2 * k + 1) ≤
        Real.log (1 + a⁻¹) ∧
      Real.log (1 + a⁻¹) ≤
        ∑ k ∈ range K, (2 : ℝ) * (1 / (2 * k + 1)) * (1 / (2 * a + 1)) ^ (2 * k + 1) +
          2 / (2 * K + 1) * (1 / (2 * a + 1)) ^ (2 * K + 1) / (1 - (1 / (2 * a + 1)) ^ 2) := by
  have h := Real.hasSum_log_one_add_inv ha
  refine ⟨sum_le_hasSum _ (fun k _ => log_term_nonneg ha k) h, ?_⟩
  set y : ℝ := 1 / (2 * a + 1) with hy
  have hy0 : 0 < y := by positivity
  have hy1 : y < 1 := by rw [hy, div_lt_one (by linarith)]; linarith
  have hy2 : y ^ 2 < 1 := by nlinarith
  set f : ℕ → ℝ := fun k => (2 : ℝ) * (1 / (2 * k + 1)) * y ^ (2 * k + 1) with hf
  have htail := (hasSum_nat_add_iff' K).2 h
  have hg : HasSum (fun k : ℕ => 2 / (2 * K + 1) * y ^ (2 * K + 1) * (y ^ 2) ^ k)
      (2 / (2 * K + 1) * y ^ (2 * K + 1) / (1 - y ^ 2)) := by
    have := (hasSum_geometric_of_lt_one (by positivity) hy2).mul_left
      (2 / (2 * K + 1) * y ^ (2 * K + 1))
    rwa [← div_eq_mul_inv] at this
  have hle : ∀ k, f (k + K) ≤ 2 / (2 * K + 1) * y ^ (2 * K + 1) * (y ^ 2) ^ k := by
    intro k
    simp only [hf]
    have e2 : y ^ (2 * (k + K) + 1) = y ^ (2 * K + 1) * (y ^ 2) ^ k := by
      rw [← pow_mul, ← pow_add]; congr 1; ring
    rw [show (2 : ℝ) * ((k + K : ℕ) : ℝ) + 1 = 2 * (k + K : ℕ) + 1 from rfl, e2]
    have hk : (2 : ℝ) * (1 / (2 * ((k + K : ℕ) : ℝ) + 1)) ≤ 2 / (2 * K + 1) := by
      rw [mul_one_div]
      apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
      push_cast; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    have hp : 0 ≤ y ^ (2 * K + 1) * (y ^ 2) ^ k := by positivity
    calc (2 : ℝ) * (1 / (2 * ((k + K : ℕ) : ℝ) + 1)) * (y ^ (2 * K + 1) * (y ^ 2) ^ k)
        ≤ 2 / (2 * K + 1) * (y ^ (2 * K + 1) * (y ^ 2) ^ k) := mul_le_mul_of_nonneg_right hk hp
      _ = _ := by ring
  have hT := hasSum_le hle htail hg
  linarith

/-- Integer lower bound for `D_const * (log (A + h) - log A)` using 3 arctanh terms. -/
def logIncLo (A h : ℕ) : ℕ :=
  let q := 2 * A + h
  2 * D_const * h / q + 2 * D_const * h ^ 3 / (3 * q ^ 3) + 2 * D_const * h ^ 5 / (5 * q ^ 5)

/-- Integer upper bound for `D_const * (log (A + h) - log A)` with geometric remainder. -/
def logIncHi (A h : ℕ) : ℕ :=
  let q := 2 * A + h
  (2 * D_const * h / q + 1) + (2 * D_const * h ^ 3 / (3 * q ^ 3) + 1) +
    (2 * D_const * h ^ 5 / (5 * q ^ 5) + 1) +
    (2 * D_const * h ^ 7 / (7 * q ^ 5 * (4 * A * (A + h))) + 1)

/-- Soundness of the integer log-increment bracket `[logIncLo A h, logIncHi A h]`. -/
theorem logInc_bounds {A h : ℕ} (hA : 1 ≤ A) (hh : 1 ≤ h) :
    (logIncLo A h : ℝ) ≤ (D_const : ℝ) * (Real.log (A + h) - Real.log A) ∧
      (D_const : ℝ) * (Real.log (A + h) - Real.log A) ≤ (logIncHi A h : ℝ) := by
  have hA0 : (0 : ℝ) < A := by exact_mod_cast hA
  have hh0 : (0 : ℝ) < h := by exact_mod_cast hh
  set a : ℝ := (A : ℝ) / h with ha
  have ha0 : 0 < a := by positivity
  obtain ⟨hlo, hhi⟩ := log_one_add_inv_bounds ha0 3
  have hlog : Real.log (1 + a⁻¹) = Real.log (A + h) - Real.log A := by
    rw [← Real.log_div (by positivity) hA0.ne']; congr 1; rw [ha]; field_simp
  rw [hlog] at hlo hhi
  have hy : 1 / (2 * a + 1) = (h : ℝ) / (2 * A + h) := by rw [ha]; field_simp
  rw [hy] at hlo hhi
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at hlo hhi
  have hqpos : (0 : ℝ) < 2 * A + h := by positivity
  have hApos : (0 : ℝ) < 4 * A * (A + h) := by positivity
  have L1 : 2 * (h : ℝ) / (2 * A + h) + 2 * (h : ℝ) ^ 3 / (3 * (2 * A + h) ^ 3) +
      2 * (h : ℝ) ^ 5 / (5 * (2 * A + h) ^ 5) ≤ Real.log (A + h) - Real.log A := by
    refine le_trans (le_of_eq ?_) hlo; push_cast; field_simp; ring
  have L2 : Real.log (A + h) - Real.log A ≤ 2 * (h : ℝ) / (2 * A + h) +
      2 * (h : ℝ) ^ 3 / (3 * (2 * A + h) ^ 3) + 2 * (h : ℝ) ^ 5 / (5 * (2 * A + h) ^ 5) +
      2 * (h : ℝ) ^ 7 / (7 * (2 * A + h) ^ 5 * (4 * A * (A + h))) := by
    refine le_trans hhi (le_of_eq ?_)
    have e1 : 1 - ((h : ℝ) / (2 * A + h)) ^ 2 = 4 * A * (A + h) / (2 * A + h) ^ 2 := by
      field_simp; ring
    rw [e1]; push_cast; field_simp; ring
  have hD := D_pos
  have M1 := mul_le_mul_of_nonneg_left L1 hD.le
  have M2 := mul_le_mul_of_nonneg_left L2 hD.le
  have a0 := floor_div_le (2 * D_const * h) (2 * A + h)
  have a1 := floor_div_le (2 * D_const * h ^ 3) (3 * (2 * A + h) ^ 3)
  have a2 := floor_div_le (2 * D_const * h ^ 5) (5 * (2 * A + h) ^ 5)
  have b0 := le_floor_div_add_one (2 * D_const * h) (2 * A + h) (by omega)
  have b1 := le_floor_div_add_one (2 * D_const * h ^ 3) (3 * (2 * A + h) ^ 3) (by positivity)
  have b2 := le_floor_div_add_one (2 * D_const * h ^ 5) (5 * (2 * A + h) ^ 5) (by positivity)
  have b3 := le_floor_div_add_one (2 * D_const * h ^ 7) (7 * (2 * A + h) ^ 5 * (4 * A * (A + h)))
    (by positivity)
  push_cast at a0 a1 a2 b0 b1 b2 b3
  have e1 : (D_const : ℝ) * (2 * (h : ℝ) / (2 * A + h) + 2 * (h : ℝ) ^ 3 / (3 * (2 * A + h) ^ 3) +
      2 * (h : ℝ) ^ 5 / (5 * (2 * A + h) ^ 5)) = 2 * D_const * h / (2 * A + h) +
      2 * D_const * h ^ 3 / (3 * (2 * A + h) ^ 3) + 2 * D_const * h ^ 5 / (5 * (2 * A + h) ^ 5) := by ring
  have e2 : (D_const : ℝ) * (2 * (h : ℝ) / (2 * A + h) + 2 * (h : ℝ) ^ 3 / (3 * (2 * A + h) ^ 3) +
      2 * (h : ℝ) ^ 5 / (5 * (2 * A + h) ^ 5) +
      2 * (h : ℝ) ^ 7 / (7 * (2 * A + h) ^ 5 * (4 * A * (A + h)))) = 2 * D_const * h / (2 * A + h) +
      2 * D_const * h ^ 3 / (3 * (2 * A + h) ^ 3) + 2 * D_const * h ^ 5 / (5 * (2 * A + h) ^ 5) +
      2 * D_const * h ^ 7 / (7 * (2 * A + h) ^ 5 * (4 * A * (A + h))) := by ring
  rw [e1] at M1; rw [e2] at M2
  unfold logIncHi logIncLo
  simp only
  push_cast
  constructor <;> linarith

/-- 64-step lower sum for `D_const * log 2` via `log(128) - log(64)`. -/
def logTwoSumLo : ℕ → ℕ
  | 0 => 0
  | k + 1 => logTwoSumLo k + logIncLo (64 + k) 1

/-- 64-step upper sum for `D_const * log 2` via `log(128) - log(64)`. -/
def logTwoSumHi : ℕ → ℕ
  | 0 => 0
  | k + 1 => logTwoSumHi k + logIncHi (64 + k) 1

lemma logTwoSum_bounds (k : ℕ) :
    (logTwoSumLo k : ℝ) ≤ (D_const : ℝ) * (Real.log ((64 + k : ℕ) : ℝ) - Real.log (64 : ℝ)) ∧
    (D_const : ℝ) * (Real.log ((64 + k : ℕ) : ℝ) - Real.log (64 : ℝ)) ≤ (logTwoSumHi k : ℝ) := by
  induction k with
  | zero => simp [logTwoSumLo, logTwoSumHi]
  | succ k ih =>
    have v := logInc_bounds (A := 64 + k) (h := 1) (by omega) (by decide)
    push_cast at ih v ⊢
    simp only [logTwoSumLo, logTwoSumHi, Nat.cast_add]
    simp only [add_assoc] at v
    constructor <;> linarith only [ih.1, ih.2, v.1, v.2]

theorem logTwoSum_check : loTwo ≤ logTwoSumLo 64 ∧ logTwoSumHi 64 ≤ hiTwo := by
  decide +kernel

/-- 15-digit certified bracket `[loTwo, hiTwo]` for `D_const * log 2` (width `7e-15`). -/
theorem logTwoBounds :
    (loTwo : ℝ) ≤ (D_const : ℝ) * Real.log 2 ∧ (D_const : ℝ) * Real.log 2 ≤ (hiTwo : ℝ) := by
  have hb := logTwoSum_bounds 64
  have hlog : Real.log ((64 + 64 : ℕ) : ℝ) - Real.log (64 : ℝ) = Real.log 2 := by
    rw [← Real.log_div (by norm_num) (by norm_num)]
    congr 1; norm_num
  rw [hlog] at hb
  have hc1 : (loTwo : ℝ) ≤ (logTwoSumLo 64 : ℝ) := by exact_mod_cast logTwoSum_check.1
  have hc2 : (logTwoSumHi 64 : ℝ) ≤ (hiTwo : ℝ) := by exact_mod_cast logTwoSum_check.2
  exact ⟨hc1.trans hb.1, hb.2.trans hc2⟩

/-- 32-bucket lower base values for `D_const * log (32 + k)`. -/
def logBaseLo : ℕ → ℕ
  | 0 => 5 * loTwo
  | k + 1 => logBaseLo k + logIncLo (32 + k) 1

/-- 32-bucket upper base values for `D_const * log (32 + k)`. -/
def logBaseHi : ℕ → ℕ
  | 0 => 5 * hiTwo
  | k + 1 => logBaseHi k + logIncHi (32 + k) 1

lemma logBaseBounds (k : ℕ) :
    (logBaseLo k : ℝ) ≤ (D_const : ℝ) * Real.log ((32 + k : ℕ) : ℝ) ∧
    (D_const : ℝ) * Real.log ((32 + k : ℕ) : ℝ) ≤ (logBaseHi k : ℝ) := by
  induction k with
  | zero =>
    have h : Real.log (32 : ℝ) = 5 * Real.log 2 := by
      rw [show (32 : ℝ) = 2 ^ (5 : ℕ) by norm_num, Real.log_pow]; norm_num
    dsimp [logBaseLo, logBaseHi]
    rw [h]; push_cast
    constructor <;> nlinarith only [logTwoBounds.1, logTwoBounds.2]
  | succ k ih =>
    have v := logInc_bounds (A := 32 + k) (h := 1) (by omega) (by decide)
    push_cast at ih v ⊢
    simp only [logBaseLo, logBaseHi, Nat.cast_add]
    simp only [add_assoc] at v
    constructor <;> linarith only [ih.1, ih.2, v.1, v.2]

/-- Packed 32-entry 128-bit lower lookup table for `logBaseLo 0 .. logBaseLo 31`. -/
def logLowTable : ℕ := 0x344b30b88aabf104345ccb368a00000034177d8c78417082488775e13500000033e2f3293d8257f360f8a7e31d00000033ad8a716740290b0b37dfb2fc00000033773beba9a899fdafd70c2885000000333fffbc98616c428ae9426be90000003307cd9fd2ce0380b43424b53c00000032ce9ce095a47e15232fc4984000000032946451a11867a09a5078bca400000032591a4460bb0824e9e69113b8000000321cb47f3fb8f5b1817a6f63a600000031df28331143cfb96effb21e1900000031a069ef71ad10a26393e827fc00000031606d9600e77c41ee6058f3c5000000311f264c52b79cd4590d8e5b3600000030dc866c6bb3b638af9b6d30c200000030987f739c2d2983a377671793000000305301ef830d624d482ff20744000000300bfd68fa628ce8178dcdfd7d0000002fc3604ca58c2b6714d7bf73720000002f7917d0cd5e05b1379be319660000002f2d0fd828c724f4c313be23060000002edf32d1201939829e7953d3df0000002e8f6991055ba7958d3b35ff300000002e3d9b2aa466e544fd693584100000002de9acbf70e9ebf67542d1b8b20000002d93814a75c59dee5913f045df0000002d3af963fed789cbf82cdc8a030000002cdff2fcc2701d6eb50f21dfb40000002c82490f0fca747537aefce01e0000002c21d34438b15472486081277e0000002bbe658c09d26fbb5896c18000

/-- Packed 32-entry 128-bit upper lookup table for `logBaseHi 0 .. logBaseHi 31`. -/
def logHighTable : ℕ := 0x344b30b88ab1254790134217a400000034177d8c7846a2a4a6625997d800000033e2f3293d8787b39c95741c1b00000033ad8a716745561ef2e823a30400000033773beba9adc410940667cf02000000333fffbc986692f38b348b89db0000003307cd9fd2d32660bcd5c0b90f00000032ce9ce095a99ca48a67b6d60b00000032946451a11d814c49b3f124e800000032591a4460c01c42fad7a45584000000321cb47f3fbe037d2e2a914fad00000031df28331148d64e31f7fa162300000031a069ef71b20ef6165bce38e600000031606d9600ec711dabe9879b54000000311f264c52bc86cbd944c253be00000030dc866c6bb8939fbddda5202100000030987f739c31f86138527975a1000000305301ef8312204badf094d090000000300bfd68fa6737415630b609010000002fc3604ca590becca9a0ce97c10000002f7917d0cd627e2dd24026c2750000002f2d0fd828cb7dc65fad5893b70000002edf32d1201d6ceacf93f4ebbf0000002e8f6991055fae9d17d59eb9540000002e3d9b2aa46ab76ef869a8215f0000002de9acbf70ed7eddd5dfa09bdc0000002d93814a75c8e4c712b747ea5b0000002d3af963feda74be6544a828230000002cdff2fcc27298c09475304e560000002c82490f0fcc676eba076bf8da0000002c21d34438b29fe6ce70ba76af0000002bbe658c09d2ec13a91de50000

/-- Extract the `k`-th 128-bit lane from a packed table integer. -/
def tableEntry (v k : ℕ) : ℕ := (v >>> (128 * k)) &&& (2 ^ 128 - 1)

theorem tableCorrect (k : ℕ) (hk : k < 32) :
    tableEntry logLowTable k = logBaseLo k ∧ tableEntry logHighTable k = logBaseHi k := by
  interval_cases k <;> decide +kernel

/-- Bucketed integer bracket for `D_const * log (m * 2^b + t)` with `32 <= m < 64`. -/
def logBucketBounds (b m t : ℕ) : ℕ × ℕ :=
  let a := m * 2 ^ b
  (b * loTwo + tableEntry logLowTable (m - 32) + logIncLo a t,
   b * hiTwo + tableEntry logHighTable (m - 32) + logIncHi a t)

/-- Soundness of `logBucketBounds` for arbitrary shift `b` and `32 <= m < 64`. -/
theorem logBucketBounds_sound (b m t : ℕ) (hm : 32 ≤ m) (hm' : m < 64) :
    let v := logBucketBounds b m t
    (v.1 : ℝ) ≤ (D_const : ℝ) * Real.log ((m * 2 ^ b + t : ℕ) : ℝ) ∧
    (D_const : ℝ) * Real.log ((m * 2 ^ b + t : ℕ) : ℝ) ≤ (v.2 : ℝ) := by
  obtain ⟨hl, hu⟩ := tableCorrect (m - 32) (by omega)
  obtain ⟨hmL, hmU⟩ := logBaseBounds (m - 32)
  rw [show 32 + (m - 32) = m by omega] at hmL hmU
  have he : Real.log ((m * 2 ^ b : ℕ) : ℝ) = Real.log (m : ℝ) + (b : ℝ) * Real.log 2 := by
    push_cast; rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
  have hbL := mul_le_mul_of_nonneg_left logTwoBounds.1 (Nat.cast_nonneg b)
  have hbU := mul_le_mul_of_nonneg_left logTwoBounds.2 (Nat.cast_nonneg b)
  have ha : 1 ≤ m * 2 ^ b := Nat.mul_pos (by omega) (Nat.two_pow_pos _)
  have hv : (logIncLo (m * 2 ^ b) t : ℝ) ≤ (D_const : ℝ) *
        (Real.log ((m * 2 ^ b + t : ℕ) : ℝ) - Real.log ((m * 2 ^ b : ℕ) : ℝ)) ∧
      (D_const : ℝ) * (Real.log ((m * 2 ^ b + t : ℕ) : ℝ) - Real.log ((m * 2 ^ b : ℕ) : ℝ)) ≤
        (logIncHi (m * 2 ^ b) t : ℝ) := by
    cases t with
    | zero => simp [logIncLo, logIncHi]
    | succ t =>
      simpa only [Nat.cast_add] using (logInc_bounds (A := m * 2 ^ b) (h := t + 1) ha (by omega))
  rw [he] at hv
  simp only [Nat.cast_add, Nat.cast_mul] at hv
  simp only [logBucketBounds, hl, hu, Nat.cast_add, Nat.cast_mul]
  constructor <;> nlinarith only [hv.1, hv.2, hbL, hbU, hmL, hmU]

/-- Certified `10^30`-scaled lower and upper bracket for `log n` (`32 <= n`). -/
def rawBounds (n : ℕ) : ℕ × ℕ :=
  let b := n.log2 - 5
  let d := 2 ^ b
  logBucketBounds b (n / d) (HMod.hMod n d)

/-- Quantized lower log tag `floor(gridScale * (rawBounds n).1 / D_const)`. -/
def fastAbsTag (n : ℕ) : ℕ := gridScale * (rawBounds n).1 / D_const

/-- Quantized upper log tag `fastAbsTag n + 2`. -/
def utag (n : ℕ) : ℕ := fastAbsTag n + 2

/-- Parameterized integer upper bound for `scale * log n`. -/
def qLogHi (scale n : ℕ) : ℕ := scale * (rawBounds n).2 / D_const + 1

/-- Boolean certificate check ensuring `utag n` brackets `gridScale * log n`. -/
def tagOK (n : ℕ) : Bool :=
  let m := n / (2 ^ (n.log2 - 5))
  (32 ≤ m && m < 64) && (gridScale * (rawBounds n).2 ≤ D_const * (fastAbsTag n + 2))

/-- Soundness of `rawBounds n` for every `n >= 32`. -/
theorem rawBounds_sound (n : ℕ) (hn : 32 ≤ n) :
    ((rawBounds n).1 : ℝ) ≤ (D_const : ℝ) * Real.log n ∧
    (D_const : ℝ) * Real.log n ≤ ((rawBounds n).2 : ℝ) := by
  have hlog2 : 5 ≤ n.log2 := (Nat.le_log2 (by omega)).mpr (by omega)
  set b := n.log2 - 5
  have hd_pos : 0 < 2 ^ b := by positivity
  have hm_ge : 32 ≤ n / 2 ^ b := by
    have h1 : 2 ^ n.log2 ≤ n := Nat.log2_self_le (by omega)
    have h2 : 32 * 2 ^ b = 2 ^ n.log2 := by
      rw [show (32 : ℕ) = 2 ^ 5 by rfl, ← pow_add, show 5 + b = n.log2 by omega]
    exact (Nat.le_div_iff_mul_le hd_pos).mpr (by linarith)
  have hm_lt : n / 2 ^ b < 64 := by
    have h1 : n < 2 ^ (n.log2 + 1) := Nat.lt_log2_self
    have h2 : 64 * 2 ^ b = 2 ^ (n.log2 + 1) := by
      rw [show (64 : ℕ) = 2 ^ 6 by rfl, ← pow_add, show 6 + b = n.log2 + 1 by omega]
    exact (Nat.div_lt_iff_lt_mul hd_pos).mpr (by linarith)
  have he : n / 2 ^ b * 2 ^ b + HMod.hMod n (2 ^ b) = n := Nat.div_add_mod' _ _
  have hv := logBucketBounds_sound b (n / 2 ^ b) (HMod.hMod n (2 ^ b)) hm_ge hm_lt
  rw [he] at hv
  exact hv

/-- Lower bound soundness of `fastAbsTag n` for all `n >= 32`. -/
theorem fastAbsTag_le (n : ℕ) (hn : 32 ≤ n) :
    (fastAbsTag n : ℝ) ≤ (gridScale : ℝ) * Real.log n := by
  have hv := (rawBounds_sound n hn).1
  have hquot : fastAbsTag n * D_const ≤ gridScale * (rawBounds n).1 := Nat.div_mul_le_self _ _
  have hlow : (fastAbsTag n : ℝ) * (D_const : ℝ) ≤ gridScale * ((rawBounds n).1 : ℝ) := by
    exact_mod_cast hquot
  have hLo := hlow.trans (mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg _))
  apply (mul_le_mul_iff_left₀ D_pos).mp
  nlinarith only [hLo]

/-- Parameterized upper bound soundness of `qLogHi scale n` for any `scale : ℕ` and `n >= 32`. -/
theorem qLogHi_sound (scale n : ℕ) (hn : 32 ≤ n) :
    (scale : ℝ) * Real.log n ≤ (qLogHi scale n : ℝ) := by
  have hv := (rawBounds_sound n hn).2
  have hdiv := le_floor_div_add_one (scale * (rawBounds n).2) D_const (by norm_num [D_const])
  have hS : (0 : ℝ) ≤ (scale : ℝ) := Nat.cast_nonneg _
  have h1 : (scale : ℝ) * ((D_const : ℝ) * Real.log n) ≤ (scale : ℝ) * ((rawBounds n).2 : ℝ) :=
    mul_le_mul_of_nonneg_left hv hS
  have h2 : (scale : ℝ) * Real.log n ≤ ((scale * (rawBounds n).2 : ℕ) : ℝ) / (D_const : ℝ) := by
    rw [le_div_iff₀ D_pos, Nat.cast_mul]; linarith
  have h3 : ((scale * (rawBounds n).2 : ℕ) : ℝ) / (D_const : ℝ) ≤ (qLogHi scale n : ℝ) := by
    simpa only [qLogHi, Nat.cast_add, Nat.cast_one] using hdiv
  exact h2.trans h3

/-- Two-sided soundness of `tagOK n = true`. -/
theorem tagOK_sound (n : ℕ) (h : tagOK n = true) :
    (fastAbsTag n : ℝ) ≤ (gridScale : ℝ) * Real.log n ∧
    (gridScale : ℝ) * Real.log n ≤ (utag n : ℝ) := by
  simp only [tagOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hm, hm'⟩, hc⟩ := h
  let b := n.log2 - 5
  have he : n / 2 ^ b * 2 ^ b + HMod.hMod n (2 ^ b) = n := Nat.div_add_mod' _ _
  have hv := logBucketBounds_sound b (n / 2 ^ b) (HMod.hMod n (2 ^ b)) hm hm'
  rw [he] at hv
  change ((rawBounds n).1 : ℝ) ≤ (D_const : ℝ) * Real.log n ∧
    (D_const : ℝ) * Real.log n ≤ ((rawBounds n).2 : ℝ) at hv
  have hquot : fastAbsTag n * D_const ≤ gridScale * (rawBounds n).1 := Nat.div_mul_le_self _ _
  have hlow : (fastAbsTag n : ℝ) * (D_const : ℝ) ≤ gridScale * ((rawBounds n).1 : ℝ) := by
    exact_mod_cast hquot
  have hupper : (gridScale : ℝ) * ((rawBounds n).2 : ℝ) ≤ (D_const : ℝ) * ((utag n : ℝ)) := by
    change (gridScale : ℝ) * ((rawBounds n).2 : ℝ) ≤ (D_const : ℝ) * ((fastAbsTag n + 2 : ℕ) : ℝ)
    exact_mod_cast hc
  have hS : 0 ≤ (gridScale : ℝ) := Nat.cast_nonneg _
  have hLo := hlow.trans (mul_le_mul_of_nonneg_left hv.1 hS)
  have hHi := (mul_le_mul_of_nonneg_left hv.2 hS).trans hupper
  constructor
  · apply (mul_le_mul_iff_left₀ D_pos).mp
    simpa only [mul_assoc] using
      (show (fastAbsTag n : ℝ) * D_const ≤ gridScale * Real.log n * D_const from by linarith only [hLo])
  · apply (mul_le_mul_iff_left₀ D_pos).mp
    nlinarith only [hHi]

/-- Every bucket entry in the 32-entry table has bracket gap `<= 4e17` (`4e-13` after scaling). -/
theorem table_gap_le :
    ∀ k < 32, tableEntry logHighTable k - tableEntry logLowTable k ≤ 400000000000000000 := by
  intro k hk; interval_cases k <;> decide +kernel

/-- Uniform `10^-12` bracket tightness across ALL 64-bit naturals `2049 <= n < 2^64`:
`(rawBounds n).2 <= (rawBounds n).1 + 10^18` (over 19,000x tighter than `1.961e22`). -/
theorem rawBounds_gap_le (n : ℕ) (hn : 2049 ≤ n) (hcap : n < 2 ^ 64) :
    (rawBounds n).2 ≤ (rawBounds n).1 + 1000000000000000000 := by
  have hlog2_ge : 11 ≤ n.log2 := (Nat.le_log2 (by omega)).mpr (by omega)
  have hlog2_lt : n.log2 < 64 := by
    by_contra hge; push Not at hge
    have : 2 ^ 64 ≤ n := (Nat.le_log2 (by omega)).mp hge
    omega
  set b := n.log2 - 5
  have hb_ge : 6 ≤ b := by omega
  have hb_le : b ≤ 58 := by omega
  set d := 2 ^ b
  have hd_pos : 0 < d := by positivity
  set m := n / d
  set t := HMod.hMod n d
  have hm_ge : 32 ≤ m := by
    have h1 : 2 ^ n.log2 ≤ n := Nat.log2_self_le (by omega)
    have h2 : 32 * d = 2 ^ n.log2 := by
      rw [show (32 : ℕ) = 2 ^ 5 by rfl, ← pow_add, show 5 + b = n.log2 by omega]
    exact (Nat.le_div_iff_mul_le hd_pos).mpr (by linarith)
  have hm_lt : m < 64 := by
    have h1 : n < 2 ^ (n.log2 + 1) := Nat.lt_log2_self
    have h2 : 64 * d = 2 ^ (n.log2 + 1) := by
      rw [show (64 : ℕ) = 2 ^ 6 by rfl, ← pow_add, show 6 + b = n.log2 + 1 by omega]
    exact (Nat.div_lt_iff_lt_mul hd_pos).mpr (by linarith)
  have ht_lt : t < d := Nat.mod_lt n hd_pos
  have htab := table_gap_le (m - 32) (by omega)
  have htab_le : tableEntry logLowTable (m - 32) ≤ tableEntry logHighTable (m - 32) := by
    have := tableCorrect (m - 32) (by omega)
    rw [this.1, this.2]
    clear this
    have h1 := logBaseBounds (m - 32)
    have : (logBaseLo (m - 32) : ℝ) ≤ (logBaseHi (m - 32) : ℝ) := h1.1.trans h1.2
    exact_mod_cast this
  set A := m * d
  have hA_ge : 2048 ≤ A := by
    have : 2 ^ 6 ≤ d := Nat.pow_le_pow_right (by omega) hb_ge
    exact (by decide : 2048 = 32 * 2 ^ 6) ▸ Nat.mul_le_mul hm_ge this
  have ht_le_A : 32 * t ≤ A :=
    (Nat.mul_le_mul_left 32 ht_lt.le).trans (Nat.mul_le_mul_right d hm_ge)
  set q := 2 * A + t
  have hq_ge : 2 * A ≤ q := by omega
  have hq5_ge : (2 * A) ^ 5 ≤ q ^ 5 := Nat.pow_le_pow_left hq_ge 5
  have ht7_le : 2 * D_const * t ^ 7 ≤ 2 * D_const * (A / 32) ^ 7 := by
    have : t ≤ A / 32 := (Nat.le_div_iff_mul_le (by omega)).mpr (by linarith)
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left this 7)
  have hinc_err : logIncHi A t ≤ logIncLo A t + 100000000000000000 := by
    unfold logIncHi logIncLo
    dsimp only
    have hterm4 :
        2 * D_const * t ^ 7 / (7 * q ^ 5 * (4 * A * (A + t))) ≤ 100000000000000000 - 4 := by
      apply Nat.div_le_of_le_mul
      have hA_pos : 0 < A := by omega
      have hdenom : 7 * (2 * A) ^ 5 * (4 * A * A) ≤ 7 * q ^ 5 * (4 * A * (A + t)) := by
        refine Nat.mul_le_mul (Nat.mul_le_mul_left 7 hq5_ge)
          (Nat.mul_le_mul_left (4 * A) (by omega))
      have hnum : 2 * D_const * t ^ 7 ≤ 2 * D_const * (A / 32) ^ 7 := ht7_le
      have h32 : (A / 32) ^ 7 * 32 ^ 7 ≤ A ^ 7 := by
        rw [← mul_pow]; exact Nat.pow_le_pow_left (Nat.div_mul_le_self A 32) 7
      have hcalc : (100000000000000000 - 4) * (7 * (2 * A) ^ 5 * (4 * A * A)) ≥
          2 * D_const * (A / 32) ^ 7 := by
        have : 7 * (2 * A) ^ 5 * (4 * A * A) = 896 * A ^ 7 := by ring
        rw [this]
        have h1 : 2 * D_const * A ^ 7 ≤
            32 ^ 7 * ((100000000000000000 - 4) * (896 * A ^ 7)) := by
          have : 2 * D_const ≤ 32 ^ 7 * ((100000000000000000 - 4) * 896) := by norm_num [D_const]
          calc 2 * D_const * A ^ 7
              ≤ (32 ^ 7 * ((100000000000000000 - 4) * 896)) * A ^ 7 := Nat.mul_le_mul_right _ this
            _ = 32 ^ 7 * ((100000000000000000 - 4) * (896 * A ^ 7)) := by ring
        nlinarith
      have hres := hnum.trans (hcalc.trans (Nat.mul_le_mul_left (100000000000000000 - 4) hdenom))
      rwa [mul_comm (100000000000000000 - 4) _] at hres
    change 2 * D_const * t ^ 7 / (7 * (2 * A + t) ^ 5 * (4 * A * (A + t))) ≤
      100000000000000000 - 4 at hterm4
    omega
  have hinc_err' : logIncHi (m * 2 ^ b) t ≤ logIncLo (m * 2 ^ b) t + 100000000000000000 := hinc_err
  change (logBucketBounds b m t).2 ≤ (logBucketBounds b m t).1 + 1000000000000000000
  unfold logBucketBounds
  dsimp only
  have hlo_hi : loTwo ≤ hiTwo := by norm_num [loTwo, hiTwo]
  have hb_mul : b * hiTwo ≤ b * loTwo + 58 * (hiTwo - loTwo) := by
    have : b * (hiTwo - loTwo) ≤ 58 * (hiTwo - loTwo) := Nat.mul_le_mul_right _ hb_le
    zify [hlo_hi] at this ⊢; linarith
  have h58 : 58 * (hiTwo - loTwo) ≤ 500000000000000000 := by norm_num [hiTwo, loTwo]
  omega

/-- Universal `tagOK` certificate for every 64-bit natural `2049 <= n < 2^64`
(covers both the `10^12` and `10^19` horizons with zero table expansion). -/
theorem tightOK_and_gap (n : ℕ) (hn : 2049 ≤ n) (hcap : n < 2 ^ 64) :
    tagOK n = true := by
  have hlog2_ge : 11 ≤ n.log2 := (Nat.le_log2 (by omega)).mpr (by omega)
  set b := n.log2 - 5
  have hd_pos : 0 < 2 ^ b := by positivity
  have hm_ge : 32 ≤ n / 2 ^ b := by
    have h1 : 2 ^ n.log2 ≤ n := Nat.log2_self_le (by omega)
    have h2 : 32 * 2 ^ b = 2 ^ n.log2 := by
      rw [show (32 : ℕ) = 2 ^ 5 by rfl, ← pow_add, show 5 + b = n.log2 by omega]
    exact (Nat.le_div_iff_mul_le hd_pos).mpr (by linarith)
  have hm_lt : n / 2 ^ b < 64 := by
    have h1 : n < 2 ^ (n.log2 + 1) := Nat.lt_log2_self
    have h2 : 64 * 2 ^ b = 2 ^ (n.log2 + 1) := by
      rw [show (64 : ℕ) = 2 ^ 6 by rfl, ← pow_add, show 6 + b = n.log2 + 1 by omega]
    exact (Nat.div_lt_iff_lt_mul hd_pos).mpr (by linarith)
  have hraw := rawBounds_gap_le n hn hcap
  have hgap_mul : gridScale * (rawBounds n).2 ≤ D_const * (fastAbsTag n + 2) := by
    have h1 : gridScale * 1000000000000000000 ≤ D_const := by norm_num [gridScale, D_const]
    have h2 : gridScale * (rawBounds n).1 < D_const * (fastAbsTag n + 1) := by
      have hdiv := Nat.lt_div_mul_add (a := gridScale * (rawBounds n).1)
        (by norm_num [D_const] : 0 < D_const)
      change gridScale * (rawBounds n).1 < fastAbsTag n * D_const + D_const at hdiv
      rw [mul_comm D_const (fastAbsTag n + 1), add_mul, one_mul]
      exact hdiv
    have h3 : gridScale * (rawBounds n).2 ≤ gridScale * (rawBounds n).1 + D_const := by
      calc gridScale * (rawBounds n).2
          ≤ gridScale * ((rawBounds n).1 + 1000000000000000000) := Nat.mul_le_mul_left _ hraw
        _ = gridScale * (rawBounds n).1 + gridScale * 1000000000000000000 := Nat.mul_add _ _ _
        _ ≤ gridScale * (rawBounds n).1 + D_const := Nat.add_le_add_left h1 _
    have h4 : D_const * (fastAbsTag n + 1) + D_const = D_const * (fastAbsTag n + 2) := by
      rw [Nat.mul_add, Nat.mul_add, Nat.mul_one, Nat.mul_two, add_assoc]
    exact (h3.trans (Nat.add_le_add_right h2.le D_const)).trans_eq h4
  simp only [tagOK, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨hm_ge, hm_lt⟩, hgap_mul⟩

/-- Structural `Nat.rec` checker for verifying `tagOK` on finite intervals `[lo, lo + k)`. -/
def checkTagRange (lo : ℕ) : ℕ → Bool
  | 0 => true
  | k + 1 => tagOK (lo + k) && checkTagRange lo k

/-- Soundness of `checkTagRange`. -/
theorem checkTagRange_sound (lo k : ℕ) (h : checkTagRange lo k = true) :
    ∀ n, lo ≤ n → n < lo + k → tagOK n = true := by
  induction k with
  | zero => intro n h1 h2; omega
  | succ k ih =>
    simp only [checkTagRange, Bool.and_eq_true] at h
    intro n h1 h2
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp h2) with hlt | heq
    · exact ih h.2 n h1 hlt
    · rw [heq]; exact h.1

/-- Concavity tangent upper bound `log n <= log mid + (n - mid) / mid`. -/
theorem log_le_tangent (n mid : ℕ) (hn : 1 ≤ n) (hm : 1 ≤ mid) :
    Real.log n ≤ Real.log mid + ((n : ℝ) - (mid : ℝ)) / (mid : ℝ) := by
  have hn0 : (0 : ℝ) < n := by positivity
  have hm0 : (0 : ℝ) < mid := by positivity
  have h := Real.log_le_sub_one_of_pos (div_pos hn0 hm0)
  rw [Real.log_div hn0.ne' hm0.ne'] at h
  have hsub : (n : ℝ) / (mid : ℝ) - 1 = ((n : ℝ) - (mid : ℝ)) / (mid : ℝ) := by field_simp
  linarith

/-- Concavity secant lower bound `log a + (b - a) / b <= log b` for `1 <= a <= b`. -/
theorem log_ge_secant (a b : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) :
    Real.log a + ((b - a : ℕ) : ℝ) / (b : ℝ) ≤ Real.log b := by
  have ha0 : (0 : ℝ) < a := by positivity
  have hb0 : (0 : ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  have h := Real.log_le_sub_one_of_pos (div_pos ha0 hb0)
  rw [Real.log_div ha0.ne' hb0.ne'] at h
  have hcast : ((b - a : ℕ) : ℝ) = (b : ℝ) - (a : ℝ) := Nat.cast_sub hab
  rw [hcast]
  have hsub : 1 - (a : ℝ) / (b : ℝ) = ((b : ℝ) - (a : ℝ)) / (b : ℝ) := by field_simp
  linarith

/-! ## Section 2: Bit-Doubling `repK`, Mod-30 Wheel Sieve, & Structural Primality -/

/-- Identity barrier preventing unwanted kernel expression sharing during recursion. -/
def brk {α : Sort u} (x : α) : α := x

/-- Strict `Nat.casesOn` evaluator for eager kernel reduction of natural intermediates. -/
def forcedNat {α : Sort u} (x : ℕ) (k : ℕ → α) : α :=
  Nat.casesOn x (k 0) (fun v => k (Nat.succ v))

lemma forcedNat_eq {α : Sort u} (x : ℕ) (k : ℕ → α) : forcedNat x k = k x := by
  cases x <;> rfl

lemma nat_lor_eq (a b : ℕ) : Nat.lor a b = a ||| b := rfl
lemma nat_land_eq (a b : ℕ) : Nat.land a b = a &&& b := rfl
lemma nat_xor_eq (a b : ℕ) : Nat.xor a b = a ^^^ b := rfl
lemma nat_shl_eq (a b : ℕ) : Nat.shiftLeft a b = a <<< b := rfl
lemma nat_shr_eq (a b : ℕ) : Nat.shiftRight a b = a >>> b := rfl
lemma nat_add_eq (a b : ℕ) : Nat.add a b = a + b := rfl
lemma nat_sub_eq (a b : ℕ) : Nat.sub a b = a - b := rfl
lemma nat_mul_eq (a b : ℕ) : Nat.mul a b = a * b := rfl
lemma nat_div_eq (a b : ℕ) : Nat.div a b = a / b := rfl
lemma nat_mod_eq (a b : ℕ) : Nat.mod a b = HMod.hMod a b := rfl

/-- Repeat an `s`-bit word `2^k` times using `k` shift-OR doubling steps. -/
def repK (k : ℕ) : ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ) (fun x _ => x)
    (fun _ ih x s => let y := Nat.lor x (Nat.shiftLeft x s); brk (ih y (Nat.add s s))) k

lemma repK_zero (x s : ℕ) : repK 0 x s = x := rfl

lemma repK_succ (k x s : ℕ) :
    repK (k + 1) x s = repK k (x ||| (x <<< s)) (s + s) := rfl

/-- GMP-friendly variant of `repK` using `Nat.mul` and `Nat.pow 2 s` instead of
`Nat.shiftLeft` (which lacks a GMP kernel primitive in v4.36.0 and falls back
to linear bit-by-bit recursion on multi-megabit words). -/
def repKMul (k : ℕ) : ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ) (fun x _ => x)
    (fun _ ih x s => let y := Nat.lor x (Nat.mul x (Nat.pow 2 s)); brk (ih y (Nat.add s s))) k

/-- `repKMul` is extensionally equal to `repK` for all inputs, letting `decide +kernel`
use GMP multiplication while reusing `testBit_repK` and `repK_lt`. -/
theorem repKMul_eq_repK (k x s : ℕ) : repKMul k x s = repK k x s := by
  induction k generalizing x s with
  | zero => rfl
  | succ k ih =>
    change repKMul k (Nat.lor x (Nat.mul x (Nat.pow 2 s))) (Nat.add s s) =
      repK k (x ||| (x <<< s)) (s + s)
    rw [nat_lor_eq, nat_mul_eq, Nat.shiftLeft_eq, ih]
    rfl

/-- Exact bit specification of `repK k x s` for any `s`-bit seed `x < 2^s`. -/
theorem testBit_repK (k x s : ℕ) (hs : 0 < s) (hx : x < 2 ^ s) (j : ℕ) :
    (repK k x s).testBit j = (decide (j / s < 2 ^ k) && x.testBit (HMod.hMod j s)) := by
  induction k generalizing x s j with
  | zero =>
    rw [repK_zero]
    by_cases hj : j < s
    · have hd : j / s = 0 := Nat.div_eq_of_lt hj
      have hm : HMod.hMod j s = j := Nat.mod_eq_of_lt hj
      simp [hd, hm]
    · have hd : 1 ≤ j / s := (Nat.le_div_iff_mul_le hs).mpr (by omega)
      have hge : 2 ^ s ≤ 2 ^ j := Nat.pow_le_pow_right (by omega) (by omega)
      have htb : x.testBit j = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le hx hge)
      simp [htb, show ¬ j / s < 1 by omega]
  | succ k ih =>
    rw [repK_succ]
    have hx' : x ||| (x <<< s) < 2 ^ (s + s) := by
      have h1 : x < 2 ^ (s + s) := lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega) (by omega))
      have h2 : x <<< s < 2 ^ (s + s) := by
        rw [Nat.shiftLeft_eq, pow_add]; exact Nat.mul_lt_mul_of_pos_right hx (by positivity)
      exact Nat.or_lt_two_pow h1 h2
    rw [ih (x ||| (x <<< s)) (s + s) (by omega) hx' j]
    have hdiv2 : j / (s + s) = (j / s) / 2 := by
      rw [show s + s = s * 2 by ring, ← Nat.div_div_eq_div_mul]
    have hlt_iff : (j / (s + s) < 2 ^ k) ↔ (j / s < 2 ^ (k + 1)) := by
      rw [hdiv2, pow_succ, Nat.div_lt_iff_lt_mul (by omega)]
    have hmod_tb : (x ||| (x <<< s)).testBit (HMod.hMod j (s + s)) = x.testBit (HMod.hMod j s) := by
      rw [Nat.testBit_or, Nat.testBit_shiftLeft]
      set r := HMod.hMod j (s + s)
      set q := j / (s + s)
      have hr_lt : r < s + s := Nat.mod_lt j (by omega)
      have hd : (s + s) * q + r = j := Nat.div_add_mod j (s + s)
      by_cases hrs : r < s
      · have hmod_eq : HMod.hMod j s = r := by
          have hj_eq : j = r + s * (2 * q) := by rw [← hd]; ring
          conv_lhs => rw [hj_eq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hrs]
        rw [hmod_eq]
        simp [show ¬ s ≤ r by omega]
      · have hmod_eq : HMod.hMod j s = r - s := by
          have hmul : (s + s) * q + s = s * (2 * q + 1) := by ring
          have hj_eq : j = (r - s) + s * (2 * q + 1) := by omega
          conv_lhs => rw [hj_eq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
        rw [hmod_eq]
        have hfalse : x.testBit r = false :=
          Nat.testBit_lt_two_pow (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega) (by omega)))
        simp [hfalse, show s ≤ r by omega]
    rw [hmod_tb]
    by_cases h : j / s < 2 ^ (k + 1)
    · simp [h, hlt_iff.mpr h]
    · simp [h, show ¬ j / (s + s) < 2 ^ k from mt hlt_iff.mp h]

/-- Bit-width upper bound for `repK k x s`. -/
theorem repK_lt (k x s : ℕ) (hs : 0 < s) (hx : x < 2 ^ s) :
    repK k x s < 2 ^ (s * 2 ^ k) := by
  induction k generalizing x s with
  | zero => simpa [repK_zero] using hx
  | succ k ih =>
    rw [repK_succ]
    have hx' : x ||| (x <<< s) < 2 ^ (s + s) := by
      have h1 : x < 2 ^ (s + s) := lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega) (by omega))
      have h2 : x <<< s < 2 ^ (s + s) := by
        rw [Nat.shiftLeft_eq, pow_add]; exact Nat.mul_lt_mul_of_pos_right hx (by positivity)
      exact Nat.or_lt_two_pow h1 h2
    have h := ih (x ||| (x <<< s)) (s + s) (by omega) hx'
    simpa only [show (s + s) * 2 ^ k = s * 2 ^ (k + 1) by ring] using h

/-- An integer `n` is `R`-rough if no prime `p <= R` divides `n`. -/
def Rough (R n : ℕ) : Prop := ∀ p : ℕ, p.Prime → p ≤ R → ¬ p ∣ n

/-- The 8 residues coprime to 30: `1, 7, 11, 13, 17, 19, 23, 29`. -/
def res30 (r : ℕ) : ℕ :=
  match r with
  | 0 => 1 | 1 => 7 | 2 => 11 | 3 => 13 | 4 => 17 | 5 => 19 | 6 => 23 | _ => 29

/-- Integer value encoded by wheel slot `j` starting at 30-block base `b`. -/
def val30 (b j : ℕ) : ℕ := 30 * (b + j / 8) + res30 (HMod.hMod j 8)

/-- Packed 3-bit inverse lookup table mapping residues mod 30 to wheel indices `0..7`. -/
def resIdx30Tab : ℕ := 0x38000c00a20018400200000

/-- Wheel index `0..7` of a residue `m` mod 30. -/
def resIdx30 (m : ℕ) : ℕ := Nat.land (Nat.shiftRight resIdx30Tab (Nat.mul 3 m)) 7

/-- Canonical list of residues coprime to 30. -/
def residues30 : List ℕ := [1, 7, 11, 13, 17, 19, 23, 29]

/-- One-period (`8 * p`-bit) sieve seed marking all multiples of `p` on the mod-30 wheel. -/
def seed30 (p : ℕ) : ℕ :=
  residues30.foldl (fun acc r =>
    let x := Nat.mul r p
    Nat.lor acc
      (Nat.shiftLeft 1 (Nat.add (Nat.mul 8 (Nat.div x 30)) (resIdx30 (Nat.mod x 30))))) 0

/-- Fast periodic bitmask of length `>= L` marking all multiples of `p` on the mod-30 wheel. -/
def pat30Fast (L p : ℕ) : ℕ :=
  let per := Nat.mul 8 p
  let n := Nat.succ (Nat.div (Nat.add L per) per)
  let s0 := seed30 p
  let s1 := Nat.lor s0 (Nat.shiftLeft s0 per)
  let p2 := Nat.add per per
  let s2 := Nat.lor s1 (Nat.shiftLeft s1 p2)
  let p4 := Nat.add p2 p2
  let s3 := Nat.lor s2 (Nat.shiftLeft s2 p4)
  let k := Nat.log2 n
  let u := repK (Nat.sub k 3) s3 (Nat.add p4 p4)
  Nat.lor u (Nat.shiftLeft u (Nat.mul (Nat.sub n (Nat.shiftLeft 1 k)) per))

/-- Pre-combined survival bitmask for a prime group `(M, ps)` of period `M` on `L` wheel slots. -/
def groupAllows (L : ℕ) (g : ℕ × List ℕ) : ℕ :=
  let len := Nat.add L (Nat.mul 8 g.1)
  let full := Nat.sub (Nat.shiftLeft 1 len) 1
  let m := g.2.foldl (fun acc p => Nat.lor acc (pat30Fast len p)) 0
  Nat.xor full (Nat.land m full)

lemma res30_lt_30 (r : ℕ) (hr : r < 8) : res30 r < 30 := by
  interval_cases r <;> decide

lemma res30_coprime_30 (r : ℕ) (hr : r < 8) : Nat.Coprime (res30 r) 30 := by
  interval_cases r <;> decide

lemma resIdx30_res30 (r : ℕ) (hr : r < 8) : resIdx30 (res30 r) = r := by
  interval_cases r <;> decide +kernel

lemma resIdx30_lt_8 (m : ℕ) : resIdx30 m < 8 := by
  dsimp [resIdx30]
  have h : (resIdx30Tab >>> (3 * m)) &&& 7 = HMod.hMod (resIdx30Tab >>> (3 * m)) (2 ^ 3) := by
    simpa using Nat.and_two_pow_sub_one_eq_mod (resIdx30Tab >>> (3 * m)) 3
  change (resIdx30Tab >>> (3 * m)) &&& 7 < 8
  rw [h]; exact Nat.mod_lt _ (by decide)

/-- `val30 b` is injective on wheel slot indices. -/
theorem val30_inj (b : ℕ) : Function.Injective (val30 b) := by
  intro j1 j2 h
  dsimp [val30] at h
  have h1 : HMod.hMod j1 8 < 8 := Nat.mod_lt j1 (by omega)
  have h2 : HMod.hMod j2 8 < 8 := Nat.mod_lt j2 (by omega)
  have hmod1 : HMod.hMod (val30 b j1) 30 = res30 (HMod.hMod j1 8) := by
    dsimp [val30]; rw [add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (res30_lt_30 _ h1)]
  have hmod2 : HMod.hMod (val30 b j2) 30 = res30 (HMod.hMod j2 8) := by
    dsimp [val30]; rw [add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (res30_lt_30 _ h2)]
  have hrem : res30 (HMod.hMod j1 8) = res30 (HMod.hMod j2 8) := by
    rw [← hmod1, ← hmod2]; congr 1
  have hr_eq : HMod.hMod j1 8 = HMod.hMod j2 8 := by
    interval_cases h1v : HMod.hMod j1 8 <;> interval_cases h2v : HMod.hMod j2 8 <;>
      simp_all [res30]
  have hdiv : j1 / 8 = j2 / 8 := by rw [hr_eq] at h; omega
  have hd1 := Nat.div_add_mod j1 8
  have hd2 := Nat.div_add_mod j2 8
  omega

/-- Every integer produced by `val30 b j` is coprime to 30. -/
theorem val30_coprime_30 (b j : ℕ) : Nat.Coprime (val30 b j) 30 := by
  have h1 : HMod.hMod j 8 < 8 := Nat.mod_lt j (by omega)
  have hmod : HMod.hMod (val30 b j) 30 = res30 (HMod.hMod j 8) := by
    dsimp [val30]; rw [add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (res30_lt_30 _ h1)]
  change Nat.gcd (val30 b j) 30 = 1
  rw [Nat.gcd_comm, Nat.gcd_rec, hmod]
  exact res30_coprime_30 _ h1

lemma exists_res30_of_coprime_30 {n : ℕ} (hc : Nat.Coprime n 30) :
    ∃ r < 8, HMod.hMod n 30 = res30 r := by
  have hc' : Nat.Coprime (HMod.hMod n 30) 30 := by
    change Nat.gcd (HMod.hMod n 30) 30 = 1
    rw [← Nat.gcd_rec, Nat.gcd_comm]; exact hc
  have hlt : HMod.hMod n 30 < 30 := Nat.mod_lt n (by decide)
  interval_cases hm : HMod.hMod n 30
  all_goals
    first
    | exact absurd hc' (by decide)
    | exact ⟨0, by decide, rfl⟩ | exact ⟨1, by decide, rfl⟩ | exact ⟨2, by decide, rfl⟩
    | exact ⟨3, by decide, rfl⟩ | exact ⟨4, by decide, rfl⟩ | exact ⟨5, by decide, rfl⟩
    | exact ⟨6, by decide, rfl⟩ | exact ⟨7, by decide, rfl⟩

lemma mem_residues30_iff (q : ℕ) : q ∈ residues30 ↔ q < 30 ∧ Nat.Coprime q 30 := by
  constructor
  · intro h
    simp only [residues30, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · rintro ⟨hlt, hc⟩
    interval_cases q <;> first | exact absurd hc (by decide) | decide

lemma val30_seedIdx (x : ℕ) (hcop : Nat.Coprime x 30) :
    val30 0 (8 * (x / 30) + resIdx30 (HMod.hMod x 30)) = x := by
  obtain ⟨r, hr, hmod⟩ := exists_res30_of_coprime_30 hcop
  rw [hmod, resIdx30_res30 r hr]
  dsimp [val30]
  rw [zero_add, add_comm (8 * (x / 30)) r, Nat.add_mul_div_left _ _ (by omega),
      Nat.div_eq_of_lt hr, zero_add, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr, ← hmod]
  exact Nat.div_add_mod x 30

lemma foldl_lor_lt (l : List ℕ) (f : ℕ → ℕ) (init B : ℕ)
    (hinit : init < 2 ^ B) (hf : ∀ r ∈ l, f r < 2 ^ B) :
    l.foldl (fun acc r => Nat.lor acc (f r)) init < 2 ^ B := by
  induction l generalizing init with
  | nil => exact hinit
  | cons a t ih =>
    simp only [List.foldl_cons, nat_lor_eq]
    apply ih
    · exact Nat.or_lt_two_pow hinit (hf a (List.mem_cons_self ..))
    · intro r hr; exact hf r (List.mem_cons_of_mem a hr)

lemma testBit_foldl_lor (l : List ℕ) (f : ℕ → ℕ) (init j : ℕ) :
    (l.foldl (fun acc r => Nat.lor acc (f r)) init).testBit j =
      (init.testBit j || l.any (fun r => (f r).testBit j)) := by
  induction l generalizing init with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons, List.any_cons]
    rw [ih, nat_lor_eq, Nat.testBit_or, Bool.or_assoc]

lemma seed30_lt (p : ℕ) (_hp : 1 ≤ p) : seed30 p < 2 ^ (8 * p) := by
  unfold seed30
  apply foldl_lor_lt
  · positivity
  · intro r hr
    simp only [nat_shl_eq, nat_add_eq, nat_mul_eq, nat_div_eq, nat_mod_eq]
    have hr30 : r < 30 := ((mem_residues30_iff r).mp hr).1
    have hdiv : (r * p) / 30 < p := by
      rw [Nat.div_lt_iff_lt_mul (by omega)]; nlinarith
    have hidx : 8 * ((r * p) / 30) + resIdx30 (HMod.hMod (r * p) 30) < 8 * p := by
      have := resIdx30_lt_8 (HMod.hMod (r * p) 30); omega
    rw [Nat.shiftLeft_eq, one_mul]
    exact Nat.pow_lt_pow_right (by omega) hidx

/-- Exact bit specification of the single-period mod-30 wheel seed `seed30 p`. -/
theorem seed30_testBit (p : ℕ) (_hp : 1 ≤ p) (hcop : Nat.Coprime p 30) (j : ℕ) (hj : j < 8 * p) :
    (seed30 p).testBit j = decide (p ∣ val30 0 j) := by
  unfold seed30
  rw [testBit_foldl_lor, Nat.zero_testBit, Bool.false_or]
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, decide_eq_true_eq, nat_shl_eq, nat_add_eq, nat_mul_eq,
    nat_div_eq, nat_mod_eq]
  have h1 : ∀ a b : ℕ, (1 <<< a).testBit b = true ↔ a = b := by
    intro a b
    rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow, decide_eq_true_eq]
  simp_rw [h1]
  constructor
  · rintro ⟨r, hr, heq⟩
    have hrcop : Nat.Coprime r 30 := ((mem_residues30_iff r).mp hr).2
    have hval := val30_seedIdx (r * p) (hrcop.mul_left hcop)
    rw [heq] at hval
    rw [hval]; exact dvd_mul_left p r
  · rintro ⟨q, hq⟩
    have hj8 : j / 8 < p := by omega
    have hval_lt : val30 0 j < 30 * p := by
      dsimp [val30]; have := res30_lt_30 _ (Nat.mod_lt j (by omega)); omega
    have hq_lt : q < 30 := by nlinarith
    have hval_cop : Nat.Coprime (val30 0 j) 30 := val30_coprime_30 0 j
    rw [hq] at hval_cop
    have hq_cop : Nat.Coprime q 30 := (Nat.coprime_mul_iff_left.mp hval_cop).2
    refine ⟨q, (mem_residues30_iff q).mpr ⟨hq_lt, hq_cop⟩, ?_⟩
    apply val30_inj 0
    rw [val30_seedIdx (q * p) (hq_cop.mul_left hcop), hq, mul_comm]

lemma val30_mod_period (p j : ℕ) :
    val30 0 j = val30 0 (HMod.hMod j (8 * p)) + 30 * p * (j / (8 * p)) := by
  set q := j / (8 * p)
  set r := HMod.hMod j (8 * p)
  have hd : 8 * p * q + r = j := Nat.div_add_mod j (8 * p)
  have hmod8 : HMod.hMod j 8 = HMod.hMod r 8 := by
    have : j = r + 8 * (p * q) := by rw [← hd]; ring
    conv_lhs => rw [this, Nat.add_mul_mod_self_left]
  have hdiv8 : j / 8 = r / 8 + p * q := by
    have : j = r + 8 * (p * q) := by rw [← hd]; ring
    conv_lhs => rw [this, Nat.add_mul_div_left _ _ (by omega)]
  dsimp [val30]
  rw [hmod8, hdiv8]; ring

/-- Soundness of the doubled periodic wheel bitmask `pat30Fast L p` on all `j < L`. -/
theorem pat30Fast_testBit (L p : ℕ) (hp : 7 ≤ p) (hcop : Nat.Coprime p 30)
    (hL : 8 * (8 * p) ≤ L) (j : ℕ) (hj : j < L) :
    (pat30Fast L p).testBit j = decide (p ∣ val30 0 j) := by
  unfold pat30Fast
  simp only [nat_lor_eq, nat_shl_eq, nat_add_eq, nat_sub_eq, nat_mul_eq, nat_div_eq]
  set per := 8 * p
  set n := (L + per) / per + 1
  set s0 := seed30 p
  have hper_pos : 0 < per := by omega
  have hs0_lt : s0 < 2 ^ per := seed30_lt p (by omega)
  have hn_ge8 : 8 ≤ n := by
    have : 8 * per ≤ L + per := by omega
    have hdiv : 8 ≤ (L + per) / per := (Nat.le_div_iff_mul_le hper_pos).mpr this
    omega
  set k := Nat.log2 n
  have hk_ge3 : 3 ≤ k := (Nat.le_log2 (by omega)).mpr (by omega)
  have h2k_le : 2 ^ k ≤ n := Nat.log2_self_le (by omega)
  have hn_lt : n < 2 ^ (k + 1) := Nat.lt_log2_self
  have hrep_split : ∀ a b x s, repK a (repK b x s) (s * 2 ^ b) = repK (b + a) x s := by
    intro a b
    induction b with
    | zero => intro x s; simp [repK_zero]
    | succ b ih =>
      intro x s
      rw [show b + 1 + a = (b + a) + 1 by omega, repK_succ (b + a), repK_succ b]
      rw [← ih (x ||| (x <<< s)) (s + s)]
      congr 1; ring
  have hu_eq : repK (k - 3)
      (((s0 ||| (s0 <<< per)) ||| ((s0 ||| (s0 <<< per)) <<< (per + per))) |||
        (((s0 ||| (s0 <<< per)) ||| ((s0 ||| (s0 <<< per)) <<< (per + per))) <<<
          ((per + per) + (per + per))))
      (((per + per) + (per + per)) + ((per + per) + (per + per))) = repK k s0 per := by
    have h8 : (((per + per) + (per + per)) + ((per + per) + (per + per))) = per * 2 ^ 3 := by ring
    rw [h8]
    have hstep := hrep_split (k - 3) 3 s0 per
    rw [show 3 + (k - 3) = k by omega] at hstep
    exact hstep
  have hsh_one : (1 <<< k) = 2 ^ k := by rw [Nat.shiftLeft_eq, one_mul]
  change ((repK (k - 3)
      (((s0 ||| (s0 <<< per)) ||| ((s0 ||| (s0 <<< per)) <<< (per + per))) |||
        (((s0 ||| (s0 <<< per)) ||| ((s0 ||| (s0 <<< per)) <<< (per + per))) <<<
          ((per + per) + (per + per))))
      (((per + per) + (per + per)) + ((per + per) + (per + per)))) |||
      ((repK (k - 3)
      (((s0 ||| (s0 <<< per)) ||| ((s0 ||| (s0 <<< per)) <<< (per + per))) |||
        (((s0 ||| (s0 <<< per)) ||| ((s0 ||| (s0 <<< per)) <<< (per + per))) <<<
          ((per + per) + (per + per))))
      (((per + per) + (per + per)) + ((per + per) + (per + per)))) <<<
        ((n - (1 <<< k)) * per))).testBit j =
    decide (p ∣ val30 0 j)
  rw [hu_eq, hsh_one, Nat.testBit_or, Nat.testBit_shiftLeft]
  have htb_u : ∀ i, (repK k s0 per).testBit i =
      (decide (i / per < 2 ^ k) && s0.testBit (HMod.hMod i per)) :=
    testBit_repK k s0 per hper_pos hs0_lt
  rw [htb_u j]
  have hj_div_lt : j / per < n := by
    have : j < L + per := by omega
    have hle : j / per ≤ (L + per) / per := Nat.div_le_div_right this.le
    omega
  have hdvd_mod : (p ∣ val30 0 (HMod.hMod j per)) ↔ (p ∣ val30 0 j) := by
    have h := val30_mod_period p j
    constructor
    · intro h1; rw [h]; exact dvd_add h1 ⟨30 * (j / per), by ring⟩
    · intro h1; rw [h] at h1
      exact (Nat.dvd_add_left ⟨30 * (j / per), by ring⟩).mp h1
  have hs0_j : s0.testBit (HMod.hMod j per) = decide (p ∣ val30 0 j) := by
    rw [seed30_testBit p (by omega) hcop _ (Nat.mod_lt j hper_pos)]
    exact Bool.eq_iff_iff.mpr (by simpa [per] using hdvd_mod)
  by_cases hlow : j / per < 2 ^ k
  · simp only [hlow, decide_true, Bool.true_and, hs0_j]
    cases htb : decide (p ∣ val30 0 j)
    · simp only [Bool.false_or, Bool.and_eq_false_iff, decide_eq_false_iff_not]
      by_cases hge : (n - 2 ^ k) * per ≤ j
      · right
        rw [htb_u (j - (n - 2 ^ k) * per)]
        have hmod_sub : HMod.hMod (j - (n - 2 ^ k) * per) per = HMod.hMod j per := by
          have hmc : per * (n - 2 ^ k) = (n - 2 ^ k) * per := mul_comm _ _
          have : j = (j - (n - 2 ^ k) * per) + per * (n - 2 ^ k) := by omega
          conv_rhs => rw [this, Nat.add_mul_mod_self_left]
        rw [hmod_sub, hs0_j, htb, Bool.and_false]
      · left; exact hge
    · simp
  · have hge : (n - 2 ^ k) * per ≤ j := by
      have : n - 2 ^ k ≤ 2 ^ k := by rw [pow_succ] at hn_lt; omega
      have hdiv_ge : 2 ^ k ≤ j / per := by omega
      have h1 : (n - 2 ^ k) * per ≤ (j / per) * per :=
        Nat.mul_le_mul_right per (this.trans hdiv_ge)
      have h2 : (j / per) * per ≤ j := Nat.div_mul_le_self j per
      omega
    simp only [hlow, decide_false, Bool.false_and, Bool.false_or, hge, decide_true, Bool.true_and]
    rw [htb_u (j - (n - 2 ^ k) * per)]
    have hdiv_sub : (j - (n - 2 ^ k) * per) / per < 2 ^ k := by
      have h1 : j - (n - 2 ^ k) * per < 2 ^ k * per := by
        have hlt_n : j < n * per := (Nat.div_lt_iff_lt_mul hper_pos).mp hj_div_lt
        have hmul : (n - 2 ^ k) * per + 2 ^ k * per = n * per := by
          rw [← Nat.add_mul, Nat.sub_add_cancel h2k_le]
        omega
      exact (Nat.div_lt_iff_lt_mul hper_pos).mpr h1
    have hmod_sub : HMod.hMod (j - (n - 2 ^ k) * per) per = HMod.hMod j per := by
      have hmc : per * (n - 2 ^ k) = (n - 2 ^ k) * per := mul_comm _ _
      have : j = (j - (n - 2 ^ k) * per) + per * (n - 2 ^ k) := by omega
      conv_rhs => rw [this, Nat.add_mul_mod_self_left]
    rw [hmod_sub, hs0_j]
    simp [hdiv_sub]

/-- Soundness of shifting a pre-combined prime-group survival mask `groupAllows L (M, ps)`
to any base 30-block `b`. -/
theorem groupAllows_testBit (L M : ℕ) (ps : List ℕ) (hM : 0 < M)
    (hok : ∀ p ∈ ps, p ∣ M ∧ 7 ≤ p ∧ Nat.Coprime p 30 ∧ 8 * (8 * p) ≤ L)
    (b j : ℕ) (hj : j < L) :
    ((groupAllows L (M, ps)) >>> (8 * HMod.hMod b M)).testBit j =
      decide (∀ p ∈ ps, ¬ p ∣ val30 b j) := by
  unfold groupAllows
  simp only [nat_xor_eq, nat_land_eq, nat_shl_eq, nat_add_eq, nat_sub_eq, nat_mul_eq]
  set len := L + 8 * M
  set full := (1 <<< len) - 1
  set j' := 8 * HMod.hMod b M + j
  have hj'_lt : j' < len := by
    have : HMod.hMod b M < M := Nat.mod_lt b hM
    omega
  rw [Nat.testBit_shiftRight, Nat.testBit_xor, Nat.testBit_and]
  have hfull_bit : full.testBit j' = true := by
    dsimp [full]
    rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one]
    simp [hj'_lt]
  rw [hfull_bit, Bool.and_true, Bool.true_xor]
  rw [testBit_foldl_lor, Nat.zero_testBit, Bool.false_or]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.not_eq_true', List.any_eq_false, decide_eq_true_eq]
  constructor
  · intro hall p hp hdvd
    have ⟨hpM, hp7, hcop, hLp⟩ := hok p hp
    have hpat := pat30Fast_testBit len p hp7 hcop (by omega) j' hj'_lt
    have hne := hall p hp
    rw [hpat] at hne
    have hval_congr : val30 b j = val30 0 j' + 30 * M * (b / M) := by
      have hbm : M * (b / M) + HMod.hMod b M = b := Nat.div_add_mod b M
      have hdiv8 : j' / 8 = HMod.hMod b M + j / 8 := by
        dsimp [j']; rw [add_comm, Nat.add_mul_div_left _ _ (by omega), add_comm]
      have hmod8 : HMod.hMod j' 8 = HMod.hMod j 8 := by
        dsimp [j']; rw [add_comm, Nat.add_mul_mod_self_left]
      dsimp [val30]; rw [hdiv8, hmod8, zero_add]
      conv_lhs => rw [← hbm]
      ring
    have hdvd' : p ∣ val30 0 j' := by
      rw [hval_congr] at hdvd
      obtain ⟨k, hk⟩ := hpM
      exact (Nat.dvd_add_left ⟨30 * k * (b / M), by rw [hk]; ring⟩).mp hdvd
    simp [hdvd'] at hne
  · intro hall p hp
    have ⟨hpM, hp7, hcop, hLp⟩ := hok p hp
    rw [pat30Fast_testBit len p hp7 hcop (by omega) j' hj'_lt, decide_eq_true_eq]
    intro hdvd'
    have hval_congr : val30 b j = val30 0 j' + 30 * M * (b / M) := by
      have hbm : M * (b / M) + HMod.hMod b M = b := Nat.div_add_mod b M
      have hdiv8 : j' / 8 = HMod.hMod b M + j / 8 := by
        dsimp [j']; rw [add_comm, Nat.add_mul_div_left _ _ (by omega), add_comm]
      have hmod8 : HMod.hMod j' 8 = HMod.hMod j 8 := by
        dsimp [j']; rw [add_comm, Nat.add_mul_mod_self_left]
      dsimp [val30]; rw [hdiv8, hmod8, zero_add]
      conv_lhs => rw [← hbm]
      ring
    obtain ⟨k, hk⟩ := hpM
    have hdvd : p ∣ val30 b j := by
      rw [hval_congr]; exact dvd_add hdvd' ⟨30 * k * (b / M), by rw [hk]; ring⟩
    exact hall p hp hdvd

/-- Fuel-bounded structural trial-division loop (avoids well-founded recursion overhead). -/
def isPrimeFastLoop (p : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | fuel + 1, d =>
    if Nat.blt p (Nat.mul d d) then true
    else if Nat.beq (Nat.mod p d) 0 then false
    else isPrimeFastLoop p fuel (Nat.succ d)

/-- Fast structural trial-division primality test (returns `true` on every prime). -/
def isPrimeFast (p : ℕ) : Bool :=
  if Nat.blt p 2 then false else isPrimeFastLoop p p 2

lemma isPrimeFastLoop_of_prime (p : ℕ) (hp : p.Prime) :
    ∀ fuel d, 2 ≤ d → isPrimeFastLoop p fuel d = true := by
  intro fuel
  induction fuel with
  | zero => intro _ _; rfl
  | succ fuel ih =>
    intro d hd
    dsimp only [isPrimeFastLoop]
    split_ifs with hgt hmod
    · rfl
    · exfalso
      have hle : d * d ≤ p := by
        simp only [Nat.blt_eq] at hgt
        change ¬ p < d * d at hgt; omega
      have hdvd : d ∣ p := by
        simp only [Nat.beq_eq] at hmod
        exact Nat.dvd_of_mod_eq_zero hmod
      rcases hp.eq_one_or_self_of_dvd d hdvd with rfl | rfl
      · omega
      · nlinarith [hp.two_le]
    · exact ih (d + 1) (by omega)

/-- Completeness of `isPrimeFast` for all primes `p`. -/
theorem isPrimeFast_of_prime (p : ℕ) (hp : p.Prime) : isPrimeFast p = true := by
  unfold isPrimeFast
  have h2 : ¬ Nat.blt p 2 = true := by
    simp only [Nat.blt_eq]; have := hp.two_le; omega
  simp only [h2]
  exact isPrimeFastLoop_of_prime p hp p 2 (by omega)

/-- Structural checker confirming that `flat` contains every prime in `[lo, lo + k)`. -/
def allPrimesCoveredRec (lo : ℕ) (flat : List ℕ) : ℕ → Bool
  | 0 => true
  | k + 1 =>
    let p := lo + k
    (if isPrimeFast p then flat.contains p else true) && allPrimesCoveredRec lo flat k

/-- Soundness of `allPrimesCoveredRec`: every prime in `[lo, lo + k)` belongs to `flat`. -/
theorem allPrimesCoveredRec_sound (lo : ℕ) (flat : List ℕ) (k : ℕ)
    (h : allPrimesCoveredRec lo flat k = true) :
    ∀ p, lo ≤ p → p < lo + k → p.Prime → p ∈ flat := by
  induction k with
  | zero => intro p h1 h2 _; omega
  | succ k ih =>
    simp only [allPrimesCoveredRec, Bool.and_eq_true] at h
    intro p h1 h2 hp
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp h2) with hlt | heq
    · exact ih h.2 p h1 hlt hp
    · rw [heq] at hp ⊢
      have hpf : isPrimeFast (lo + k) = true := isPrimeFast_of_prime (lo + k) hp
      have hc := h.1
      rw [hpf] at hc
      simp only [↓reduceIte, List.contains_eq_mem, decide_eq_true_eq] at hc
      exact hc

/-! ## Section 3: Generic SWAR Popcount & 256-Bit Moment-SWAR -/

/-- Number of set bits of `x` in the half-open bit range `[lo, lo + len)`. -/
def cnt (x lo len : ℕ) : ℕ :=
  ((Finset.Ico lo (lo + len)).filter (fun j => x.testBit j = true)).card

lemma cnt_add (x lo a b : ℕ) :
    cnt x lo (a + b) = cnt x lo a + cnt x (lo + a) b := by
  unfold cnt
  have hU : Finset.Ico lo (lo + (a + b)) =
      Finset.Ico lo (lo + a) ∪ Finset.Ico (lo + a) (lo + a + b) := by
    ext i; simp only [Finset.mem_Ico, Finset.mem_union]; omega
  rw [hU, Finset.filter_union, Finset.card_union_of_disjoint]
  rw [Finset.disjoint_left]
  intro i h1 h2
  simp only [Finset.mem_filter, Finset.mem_Ico] at h1 h2
  omega

lemma cnt_le (x lo len : ℕ) : cnt x lo len ≤ len := by
  unfold cnt
  exact (Finset.card_filter_le _ _).trans (by simp)

lemma cnt_one (x lo : ℕ) : cnt x lo 1 = if x.testBit lo = true then 1 else 0 := by
  unfold cnt
  have hIco : Finset.Ico lo (lo + 1) = {lo} := by
    ext i; simp only [Finset.mem_Ico, Finset.mem_singleton]; omega
  rw [hIco]
  by_cases h : x.testBit lo = true <;> simp [Finset.filter_singleton, h]

/-- Extract the `i`-th `w`-bit lane from `x`. -/
def fld (x w i : ℕ) : ℕ := HMod.hMod (x >>> (w * i)) (2 ^ w)

lemma fld_lt (x w i : ℕ) : fld x w i < 2 ^ w := Nat.mod_lt _ (by positivity)

lemma testBit_fld (x w i j : ℕ) :
    (fld x w i).testBit j = (decide (j < w) && x.testBit (w * i + j)) := by
  unfold fld
  rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]

lemma fld_zero_of_lt (x w i : ℕ) (hx : x < 2 ^ (w * i)) : fld x w i = 0 := by
  unfold fld
  rw [Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hx, Nat.zero_mod]

/-- GMP-friendly variant of `fld` using `Nat.div` and `Nat.pow 2 _` instead of
`Nat.shiftRight` for fast kernel evaluation on multi-megabit integers. -/
def fldDiv (x w i : ℕ) : ℕ := Nat.mod (Nat.div x (Nat.pow 2 (Nat.mul w i))) (Nat.pow 2 w)

/-- `fldDiv` equals `fld` for all `x, w, i`. -/
theorem fldDiv_eq_fld (x w i : ℕ) : fldDiv x w i = fld x w i := by
  unfold fldDiv fld
  rw [nat_mod_eq, nat_div_eq, nat_mul_eq, Nat.shiftRight_eq_div_pow]
  rfl

/-- SWAR popcount invariant at level `r`: each `2^r`-bit lane of `y` holds the popcount
of the corresponding `2^r`-bit block of `x`. -/
def swarInv (L r y x : ℕ) : Prop :=
  y < 2 ^ L ∧ ∀ i, i * 2 ^ r < L → fld y (2 ^ r) i = cnt x (i * 2 ^ r) (2 ^ r)

/-- Base case `r = 0` of `swarInv`: every bit is its own 1-bit popcount. -/
theorem swarInv_zero (L x : ℕ) (hx : x < 2 ^ L) : swarInv L 0 x x := by
  refine ⟨hx, fun i _ => ?_⟩
  simp only [pow_zero, mul_one, fld, pow_one, cnt_one]
  have htb : x.testBit i = decide (HMod.hMod (x >>> i) 2 = 1) := by
    rw [Nat.testBit, Nat.and_comm, Nat.and_one_is_mod]
    have hlt : HMod.hMod (x >>> i) 2 < 2 := Nat.mod_lt _ (by omega)
    interval_cases HMod.hMod (x >>> i) 2 <;> decide
  rw [htb]
  have hlt : HMod.hMod (x >>> i) 2 < 2 := Nat.mod_lt _ (by omega)
  interval_cases hm : HMod.hMod (x >>> i) 2 <;> simp [hm]

/-- Carry-free lane addition: if every `w`-bit lane sum is `< 2^w`, addition acts lane-wise. -/
theorem fld_add_no_carry (w a b : ℕ) (ha : ∀ i, fld a w i + fld b w i < 2 ^ w) :
    ∀ i, fld (a + b) w i = fld a w i + fld b w i := by
  intro i
  induction i generalizing a b with
  | zero =>
    simp only [fld, mul_zero, Nat.shiftRight_zero]
    have h0 := ha 0
    simp only [fld, mul_zero, Nat.shiftRight_zero] at h0
    have hda := Nat.div_add_mod a (2 ^ w)
    have hdb := Nat.div_add_mod b (2 ^ w)
    have heq : a + b =
        (HMod.hMod a (2 ^ w) + HMod.hMod b (2 ^ w)) + 2 ^ w * (a / 2 ^ w + b / 2 ^ w) := by
      linarith
    rw [heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h0]
  | succ i ih =>
    have hpos : 0 < 2 ^ w := by positivity
    have h0 := ha 0
    simp only [fld, mul_zero, Nat.shiftRight_zero] at h0
    have hda := Nat.div_add_mod a (2 ^ w)
    have hdb := Nat.div_add_mod b (2 ^ w)
    have hdiv : (a + b) / 2 ^ w = a / 2 ^ w + b / 2 ^ w := by
      have heq : a + b =
          (HMod.hMod a (2 ^ w) + HMod.hMod b (2 ^ w)) + 2 ^ w * (a / 2 ^ w + b / 2 ^ w) := by
        linarith
      rw [heq, Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt h0, zero_add]
    have ha' : ∀ k, fld (a / 2 ^ w) w k + fld (b / 2 ^ w) w k < 2 ^ w := by
      intro k
      have hk := ha (k + 1)
      simpa only [fld, Nat.shiftRight_eq_div_pow, show w * (k + 1) = w + w * k by ring,
        pow_add, ← Nat.div_div_eq_div_mul] using hk
    have hstep := ih (a / 2 ^ w) (b / 2 ^ w) ha'
    rw [← hdiv] at hstep
    simpa only [fld, Nat.shiftRight_eq_div_pow, show w * (i + 1) = w + w * i by ring,
      pow_add, ← Nat.div_div_eq_div_mul] using hstep

lemma fld_land_repMask (y w keep k i : ℕ) (hkeep : keep ≤ w) (hi : i < 2 ^ k) :
    fld (y &&& repK k (2 ^ keep - 1) w) w i = HMod.hMod (fld y w i) (2 ^ keep) := by
  apply Nat.eq_of_testBit_eq; intro b
  rw [testBit_fld, Nat.testBit_mod_two_pow, testBit_fld, Nat.testBit_and]
  by_cases hbw : b < w
  · have hpos : 0 < w := by omega
    have hlt : 2 ^ keep - 1 < 2 ^ w := by
      have h1 : 2 ^ keep ≤ 2 ^ w := Nat.pow_le_pow_right (by omega) hkeep
      have h2 : 0 < 2 ^ keep := by positivity
      omega
    rw [testBit_repK k (2 ^ keep - 1) w hpos hlt (w * i + b)]
    have hdiv : (w * i + b) / w = i := by
      rw [add_comm, Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt hbw, zero_add]
    have hmod : HMod.hMod (w * i + b) w = b := by
      rw [add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hbw]
    rw [hdiv, hmod, Nat.testBit_two_pow_sub_one]
    simp [hbw, hi, Bool.and_comm]
  · simp [hbw, show ¬ b < keep by omega]

lemma fld_double_lo_hi (y s i : ℕ) :
    fld y (2 * s) i = fld y s (2 * i) + 2 ^ s * fld y s (2 * i + 1) := by
  unfold fld
  have h1 : 2 * s * i = s * (2 * i) := by ring
  have h2 : s * (2 * i + 1) = 2 * s * i + s := by ring
  rw [h1, h2, ← h1]
  set z := y >>> (2 * s * i)
  have hz_shift : y >>> (2 * s * i + s) = z / 2 ^ s := by
    simp only [z, Nat.shiftRight_eq_div_pow, pow_add, ← Nat.div_div_eq_div_mul]
  rw [hz_shift]
  have hpow : 2 ^ (2 * s) = 2 ^ s * 2 ^ s := by rw [two_mul, pow_add]
  rw [hpow]
  have hd := Nat.div_add_mod z (2 ^ s)
  have hd2 := Nat.div_add_mod (z / 2 ^ s) (2 ^ s)
  have hdecomp : z = (HMod.hMod z (2 ^ s) + 2 ^ s * HMod.hMod (z / 2 ^ s) (2 ^ s)) +
      (2 ^ s * 2 ^ s) * ((z / 2 ^ s) / 2 ^ s) := by
    conv_lhs => rw [← hd, ← hd2]
    ring
  have hlt1 : HMod.hMod z (2 ^ s) < 2 ^ s := Nat.mod_lt _ (by positivity)
  have hlt2 : HMod.hMod (z / 2 ^ s) (2 ^ s) < 2 ^ s := Nat.mod_lt _ (by positivity)
  have hlt : HMod.hMod z (2 ^ s) + 2 ^ s * HMod.hMod (z / 2 ^ s) (2 ^ s) < 2 ^ s * 2 ^ s := by
    have : 2 ^ s * (HMod.hMod (z / 2 ^ s) (2 ^ s) + 1) ≤ 2 ^ s * 2 ^ s :=
      Nat.mul_le_mul_left _ hlt2
    linarith
  conv_lhs => rw [hdecomp, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]

/-- Masked SWAR popcount step (`(y &&& m) + ((y >>> s) &&& m)`), valid for all `r < k`. -/
theorem swarStep_masked_inv (k r y x : ℕ) (hL : r < k)
    (hinv : swarInv (2 ^ k) r y x) :
    let s := 2 ^ r
    let m := repK (k - r - 1) (2 ^ s - 1) (2 * s)
    let y' := (y &&& m) + ((y >>> s) &&& m)
    swarInv (2 ^ k) (r + 1) y' x := by
  dsimp only
  set s := 2 ^ r
  set m := repK (k - r - 1) (2 ^ s - 1) (2 * s)
  have hs_pos : 0 < s := by positivity
  have h2s_pos : 0 < 2 ^ s := by positivity
  have hlt_pow : 2 ^ s - 1 < 2 ^ (2 * s) := by
    have : 2 ^ s < 2 ^ (2 * s) := Nat.pow_lt_pow_right (by omega) (by omega)
    omega
  have hpow_split : 2 * s * 2 ^ (k - r - 1) = 2 ^ k := by
    dsimp [s]; rw [← pow_succ', ← pow_add]; congr 1; omega
  have hm_lt : m < 2 ^ (2 ^ k) := by
    have hlt := repK_lt (k - r - 1) (2 ^ s - 1) (2 * s) (by omega) hlt_pow
    rw [hpow_split] at hlt; exact hlt
  have hfld_lo : ∀ i, fld (y &&& m) (2 * s) i =
      if i < 2 ^ (k - r - 1) then fld y s (2 * i) else 0 := by
    intro i
    split_ifs with hi
    · rw [fld_land_repMask y (2 * s) s (k - r - 1) i (by omega) hi]
      rw [fld_double_lo_hi y s i, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (fld_lt y s (2 * i))]
    · apply fld_zero_of_lt
      have h1 : y &&& m < 2 ^ (2 ^ k) := Nat.and_lt_two_pow y hm_lt
      exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega)
        (by rw [← hpow_split]; exact Nat.mul_le_mul_left _ (by omega)))
  have hfld_hi : ∀ i, fld ((y >>> s) &&& m) (2 * s) i =
      if i < 2 ^ (k - r - 1) then fld y s (2 * i + 1) else 0 := by
    intro i
    split_ifs with hi
    · rw [fld_land_repMask (y >>> s) (2 * s) s (k - r - 1) i (by omega) hi]
      have hsh : fld (y >>> s) s (2 * i) = fld y s (2 * i + 1) := by
        unfold fld
        rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
            Nat.div_div_eq_div_mul, ← pow_add, show s + s * (2 * i) = s * (2 * i + 1) by ring]
      rw [fld_double_lo_hi (y >>> s) s i, Nat.add_mul_mod_self_left,
          Nat.mod_eq_of_lt (fld_lt _ s (2 * i)), hsh]
    · apply fld_zero_of_lt
      have h1 : (y >>> s) &&& m < 2 ^ (2 ^ k) := Nat.and_lt_two_pow _ hm_lt
      exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega)
        (by rw [← hpow_split]; exact Nat.mul_le_mul_left _ (by omega)))
  have hno_carry : ∀ i, fld (y &&& m) (2 * s) i + fld ((y >>> s) &&& m) (2 * s) i < 2 ^ (2 * s) := by
    intro i
    rw [hfld_lo i, hfld_hi i]
    split_ifs with hi
    · have h1 : fld y s (2 * i) ≤ s := by
        have hlt_L : (2 * i) * s < 2 ^ k := by rw [← hpow_split]; nlinarith
        rw [hinv.2 (2 * i) hlt_L]; exact cnt_le _ _ _
      have h2 : fld y s (2 * i + 1) ≤ s := by
        have hlt_L : (2 * i + 1) * s < 2 ^ k := by rw [← hpow_split]; nlinarith
        rw [hinv.2 (2 * i + 1) hlt_L]; exact cnt_le _ _ _
      have hpow_gt : 2 * s < 2 ^ (2 * s) := Nat.lt_two_pow_self
      omega
    · positivity
  constructor
  · have h2k_pos : 0 < 2 ^ k := by positivity
    have h2km1_pos : 0 < 2 ^ (2 ^ k - 1) := by positivity
    have hm_half : m < 2 ^ (2 ^ k - 1) := by
      have hbit : ∀ j, 2 ^ k - 1 ≤ j → m.testBit j = false := by
        intro j hj
        rw [testBit_repK (k - r - 1) (2 ^ s - 1) (2 * s) (by omega) hlt_pow j]
        by_cases hq : j / (2 * s) < 2 ^ (k - r - 1)
        · have hNpos : 0 < 2 ^ (k - r - 1) := by positivity
          have hj_lt : j < 2 ^ k := by
            have := (Nat.div_lt_iff_lt_mul (by omega : 0 < 2 * s)).mp hq
            nlinarith [hpow_split]
          have hj_eq : j = 2 ^ k - 1 := by omega
          have hmul : 2 * s * (2 ^ (k - r - 1) - 1) + 2 * s = 2 ^ k := by
            have : 2 * s * (2 ^ (k - r - 1) - 1) + 2 * s = 2 * s * ((2 ^ (k - r - 1) - 1) + 1) := by
              ring
            rw [this, Nat.sub_add_cancel hNpos, hpow_split]
          have hj_decomp : j = (2 * s - 1) + (2 * s) * (2 ^ (k - r - 1) - 1) := by omega
          have hmod_ge : HMod.hMod j (2 * s) = 2 * s - 1 := by
            conv_lhs => rw [hj_decomp, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
          rw [hmod_ge, Nat.testBit_two_pow_sub_one]; simp [show ¬ (2 * s - 1 < s) by omega]
        · simp [hq]
      by_contra hml; push Not at hml
      have hm_ne : m ≠ 0 := by omega
      have hlog : 2 ^ k - 1 ≤ m.log2 := (Nat.le_log2 hm_ne).mpr hml
      have htop : m.testBit m.log2 = true := Nat.testBit_log2 hm_ne
      rw [hbit m.log2 hlog] at htop; contradiction
    have ha1 : y &&& m < 2 ^ (2 ^ k - 1) := Nat.and_lt_two_pow y hm_half
    have ha2 : (y >>> s) &&& m < 2 ^ (2 ^ k - 1) := Nat.and_lt_two_pow _ hm_half
    have h2pow : 2 ^ (2 ^ k - 1) + 2 ^ (2 ^ k - 1) = 2 ^ (2 ^ k) := by
      rw [← two_mul, ← pow_succ', Nat.sub_add_cancel h2k_pos]
    omega
  · intro i hi
    have hpow : 2 ^ (r + 1) = 2 * s := by dsimp [s]; rw [pow_succ']
    rw [hpow] at hi ⊢
    have hi_lt : i < 2 ^ (k - r - 1) := by nlinarith [hpow_split]
    rw [fld_add_no_carry (2 * s) _ _ hno_carry i, hfld_lo i, hfld_hi i]
    simp only [hi_lt, ↓reduceIte]
    have h1 : (2 * i) * s < 2 ^ k := by nlinarith
    have h2 : (2 * i + 1) * s < 2 ^ k := by nlinarith
    have hc1 := hinv.2 (2 * i) h1
    have hc2 := hinv.2 (2 * i + 1) h2
    dsimp only [s] at hc1 hc2 ⊢
    rw [hc1, hc2]
    have hcnt := cnt_add x (i * (2 * 2 ^ r)) (2 ^ r) (2 ^ r)
    rw [show i * (2 * 2 ^ r) = 2 * i * 2 ^ r by ring,
        show 2 * i * 2 ^ r + 2 ^ r = (2 * i + 1) * 2 ^ r by ring,
        show 2 ^ r + 2 ^ r = 2 * 2 ^ r by ring] at hcnt
    rw [← hcnt, show 2 * i * 2 ^ r = i * (2 * 2 ^ r) by ring]

/-- Fast single-mask SWAR popcount step (`(y + (y >>> s)) &&& m`), valid for all `2 <= r < k`. -/
theorem swarStep_fast_inv (k r y x : ℕ) (hr : 2 ≤ r) (hL : r < k)
    (hinv : swarInv (2 ^ k) r y x) :
    let s := 2 ^ r
    let m := repK (k - r - 1) (2 ^ s - 1) (2 * s)
    let y' := (y + (y >>> s)) &&& m
    swarInv (2 ^ k) (r + 1) y' x := by
  dsimp only
  set s := 2 ^ r
  set m := repK (k - r - 1) (2 ^ s - 1) (2 * s)
  have hs_ge4 : 4 ≤ s := by
    have : 2 ^ 2 ≤ 2 ^ r := Nat.pow_le_pow_right (by omega) hr
    simpa [s] using this
  have h2s_pos : 0 < 2 ^ s := by positivity
  have hlt_pow : 2 ^ s - 1 < 2 ^ (2 * s) := by
    have : 2 ^ s < 2 ^ (2 * s) := Nat.pow_lt_pow_right (by omega) (by omega)
    omega
  have hpow_split : 2 * s * 2 ^ (k - r - 1) = 2 ^ k := by
    dsimp [s]; rw [← pow_succ', ← pow_add]; congr 1; omega
  have hm_lt : m < 2 ^ (2 ^ k) := by
    have hlt := repK_lt (k - r - 1) (2 ^ s - 1) (2 * s) (by omega) hlt_pow
    rw [hpow_split] at hlt; exact hlt
  have hno_carry : ∀ i, fld y s i + fld (y >>> s) s i < 2 ^ s := by
    intro i
    have hsh : fld (y >>> s) s i = fld y s (i + 1) := by
      unfold fld
      rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
          Nat.div_div_eq_div_mul, ← pow_add, show s + s * i = s * (i + 1) by ring]
    rw [hsh]
    have hbound : ∀ t, fld y s t ≤ s := by
      intro t
      by_cases ht : t * s < 2 ^ k
      · rw [hinv.2 t ht]; exact cnt_le _ _ _
      · rw [fld_zero_of_lt y s t (lt_of_lt_of_le hinv.1
          (Nat.pow_le_pow_right (by omega) (by rw [mul_comm]; omega)))]; omega
    have h1 := hbound i
    have h2 := hbound (i + 1)
    have hpow_big : 2 * s < 2 ^ s := by
      have h4 : ∀ n, 4 ≤ n → 2 * n < 2 ^ n := by
        intro n hn; induction n with
        | zero => omega
        | succ n ih =>
          rcases lt_or_ge n 4 with h | h
          · interval_cases n <;> omega
          · have := ih h; rw [pow_succ']; omega
      exact h4 s hs_ge4
    omega
  constructor
  · exact Nat.and_lt_two_pow _ hm_lt
  · intro i hi
    have hpow : 2 ^ (r + 1) = 2 * s := by dsimp [s]; rw [pow_succ']
    rw [hpow] at hi ⊢
    have hi_lt : i < 2 ^ (k - r - 1) := by nlinarith [hpow_split]
    rw [fld_land_repMask (y + (y >>> s)) (2 * s) s (k - r - 1) i (by omega) hi_lt]
    rw [fld_double_lo_hi (y + (y >>> s)) s i, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt (fld_lt _ s (2 * i))]
    rw [fld_add_no_carry s y (y >>> s) hno_carry (2 * i)]
    have hsh : fld (y >>> s) s (2 * i) = fld y s (2 * i + 1) := by
      unfold fld
      rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
          Nat.div_div_eq_div_mul, ← pow_add, show s + s * (2 * i) = s * (2 * i + 1) by ring]
    rw [hsh]
    have h1 : (2 * i) * s < 2 ^ k := by nlinarith
    have h2 : (2 * i + 1) * s < 2 ^ k := by nlinarith
    have hc1 := hinv.2 (2 * i) h1
    have hc2 := hinv.2 (2 * i + 1) h2
    dsimp only [s] at hc1 hc2 ⊢
    rw [hc1, hc2]
    have hcnt := cnt_add x (i * (2 * 2 ^ r)) (2 ^ r) (2 ^ r)
    rw [show i * (2 * 2 ^ r) = 2 * i * 2 ^ r by ring,
        show 2 * i * 2 ^ r + 2 ^ r = (2 * i + 1) * 2 ^ r by ring,
        show 2 ^ r + 2 ^ r = 2 * 2 ^ r by ring] at hcnt
    rw [← hcnt, show 2 * i * 2 ^ r = i * (2 * 2 ^ r) by ring]

/-- 256-bit Moment-SWAR invariant at merge stage `j <= 14` on a `4,194,304`-bit word
(parameterized by `L` so tactics never unfold `2^4194304`): each `256 * 2^j`-bit lane
packs `count + 2^24 * first_moment` over `2^j` sub-blocks of 256 bits. -/
def momInv256 (L j z x : ℕ) : Prop :=
  z < 2 ^ L ∧
  ∀ i < 2 ^ (14 - j),
    fld z (256 * 2 ^ j) i =
      (∑ r ∈ Finset.range (2 ^ j), cnt x (256 * (i * 2 ^ j + r)) 256) +
      2 ^ 24 * (∑ r ∈ Finset.range (2 ^ j), r * cnt x (256 * (i * 2 ^ j + r)) 256)

/-- Transition from 8-step SWAR popcount (`r = 8`) into stage `j = 0` of 256-bit Moment-SWAR. -/
theorem momInv256_zero (L z x : ℕ) (hL : L = 4194304) (hsw : swarInv L 8 z x) :
    momInv256 L 0 z x := by
  refine ⟨hsw.1, fun i hi => ?_⟩
  simp only [pow_zero, mul_one, Finset.range_one, Finset.sum_singleton, add_zero, zero_mul, mul_zero]
  have h := hsw.2 i (by omega)
  simpa only [show (2 : ℕ) ^ 8 = 256 by decide, mul_comm 256 i] using h

/-- Exact preservation of the 256-bit Moment-SWAR invariant under one shift-add-moment fold. -/
theorem momStep256_inv (L j z x : ℕ) (hL : L = 4194304) (hj : j < 14) (hinv : momInv256 L j z x) :
    let S := 256 * 2 ^ j
    let momM := repK (13 - j) (2 ^ 64 - 1) (2 * S)
    let cntM := repK (13 - j) (2 ^ 24 - 1) (2 * S)
    let hi := z >>> S
    let z' := ((z + hi) + ((hi &&& cntM) <<< (24 + j))) &&& momM
    momInv256 L (j + 1) z' x := by
  dsimp only
  set S := 256 * 2 ^ j
  set momM := repK (13 - j) (2 ^ 64 - 1) (2 * S)
  set cntM := repK (13 - j) (2 ^ 24 - 1) (2 * S)
  set hi := z >>> S
  have hS_ge : 256 ≤ S := by
    have : 1 ≤ 2 ^ j := Nat.one_le_two_pow
    exact Nat.le_mul_of_pos_right 256 this
  have hpow_split : 2 * S * 2 ^ (13 - j) = L := by
    have : 2 * (256 * 2 ^ j) * 2 ^ (13 - j) = 512 * (2 ^ j * 2 ^ (13 - j)) := by ring
    rw [show S = 256 * 2 ^ j from rfl, this, ← pow_add, show j + (13 - j) = 13 by omega, hL]
    norm_num
  have h64_lt : 2 ^ 64 - 1 < 2 ^ (2 * S) := by
    have h1 : 2 ^ 64 < 2 ^ (2 * S) := Nat.pow_lt_pow_right (by omega) (by omega)
    omega
  have h24_lt : 2 ^ 24 - 1 < 2 ^ (2 * S) := by
    have h1 : 2 ^ 24 < 2 ^ (2 * S) := Nat.pow_lt_pow_right (by omega) (by omega)
    omega
  have hmomM_lt : momM < 2 ^ L := by
    have hlt := repK_lt (13 - j) (2 ^ 64 - 1) (2 * S) (by omega) h64_lt
    rw [hpow_split] at hlt; exact hlt
  have hcntM_lt : cntM < 2 ^ L := by
    have hlt := repK_lt (13 - j) (2 ^ 24 - 1) (2 * S) (by omega) h24_lt
    rw [hpow_split] at hlt; exact hlt
  have hlane_bound : ∀ t, fld z S t < 2 ^ 60 := by
    intro t
    by_cases ht : t < 2 ^ (14 - j)
    · rw [hinv.2 t ht]
      have hC : ∑ r ∈ Finset.range (2 ^ j), cnt x (256 * (t * 2 ^ j + r)) 256 ≤ 2 ^ j * 256 := by
        calc ∑ r ∈ Finset.range (2 ^ j), cnt x (256 * (t * 2 ^ j + r)) 256
            ≤ ∑ _r ∈ Finset.range (2 ^ j), 256 := Finset.sum_le_sum (fun _ _ => cnt_le _ _ _)
          _ = 2 ^ j * 256 := by simp
      have hM : ∑ r ∈ Finset.range (2 ^ j), r * cnt x (256 * (t * 2 ^ j + r)) 256 ≤
          2 ^ j * (2 ^ j * 256) := by
        calc ∑ r ∈ Finset.range (2 ^ j), r * cnt x (256 * (t * 2 ^ j + r)) 256
            ≤ ∑ _r ∈ Finset.range (2 ^ j), 2 ^ j * 256 := Finset.sum_le_sum (fun r hr => by
              rw [Finset.mem_range] at hr
              exact Nat.mul_le_mul hr.le (cnt_le _ _ _))
          _ = 2 ^ j * (2 ^ j * 256) := by simp
      have h2j : 2 ^ j ≤ 8192 := by
        calc 2 ^ j ≤ 2 ^ 13 := Nat.pow_le_pow_right (by omega) (by omega)
          _ = 8192 := by norm_num
      have hC' : 2 ^ j * 256 ≤ 8192 * 256 := Nat.mul_le_mul_right 256 h2j
      have hM' : 2 ^ j * (2 ^ j * 256) ≤ 8192 * (8192 * 256) := Nat.mul_le_mul h2j hC'
      have hbig : 8192 * 256 + 2 ^ 24 * (8192 * (8192 * 256)) < 2 ^ 60 := by norm_num
      omega
    · rw [fld_zero_of_lt z S t]
      · positivity
      · refine lt_of_lt_of_le hinv.1 (Nat.pow_le_pow_right (by omega) ?_)
        have h1 : S * 2 ^ (14 - j) = L := by
          have : 2 ^ (14 - j) = 2 * 2 ^ (13 - j) := by
            rw [← pow_succ', show 13 - j + 1 = 14 - j by omega]
          rw [this]; linarith [hpow_split]
        have : S * 2 ^ (14 - j) ≤ S * t := Nat.mul_le_mul_left S (by omega)
        omega
  have hsh_fld : ∀ t, fld hi S t = fld z S (t + 1) := by
    intro t; unfold fld hi
    rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
        Nat.div_div_eq_div_mul, ← pow_add, show S + S * t = S * (t + 1) by ring]
  have hno_carry1 : ∀ t, fld z S t + fld hi S t < 2 ^ S := by
    intro t
    have h1 := hlane_bound t
    have h2 : fld hi S t < 2 ^ 60 := by rw [hsh_fld]; exact hlane_bound (t + 1)
    have hpow : 2 ^ 61 ≤ 2 ^ S := Nat.pow_le_pow_right (by omega) (by omega)
    have : 2 ^ 60 + 2 ^ 60 = 2 ^ 61 := by norm_num
    omega
  have hfld_cnt_sh : ∀ t, fld ((hi &&& cntM) <<< (24 + j)) (2 * S) t =
      if t < 2 ^ (13 - j) then 2 ^ (24 + j) * HMod.hMod (fld z S (2 * t + 1)) (2 ^ 24) else 0 := by
    intro t
    split_ifs with ht
    · have h1 := fld_land_repMask hi (2 * S) 24 (13 - j) t (by omega) ht
      have h2 : fld hi (2 * S) t = fld hi S (2 * t) + 2 ^ S * fld hi S (2 * t + 1) :=
        fld_double_lo_hi hi S t
      have hmod24 : HMod.hMod (fld hi (2 * S) t) (2 ^ 24) = HMod.hMod (fld z S (2 * t + 1)) (2 ^ 24) := by
        rw [h2, hsh_fld (2 * t)]
        have hdiv : 2 ^ S = 2 ^ 24 * 2 ^ (S - 24) := by rw [← pow_add, Nat.add_sub_of_le (by omega)]
        rw [hdiv, mul_assoc, Nat.add_mul_mod_self_left]
      have hsh_eq : fld ((hi &&& cntM) <<< (24 + j)) (2 * S) t =
          2 ^ (24 + j) * fld (hi &&& cntM) (2 * S) t := by
        apply Nat.eq_of_testBit_eq; intro b
        rw [testBit_fld, Nat.testBit_shiftLeft]
        have hmul_tb : (2 ^ (24 + j) * fld (hi &&& cntM) (2 * S) t).testBit b =
            (decide (24 + j ≤ b) && (fld (hi &&& cntM) (2 * S) t).testBit (b - (24 + j))) := by
          rw [mul_comm, ← Nat.shiftLeft_eq, Nat.testBit_shiftLeft]
        rw [hmul_tb, testBit_fld]
        by_cases hbw : b < 2 * S
        · by_cases hbj : 24 + j ≤ b
          · have hsub : 2 * S * t + b - (24 + j) = 2 * S * t + (b - (24 + j)) := by omega
            simp [hbw, hbj, hsub, show 24 + j ≤ 2 * S * t + b by omega,
              show b - (24 + j) < 2 * S by omega]
          · simp only [hbw, decide_true, Bool.true_and, hbj, decide_false, Bool.false_and]
            by_cases hge : 24 + j ≤ 2 * S * t + b
            · simp only [hge, decide_true, Bool.true_and, Nat.testBit_and]
              have ht_pos : 1 ≤ t := by
                rcases Nat.eq_zero_or_pos t with rfl | hp
                · simp at hge; omega
                · exact hp
              have hm0 : cntM.testBit (2 * S * t + b - (24 + j)) = false := by
                rw [testBit_repK (13 - j) (2 ^ 24 - 1) (2 * S) (by omega) h24_lt]
                have hprev : 2 * S * t + b - (24 + j) = (2 * S + b - (24 + j)) + 2 * S * (t - 1) := by
                  have htmul : 2 * S * (t - 1) + 2 * S = 2 * S * t := by
                    have : 2 * S * (t - 1) + 2 * S = 2 * S * ((t - 1) + 1) := by ring
                    rw [this, Nat.sub_add_cancel ht_pos]
                  omega
                have hmod_big :
                    HMod.hMod (2 * S * t + b - (24 + j)) (2 * S) = 2 * S + b - (24 + j) := by
                  conv_lhs => rw [hprev, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
                rw [hmod_big, Nat.testBit_two_pow_sub_one]
                simp [show ¬ (2 * S + b - (24 + j) < 24) by omega]
              rw [hm0, Bool.and_false]
            · simp [hge]
        · simp only [hbw, decide_false, Bool.false_and]
          by_cases hbj : 24 + j ≤ b
          · simp only [hbj, decide_true, Bool.true_and]
            by_cases hsub : b - (24 + j) < 2 * S
            · simp only [hsub, decide_true, Bool.true_and]
              have hm0 : cntM.testBit (2 * S * t + (b - (24 + j))) = false := by
                rw [testBit_repK (13 - j) (2 ^ 24 - 1) (2 * S) (by omega) h24_lt]
                have hmod_eq : HMod.hMod (2 * S * t + (b - (24 + j))) (2 * S) = b - (24 + j) := by
                  rw [add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hsub]
                rw [hmod_eq, Nat.testBit_two_pow_sub_one]
                simp [show ¬ (b - (24 + j) < 24) by omega]
              rw [Nat.testBit_and, hm0, Bool.and_false]
            · simp [hsub]
          · simp [hbj]
      rw [hsh_eq, h1, hmod24]
    · apply fld_zero_of_lt
      have hlt_cnt : hi &&& cntM < 2 ^ (L - (2 * S - 24)) := by
        by_contra hge; push Not at hge
        have hpos_pow : 0 < 2 ^ (L - (2 * S - 24)) := by positivity
        have hne : hi &&& cntM ≠ 0 := by omega
        have hlog : L - (2 * S - 24) ≤ (hi &&& cntM).log2 := (Nat.le_log2 hne).mpr hge
        have htop : (hi &&& cntM).testBit (hi &&& cntM).log2 = true := Nat.testBit_log2 hne
        rw [Nat.testBit_and] at htop
        have hcm : cntM.testBit (hi &&& cntM).log2 = true := (Bool.and_eq_true _ _ |>.mp htop).2
        rw [testBit_repK (13 - j) (2 ^ 24 - 1) (2 * S) (by omega) h24_lt] at hcm
        rw [Bool.and_eq_true, decide_eq_true_eq, Nat.testBit_two_pow_sub_one, decide_eq_true_eq] at hcm
        have hd := Nat.div_add_mod (hi &&& cntM).log2 (2 * S)
        have h1 : 0 < 2 ^ (13 - j) := by positivity
        have hle_div : 2 * S * ((hi &&& cntM).log2 / (2 * S)) ≤ 2 * S * (2 ^ (13 - j) - 1) :=
          Nat.mul_le_mul_left _ (by omega)
        have hmul : 2 * S * (2 ^ (13 - j) - 1) + 2 * S = L := by
          have : 2 * S * (2 ^ (13 - j) - 1) + 2 * S = 2 * S * ((2 ^ (13 - j) - 1) + 1) := by ring
          rw [this, Nat.sub_add_cancel h1, hpow_split]
        omega
      have hsh_lt : (hi &&& cntM) <<< (24 + j) < 2 ^ L := by
        rw [Nat.shiftLeft_eq]
        calc (hi &&& cntM) * 2 ^ (24 + j)
            < 2 ^ (L - (2 * S - 24)) * 2 ^ (24 + j) :=
              Nat.mul_lt_mul_of_pos_right hlt_cnt (by positivity)
          _ = 2 ^ (L - (2 * S - 24) + (24 + j)) := (pow_add ..).symm
          _ ≤ 2 ^ L := Nat.pow_le_pow_right (by omega) (by omega)
      exact lt_of_lt_of_le hsh_lt (Nat.pow_le_pow_right (by omega)
        (by rw [← hpow_split]; exact Nat.mul_le_mul_left _ (by omega)))
  have hno_carry2 : ∀ t, fld (z + hi) (2 * S) t + fld ((hi &&& cntM) <<< (24 + j)) (2 * S) t <
      2 ^ (2 * S) := by
    intro t
    have h1 : fld (z + hi) (2 * S) t = (fld z S (2 * t) + fld hi S (2 * t)) +
        2 ^ S * (fld z S (2 * t + 1) + fld hi S (2 * t + 1)) := by
      rw [fld_double_lo_hi (z + hi) S t, fld_add_no_carry S z hi hno_carry1 (2 * t),
          fld_add_no_carry S z hi hno_carry1 (2 * t + 1)]
    have h2 : fld z S (2 * t) + fld hi S (2 * t) < 2 ^ 61 := by
      have := hlane_bound (2 * t); have := hlane_bound (2 * t + 1); rw [hsh_fld]
      have : 2 ^ 60 + 2 ^ 60 = 2 ^ 61 := by norm_num
      omega
    have h3 : fld z S (2 * t + 1) + fld hi S (2 * t + 1) < 2 ^ 61 := by
      have := hlane_bound (2 * t + 1); have := hlane_bound (2 * t + 1 + 1); rw [hsh_fld]
      have : 2 ^ 60 + 2 ^ 60 = 2 ^ 61 := by norm_num
      omega
    have h4 : fld ((hi &&& cntM) <<< (24 + j)) (2 * S) t < 2 ^ 62 := by
      rw [hfld_cnt_sh t]; split_ifs with ht
      · have hm : HMod.hMod (fld z S (2 * t + 1)) (2 ^ 24) < 2 ^ 24 := Nat.mod_lt _ (by positivity)
        have h2j : 2 ^ (24 + j) ≤ 2 ^ 37 := Nat.pow_le_pow_right (by omega) (by omega)
        calc 2 ^ (24 + j) * HMod.hMod (fld z S (2 * t + 1)) (2 ^ 24)
            < 2 ^ (24 + j) * 2 ^ 24 := Nat.mul_lt_mul_of_pos_left hm (by positivity)
          _ ≤ 2 ^ 37 * 2 ^ 24 := Nat.mul_le_mul_right _ h2j
          _ < 2 ^ 62 := by norm_num
      · positivity
    have hpow1 : 2 ^ 61 + 2 ^ 62 < 2 ^ S := by
      have : 2 ^ 63 ≤ 2 ^ S := Nat.pow_le_pow_right (by omega) (by omega)
      have : 2 ^ 61 + 2 ^ 62 < 2 ^ 63 := by norm_num
      omega
    have hpow2 : 2 ^ S * (2 ^ 61 + 1) ≤ 2 ^ (2 * S) := by
      rw [two_mul, pow_add]
      exact Nat.mul_le_mul_left _ (by
        have : 2 ^ 62 ≤ 2 ^ S := Nat.pow_le_pow_right (by omega) (by omega)
        have : 2 ^ 61 + 1 ≤ 2 ^ 62 := by norm_num
        omega)
    have hstep_hi : 2 ^ S * (fld z S (2 * t + 1) + fld hi S (2 * t + 1)) ≤ 2 ^ S * 2 ^ 61 :=
      Nat.mul_le_mul_left _ h3.le
    have hstep_lo : fld z S (2 * t) + fld hi S (2 * t) +
        fld ((hi &&& cntM) <<< (24 + j)) (2 * S) t < 2 ^ S := by
      omega
    rw [h1]
    have hmul_sum : 2 ^ S * 2 ^ 61 + 2 ^ S = 2 ^ S * (2 ^ 61 + 1) := by ring
    omega
  constructor
  · exact Nat.and_lt_two_pow _ hmomM_lt
  · intro i hi_lt
    have hi_lt' : i < 2 ^ (13 - j) := by
      have : 14 - (j + 1) = 13 - j := by omega
      rwa [this] at hi_lt
    have h2S : 256 * 2 ^ (j + 1) = 2 * S := by dsimp [S]; rw [pow_succ']; ring
    rw [h2S, fld_land_repMask _ (2 * S) 64 (13 - j) i (by omega) hi_lt']
    rw [fld_add_no_carry (2 * S) _ _ hno_carry2 i, hfld_cnt_sh i]
    simp only [hi_lt', ↓reduceIte]
    rw [fld_double_lo_hi (z + hi) S i, fld_add_no_carry S z hi hno_carry1 (2 * i),
        fld_add_no_carry S z hi hno_carry1 (2 * i + 1), hsh_fld (2 * i)]
    have hS64 : 2 ^ S = 2 ^ 64 * 2 ^ (S - 64) := by rw [← pow_add, Nat.add_sub_of_le (by omega)]
    have hrearr : fld z S (2 * i) + fld z S (2 * i + 1) +
        2 ^ S * (fld z S (2 * i + 1) + fld hi S (2 * i + 1)) +
        2 ^ (24 + j) * HMod.hMod (fld z S (2 * i + 1)) (2 ^ 24) =
        (fld z S (2 * i) + fld z S (2 * i + 1) +
          2 ^ (24 + j) * HMod.hMod (fld z S (2 * i + 1)) (2 ^ 24)) +
        2 ^ 64 * (2 ^ (S - 64) * (fld z S (2 * i + 1) + fld hi S (2 * i + 1))) := by
      rw [hS64]; ring
    rw [hrearr, Nat.add_mul_mod_self_left]
    have h2i_lt : 2 * i < 2 ^ (14 - j) := by
      have : 2 ^ (14 - j) = 2 * 2 ^ (13 - j) := by
        rw [← pow_succ', show 13 - j + 1 = 14 - j by omega]
      omega
    have h2i1_lt : 2 * i + 1 < 2 ^ (14 - j) := by
      have : 2 ^ (14 - j) = 2 * 2 ^ (13 - j) := by
        rw [← pow_succ', show 13 - j + 1 = 14 - j by omega]
      omega
    set C0 := ∑ r ∈ Finset.range (2 ^ j), cnt x (256 * (2 * i * 2 ^ j + r)) 256
    set M0 := ∑ r ∈ Finset.range (2 ^ j), r * cnt x (256 * (2 * i * 2 ^ j + r)) 256
    set C1 := ∑ r ∈ Finset.range (2 ^ j), cnt x (256 * ((2 * i + 1) * 2 ^ j + r)) 256
    set M1 := ∑ r ∈ Finset.range (2 ^ j), r * cnt x (256 * ((2 * i + 1) * 2 ^ j + r)) 256
    have hz0 : fld z S (2 * i) = C0 + 2 ^ 24 * M0 := hinv.2 (2 * i) h2i_lt
    have hz1 : fld z S (2 * i + 1) = C1 + 2 ^ 24 * M1 := hinv.2 (2 * i + 1) h2i1_lt
    have hC1_lt : C1 < 2 ^ 24 := by
      have hC : C1 ≤ 2 ^ j * 256 := by
        calc C1 ≤ ∑ _r ∈ Finset.range (2 ^ j), 256 := Finset.sum_le_sum (fun _ _ => cnt_le _ _ _)
          _ = 2 ^ j * 256 := by simp
      have h2j : 2 ^ j ≤ 8192 := by
        calc 2 ^ j ≤ 2 ^ 13 := Nat.pow_le_pow_right (by omega) (by omega)
          _ = 8192 := by norm_num
      have hC' : 2 ^ j * 256 ≤ 8192 * 256 := Nat.mul_le_mul_right 256 h2j
      have hbig : 8192 * 256 < 2 ^ 24 := by norm_num
      omega
    have hmod_C1 : HMod.hMod (fld z S (2 * i + 1)) (2 ^ 24) = C1 := by
      rw [hz1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hC1_lt]
    rw [hmod_C1]
    have hsum_lt : fld z S (2 * i) + fld z S (2 * i + 1) + 2 ^ (24 + j) * C1 < 2 ^ 64 := by
      have hb0 := hlane_bound (2 * i)
      have hb1 := hlane_bound (2 * i + 1)
      have h2j : 2 ^ (24 + j) ≤ 2 ^ 37 := Nat.pow_le_pow_right (by omega) (by omega)
      have hprod : 2 ^ (24 + j) * C1 < 2 ^ 37 * 2 ^ 24 := by
        calc 2 ^ (24 + j) * C1 < 2 ^ (24 + j) * 2 ^ 24 :=
              Nat.mul_lt_mul_of_pos_left hC1_lt (by positivity)
          _ ≤ 2 ^ 37 * 2 ^ 24 := Nat.mul_le_mul_right _ h2j
      have hbig : 2 ^ 60 + 2 ^ 60 + 2 ^ 37 * 2 ^ 24 ≤ 2 ^ 64 := by norm_num
      omega
    rw [Nat.mod_eq_of_lt hsum_lt, hz0, hz1]
    have hC_sum : ∑ r ∈ Finset.range (2 ^ (j + 1)), cnt x (256 * (i * 2 ^ (j + 1) + r)) 256 =
        C0 + C1 := by
      rw [pow_succ, mul_two, Finset.sum_range_add]
      congr 1
      · refine Finset.sum_congr rfl fun r _ => ?_; congr 2; ring
      · refine Finset.sum_congr rfl fun r _ => ?_; congr 2; ring
    have hM_sum : ∑ r ∈ Finset.range (2 ^ (j + 1)), r * cnt x (256 * (i * 2 ^ (j + 1) + r)) 256 =
        M0 + M1 + 2 ^ j * C1 := by
      rw [pow_succ, mul_two, Finset.sum_range_add]
      have hL : ∑ r ∈ Finset.range (2 ^ j), r * cnt x (256 * (i * (2 ^ j + 2 ^ j) + r)) 256 = M0 := by
        refine Finset.sum_congr rfl fun r _ => ?_; congr 3; ring
      have hR : ∑ r ∈ Finset.range (2 ^ j),
          (2 ^ j + r) * cnt x (256 * (i * (2 ^ j + 2 ^ j) + (2 ^ j + r))) 256 =
          2 ^ j * C1 + M1 := by
        simp_rw [Nat.add_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
        congr 1
        · congr 1; refine Finset.sum_congr rfl fun r _ => ?_; congr 2; ring
        · refine Finset.sum_congr rfl fun r _ => ?_; congr 3; ring
      rw [hL, hR]; ring
    rw [hC_sum, hM_sum, pow_add]; ring

/-! ## Section 4: Base-`2^64` Polynomial Arithmetic, `(cnt, wt)` Extractor, Abel Sum, `Piece`, & `CTree` -/

/-- Base `2^64` for 64-bit lane-packed integer polynomials (eliminates 24-bit count overflow). -/
def B64 : ℕ := 2 ^ 64

/-- Modulus `M64 = 2^64 - 1` used for exact `O(1)` `(cnt, wt)` extraction via `mod M64^2`. -/
def M64 : ℕ := 2 ^ 64 - 1

/-- Extract the `k`-th 64-bit digit of `x`. -/
def digit64 (x k : ℕ) : ℕ := HMod.hMod (x >>> (64 * k)) (2 ^ 64)

/-- GMP-friendly variant of `digit64` using `Nat.div` and `Nat.pow 2 (64 * k)` instead of
`Nat.shiftRight` for fast kernel evaluation on multi-megabit integers. -/
def digit64Div (x k : ℕ) : ℕ := Nat.mod (Nat.div x (Nat.pow 2 (Nat.mul 64 k))) (Nat.pow 2 64)

/-- `digit64Div` equals `digit64` for all `x, k`. -/
theorem digit64Div_eq_digit64 (x k : ℕ) : digit64Div x k = digit64 x k := by
  unfold digit64Div digit64
  rw [nat_mod_eq, nat_div_eq, nat_mul_eq, Nat.shiftRight_eq_div_pow]
  rfl

/-- Base-`2^64` histogram polynomial `sum_{a in S} 2^(64 * f a)`. -/
def polySum {α : Type*} (S : Finset α) (f : α → ℕ) : ℕ :=
  S.sum (fun a => (2 : ℕ) ^ (64 * f a))

lemma polySum_empty {α : Type*} (f : α → ℕ) : polySum (∅ : Finset α) f = 0 := rfl

lemma polySum_union {α : Type*} [DecidableEq α] {A B : Finset α} (h : Disjoint A B) (f : α → ℕ) :
    polySum (A ∪ B) f = polySum A f + polySum B f :=
  Finset.sum_union h

/-- Multiplication of base-`2^64` polynomials corresponds to Cartesian convolution of indices. -/
theorem polySum_mul {α β : Type*} (A : Finset α) (B : Finset β) (f : α → ℕ) (g : β → ℕ) :
    polySum A f * polySum B g = polySum (A ×ˢ B) (fun p => f p.1 + g p.2) := by
  simp only [polySum, Finset.sum_mul_sum, Finset.sum_product]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [← pow_add, ← Nat.mul_add]

lemma polySum_shift {α : Type*} (S : Finset α) (f : α → ℕ) (sh : ℕ) :
    polySum S f <<< (64 * sh) = polySum S (fun a => f a + sh) := by
  rw [Nat.shiftLeft_eq, polySum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← pow_add, ← Nat.mul_add]

lemma polySum_lt_of_lt {α : Type*} (S : Finset α) (f : α → ℕ) (D : ℕ)
    (hcard : S.card < 2 ^ 64) (hf : ∀ a ∈ S, f a < D) :
    polySum S f < 2 ^ (64 * D) := by
  rcases Nat.eq_zero_or_pos D with rfl | hD
  · have hE : S = ∅ := by
      ext a; simp only [notMem_empty, iff_false]
      intro ha; have := hf a ha; omega
    subst hE; simp [polySum]
  · have hbound : polySum S f ≤ S.card * 2 ^ (64 * (D - 1)) := by
      calc polySum S f
          ≤ S.sum (fun _ => 2 ^ (64 * (D - 1))) := Finset.sum_le_sum fun a ha =>
            Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left 64 (by have := hf a ha; omega))
        _ = S.card * 2 ^ (64 * (D - 1)) := by simp
    have hlt : S.card * 2 ^ (64 * (D - 1)) < 2 ^ 64 * 2 ^ (64 * (D - 1)) :=
      Nat.mul_lt_mul_of_pos_right hcard (by positivity)
    have hpow : 2 ^ 64 * 2 ^ (64 * (D - 1)) = 2 ^ (64 * D) := by
      rw [← pow_add, show 64 + 64 * (D - 1) = 64 * (1 + (D - 1)) by ring, Nat.add_sub_of_le hD]
    omega

lemma polySum_split_at {α : Type*} [DecidableEq α] (S : Finset α) (f : α → ℕ) (D : ℕ) :
    polySum S f = polySum (S.filter (fun a => f a < D)) f +
      2 ^ (64 * D) * polySum (S.filter (fun a => D ≤ f a)) (fun a => f a - D) := by
  have hU : S = S.filter (fun a => f a < D) ∪ S.filter (fun a => D ≤ f a) := by
    ext a; simp only [mem_union, mem_filter]; constructor
    · intro ha; rcases lt_or_ge (f a) D with h | h <;> [exact Or.inl ⟨ha, h⟩; exact Or.inr ⟨ha, h⟩]
    · rintro (⟨ha, _⟩ | ⟨ha, _⟩) <;> exact ha
  have hdisj : Disjoint (S.filter (fun a => f a < D)) (S.filter (fun a => D ≤ f a)) := by
    rw [Finset.disjoint_left]; intro a h1 h2; simp only [mem_filter] at h1 h2; omega
  conv_lhs => rw [hU]
  rw [polySum_union hdisj]
  congr 1
  unfold polySum
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  simp only [mem_filter] at ha
  rw [← pow_add, show 64 * D + 64 * (f a - D) = 64 * (D + (f a - D)) by ring,
    Nat.add_sub_of_le ha.2]

/-- Exact low-degree slice `polySum S f mod 2^(64 * D)` when `S.card < 2^64`. -/
theorem loSlice_polySum {α : Type*} [DecidableEq α] (S : Finset α) (f : α → ℕ)
    (hcard : S.card < 2 ^ 64) (D : ℕ) :
    HMod.hMod (polySum S f) (2 ^ (64 * D)) = polySum (S.filter (fun a => f a < D)) f := by
  rw [polySum_split_at S f D, Nat.add_mul_mod_self_left]
  apply Nat.mod_eq_of_lt
  apply polySum_lt_of_lt
  · exact lt_of_le_of_lt (Finset.card_filter_le _ _) hcard
  · intro a ha; exact (Finset.mem_filter.mp ha).2

/-- Exact high-degree slice `polySum S f >>> (64 * D)` when `S.card < 2^64`. -/
theorem hiSlice_polySum {α : Type*} [DecidableEq α] (S : Finset α) (f : α → ℕ)
    (hcard : S.card < 2 ^ 64) (D : ℕ) :
    (polySum S f) >>> (64 * D) = polySum (S.filter (fun a => D ≤ f a)) (fun a => f a - D) := by
  rw [Nat.shiftRight_eq_div_pow, polySum_split_at S f D, Nat.add_mul_div_left _ _ (by positivity)]
  have hlt : polySum (S.filter (fun a => f a < D)) f < 2 ^ (64 * D) := by
    apply polySum_lt_of_lt
    · exact lt_of_le_of_lt (Finset.card_filter_le _ _) hcard
    · intro a ha; exact (Finset.mem_filter.mp ha).2
  rw [Nat.div_eq_of_lt hlt, zero_add]

/-- General base-`2^64` bin polynomial `sum_{m < L} c m * 2^(64 * m)`. -/
def binPoly (L : ℕ) (c : ℕ → ℕ) : ℕ :=
  (Finset.range L).sum (fun m => c m * (2 : ℕ) ^ (64 * m))

lemma binPoly_lt (L : ℕ) (c : ℕ → ℕ) (hc : ∀ m < L, c m < 2 ^ 64) :
    binPoly L c < 2 ^ (64 * L) := by
  induction L with
  | zero => simp [binPoly]
  | succ L ih =>
    unfold binPoly
    rw [Finset.sum_range_succ]
    have h1 : binPoly L c < 2 ^ (64 * L) := ih (fun m hm => hc m (by omega))
    have h2 : c L < 2 ^ 64 := hc L (by omega)
    have hpow : 2 ^ (64 * (L + 1)) = 2 ^ 64 * 2 ^ (64 * L) := by
      rw [← pow_add]; congr 1; ring
    have hmul : (c L + 1) * 2 ^ (64 * L) ≤ 2 ^ 64 * 2 ^ (64 * L) :=
      Nat.mul_le_mul_right _ h2
    have hsum : binPoly L c + c L * 2 ^ (64 * L) < (c L + 1) * 2 ^ (64 * L) := by
      rw [Nat.add_mul, one_mul, add_comm (c L * _)]
      exact Nat.add_lt_add_right h1 _
    rw [hpow]
    exact lt_of_lt_of_le hsum hmul

/-- Extracting the `k`-th 64-bit digit of `binPoly L c` recovers `c k` exactly. -/
theorem digit64_binPoly (L : ℕ) (c : ℕ → ℕ) (hc : ∀ m < L, c m < 2 ^ 64) (k : ℕ) (hk : k < L) :
    digit64 (binPoly L c) k = c k := by
  have hsplit1 : binPoly L c = binPoly k c +
      2 ^ (64 * k) * (c k + 2 ^ 64 *
        (Finset.range (L - k - 1)).sum (fun r => c (k + 1 + r) * 2 ^ (64 * r))) := by
    unfold binPoly
    have hU1 : Finset.range L = Finset.range k ∪ Finset.Ico k L := by
      ext m; simp only [mem_range, mem_union, mem_Ico]; omega
    have hD1 : Disjoint (Finset.range k) (Finset.Ico k L) := by
      rw [Finset.disjoint_left]; intro m h1 h2; simp only [mem_range, mem_Ico] at h1 h2; omega
    rw [hU1, Finset.sum_union hD1]
    congr 1
    have hU2 : Finset.Ico k L = insert k (Finset.Ico (k + 1) L) := by
      ext m; simp only [mem_Ico, mem_insert]; omega
    rw [hU2, Finset.sum_insert (by simp)]
    have hIco : (Finset.Ico (k + 1) L).sum (fun m => c m * 2 ^ (64 * m)) =
        2 ^ (64 * k) * (2 ^ 64 *
          (Finset.range (L - k - 1)).sum (fun r => c (k + 1 + r) * 2 ^ (64 * r))) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_bij (fun m _ => m - (k + 1)) ?_ ?_ ?_ ?_
      · intro m hm; simp only [mem_Ico] at hm; simp only [mem_range]; omega
      · intro m1 hm1 m2 hm2 heq; simp only [mem_Ico] at hm1 hm2; omega
      · intro r hr; simp only [mem_range] at hr
        exact ⟨k + 1 + r, by simp only [mem_Ico]; omega, by omega⟩
      · intro m hm
        simp only [mem_Ico] at hm
        have hm_eq : k + 1 + (m - (k + 1)) = m := by omega
        rw [hm_eq]
        have hexp : 2 ^ (64 * m) = 2 ^ (64 * k) * (2 ^ 64 * 2 ^ (64 * (m - (k + 1)))) := by
          rw [← pow_add, ← pow_add]; congr 1; omega
        rw [hexp]; ring
    rw [hIco]; ring
  unfold digit64
  rw [Nat.shiftRight_eq_div_pow, hsplit1, Nat.add_mul_div_left _ _ (by positivity)]
  have hlo : binPoly k c < 2 ^ (64 * k) := binPoly_lt k c (fun m hm => hc m (by omega))
  rw [Nat.div_eq_of_lt hlo, zero_add, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hc k hk)]

lemma polySum_eq_binPoly {α : Type*} [DecidableEq α] (S : Finset α) (f : α → ℕ) (L : ℕ)
    (hf : ∀ a ∈ S, f a < L) :
    polySum S f = binPoly L (fun m => (S.filter (fun a => f a = m)).card) := by
  unfold polySum binPoly
  rw [← Finset.sum_fiberwise_of_maps_to (g := f) (t := Finset.range L)
    (fun a ha => Finset.mem_range.mpr (hf a ha))]
  refine Finset.sum_congr rfl fun m _ => ?_
  have hconst : (S.filter (fun i => f i = m)).sum (fun i => (2 : ℕ) ^ (64 * f i)) =
      (S.filter (fun i => f i = m)).sum (fun _ => (2 : ℕ) ^ (64 * m)) :=
    Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2]
  rw [hconst, Finset.sum_const, smul_eq_mul]

lemma pow64_mod_M64_sq (k : ℕ) : ∃ q, (2 : ℕ) ^ (64 * k) = 1 + k * M64 + M64 * M64 * q := by
  induction k with
  | zero => exact ⟨0, by simp⟩
  | succ k ih =>
    obtain ⟨q, hq⟩ := ih
    have hB : (2 : ℕ) ^ 64 = 1 + M64 := by decide
    have hpow : (2 : ℕ) ^ (64 * (k + 1)) = (2 : ℕ) ^ (64 * k) * (1 + M64) := by
      rw [← hB, ← pow_add, show 64 * (k + 1) = 64 * k + 64 by ring]
    refine ⟨q * (1 + M64) + k, ?_⟩
    rw [hpow, hq]; ring

lemma polySum_mod_M64_sq_exists {α : Type*} [DecidableEq α] (S : Finset α) (f : α → ℕ) :
    ∃ q, polySum S f = S.card + M64 * (S.sum f) + M64 * M64 * q := by
  induction S using Finset.induction_on with
  | empty => exact ⟨0, by simp [polySum]⟩
  | insert a s ha ih =>
    obtain ⟨q1, hq1⟩ := pow64_mod_M64_sq (f a)
    obtain ⟨q2, hq2⟩ := ih
    refine ⟨q1 + q2, ?_⟩
    unfold polySum at hq2 ⊢
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha, Finset.sum_insert ha, hq1, hq2]
    ring

/-- Exact `O(1)` extraction of `(S.card, S.sum f)` from a base-`2^64` polynomial via a
single reduction modulo `(2^64 - 1)^2` (first-order Taylor expansion at `X = 1 + M64`). -/
theorem polySum_cnt_wt_exact {α : Type*} [DecidableEq α] (S : Finset α) (f : α → ℕ)
    (hcard : S.card < M64) (hwt : S.sum f < M64) :
    let rem := HMod.hMod (polySum S f) (M64 * M64)
    HMod.hMod rem M64 = S.card ∧ rem / M64 = S.sum f := by
  dsimp only
  obtain ⟨q, hq⟩ := polySum_mod_M64_sq_exists S f
  have hMpos : 0 < M64 := by dsimp [M64]; norm_num
  have hlt : S.card + M64 * (S.sum f) < M64 * M64 := by
    have h1 : M64 * (S.sum f + 1) ≤ M64 * M64 := Nat.mul_le_mul_left M64 hwt
    have h2 : M64 * (S.sum f + 1) = M64 * S.sum f + M64 := by ring
    omega
  have hrem : HMod.hMod (polySum S f) (M64 * M64) = S.card + M64 * (S.sum f) := by
    rw [hq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
  rw [hrem]
  constructor
  · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hcard]
  · rw [Nat.add_mul_div_left _ _ hMpos, Nat.div_eq_of_lt hcard, zero_add]

/-- All-ones base-`2^64` polynomial `sum_{j < L} 2^(64 * j)` for one-multiplication cumulative sums. -/
def repOnes64 (L : ℕ) : ℕ := (Finset.range L).sum (fun j => (2 : ℕ) ^ (64 * j))

/-- Multiplying `binPoly L c` by `repOnes64 L` computes all running sums simultaneously
in base-`2^64` lanes whenever the total sum is `< 2^64`. -/
theorem digit64_mul_repOnes64 (L : ℕ) (c : ℕ → ℕ) (hsum : (Finset.range L).sum c < 2 ^ 64)
    (j : ℕ) (hj : j < L) :
    digit64 (binPoly L c * repOnes64 L) j = (Finset.range (j + 1)).sum c := by
  have hprod : binPoly L c * repOnes64 L =
      binPoly (2 * L)
        (fun m => (Finset.range L).sum (fun a => if a ≤ m ∧ m - a < L then c a else 0)) := by
    unfold binPoly repOnes64
    rw [Finset.sum_mul_sum]
    have h1 : ∀ a ∈ Finset.range L, ∀ b ∈ Finset.range L,
        c a * 2 ^ (64 * a) * 2 ^ (64 * b) = c a * 2 ^ (64 * (a + b)) := by
      intro a _ b _; rw [mul_assoc, ← pow_add, ← Nat.mul_add]
    rw [Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => h1 a ha b hb]
    simp_rw [Finset.sum_mul]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a ha => ?_
    simp only [mem_range] at ha
    have hite : ∀ m, (if a ≤ m ∧ m - a < L then c a else 0) * 2 ^ (64 * m) =
        if a ≤ m ∧ m - a < L then c a * 2 ^ (64 * m) else 0 := fun m => by split_ifs <;> simp
    simp_rw [hite, ← Finset.sum_filter]
    refine Finset.sum_bij (fun b _ => a + b) ?_ ?_ ?_ ?_
    · intro b hb; simp only [mem_range] at hb; simp only [mem_filter, mem_range]; omega
    · intro b1 _ b2 _ heq; omega
    · intro m hm; simp only [mem_filter, mem_range] at hm
      exact ⟨m - a, by simp only [mem_range]; omega, by omega⟩
    · intro b _; rfl
  rw [hprod]
  have hd_lt : ∀ m < 2 * L,
      (Finset.range L).sum (fun a => if a ≤ m ∧ m - a < L then c a else 0) < 2 ^ 64 := by
    intro m _
    calc (Finset.range L).sum (fun a => if a ≤ m ∧ m - a < L then c a else 0)
        ≤ (Finset.range L).sum c := Finset.sum_le_sum fun a _ => by split_ifs <;> omega
      _ < 2 ^ 64 := hsum
  rw [digit64_binPoly (2 * L) _ hd_lt j (by omega)]
  have hU : Finset.range L = Finset.range (j + 1) ∪ Finset.Ico (j + 1) L := by
    ext a; simp only [mem_range, mem_union, mem_Ico]; omega
  have hD : Disjoint (Finset.range (j + 1)) (Finset.Ico (j + 1) L) := by
    rw [Finset.disjoint_left]; intro a h1 h2; simp only [mem_range, mem_Ico] at h1 h2; omega
  rw [hU, Finset.sum_union hD]
  have hzero : (Finset.Ico (j + 1) L).sum (fun a => if a ≤ j ∧ j - a < L then c a else 0) = 0 := by
    apply Finset.sum_eq_zero; intro a ha; simp only [mem_Ico] at ha; simp [show ¬ a ≤ j by omega]
  rw [hzero, add_zero]
  refine Finset.sum_congr rfl fun a ha => ?_
  simp only [mem_range] at ha
  simp [show a ≤ j by omega, show j - a < L by omega]

/-- Discrete Abel summation identity relating a weighted sum `sum c m * (K_LO + m - err)`
to running counts and double running counts. -/
theorem abel_sum_identity (c : ℕ → ℕ) (K_LO err j : ℕ) (herr : err ≤ K_LO) :
    (Finset.range (j + 1)).sum (fun m => c m * (K_LO + m - err)) +
      (Finset.range j).sum (fun t => (Finset.range (t + 1)).sum c) =
    (K_LO + j - err) * (Finset.range (j + 1)).sum c := by
  induction j with
  | zero => simp [mul_comm]
  | succ j ih =>
    rw [Finset.sum_range_succ (fun m => c m * (K_LO + m - err)) (j + 1),
        Finset.sum_range_succ (fun t => (Finset.range (t + 1)).sum c) j,
        Finset.sum_range_succ c (j + 1)]
    have hstep : K_LO + (j + 1) - err = (K_LO + j - err) + 1 := by omega
    rw [hstep]
    linarith

/-- Offset-shifted base-`2^64` polynomial piece for sparse interval merging. -/
inductive Piece
  | zero
  | terms (off val : ℕ)

/-- Merge two offset-shifted base-`2^64` polynomial pieces without zero-padding. -/
def Piece.merge : Piece → Piece → Piece
  | .zero, y => y
  | x, .zero => x
  | .terms a v, .terms b w =>
    if a ≤ b then .terms a (v + (w <<< (64 * (b - a))))
    else .terms b (w + (v <<< (64 * (a - b))))

/-- Evaluate a `Piece` as an unshifted base-`2^64` integer polynomial. -/
def Piece.eval : Piece → ℕ
  | .zero => 0
  | .terms off val => val <<< (64 * off)

/-- Rebase a `Piece` relative to a lower bin offset `binLo`. -/
def Piece.toPoly (binLo : ℕ) : Piece → ℕ
  | .zero => 0
  | .terms off val => val <<< (64 * (off - binLo))

/-- `Piece.merge` is an exact additive homomorphism under `Piece.eval`. -/
theorem Piece.eval_merge (p1 p2 : Piece) : (p1.merge p2).eval = p1.eval + p2.eval := by
  cases p1 with
  | zero => simp [Piece.merge, Piece.eval]
  | terms a v =>
    cases p2 with
    | zero => simp [Piece.merge, Piece.eval]
    | terms b w =>
      dsimp only [Piece.merge]
      split_ifs with h
      · simp only [Piece.eval, Nat.shiftLeft_eq]
        rw [Nat.add_mul, mul_assoc, ← pow_add, ← Nat.mul_add, Nat.sub_add_cancel h]
      · simp only [Piece.eval, Nat.shiftLeft_eq]
        have hba : b ≤ a := by omega
        rw [Nat.add_mul, mul_assoc, ← pow_add, ← Nat.mul_add, Nat.sub_add_cancel hba, add_comm]

/-- Shifting `p.toPoly binLo` left by `64 * binLo` recovers `p.eval`. -/
theorem Piece.toPoly_shift (binLo : ℕ) (p : Piece)
    (hge : match p with | .zero => True | .terms off _ => binLo ≤ off) :
    p.toPoly binLo <<< (64 * binLo) = p.eval := by
  cases p with
  | zero => simp [Piece.toPoly, Piece.eval]
  | terms off val =>
    simp only [Piece.toPoly, Piece.eval, Nat.shiftLeft_eq]
    rw [mul_assoc, ← pow_add, ← Nat.mul_add, Nat.sub_add_cancel hge]

/-- Complete binary page tree for `O(depth)` random access into huge packed integers. -/
inductive CTree
  | leaf : ℕ → CTree
  | br : CTree → CTree → CTree

/-- Recursively bisect a packed integer `v` into `2^d` leaves of `pageBits` bits each. -/
def mkPageTree (pageBits : ℕ) : ℕ → ℕ → CTree
  | 0, v => .leaf (HMod.hMod v (2 ^ pageBits))
  | d + 1, v =>
    let halfBits := pageBits <<< d
    let lo := Nat.land v (Nat.sub (Nat.shiftLeft 1 halfBits) 1)
    let hi := Nat.shiftRight v halfBits
    .br (mkPageTree pageBits d lo) (mkPageTree pageBits d hi)

/-- Look up leaf `key` in a `CTree` of depth `depth` by reading the top `depth` bits of `key`. -/
def seek (t : CTree) (depth key : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => CTree → ℕ)
    (fun t => match t with | .leaf v => v | .br _ _ => 0)
    (fun k ih t => match t with
      | .leaf v => v
      | .br l r => ih (Bool.rec l r (Nat.beq (Nat.land (Nat.shiftRight key k) 1) 1))) depth t

/-- Zero-loss lookup soundness for `mkPageTree` at arbitrary bit-width and depth. -/
theorem seek_mkPageTree (pageBits d v key : ℕ) (hkey : key < 2 ^ d) :
    seek (mkPageTree pageBits d v) d key = HMod.hMod (v >>> (pageBits * key)) (2 ^ pageBits) := by
  induction d generalizing v key with
  | zero =>
    have hk0 : key = 0 := by omega
    subst hk0; simp [seek, mkPageTree]
  | succ d ih =>
    have hstep : seek (mkPageTree pageBits (d + 1) v) (d + 1) key =
        seek (Bool.rec
          (mkPageTree pageBits d (v &&& ((1 <<< (pageBits <<< d)) - 1)))
          (mkPageTree pageBits d (v >>> (pageBits <<< d)))
          (Nat.beq ((key >>> d) &&& 1) 1)) d key := rfl
    rw [hstep]
    have hbit_eq : ((key >>> d) &&& 1) = key / 2 ^ d := by
      rw [Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod]
      have hdiv_lt : key / 2 ^ d < 2 := by
        rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_succ']
        exact hkey
      exact Nat.mod_eq_of_lt hdiv_lt
    have hhalf : pageBits <<< d = pageBits * 2 ^ d := Nat.shiftLeft_eq pageBits d
    have hmask : v &&& ((1 <<< (pageBits <<< d)) - 1) = HMod.hMod v (2 ^ (pageBits * 2 ^ d)) := by
      rw [hhalf, Nat.shiftLeft_eq, one_mul, Nat.and_two_pow_sub_one_eq_mod]
    rcases lt_or_ge key (2 ^ d) with hlt | hge
    · have hd0 : key / 2 ^ d = 0 := Nat.div_eq_of_lt hlt
      rw [hbit_eq, hd0]
      change seek (mkPageTree pageBits d (v &&& ((1 <<< (pageBits <<< d)) - 1))) d key = _
      rw [hmask, ih _ key hlt]
      apply Nat.eq_of_testBit_eq; intro b
      rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, Nat.testBit_mod_two_pow,
          Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
      by_cases hb : b < pageBits
      · have hlt2 : pageBits * key + b < pageBits * 2 ^ d := by
          have : pageBits * (key + 1) ≤ pageBits * 2 ^ d := Nat.mul_le_mul_left pageBits hlt
          linarith
        simp [hb, hlt2]
      · simp [hb]
    · have hd1 : key / 2 ^ d = 1 := by
        have hlt2 : key < 2 * 2 ^ d := by rw [← pow_succ']; exact hkey
        exact Nat.div_eq_of_lt_le (by omega) (by omega)
      rw [hbit_eq, hd1]
      change seek (mkPageTree pageBits d (v >>> (pageBits <<< d))) d key = _
      have hseek_mod : ∀ (t : CTree) (k1 k2 : ℕ), HMod.hMod k1 (2 ^ d) = HMod.hMod k2 (2 ^ d) →
          seek t d k1 = seek t d k2 := by
        clear ih hstep hbit_eq hhalf hmask hge hd1 v key hkey
        induction d with
        | zero => intro t k1 k2 _; rfl
        | succ d' ihd =>
          intro t k1 k2 hmod
          cases t with
          | leaf w => rfl
          | br l r =>
            have hbit : (k1 >>> d') &&& 1 = (k2 >>> d') &&& 1 := by
              have h1 := Nat.testBit_mod_two_pow k1 (d' + 1) d'
              have h2 := Nat.testBit_mod_two_pow k2 (d' + 1) d'
              have hdlt : d' < d' + 1 := by omega
              simp only [hdlt, decide_true, Bool.true_and, hmod] at h1 h2
              have htb : k1.testBit d' = k2.testBit d' := h1.symm.trans h2
              rw [Nat.testBit, Nat.and_comm, Nat.testBit, Nat.and_comm] at htb
              have hl1 : (k1 >>> d') &&& 1 < 2 := by
                rw [Nat.and_one_is_mod]; exact Nat.mod_lt _ (by omega)
              have hl2 : (k2 >>> d') &&& 1 < 2 := by
                rw [Nat.and_one_is_mod]; exact Nat.mod_lt _ (by omega)
              interval_cases h1v : (k1 >>> d') &&& 1 <;>
                interval_cases h2v : (k2 >>> d') &&& 1 <;> simp_all
            have hmod' : HMod.hMod k1 (2 ^ d') = HMod.hMod k2 (2 ^ d') := by
              have h1 : HMod.hMod (HMod.hMod k1 (2 ^ (d' + 1))) (2 ^ d') = HMod.hMod k1 (2 ^ d') :=
                Nat.mod_mod_of_dvd k1 ⟨2, by rw [pow_succ]⟩
              have h2 : HMod.hMod (HMod.hMod k2 (2 ^ (d' + 1))) (2 ^ d') = HMod.hMod k2 (2 ^ d') :=
                Nat.mod_mod_of_dvd k2 ⟨2, by rw [pow_succ]⟩
              rw [← h1, hmod, h2]
            change seek (Bool.rec l r (Nat.beq ((k1 >>> d') &&& 1) 1)) d' k1 =
                seek (Bool.rec l r (Nat.beq ((k2 >>> d') &&& 1) 1)) d' k2
            rw [hbit]
            exact ihd _ k1 k2 hmod'
      have hkey' : key - 2 ^ d < 2 ^ d := by rw [pow_succ'] at hkey; omega
      have hmod_eq : HMod.hMod key (2 ^ d) = HMod.hMod (key - 2 ^ d) (2 ^ d) := by
        have : key = (key - 2 ^ d) + 2 ^ d * 1 := by omega
        conv_lhs => rw [this, Nat.add_mul_mod_self_left]
      rw [hseek_mod _ key (key - 2 ^ d) hmod_eq, ih _ (key - 2 ^ d) hkey']
      rw [hhalf, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
          Nat.div_div_eq_div_mul, ← pow_add]
      congr 2
      have : pageBits * 2 ^ d + pageBits * (key - 2 ^ d) = pageBits * (2 ^ d + (key - 2 ^ d)) := by
        ring
      rw [this, Nat.add_sub_of_le hge]

/-- Depth-13 / 512-entry (32,768-bit) page tree lookup matches `digit64 v j` on all `j < 2^22`. -/
theorem digit64_seek_page512 (v j : ℕ) (hj : j < 4194304) :
    digit64 (seek (mkPageTree 32768 13 v) 13 (j >>> 9)) (j &&& 511) = digit64 v j := by
  have hpIdx_lt : j >>> 9 < 2 ^ 13 := by
    rw [Nat.shiftRight_eq_div_pow, Nat.div_lt_iff_lt_mul (by positivity)]
    norm_num at *; omega
  rw [seek_mkPageTree 32768 13 v (j >>> 9) hpIdx_lt]
  have hrem_eq : j &&& 511 = HMod.hMod j 512 := by
    simpa using Nat.and_two_pow_sub_one_eq_mod j 9
  have hdiv_eq : j >>> 9 = j / 512 := Nat.shiftRight_eq_div_pow j 9
  rw [hrem_eq, hdiv_eq]
  apply Nat.eq_of_testBit_eq; intro b
  unfold digit64
  rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, Nat.testBit_mod_two_pow,
      Nat.testBit_shiftRight, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  by_cases hb : b < 64
  · have hrem_lt : HMod.hMod j 512 < 512 := Nat.mod_lt j (by decide)
    have hlt : 64 * HMod.hMod j 512 + b < 32768 := by omega
    have hidx : 32768 * (j / 512) + (64 * HMod.hMod j 512 + b) = 64 * j + b := by
      have hd := Nat.div_add_mod j 512
      omega
    simp [hb, hlt, hidx]
  · simp [hb]

/-! ## Section 5: Parameterized Exact-Integer Guards & Rough / Fiber Bridges -/

/-- Exact integer quadratic check certifying `u / scale <= a + (cNum / cDen) * sqrt a`
without floating-point or square-root arithmetic. -/
def roomCheckExact (scale cNum cDen a u : ℕ) : Bool :=
  let base := scale * a
  if u ≤ base then true
  else
    let d := u - base
    cDen * cDen * (d * d) ≤ (cNum * scale) * (cNum * scale) * a

/-- Soundness of `roomCheckExact` for any positive scale and rational threshold `cNum / cDen`. -/
theorem roomCheckExact_sound (scale cNum cDen a u : ℕ)
    (hscale : 0 < scale) (hcDen : 0 < cDen)
    (h : roomCheckExact scale cNum cDen a u = true) :
    (u : ℝ) / (scale : ℝ) ≤ (a : ℝ) + ((cNum : ℝ) / (cDen : ℝ)) * Real.sqrt (a : ℝ) := by
  have hSpos : (0 : ℝ) < (scale : ℝ) := by exact_mod_cast hscale
  have hDpos : (0 : ℝ) < (cDen : ℝ) := by exact_mod_cast hcDen
  unfold roomCheckExact at h
  dsimp only at h
  split_ifs at h with hle
  · have hleR : (u : ℝ) ≤ (scale : ℝ) * (a : ℝ) := by exact_mod_cast hle
    have h1 : (u : ℝ) / (scale : ℝ) ≤ (a : ℝ) := (div_le_iff₀ hSpos).mpr (by linarith)
    have h2 : 0 ≤ ((cNum : ℝ) / (cDen : ℝ)) * Real.sqrt (a : ℝ) := by positivity
    linarith
  · simp only [decide_eq_true_eq] at h
    have hR : ((cDen : ℝ) * (cDen : ℝ)) *
        (((u - scale * a : ℕ) : ℝ) * ((u - scale * a : ℕ) : ℝ)) ≤
        ((cNum : ℝ) * (scale : ℝ)) * ((cNum : ℝ) * (scale : ℝ)) * (a : ℝ) := by
      exact_mod_cast h
    have hsub : ((u - scale * a : ℕ) : ℝ) = (u : ℝ) - (scale : ℝ) * (a : ℝ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_mul]
    rw [hsub] at hR
    set dR : ℝ := (u : ℝ) - (scale : ℝ) * (a : ℝ)
    have hd_nonneg : 0 ≤ dR := by
      have : (scale * a : ℕ) ≤ u := by omega
      have : (scale : ℝ) * (a : ℝ) ≤ (u : ℝ) := by exact_mod_cast this
      linarith
    have hsq : (dR / (scale : ℝ)) ^ 2 ≤ (((cNum : ℝ) / (cDen : ℝ)) * Real.sqrt (a : ℝ)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg a), div_pow, div_pow]
      rw [div_le_iff₀ (by positivity)]
      have hmul : (cNum : ℝ) ^ 2 / (cDen : ℝ) ^ 2 * (a : ℝ) * (scale : ℝ) ^ 2 =
          ((cNum : ℝ) * (scale : ℝ)) * ((cNum : ℝ) * (scale : ℝ)) * (a : ℝ) /
            ((cDen : ℝ) * (cDen : ℝ)) := by
        field_simp
      rw [hmul, le_div_iff₀ (by positivity)]
      nlinarith
    have hlin : dR / (scale : ℝ) ≤ ((cNum : ℝ) / (cDen : ℝ)) * Real.sqrt (a : ℝ) := by
      have h1 := Real.sqrt_le_sqrt hsq
      rw [Real.sqrt_sq (by positivity), Real.sqrt_sq (by positivity)] at h1
      exact h1
    have heq : (u : ℝ) / (scale : ℝ) = (a : ℝ) + dR / (scale : ℝ) := by
      dsimp [dR]; field_simp; ring
    linarith

lemma le_ceil_div_mul (a m : ℕ) (hm : 0 < m) : a ≤ ((a + m - 1) / m) * m := by
  have hlt := Nat.lt_div_mul_add (a := a + m - 1) hm
  omega

/-- Parameterized Moment-SWAR tangent upper bound converting real strip mass `S` into an
exact scaled integer bound via `(count C, first-moment M)` at arbitrary positive `scale`. -/
theorem momStripUpper256_sound (scale lo_int C M logMidHi : ℕ) (hscale : 0 < scale) (S : ℝ)
    (hmid_log : (scale : ℝ) * Real.log ((lo_int + 7864320 : ℕ) : ℝ) ≤ (logMidHi : ℝ))
    (hS : S ≤ (C : ℝ) * Real.log ((lo_int + 7864320 : ℕ) : ℝ) +
          (960 : ℝ) / ((lo_int + 7864320 : ℕ) : ℝ) * (((M + C : ℕ) : ℝ) - ((8192 * C : ℕ) : ℝ)))
    (hlog_ge : 960 * 8192 ≤ (lo_int + 7864320) * logMidHi / scale ∨ 8192 * C ≤ M + C ∨
        (scale * 960 * (8192 * C - (M + C))) / (lo_int + 7864320) ≤ C * logMidHi) :
    (scale : ℝ) * S ≤
      ((if 8192 * C ≤ M + C then
          C * logMidHi +
            (scale * 960 * (M + C - 8192 * C) + (lo_int + 7864320) - 1) / (lo_int + 7864320)
        else
          C * logMidHi -
            (scale * 960 * (8192 * C - (M + C))) / (lo_int + 7864320) : ℕ) : ℝ) := by
  set mid := lo_int + 7864320
  have hmid_pos : 0 < mid := by dsimp [mid]; omega
  have hmidR : (0 : ℝ) < (mid : ℝ) := by exact_mod_cast hmid_pos
  have hQpos : (0 : ℝ) < (scale : ℝ) := by exact_mod_cast hscale
  have hQS := mul_le_mul_of_nonneg_left hS hQpos.le
  have hbase : (scale : ℝ) * ((C : ℝ) * Real.log (mid : ℝ)) ≤ (C : ℝ) * (logMidHi : ℝ) := by
    have := mul_le_mul_of_nonneg_left hmid_log (Nat.cast_nonneg C)
    linarith
  split_ifs with hge
  · set d := M + C - 8192 * C
    have hd_cast : ((M + C : ℕ) : ℝ) - ((8192 * C : ℕ) : ℝ) = (d : ℝ) := by
      rw [Nat.cast_sub hge]
    have hceil : (scale : ℝ) * ((960 : ℝ) / (mid : ℝ) * (d : ℝ)) ≤
        (((scale * 960 * d + mid - 1) / mid : ℕ) : ℝ) := by
      have hnat : scale * 960 * d ≤ ((scale * 960 * d + mid - 1) / mid) * mid :=
        le_ceil_div_mul (scale * 960 * d) mid hmid_pos
      have hR : ((scale * 960 * d : ℕ) : ℝ) ≤
          (((scale * 960 * d + mid - 1) / mid : ℕ) : ℝ) * (mid : ℝ) := by
        exact_mod_cast hnat
      rw [show (scale : ℝ) * ((960 : ℝ) / (mid : ℝ) * (d : ℝ)) =
          ((scale * 960 * d : ℕ) : ℝ) / (mid : ℝ) by
        simp only [Nat.cast_mul]; norm_num; ring]
      exact (div_le_iff₀ hmidR).mpr hR
    simp only [Nat.cast_add, Nat.cast_mul]
    rw [mul_add, hd_cast] at hQS
    linarith
  · set d := 8192 * C - (M + C)
    have hd_cast : ((M + C : ℕ) : ℝ) - ((8192 * C : ℕ) : ℝ) = -(d : ℝ) := by
      have hle : M + C ≤ 8192 * C := by omega
      have := Nat.cast_sub (R := ℝ) hle
      linarith
    have hfloor : (((scale * 960 * d) / mid : ℕ) : ℝ) ≤
        (scale : ℝ) * ((960 : ℝ) / (mid : ℝ) * (d : ℝ)) := by
      have hnat : ((scale * 960 * d) / mid) * mid ≤ scale * 960 * d := Nat.div_mul_le_self _ _
      have hR : (((scale * 960 * d) / mid : ℕ) : ℝ) * (mid : ℝ) ≤ ((scale * 960 * d : ℕ) : ℝ) := by
        exact_mod_cast hnat
      rw [show (scale : ℝ) * ((960 : ℝ) / (mid : ℝ) * (d : ℝ)) =
          ((scale * 960 * d : ℕ) : ℝ) / (mid : ℝ) by
        simp only [Nat.cast_mul]; norm_num; ring]
      exact (le_div_iff₀ hmidR).mpr hR
    have hsub_le : (scale * 960 * d) / mid ≤ C * logMidHi := by
      rcases hlog_ge with h1 | h2 | h3
      · have hd_le : d ≤ 8192 * C := by omega
        apply Nat.div_le_of_le_mul
        have h1' : 960 * 8192 * scale ≤ mid * logMidHi := by
          have := Nat.mul_le_mul_right scale h1
          exact this.trans (Nat.div_mul_le_self _ _)
        calc scale * 960 * d ≤ scale * 960 * (8192 * C) := Nat.mul_le_mul_left _ hd_le
          _ = C * (960 * 8192 * scale) := by ring
          _ ≤ C * (mid * logMidHi) := Nat.mul_le_mul_left C h1'
          _ = mid * (C * logMidHi) := by ring
      · exact absurd h2 hge
      · exact h3
    rw [Nat.cast_sub hsub_le, Nat.cast_mul]
    rw [mul_add, hd_cast] at hQS
    linarith

/-- Parameterized single-cell integer tangent upper bound for `scale * log b` around `qmid`. -/
theorem cellLogHi_sound (scale qmid b logMidHi : ℕ) (hscale : 0 < scale)
    (hb : 1 ≤ b) (hmid : 1 ≤ qmid)
    (hmid_log : (scale : ℝ) * Real.log (qmid : ℝ) ≤ (logMidHi : ℝ))
    (hge_sub : qmid ≤ b ∨ (scale * (qmid - b)) / qmid ≤ logMidHi) :
    (scale : ℝ) * Real.log (b : ℝ) ≤
      ((if qmid ≤ b then
          logMidHi + (scale * (b - qmid) + qmid - 1) / qmid
        else
          logMidHi - (scale * (qmid - b)) / qmid : ℕ) : ℝ) := by
  have hQpos : (0 : ℝ) < (scale : ℝ) := by exact_mod_cast hscale
  have hmidR : (0 : ℝ) < (qmid : ℝ) := by exact_mod_cast hmid
  have htan := log_le_tangent b qmid hb hmid
  have hQt := mul_le_mul_of_nonneg_left htan hQpos.le
  split_ifs with hle
  · have hcast : (b : ℝ) - (qmid : ℝ) = ((b - qmid : ℕ) : ℝ) := (Nat.cast_sub hle).symm
    have hceil : (scale : ℝ) * (((b - qmid : ℕ) : ℝ) / (qmid : ℝ)) ≤
        (((scale * (b - qmid) + qmid - 1) / qmid : ℕ) : ℝ) := by
      have hnat : scale * (b - qmid) ≤ ((scale * (b - qmid) + qmid - 1) / qmid) * qmid :=
        le_ceil_div_mul (scale * (b - qmid)) qmid (by omega)
      have hR : ((scale * (b - qmid) : ℕ) : ℝ) ≤
          (((scale * (b - qmid) + qmid - 1) / qmid : ℕ) : ℝ) * (qmid : ℝ) := by
        exact_mod_cast hnat
      rw [show (scale : ℝ) * (((b - qmid : ℕ) : ℝ) / (qmid : ℝ)) =
          ((scale * (b - qmid) : ℕ) : ℝ) / (qmid : ℝ) by
        simp only [Nat.cast_mul]; ring]
      exact (div_le_iff₀ hmidR).mpr hR
    simp only [Nat.cast_add]; rw [mul_add, hcast] at hQt; linarith
  · have hcast : (b : ℝ) - (qmid : ℝ) = -((qmid - b : ℕ) : ℝ) := by
      have := Nat.cast_sub (R := ℝ) (show b ≤ qmid by omega); linarith
    have hfloor : (((scale * (qmid - b)) / qmid : ℕ) : ℝ) ≤
        (scale : ℝ) * (((qmid - b : ℕ) : ℝ) / (qmid : ℝ)) := by
      have hnat : ((scale * (qmid - b)) / qmid) * qmid ≤ scale * (qmid - b) :=
        Nat.div_mul_le_self _ _
      have hR : (((scale * (qmid - b)) / qmid : ℕ) : ℝ) * (qmid : ℝ) ≤
          ((scale * (qmid - b) : ℕ) : ℝ) := by
        exact_mod_cast hnat
      rw [show (scale : ℝ) * (((qmid - b : ℕ) : ℝ) / (qmid : ℝ)) =
          ((scale * (qmid - b) : ℕ) : ℝ) / (qmid : ℝ) by
        simp only [Nat.cast_mul]; ring]
      exact (le_div_iff₀ hmidR).mpr hR
    have hsub_le : (scale * (qmid - b)) / qmid ≤ logMidHi := by
      rcases hge_sub with h1 | h2
      · exact absurd h1 hle
      · exact h2
    rw [Nat.cast_sub hsub_le]
    rw [mul_add, hcast, neg_div, mul_neg] at hQt
    linarith

open Classical in
/-- Exact prime-power upper bound for the von Mangoldt sum over all non-`R`-rough
integers in `(1, N]` given any prime list `ps` covering all primes `<= R`. -/
theorem sum_vonMangoldt_not_rough_le (R N : ℕ) (ps : List ℕ)
    (hprime : ∀ p ∈ ps, p.Prime)
    (hcov : ∀ p, p.Prime → p ≤ R → p ∈ ps) :
    ∑ n ∈ (Finset.Ioc 1 N).filter (fun n => ¬ Rough R n), ArithmeticFunction.vonMangoldt n ≤
      ∑ p ∈ ps.toFinset, ((Nat.log p N : ℕ) : ℝ) * Real.log (p : ℝ) := by
  have hsub : ∀ n ∈ (Finset.Ioc 1 N).filter (fun n => ¬ Rough R n),
      ArithmeticFunction.vonMangoldt n ≠ 0 →
      ∃ p ∈ ps.toFinset, ∃ k ∈ Finset.Icc 1 (Nat.log p N), n = p ^ k := by
    intro n hn hne
    obtain ⟨hnIoc, hnr⟩ := Finset.mem_filter.mp hn
    obtain ⟨hn1, hnN⟩ := Finset.mem_Ioc.mp hnIoc
    have hpp : IsPrimePow n := by
      by_contra hnp
      exact hne (ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hnp)
    rw [isPrimePow_nat_iff] at hpp
    obtain ⟨p, k, hp, hk, rfl⟩ := hpp
    have hpR : p ≤ R := by
      by_contra hgt
      apply hnr
      intro q hq hqR hdvd
      have hqp : q ∣ p := hq.dvd_of_dvd_pow hdvd
      rcases hp.eq_one_or_self_of_dvd q hqp with rfl | rfl
      · exact absurd hq (by decide)
      · omega
    have hk_le : k ≤ Nat.log p N := Nat.le_log_of_pow_le hp.one_lt hnN
    exact ⟨p, List.mem_toFinset.mpr (hcov p hp hpR), k, Finset.mem_Icc.mpr ⟨hk, hk_le⟩, rfl⟩
  set S := (Finset.Ioc 1 N).filter (fun n => ¬ Rough R n)
  set T := ps.toFinset.biUnion (fun p => (Finset.Icc 1 (Nat.log p N)).image (fun k => p ^ k))
  have hS_sub : S.filter (fun n => ArithmeticFunction.vonMangoldt n ≠ 0) ⊆ T := by
    intro n hn
    obtain ⟨hnS, hne⟩ := Finset.mem_filter.mp hn
    obtain ⟨p, hp, k, hk, rfl⟩ := hsub n hnS hne
    exact Finset.mem_biUnion.mpr ⟨p, hp, Finset.mem_image.mpr ⟨k, hk, rfl⟩⟩
  have hbiUnion : ∀ (A : Finset ℕ) (g : ℕ → Finset ℕ),
      ∑ n ∈ A.biUnion g, ArithmeticFunction.vonMangoldt n ≤
        ∑ p ∈ A, ∑ n ∈ g p, ArithmeticFunction.vonMangoldt n := by
    intro A g
    induction A using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.biUnion_insert, Finset.sum_insert ha]
      have hunion : ∑ n ∈ g a ∪ s.biUnion g, ArithmeticFunction.vonMangoldt n ≤
          (∑ n ∈ g a, ArithmeticFunction.vonMangoldt n) +
            ∑ n ∈ s.biUnion g, ArithmeticFunction.vonMangoldt n := by
        have := Finset.sum_union_inter (s₁ := g a) (s₂ := s.biUnion g)
          (f := fun n => ArithmeticFunction.vonMangoldt n)
        have hnn : 0 ≤ ∑ n ∈ g a ∩ s.biUnion g, ArithmeticFunction.vonMangoldt n :=
          Finset.sum_nonneg (fun _ _ => ArithmeticFunction.vonMangoldt_nonneg)
        linarith
      exact hunion.trans (add_le_add le_rfl ih)
  calc ∑ n ∈ S, ArithmeticFunction.vonMangoldt n
      = ∑ n ∈ S.filter (fun n => ArithmeticFunction.vonMangoldt n ≠ 0),
          ArithmeticFunction.vonMangoldt n := by
        rw [Finset.sum_filter_ne_zero]
    _ ≤ ∑ n ∈ T, ArithmeticFunction.vonMangoldt n :=
        Finset.sum_le_sum_of_subset_of_nonneg hS_sub
          (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
    _ ≤ ∑ p ∈ ps.toFinset,
          ∑ n ∈ (Finset.Icc 1 (Nat.log p N)).image (fun k => p ^ k),
            ArithmeticFunction.vonMangoldt n :=
        hbiUnion ps.toFinset _
    _ ≤ ∑ p ∈ ps.toFinset, ((Nat.log p N : ℕ) : ℝ) * Real.log (p : ℝ) := by
        refine Finset.sum_le_sum fun p hp => ?_
        have hpr : p.Prime := hprime p (List.mem_toFinset.mp hp)
        calc ∑ n ∈ (Finset.Icc 1 (Nat.log p N)).image (fun k => p ^ k),
                ArithmeticFunction.vonMangoldt n
            ≤ ∑ k ∈ Finset.Icc 1 (Nat.log p N), ArithmeticFunction.vonMangoldt (p ^ k) :=
              Finset.sum_image_le_of_nonneg (fun _ _ => ArithmeticFunction.vonMangoldt_nonneg)
          _ = ∑ _k ∈ Finset.Icc 1 (Nat.log p N), Real.log (p : ℝ) := by
              refine Finset.sum_congr rfl fun k hk => ?_
              have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
              rw [ArithmeticFunction.vonMangoldt_apply_pow (by omega : k ≠ 0),
                  ArithmeticFunction.vonMangoldt_apply_prime hpr]
          _ = ((Nat.log p N : ℕ) : ℝ) * Real.log (p : ℝ) := by simp

/-- Weighted log sum over elements `z in S` whose value `φ z <= N`. -/
def fiberSum {α : Type*} (S : Finset α) (φ : α → ℕ) (N : ℕ) : ℝ :=
  ∑ z ∈ S, if φ z ≤ N then Real.log (φ z : ℝ) else 0

/-- Universal tag-to-log lower bound for arbitrary fiber cardinalities (removes any
small-fiber cardinality cap): any tagged subset `D' <= D` with `T z <= ka <= scale * log a`
yields a lower bound on `scale * fiberSum D φ a`. -/
theorem fiberSum_lower_of_tag {α : Type*} (scale : ℕ) (hG : 0 < scale)
    (D' D : Finset α) (hsub : D' ⊆ D)
    (φ : α → ℕ) (T : α → ℕ) (err a ka : ℕ)
    (hpos : ∀ z ∈ D', 1 ≤ φ z)
    (ha : 1 ≤ a) (hka : (ka : ℝ) ≤ (scale : ℝ) * Real.log (a : ℝ))
    (htag : ∀ z ∈ D', ((T z - err : ℕ) : ℝ) ≤ (scale : ℝ) * Real.log (φ z : ℝ) ∧
                       (scale : ℝ) * Real.log (φ z : ℝ) ≤ (T z : ℝ)) :
    (((D'.filter (fun z => T z ≤ ka)).sum (fun z => T z - err) : ℕ) : ℝ) ≤
      (scale : ℝ) * fiberSum D φ a := by
  have hG0 : (0 : ℝ) < (scale : ℝ) := by exact_mod_cast hG
  have hle_a : ∀ z ∈ D'.filter (fun z => T z ≤ ka), φ z ≤ a := by
    intro z hz
    obtain ⟨hzD, hzT⟩ := Finset.mem_filter.mp hz
    have hTzR : (T z : ℝ) ≤ (ka : ℝ) := by exact_mod_cast hzT
    have hlog_le : Real.log (φ z : ℝ) ≤ Real.log (a : ℝ) := by
      have h1 := (htag z hzD).2.trans (hTzR.trans hka)
      exact (mul_le_mul_iff_right₀ hG0).mp h1
    have hphi_pos : (0 : ℝ) < (φ z : ℝ) := by exact_mod_cast (hpos z hzD)
    have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
    have hR : (φ z : ℝ) ≤ (a : ℝ) := (Real.log_le_log_iff hphi_pos ha_pos).mp hlog_le
    exact_mod_cast hR
  unfold fiberSum
  rw [Finset.mul_sum, Nat.cast_sum]
  calc ∑ z ∈ D'.filter (fun z => T z ≤ ka), ((T z - err : ℕ) : ℝ)
      ≤ ∑ z ∈ D'.filter (fun z => T z ≤ ka),
          (scale : ℝ) * (if φ z ≤ a then Real.log (φ z : ℝ) else 0) := by
        refine Finset.sum_le_sum fun z hz => ?_
        simp only [hle_a z hz, ↓reduceIte]
        exact (htag z (Finset.mem_filter.mp hz).1).1
    _ ≤ ∑ z ∈ D, (scale : ℝ) * (if φ z ≤ a then Real.log (φ z : ℝ) else 0) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun z hz => hsub (Finset.mem_filter.mp hz).1) ?_
        intro z _ _
        split_ifs with hle
        · have : 0 ≤ Real.log (φ z : ℝ) := Real.log_natCast_nonneg (φ z)
          exact mul_nonneg hG0.le this
        · simp

end

end ChebyshevKernelSieve

end GoldbachCircleToolkit
