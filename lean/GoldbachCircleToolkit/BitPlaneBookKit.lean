import Mathlib

/-!
# Bit-Plane Transposed Books & Pure-Nat Karatsuba Primitives

Reusable pure-Mathlib infrastructure for compact verified table storage and
kernel-accelerated `Nat` polynomial arithmetic:

1. **Binary bit-split & 3-level tree packing** (`cut`, `combine`, `glue`,
   `T0`..`T3`, `pack0`..`pack3`, `decode0`..`decode3`, `ok0`..`ok3`) plus
   binary-doubling periodic mask construction (`repMask`).
2. **Parametric involutive 3-bit XOR bit-plane transpose** (`Exchange`,
   `exchange`, `lift`, `swap`, `both`, `invol1`..`invol3`, `BookCodec.store`,
   `BookCodec.read`, `BookCodec.read_store`), allowing callers to supply compact
   masks at their chosen page width without shipping large literal tables.
3. **Front-truncated books with transposed or raw tails** (`Book`, `BookCodec.record`,
   `BookCodec.recordRaw`, `BookCodec.restore`, `certified`, `certifiedRaw`,
   `Book.truncate`, `front_record`, `front_recordRaw`, `congruent`, `masked`),
   where `.lastRaw` avoids 3x bit-plane expansion on sparse short tail pages.
4. **Pure-`Nat` 2-way and 4-way Karatsuba multiplication & squaring** (`mul2Kar`,
   `kar2_eq`, `sq2Kar`, `sq2_eq`, `sq4_r3`, `mul4_r3`), subtraction-free modulo
   nonnegativity (`p0 + p1 ≤ p2`), valid unconditionally for all `ℕ`.

## Attribution

- The 3-bit involutive XOR bit-plane transpose (`difference`, `low`, `high`,
  `Exchange`, `exchange`, `lift`, `swap`, `both`, `invol1`..`invol3`, `T0`..`T3`,
  `Book.last`, `Book.more`, `record`, `restore`, `certified`) is **adapted from**
  closed upstream work in `CGandGameEngineLearner/goldbach-proofs` (`main`),
  `lean/Conjectures/Cuts/Task063998f671e03177968767f3.lean` (Apache-2.0,
  contributed by `@bfvx`).
- Parametric `BookCodec` masks, `repMask`, `.lastRaw` / `recordRaw` /
  `certifiedRaw`, front-truncation theorems (`Book.truncate`, `front_record`,
  `front_recordRaw`, `congruent`, `masked`), and pure-`Nat` Karatsuba identities
  (`kar2_eq`, `sq2_eq`, `sq4_r3`, `mul4_r3`) are original extensions contributed
  by `@yxydw98` (assisted by Gemini 4 Neon / Antigravity) under Apache-2.0.
-/

noncomputable section

namespace GoldbachCircleToolkit.BitPlaneBookKit

/-! ## Section 1: Binary Bit-Split, 3-Level Pair Trees, and Periodic Masks -/

/-- Split `x` into its low `n` bits and high `x >>> n` bits. -/
def cut (n x : ℕ) : ℕ × ℕ :=
  (Nat.land x ((1 <<< n) - 1), Nat.shiftRight x n)

/-- Recombine low `n` bits `p.1` and shifted high bits `p.2` into one natural number. -/
def combine (n : ℕ) (p : ℕ × ℕ) : ℕ :=
  p.1 + (p.2 <<< n)

/-- Unconditional lossless round-trip for `cut` and `combine`. -/
theorem glue (n x : ℕ) : combine n (cut n x) = x := by
  unfold combine cut
  change (x &&& ((1 <<< n) - 1)) + ((x >>> n) <<< n) = x
  rw [Nat.one_shiftLeft, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow,
    Nat.shiftLeft_eq, Nat.mul_comm (x / 2 ^ n), Nat.mod_add_div]

/-- The low component produced by `cut n x` is strictly below `2 ^ n`. -/
theorem cut_fst_lt (n x : ℕ) : (cut n x).1 < 2 ^ n := by
  unfold cut
  change x &&& ((1 <<< n) - 1) < 2 ^ n
  rw [Nat.one_shiftLeft, Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_lt x (Nat.two_pow_pos n)

/-- Recombining bounded low and high parts stays below `2 ^ (n + m)`. -/
theorem combine_lt {n m : ℕ} {p : ℕ × ℕ} (h1 : p.1 < 2 ^ n) (h2 : p.2 < 2 ^ m) :
    combine n p < 2 ^ (n + m) := by
  unfold combine
  rw [Nat.shiftLeft_eq, Nat.add_comm n m, pow_add]
  have h2' : p.2 + 1 ≤ 2 ^ m := h2
  calc
    p.1 + p.2 * 2 ^ n < 2 ^ n + p.2 * 2 ^ n := Nat.add_lt_add_right h1 _
    _ = (p.2 + 1) * 2 ^ n := by ring
    _ ≤ 2 ^ m * 2 ^ n := Nat.mul_le_mul_right _ h2'

/-- Modulo reduction of `combine n p` at `2 ^ (n * (k + 1))` reduces the high half modulo `2 ^ (n * k)`. -/
theorem combine_mod_pow (n k : ℕ) {p : ℕ × ℕ} (hp1 : p.1 < 2 ^ n) :
    combine n p % 2 ^ (n * (k + 1)) = combine n (p.1, p.2 % 2 ^ (n * k)) := by
  unfold combine
  rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq]
  have hlo : p.1 + p.2 % 2 ^ (n * k) * 2 ^ n < 2 ^ (n * (k + 1)) := by
    have hrem : p.2 % 2 ^ (n * k) < 2 ^ (n * k) := Nat.mod_lt _ (Nat.two_pow_pos _)
    have hmul : p.2 % 2 ^ (n * k) + 1 ≤ 2 ^ (n * k) := hrem
    rw [Nat.mul_add, Nat.mul_one, pow_add]
    calc
      p.1 + p.2 % 2 ^ (n * k) * 2 ^ n
          < 2 ^ n + p.2 % 2 ^ (n * k) * 2 ^ n := Nat.add_lt_add_right hp1 _
      _ = (p.2 % 2 ^ (n * k) + 1) * 2 ^ n := by ring
      _ ≤ 2 ^ (n * k) * 2 ^ n := Nat.mul_le_mul_right _ hmul
  have hdiv : p.2 = p.2 % 2 ^ (n * k) + (p.2 / 2 ^ (n * k)) * 2 ^ (n * k) := by
    rw [Nat.mul_comm (p.2 / 2 ^ (n * k))]
    exact (Nat.mod_add_div _ _).symm
  have hpow : 2 ^ (n * (k + 1)) = 2 ^ (n * k) * 2 ^ n := by
    rw [Nat.mul_add, Nat.mul_one, pow_add]
  conv_lhs =>
    rw [hdiv, Nat.add_mul, Nat.mul_assoc, ← Nat.add_assoc, ← hpow, Nat.add_mul_mod_self_right]
  exact Nat.mod_eq_of_lt hlo

abbrev T0 := ℕ
abbrev T1 := T0 × T0
abbrev T2 := T1 × T1
abbrev T3 := T2 × T2

def pack0 (_ x : ℕ) : T0 := x
def decode0 (_ x : ℕ) : ℕ := x
theorem ok0 (b x : ℕ) : decode0 b (pack0 b x) = x := rfl

def pack1 (b x : ℕ) : T1 :=
  let p := cut (b <<< 0) x
  (pack0 b p.1, pack0 b p.2)

def decode1 (b : ℕ) (p : T1) : ℕ :=
  combine (b <<< 0) (decode0 b p.1, decode0 b p.2)

theorem ok1 (b x : ℕ) : decode1 b (pack1 b x) = x := by
  simp only [decode1, pack1, ok0]
  exact glue _ _

def pack2 (b x : ℕ) : T2 :=
  let p := cut (b <<< 1) x
  (pack1 b p.1, pack1 b p.2)

def decode2 (b : ℕ) (p : T2) : ℕ :=
  combine (b <<< 1) (decode1 b p.1, decode1 b p.2)

theorem ok2 (b x : ℕ) : decode2 b (pack2 b x) = x := by
  simp only [decode2, pack2, ok1]
  exact glue _ _

def pack3 (b x : ℕ) : T3 :=
  let p := cut (b <<< 2) x
  (pack2 b p.1, pack2 b p.2)

def decode3 (b : ℕ) (p : T3) : ℕ :=
  combine (b <<< 2) (decode2 b p.1, decode2 b p.2)

theorem ok3 (b x : ℕ) : decode3 b (pack3 b x) = x := by
  simp only [decode3, pack3, ok2]
  exact glue _ _

/-- Repeat a bit pattern `v` `2 ^ d` times at stride `s` using `O(d)` shift-or steps. -/
def repMask : ℕ → ℕ → ℕ → ℕ
  | 0, _, v => v
  | d + 1, s, v =>
      let x := repMask d s v
      x ||| (x <<< (s <<< d))

/-- Periodic bit-plane exchange mask: `w` set bits every `2 * w` bits across `2 ^ d` blocks. -/
def periodicMask (d w : ℕ) : ℕ :=
  repMask d (2 * w) ((1 <<< w) - 1)

/-! ## Section 2: Parametric Involutive 3-Bit XOR Bit-Plane Transpose -/

def difference (s m x y : ℕ) : ℕ := ((x >>> s) ^^^ y) &&& m
def low (s m x y : ℕ) : ℕ := x ^^^ (difference s m x y <<< s)
def high (s m x y : ℕ) : ℕ := y ^^^ difference s m x y

theorem cancel (x y k : ℕ) : (x ^^^ k) ^^^ (y ^^^ k) = x ^^^ y := by
  calc
    (x ^^^ k) ^^^ (y ^^^ k) = (x ^^^ y) ^^^ (k ^^^ k) := by ac_rfl
    _ = x ^^^ y := by simp only [Nat.xor_self, Nat.xor_zero]

theorem unchanged (s m x y : ℕ) :
    difference s m (low s m x y) (high s m x y) = difference s m x y := by
  unfold low high
  conv_lhs => unfold difference
  rw [Nat.shiftRight_xor_distrib, Nat.shiftLeft_shiftRight, cancel]
  rfl

/-- Symmetric two-component involutive swap interface. -/
structure Exchange (T : Type) where
  left : T → T → T
  right : T → T → T
  l (x y : T) : left (left x y) (right x y) = x
  r (x y : T) : right (left x y) (right x y) = y

/-- Bitwise masked exchange at shift `s` and mask `m`, unconditionally involutive. -/
def exchange (s m : ℕ) : Exchange ℕ where
  left := low s m
  right := high s m
  l _ _ := by
    rw [low, unchanged, low, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
  r _ _ := by
    rw [high, unchanged, high, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]

/-- Lift an involutive exchange componentwise across product types. -/
def lift {T : Type} (a : Exchange T) : Exchange (T × T) where
  left x y := (a.left x.1 y.1, a.left x.2 y.2)
  right x y := (a.right x.1 y.1, a.right x.2 y.2)
  l _ _ := Prod.ext (a.l ..) (a.l ..)
  r _ _ := Prod.ext (a.r ..) (a.r ..)

def swap {T : Type} (a : Exchange T) (p : T × T) : T × T :=
  (a.left p.1 p.2, a.right p.1 p.2)

theorem swap_twice {T : Type} (a : Exchange T) (p : T × T) : swap a (swap a p) = p :=
  Prod.ext (a.l ..) (a.r ..)

def both {T : Type} (f : T → T) (p : T × T) : T × T :=
  (f p.1, f p.2)

theorem both_twice {T : Type} (f : T → T) (ok : ∀ x, f (f x) = x) (p : T × T) :
    both f (both f p) = p :=
  Prod.ext (ok _) (ok _)

def level1 (m3 : ℕ) : T3 → T3 := both (both (swap (exchange 3 m3)))
def level2 (m6 : ℕ) : T3 → T3 := both (swap (lift (exchange 6 m6)))
def level3 (m12 : ℕ) : T3 → T3 := swap (lift (lift (exchange 12 m12)))

theorem invol1 (m3 : ℕ) (r : T3) : level1 m3 (level1 m3 r) = r :=
  both_twice _ (both_twice _ (swap_twice _)) r

theorem invol2 (m6 : ℕ) (r : T3) : level2 m6 (level2 m6 r) = r :=
  both_twice _ (swap_twice _) r

theorem invol3 (m12 : ℕ) (r : T3) : level3 m12 (level3 m12 r) = r :=
  swap_twice _ r

/-- Configuration bundling row bit-width and the three transpose masks. -/
structure BookCodec where
  rowBits : ℕ
  m3 : ℕ
  m6 : ℕ
  m12 : ℕ
  deriving DecidableEq

/-- Full page capacity in bits for `8` rows of `c.rowBits` bits. -/
def BookCodec.pageBits (c : BookCodec) : ℕ :=
  8 * c.rowBits

/-- Pack and 3-stage bit-plane transpose one page `x` into `T3`. -/
def BookCodec.store (c : BookCodec) (x : ℕ) : T3 :=
  level3 c.m12 (level2 c.m6 (level1 c.m3 (pack3 c.rowBits x)))

/-- Undo the 3-stage transpose and decode a `T3` page back to a natural number. -/
def BookCodec.read (c : BookCodec) (p : T3) : ℕ :=
  decode3 c.rowBits (level1 c.m3 (level2 c.m6 (level3 c.m12 p)))

/-- Exact recovery of any natural number from `BookCodec.store` and `BookCodec.read`. -/
theorem BookCodec.read_store (c : BookCodec) (x : ℕ) : c.read (c.store x) = x := by
  simp only [BookCodec.read, BookCodec.store, invol3, invol2, invol1, ok3]

/-! ## Section 3: Front-Truncated Books with Transposed or Raw Tails -/

/-- Paged bit-plane book ending in either a transposed page (`.last`) or an
    untransposed short tail word (`.lastRaw`). -/
inductive Book where
  | last (page : T3)
  | lastRaw (raw : ℕ)
  | more (page : T3) (rest : Book)
  deriving DecidableEq

/-- Encode `x` across `d` full transposed pages plus a final transposed page. -/
def BookCodec.record (c : BookCodec) : ℕ → ℕ → Book
  | 0, x => .last (c.store x)
  | d + 1, x =>
      let t := cut c.pageBits x
      .more (c.store t.1) (c.record d t.2)

/-- Encode `x` across `d` full transposed pages plus an untransposed short tail `.lastRaw`. -/
def BookCodec.recordRaw (c : BookCodec) : ℕ → ℕ → Book
  | 0, x => .lastRaw x
  | d + 1, x =>
      let t := cut c.pageBits x
      .more (c.store t.1) (c.recordRaw d t.2)

/-- Decode a `Book` back into a single natural number. -/
def BookCodec.restore (c : BookCodec) : Book → ℕ
  | .last p => c.read p
  | .lastRaw x => x
  | .more p b => combine c.pageBits (c.read p, c.restore b)

/-- Lossless round-trip for `BookCodec.record`. -/
theorem BookCodec.certified (c : BookCodec) (d x : ℕ) : c.restore (c.record d x) = x := by
  induction d generalizing x with
  | zero => exact c.read_store x
  | succ d ih =>
      simp only [BookCodec.record, BookCodec.restore, c.read_store, ih]
      exact glue _ _

/-- Lossless round-trip for `BookCodec.recordRaw`. -/
theorem BookCodec.certifiedRaw (c : BookCodec) (d x : ℕ) : c.restore (c.recordRaw d x) = x := by
  induction d generalizing x with
  | zero => rfl
  | succ d ih =>
      simp only [BookCodec.recordRaw, BookCodec.restore, c.read_store, ih]
      exact glue _ _

/-- Drop all pages beyond the first `k` full pages, replacing the remainder with `.lastRaw 0`. -/
def Book.truncate : ℕ → Book → Book
  | 0, _ => .lastRaw 0
  | k + 1, .more p rest => .more p (rest.truncate k)
  | _ + 1, b => b

/-- Every `.more` page in `b` fits strictly within `c.pageBits` bits. -/
def BoundedBook (c : BookCodec) : Book → Prop
  | .last _ => True
  | .lastRaw _ => True
  | .more p rest => c.read p < 2 ^ c.pageBits ∧ BoundedBook c rest

/-- Every page (including the tail) in `b` fits within `c.pageBits` bits. -/
def TailBoundedBook (c : BookCodec) : Book → Prop
  | .last p => c.read p < 2 ^ c.pageBits
  | .lastRaw x => x < 2 ^ c.pageBits
  | .more p rest => c.read p < 2 ^ c.pageBits ∧ TailBoundedBook c rest

theorem boundedBook_record (c : BookCodec) (d x : ℕ) : BoundedBook c (c.record d x) := by
  induction d generalizing x with
  | zero => trivial
  | succ d ih =>
      refine ⟨?_, ih _⟩
      simpa only [c.read_store] using cut_fst_lt c.pageBits x

theorem boundedBook_recordRaw (c : BookCodec) (d x : ℕ) : BoundedBook c (c.recordRaw d x) := by
  induction d generalizing x with
  | zero => trivial
  | succ d ih =>
      refine ⟨?_, ih _⟩
      simpa only [c.read_store] using cut_fst_lt c.pageBits x

/-- Truncating a `TailBoundedBook` to `k` pages agrees exactly with modulo `2 ^ (k * c.pageBits)`. -/
theorem BookCodec.congruent (c : BookCodec) (k : ℕ) :
    ∀ {b : Book}, TailBoundedBook c b →
      c.restore (b.truncate k) = c.restore b % 2 ^ (k * c.pageBits) := by
  induction k with
  | zero =>
      intro b _
      simp [Book.truncate, BookCodec.restore, Nat.mod_one]
  | succ k ih =>
      intro b hb
      cases b with
      | last p =>
          change c.read p = c.read p % 2 ^ ((k + 1) * c.pageBits)
          have hk : c.pageBits ≤ (k + 1) * c.pageBits := Nat.le_mul_of_pos_left _ (Nat.succ_pos k)
          have hpow : 2 ^ c.pageBits ≤ 2 ^ ((k + 1) * c.pageBits) := Nat.pow_le_pow_right (by decide) hk
          exact (Nat.mod_eq_of_lt (lt_of_lt_of_le hb hpow)).symm
      | lastRaw x =>
          change x = x % 2 ^ ((k + 1) * c.pageBits)
          have hk : c.pageBits ≤ (k + 1) * c.pageBits := Nat.le_mul_of_pos_left _ (Nat.succ_pos k)
          have hpow : 2 ^ c.pageBits ≤ 2 ^ ((k + 1) * c.pageBits) := Nat.pow_le_pow_right (by decide) hk
          exact (Nat.mod_eq_of_lt (lt_of_lt_of_le hb hpow)).symm
      | more p rest =>
          simp only [Book.truncate, BookCodec.restore, ih hb.2]
          rw [Nat.mul_comm k c.pageBits, Nat.mul_comm (k + 1) c.pageBits]
          exact (@combine_mod_pow c.pageBits k (c.read p, c.restore rest) hb.1).symm

/-- Front truncation on `record` matches `x % 2 ^ (k * c.pageBits)` for `k ≤ d` (unconditionally for all `x`). -/
theorem BookCodec.front_record (c : BookCodec) :
    ∀ k d x : ℕ, k ≤ d →
      c.restore ((c.record d x).truncate k) = x % 2 ^ (k * c.pageBits) := by
  intro k
  induction k with
  | zero =>
      intro d x _
      simp [Book.truncate, BookCodec.restore, Nat.mod_one]
  | succ k ih =>
      intro d x hk
      obtain ⟨d', rfl⟩ := Nat.exists_eq_add_of_le (Nat.one_le_of_lt hk)
      have hkd : k ≤ d' := by omega
      simp only [Nat.add_comm 1 d', BookCodec.record, Book.truncate, BookCodec.restore, c.read_store]
      rw [ih d' _ hkd, Nat.mul_comm k c.pageBits, Nat.mul_comm (k + 1) c.pageBits,
        ← combine_mod_pow c.pageBits k (cut_fst_lt c.pageBits x), glue]

/-- Front truncation on `recordRaw` matches `x % 2 ^ (k * c.pageBits)` for `k ≤ d` (unconditionally for all `x`). -/
theorem BookCodec.front_recordRaw (c : BookCodec) :
    ∀ k d x : ℕ, k ≤ d →
      c.restore ((c.recordRaw d x).truncate k) = x % 2 ^ (k * c.pageBits) := by
  intro k
  induction k with
  | zero =>
      intro d x _
      simp [Book.truncate, BookCodec.restore, Nat.mod_one]
  | succ k ih =>
      intro d x hk
      obtain ⟨d', rfl⟩ := Nat.exists_eq_add_of_le (Nat.one_le_of_lt hk)
      have hkd : k ≤ d' := by omega
      simp only [Nat.add_comm 1 d', BookCodec.recordRaw, Book.truncate, BookCodec.restore, c.read_store]
      rw [ih d' _ hkd, Nat.mul_comm k c.pageBits, Nat.mul_comm (k + 1) c.pageBits,
        ← combine_mod_pow c.pageBits k (cut_fst_lt c.pageBits x), glue]

/-- Any `w`-bit slice inside the first `k` pages (`off + w ≤ k * c.pageBits`) is preserved identically by truncation. -/
theorem slice_mod_two_pow_eq (x B off w : ℕ) (hfit : off + w ≤ B) :
    ((x % 2 ^ B) >>> off) % 2 ^ w = (x >>> off) % 2 ^ w := by
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
  have hpow : 2 ^ B = 2 ^ off * 2 ^ (B - off) := by
    rw [← pow_add]
    congr 1
    omega
  rw [hpow, Nat.mod_mul_right_div_self]
  exact Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (by omega : w ≤ B - off))

/-- Any bitmask `& mask` with `mask < 2 ^ w` and `off + w ≤ B` is preserved modulo `2 ^ B`. -/
theorem land_mod_two_pow_eq (x B off w mask : ℕ) (hmask : mask < 2 ^ w) (hfit : off + w ≤ B) :
    ((x % 2 ^ B) >>> off) &&& mask = (x >>> off) &&& mask := by
  have h1 : mask &&& ((1 <<< w) - 1) = mask := by
    rw [Nat.one_shiftLeft, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hmask]
  calc
    ((x % 2 ^ B) >>> off) &&& mask
        = ((x % 2 ^ B) >>> off) &&& (((1 <<< w) - 1) &&& mask) := by
          rw [Nat.and_comm ((1 <<< w) - 1) mask, h1]
    _ = (((x % 2 ^ B) >>> off) &&& ((1 <<< w) - 1)) &&& mask := by
          rw [← Nat.and_assoc]
    _ = ((x >>> off) &&& ((1 <<< w) - 1)) &&& mask := by
          rw [Nat.one_shiftLeft, Nat.and_two_pow_sub_one_eq_mod, Nat.and_two_pow_sub_one_eq_mod,
            slice_mod_two_pow_eq x B off w hfit]
    _ = (x >>> off) &&& mask := by
          rw [Nat.and_assoc, Nat.and_comm ((1 <<< w) - 1) mask, h1]

/-- Extracting any masked lane inside the first `k` pages of a truncated `record` matches `x` directly. -/
theorem BookCodec.masked_record (c : BookCodec) {k d x off w mask : ℕ}
    (hkd : k ≤ d) (hmask : mask < 2 ^ w) (hfit : off + w ≤ k * c.pageBits) :
    (c.restore ((c.record d x).truncate k) >>> off) &&& mask = (x >>> off) &&& mask := by
  rw [c.front_record k d x hkd]
  exact land_mod_two_pow_eq x (k * c.pageBits) off w mask hmask hfit

/-- Extracting any masked lane inside the first `k` pages of a truncated `recordRaw` matches `x` directly. -/
theorem BookCodec.masked_recordRaw (c : BookCodec) {k d x off w mask : ℕ}
    (hkd : k ≤ d) (hmask : mask < 2 ^ w) (hfit : off + w ≤ k * c.pageBits) :
    (c.restore ((c.recordRaw d x).truncate k) >>> off) &&& mask = (x >>> off) &&& mask := by
  rw [c.front_recordRaw k d x hkd]
  exact land_mod_two_pow_eq x (k * c.pageBits) off w mask hmask hfit

/-! ## Section 4: Pure-`Nat` 2-Way & 4-Way Karatsuba Multiplication and Squaring -/

/-- Pure-`Nat` 2-way Karatsuba multiplication for radix-`r` binomials `a0 + r * a1`, `b0 + r * b1`. -/
def mul2Kar (r a0 a1 b0 b1 : ℕ) : ℕ :=
  let p0 := a0 * b0
  let p1 := a1 * b1
  let p2 := (a0 + a1) * (b0 + b1)
  p0 + r * (p2 - (p0 + p1)) + r ^ 2 * p1

/-- Unconditional 2-way Karatsuba multiplication identity over `ℕ`. -/
theorem kar2_eq (r a0 a1 b0 b1 : ℕ) :
    mul2Kar r a0 a1 b0 b1 = (a0 + r * a1) * (b0 + r * b1) := by
  unfold mul2Kar
  dsimp only
  have hle : a0 * b0 + a1 * b1 ≤ (a0 + a1) * (b0 + b1) := by
    have hexp : (a0 + a1) * (b0 + b1) = a0 * b0 + a1 * b1 + (a0 * b1 + a1 * b0) := by ring
    omega
  have hsub : (a0 + a1) * (b0 + b1) - (a0 * b0 + a1 * b1) = a0 * b1 + a1 * b0 := by
    have hexp : (a0 + a1) * (b0 + b1) = a0 * b0 + a1 * b1 + (a0 * b1 + a1 * b0) := by ring
    omega
  rw [hsub]
  ring

/-- Pure-`Nat` 2-way Karatsuba squaring for `a0 + r * a1`. -/
def sq2Kar (r a0 a1 : ℕ) : ℕ :=
  let s0 := a0 * a0
  let s1 := a1 * a1
  let s2 := (a0 + a1) * (a0 + a1)
  s0 + r * (s2 - (s0 + s1)) + r ^ 2 * s1

/-- Unconditional 2-way Karatsuba squaring identity over `ℕ`. -/
theorem sq2_eq (r a0 a1 : ℕ) :
    sq2Kar r a0 a1 = (a0 + r * a1) ^ 2 := by
  have h : sq2Kar r a0 a1 = mul2Kar r a0 a1 a0 a1 := rfl
  rw [h, kar2_eq]
  ring

/-- 4-limb squaring via recursive 2-way Karatsuba (`9` limb squarings instead of `10` mults). -/
def sq4Kar (r a0 a1 a2 a3 : ℕ) : ℕ :=
  let s0 := sq2Kar r a0 a1
  let s1 := sq2Kar r a2 a3
  let s2 := sq2Kar r (a0 + a2) (a1 + a3)
  s0 + r ^ 2 * (s2 - (s0 + s1)) + r ^ 4 * s1

/-- Unconditional 4-limb Karatsuba squaring identity in base `r`. -/
theorem sq4_r3 (r a0 a1 a2 a3 : ℕ) :
    sq4Kar r a0 a1 a2 a3 = (a0 + r * a1 + r ^ 2 * (a2 + r * a3)) ^ 2 := by
  unfold sq4Kar
  dsimp only
  rw [sq2_eq r a0 a1, sq2_eq r a2 a3, sq2_eq r (a0 + a2) (a1 + a3)]
  have hx : a0 + a2 + r * (a1 + a3) = (a0 + r * a1) + (a2 + r * a3) := by ring
  rw [hx]
  have hmul := kar2_eq (r ^ 2) (a0 + r * a1) (a2 + r * a3) (a0 + r * a1) (a2 + r * a3)
  unfold mul2Kar at hmul
  dsimp only at hmul
  have hp0 : (a0 + r * a1) * (a0 + r * a1) = (a0 + r * a1) ^ 2 := by ring
  have hp1 : (a2 + r * a3) * (a2 + r * a3) = (a2 + r * a3) ^ 2 := by ring
  have hp2 : ((a0 + r * a1) + (a2 + r * a3)) * ((a0 + r * a1) + (a2 + r * a3)) =
      ((a0 + r * a1) + (a2 + r * a3)) ^ 2 := by ring
  have hr4 : (r ^ 2) ^ 2 = r ^ 4 := by ring
  rw [hp0, hp1, hp2, hr4] at hmul
  rw [hmul]
  ring

/-- 4-limb multiplication via recursive 2-way Karatsuba (`9` limb products instead of `16`). -/
def mul4Kar (r a0 a1 a2 a3 b0 b1 b2 b3 : ℕ) : ℕ :=
  let p0 := mul2Kar r a0 a1 b0 b1
  let p1 := mul2Kar r a2 a3 b2 b3
  let p2 := mul2Kar r (a0 + a2) (a1 + a3) (b0 + b2) (b1 + b3)
  p0 + r ^ 2 * (p2 - (p0 + p1)) + r ^ 4 * p1

/-- Unconditional 4-limb Karatsuba multiplication identity in base `r`. -/
theorem mul4_r3 (r a0 a1 a2 a3 b0 b1 b2 b3 : ℕ) :
    mul4Kar r a0 a1 a2 a3 b0 b1 b2 b3 =
      (a0 + r * a1 + r ^ 2 * (a2 + r * a3)) * (b0 + r * b1 + r ^ 2 * (b2 + r * b3)) := by
  unfold mul4Kar
  dsimp only
  rw [kar2_eq r a0 a1 b0 b1, kar2_eq r a2 a3 b2 b3, kar2_eq r (a0 + a2) (a1 + a3) (b0 + b2) (b1 + b3)]
  have hx : a0 + a2 + r * (a1 + a3) = (a0 + r * a1) + (a2 + r * a3) := by ring
  have hy : b0 + b2 + r * (b1 + b3) = (b0 + r * b1) + (b2 + r * b3) := by ring
  rw [hx, hy]
  have hmul := kar2_eq (r ^ 2) (a0 + r * a1) (a2 + r * a3) (b0 + r * b1) (b2 + r * b3)
  unfold mul2Kar at hmul
  dsimp only at hmul
  have hr4 : (r ^ 2) ^ 2 = r ^ 4 := by ring
  rw [hr4] at hmul
  exact hmul

end GoldbachCircleToolkit.BitPlaneBookKit
