/-
Copyright (c) 2026 Goldbach Circle Toolkit Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

End-to-end demonstration of `GoldbachCircleToolkit.PackedConv32Kit`.
-/
import Mathlib
import GoldbachCircleToolkit.PackedConv32Kit

namespace GoldbachCircleToolkitExamples

open GoldbachCircleToolkit.PackedConv32

/-- End-to-end demonstration of `word32AllLe_sound` and `sumPaired32_eq` (`n = 2`, `L = 4`). -/
theorem packedConv32LaneAndSumDemo :
    let f : ℕ → ℕ := fun i => if i < 4 then i + 3 else 0
    (∀ i < 4, f i ≤ 10) ∧
      sumPaired32 2 (word (2 ^ 32) 4 f) = 18 := by
  intro f
  have hf32 : ∀ i < 4, f i < 2 ^ 32 := fun i hi => by
    dsimp only [f]; simp only [hi, ↓reduceIte]; omega
  have hf24 : ∀ i < 4, f i < 2 ^ 24 := fun i hi => by
    dsimp only [f]; simp only [hi, ↓reduceIte]; omega
  have hle_ok : word32AllLe 4 10 (word (2 ^ 32) 4 f) = true := by decide
  have hle := word32AllLe_sound (L := 4) (M := 10) (by decide) f hf32 hle_ok
  have hsum : sumPaired32 2 (word (2 ^ 32) (2 * 2) f) = ∑ i ∈ Finset.range (2 * 2), f i :=
    sumPaired32_eq 2 (by decide) (by decide) f hf24
  have heval : ∑ i ∈ Finset.range 4, f i = 18 := by decide
  exact ⟨hle, by simpa [heval] using hsum⟩

/-- Demonstration of `walshMod8_packed_recover`: extracting the mod-8 residue-1
truncated convolution channel (`a * b ≡ 1 [MOD 8]`) from four signed Walsh combinations. -/
theorem packedConv32WalshMod8Demo {w M : ℕ}
    (e1 e3 e5 e7 b1 b3 b5 b7 eall ball : ℕ → ℕ)
    (he : ∀ i, eall i = e1 i + e3 i + e5 i + e7 i)
    (hb : ∀ i, ball i = b1 i + b3 i + b5 i + b7 i)
    (hc : ∀ i < M, 4 * (Finset.sum (Finset.HasAntidiagonal.antidiagonal i) fun (v : ℕ × ℕ) => eall v.1 * ball v.2) < 2 ^ w) :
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
    signedLow mask (ti + d1 + d2 + d3) >>> 2 =
      word (2 ^ w) M (fun i => Finset.sum (Finset.HasAntidiagonal.antidiagonal i) fun (v : ℕ × ℕ) =>
        e1 v.1 * b1 v.2 + e3 v.1 * b3 v.2 + e5 v.1 * b5 v.2 + e7 v.1 * b7 v.2) :=
  (walshMod8_packed_recover e1 e3 e5 e7 b1 b3 b5 b7 eall ball he hb hc).2.1

/-- Demonstration of `crtMod10_packed_recover`: extracting all three mod-10
residue channels (`1`, `3`, `7 mod 10`) from the five CRT packed evaluations. -/
theorem packedConv32CrtMod10Demo {w M : ℕ}
    (v1 v3 v7 v9 u1 u3 u7 u9 vall uall : ℕ → ℕ)
    (hv : ∀ i, vall i = v1 i + v3 i + v7 i + v9 i)
    (hu : ∀ i, uall i = u1 i + u3 i + u7 i + u9 i)
    (hc : ∀ i < M, 4 * (Finset.sum (Finset.HasAntidiagonal.antidiagonal i) fun (x : ℕ × ℕ) => vall x.1 * uall x.2) < 2 ^ w) :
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
      word (2 ^ w) M (fun i => Finset.sum (Finset.HasAntidiagonal.antidiagonal i) fun (x : ℕ × ℕ) =>
        v1 x.1 * u1 x.2 + v3 x.1 * u7 x.2 + v7 x.1 * u3 x.2 + v9 x.1 * u9 x.2)) ∧
      (signedLow mask (ti - n1 + 2 * (ss - rr - ii)) >>> 2 =
        word (2 ^ w) M (fun i => Finset.sum (Finset.HasAntidiagonal.antidiagonal i) fun (x : ℕ × ℕ) =>
          v1 x.1 * u3 x.2 + v3 x.1 * u1 x.2 + v7 x.1 * u9 x.2 + v9 x.1 * u7 x.2)) ∧
      (signedLow mask (ti - n1 - 2 * (ss - rr - ii)) >>> 2 =
        word (2 ^ w) M (fun i => Finset.sum (Finset.HasAntidiagonal.antidiagonal i) fun (x : ℕ × ℕ) =>
          v1 x.1 * u7 x.2 + v7 x.1 * u1 x.2 + v3 x.1 * u9 x.2 + v9 x.1 * u3 x.2)) :=
  crtMod10_packed_recover v1 v3 v7 v9 u1 u3 u7 u9 vall uall hv hu hc

end GoldbachCircleToolkitExamples
