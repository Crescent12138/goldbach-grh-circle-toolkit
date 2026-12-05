import Mathlib
import GoldbachCircleToolkit.BitPlaneBookKit

namespace Examples.BitPlaneBookKitDemo

open GoldbachCircleToolkit.BitPlaneBookKit

/-- Toy 24-bit codec (`rowBits = 3`, `pageBits = 24`) demonstrating transposed `.last`,
    sparse `.lastRaw`, prefix truncation `masked_recordRaw`, and 4-limb Karatsuba identities. -/
theorem bookAndKaratsubaDemo :
    let c : BookCodec :=
      { rowBits := 3
        m3 := periodicMask 2 3
        m6 := periodicMask 1 6
        m12 := periodicMask 0 12 }
    c.restore (c.record 2 0x123456789ABCDEF0) = 0x123456789ABCDEF0 ∧
      c.restore (c.recordRaw 2 0x123456789ABCDEF0) = 0x123456789ABCDEF0 ∧
      ((c.restore ((c.recordRaw 2 0x123456789ABCDEF0).truncate 1) >>> 12) &&& 0xFFF) =
        ((0x123456789ABCDEF0 >>> 12) &&& 0xFFF) ∧
      sq4Kar (2 ^ 8) 3 5 7 11 = (3 + 2 ^ 8 * 5 + (2 ^ 8) ^ 2 * (7 + 2 ^ 8 * 11)) ^ 2 ∧
      mul4Kar (2 ^ 8) 3 5 7 11 13 17 19 23 =
        (3 + 2 ^ 8 * 5 + (2 ^ 8) ^ 2 * (7 + 2 ^ 8 * 11)) *
          (13 + 2 ^ 8 * 17 + (2 ^ 8) ^ 2 * (19 + 2 ^ 8 * 23)) := by
  intro c
  refine ⟨c.certified 2 _, c.certifiedRaw 2 _, ?_, sq4_r3 (2 ^ 8) 3 5 7 11,
    mul4_r3 (2 ^ 8) 3 5 7 11 13 17 19 23⟩
  exact c.masked_recordRaw (k := 1) (d := 2) (x := 0x123456789ABCDEF0)
    (off := 12) (w := 12) (mask := 0xFFF) (by decide) (by decide) (by decide)

end Examples.BitPlaneBookKitDemo
