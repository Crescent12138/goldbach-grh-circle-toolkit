import GoldbachCircleToolkit.BinaryChunkNatPackingKit

namespace GoldbachCircleToolkitExamples

open GoldbachCircleToolkit.BinaryChunkNatPacking

/-- Splitting `2^130 + 3 * 2^64 + 7` into 4 leaves of 64 bits preserves the value,
    keeps every leaf within a 10-byte base-128 varint budget, and reads chunk 2 as `4`. -/
theorem binaryChunkNatPackingDemo :
    let n : ℕ := 2 ^ 130 + 3 * 2 ^ 64 + 7
    let t := split 64 2 n
    assemble 64 2 t = n ∧
      AllLeaves (fun v => varintBytes v ≤ 10) t ∧
      chunkAt 2 t 2 = 4 := by
  dsimp only
  have hn : 2 ^ 130 + 3 * 2 ^ 64 + 7 < 2 ^ (64 * 2 ^ 2) := by norm_num
  refine ⟨assemble_split 64 2 _, allLeaves_varintBytes_le_split (by decide) (by decide) hn, ?_⟩
  rw [chunkAt_split 64 2 _ 2 hn (by decide)]
  norm_num

end GoldbachCircleToolkitExamples
