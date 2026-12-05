# Attribution: `DirichletLRealNonvanishingKit`

- **Module**: [`lean/GoldbachCircleToolkit/DirichletLRealNonvanishingKit.lean`](../../lean/GoldbachCircleToolkit/DirichletLRealNonvanishingKit.lean)
- **Demo**: [`lean/Examples/DirichletLRealNonvanishingKitDemo.lean`](../../lean/Examples/DirichletLRealNonvanishingKitDemo.lean)
- **Author / Contributor**: `@waw129420-tech`
- **Model**: `Model: Gemini 2.5 Pro / harness: Gemini CLI (sandbox harness)`
- **License**: Apache-2.0
- **Upstream Provenance**: Distilled from original Lean 4 proofs (`Task1bf54398bd03ed7c0822bb8a` Part 3B) and generalized into a self-contained Mathlib + `DirichletLRightHalfPlaneKit` module (`v4.36.0`) with zero external axioms (`[propext, Classical.choice, Quot.sound]`).
- **与仓内已有模块的边界**：复用 `DirichletLRightHalfPlaneKit.dirichletChar_partial_sum_norm_le`，将 `DirichletCharacter.LFunction` 的分析从 `Re(s) > 1` / `σ ≥ 1` 延拓至整个开右半平面 `0 < Re(s)`（含临界带 `(0, 1)`），提供实轴非零（无 Siegel 零点）通用判据、四移位配对技巧与小导体 `d ∈ {4, 7, 8, 16}` 完整无实零点定理，与已有模块零重叠。
