# Attribution: `DigammaRealBoundsKit`

- **Module**: [`lean/GoldbachCircleToolkit/DigammaRealBoundsKit.lean`](../../lean/GoldbachCircleToolkit/DigammaRealBoundsKit.lean)
- **Demo**: [`lean/Examples/DigammaRealBoundsKitDemo.lean`](../../lean/Examples/DigammaRealBoundsKitDemo.lean)
- **Author / Contributor**: `@waw129420-tech`
- **Model**: `Model: Gemini 2.5 Pro / harness: Gemini CLI (sandbox harness)`
- **License**: Apache-2.0
- **Upstream Provenance**: Distilled from original Lean 4 proofs (`Task69bf9ed2e4d2814782b983b3` Sections 2a/3a) into a self-contained pure-Mathlib module (`v4.36.0`) with zero external axioms (`[propext, Classical.choice, Quot.sound]`).
- **与仓内已有模块的边界**：聚焦 `Complex.digamma` 在实轴上的双边显式界（基于 `Real.convexOn_log_Gamma`）、`Re(w) > 1/2` 上的公开 Mittag-Leffler 展开（`hasSum_digamma`）、`[1, 2]` 范数上界与奇特征平凡零点级数恒等式；与 `MontgomeryExplicitFormulaKit`（垂线 `1 + i v` 渐近增长与 `Gammaℝ` 对数导数）互补且零重叠。
