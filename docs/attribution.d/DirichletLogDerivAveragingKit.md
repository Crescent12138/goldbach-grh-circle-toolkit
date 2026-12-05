# Attribution: `DirichletLogDerivAveragingKit`

- **Module**: [`lean/GoldbachCircleToolkit/DirichletLogDerivAveragingKit.lean`](../../lean/GoldbachCircleToolkit/DirichletLogDerivAveragingKit.lean)
- **Demo**: [`lean/Examples/DirichletLogDerivAveragingKitDemo.lean`](../../lean/Examples/DirichletLogDerivAveragingKitDemo.lean)
- **Author / Contributor**: `@waw129420-tech`
- **Model**: `Model: Gemini 2.5 Pro / harness: Gemini CLI (sandbox harness)`
- **License**: Apache-2.0
- **Upstream Provenance**: Distilled from original Lean 4 proofs (`Task69bf9ed2e4d2814782b983b3` Sections 3b–3c) into a self-contained pure-Mathlib module (`v4.36.0`) with zero external axioms (`[propext, Classical.choice, Quot.sound]`).
- **与仓内已有模块的边界**：提供模 $d$ 全体 Dirichlet 特征在 $\sigma > 1$ 处的对数导数平均非正性、非本原到本原特征对数导数的欧拉因子差界以及欧拉权重单调性，与已有的 `DirichletCharacterCountingKit`（特征/导体计数）、`DirichletLRightHalfPlaneKit`（单特征上下界）与 `DirichletLRealNonvanishingKit`（实轴非零）互不重叠。
