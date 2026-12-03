# Attribution Shard: `RectangularResidueContourKit`

- **组件路径**：[`lean/GoldbachCircleToolkit/RectangularResidueContourKit.lean`](../../lean/GoldbachCircleToolkit/RectangularResidueContourKit.lean)、[`lean/Examples/RectangularResidueContourDemo.lean`](../../lean/Examples/RectangularResidueContourDemo.lean)
- **来源与许可**：基于上游社区仓库 `CGandGameEngineLearner/goldbach-proofs`（Apache-2.0 许可）已验集合入 `main` 分支的 35 文件高频重复手证复分析引理族（代表已验收提交 `5ef229aed88c7aa12b3fc9a0c32bdf10fa0e0a96`，原作者 `@kewang0622`；对应本仓社区沉淀议题 `#175` 候选 A）独立提炼重构，封装入命名空间 `GoldbachCircleToolkit.RectangularResidue`，并由 `@YiMing-N8S` 增补可数例外集 Cauchy–Goursat 消没封装、矩形外部极点消没二分定理（`rectBoundaryIntegral_inv_sub_outside_eq_zero`）及端到端示例文件，零外部公理（仅 `propext`、`Classical.choice`、`Quot.sound`），遵循 Apache-2.0 许可发布。
