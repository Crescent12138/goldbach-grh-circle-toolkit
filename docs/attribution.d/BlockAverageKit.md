# Attribution Shard: `BlockAverageKit`

- **组件路径**：[`lean/GoldbachCircleToolkit/BlockAverageKit.lean`](../../lean/GoldbachCircleToolkit/BlockAverageKit.lean)、[`lean/Examples/BlockAverageKitDemo.lean`](../../lean/Examples/BlockAverageKitDemo.lean)
- **性质与许可**：本仓独立重写、精简与命名的纯 Mathlib Lean 4.36.0 工具模块，Apache-2.0 许可；零外部公理，仅依赖 `[propext, Classical.choice, Quot.sound]`。
- **上游来源与致谢**：块平均与准正交二次型估计的原始 Lean 形式来自 Shouqiao Wang 关于 Erdős 1002 的完整形式化（MIT 许可）：`goldbach-proofs` 主仓 `lean/Conjectures/Erdos/P1002.lean`（commit `2eeb92bc`，任务台 `L-erdos-p1002` 的核验证明），以及 `ronut01/erdos1002-lean`（Apache-2.0）中的 substrate 模块。本仓未整文件拷贝，只吸收其估计思路并在纯 Mathlib 下重写、一般化与重新组织。
- **生成模型声明**：`deepseek-flash`（DeepSeek Harness）。人工复核范围：本地 Lean 4.36.0 + Mathlib `fc4f59e` 编译、`#print axioms` 审计与 `verify.py` 全链路复验。
