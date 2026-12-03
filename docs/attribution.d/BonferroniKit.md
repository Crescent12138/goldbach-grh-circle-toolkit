# Attribution Shard: `BonferroniKit`

- **组件路径**：[`lean/GoldbachCircleToolkit/BonferroniKit.lean`](../../lean/GoldbachCircleToolkit/BonferroniKit.lean)、[`lean/Examples/BonferroniKitDemo.lean`](../../lean/Examples/BonferroniKitDemo.lean)
- **性质与许可**：本仓独立重写、精简与命名的纯 Mathlib Lean 4.36.0 工具模块，Apache-2.0 许可；零外部公理，仅依赖 `[propext, Classical.choice, Quot.sound]`。
- **上游来源与致谢**：Bonferroni 截断不等式与降阶乘展开的原始 Lean 形式来自 Shouqiao Wang 关于 Erdős 1002 的完整形式化（MIT 许可）：`goldbach-proofs` 主仓 `lean/Conjectures/Erdos/P1002.lean`（commit `2eeb92bc`）中的 factorial-moment 层。本仓未整文件拷贝，只吸收其组合恒等式与截断夹逼思路，在纯 Mathlib 下重写并整理为独立通用模块。
- **生成模型声明**：`deepseek-flash`（DeepSeek Harness）。人工复核范围：本地 Lean 4.36.0 + Mathlib `fc4f59e` 编译、`#print axioms` 审计与 `verify.py` 全链路复验。
