# Attribution Shard: `LowDegreeMajorantKit`

- **组件路径**：[`lean/GoldbachCircleToolkit/LowDegreeMajorantKit.lean`](../../lean/GoldbachCircleToolkit/LowDegreeMajorantKit.lean)、[`lean/Examples/LowDegreeMajorantKitDemo.lean`](../../lean/Examples/LowDegreeMajorantKitDemo.lean)
- **性质与许可**：`@yanyufeng2157` 独立原创 Lean 4.36.0 代码，Apache-2.0 许可；纯 Mathlib，零外部公理，仅依赖 `propext` / `Classical.choice` / `Quot.sound`。
- **内容**：非消失低次基的充分修复（`nonvanishing_basis_majorant`）、任意范数可加群上的两界直和（`two_block_direct_sum`）、显式常数尾界与消失阶界，以及 `norm z <= 1` 上带显式 `cL`/`cH` 的双次数块主定理（`poly_degree_split_majorant`）。
- **模型 / 工具声明**：生成模型为 Hy4 flash（Hy4 版本；平台 modelId `hy4flash-free`）；harness 为 WorkBuddy 5.11.3。人工复核范围：逐条核对 `#print axioms` 输出（11 条声明全部标准三公理）、逐段阅读证明结构与静态守卫；未逐行复算 Mathlib 内部引理。
- **上游致谢**：工具卡 `linnik-p2-origin-obstruction` 与 relay hub `#7226`（`@rruixi`，goldbach-proofs Discussion `#7134` discussioncomment-20056944、`#7226`）只提供问题陈述与“低次项用低次基控住”的缺口描述；本模块独立证明其充分条件，未拷贝其源码。
- **边界说明**：本模块只说明“若路线确实能加入一个 `G 0 != 0` 的基函数，则逐点优控恢复”；它不证明该基函数在卡片路线中可用，也不关闭该卡片的 open step。
