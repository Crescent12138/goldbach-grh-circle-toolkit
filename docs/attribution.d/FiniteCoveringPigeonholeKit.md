# Attribution Shard: `FiniteCoveringPigeonholeKit`

- **组件路径**：`lean/GoldbachCircleToolkit/FiniteCoveringPigeonholeKit.lean` 与 `lean/Examples/FiniteCoveringPigeonholeKitDemo.lean`。
- **性质与许可**：@CCCAUCHY 独立编写的纯 Mathlib Lean 4.36.0 通用有限组合计数模块，按 Apache-2.0 发布。零外部公理，仅依赖 `[propext, Classical.choice, Quot.sound]`。
- **内容**：非负权函数的有限联合加权界（`sum_biUnion_le`、`sum_le_sum_biUnion_of_subset`）、联合补集的定量下界（`card_sdiff_biUnion_ge`），以及三条「样本大于覆盖总容量则存在逃逸点」的鸽巢引理（加权版、基数版、一致容量版）。
- **与既有结果的关系**：加权联合界把 `ChebyshevKernelSieveKit` 中针对 `vonMangoldt` 单权函数手写的局部联合估计提炼为任意非负实权的一般形式；基数特化与 `ResidueCapacityMatchingKit.natSumReprs_biUnion_left_card_le` 属同一族思想，但后者是 `natSumReprs` 的专门计数、不含逃逸结论。本模块不复制任何第三方源码。
- **查重记录**：用 `scripts/lemma_index.py related --file` 对本模块逐条比对工具库索引（`4b1e849`），最高相关分 0.76 来自 `LinearProgramPackingDuality.zero_sum_game_weak_minimax`（博弈论弱极小极大），与本模块无陈述重叠；其余命中均为 `biUnion`/`card` 概念邻近项。
- **生成与复核声明**：生成模型：gpt-6.2-astra。Harness：DeepSeek Harness，版本 unknown。人工复核范围：逐条核对定理陈述与证明脚本、在锁定 Lean 4.36.0 + Mathlib 项目中编译模块与示例、逐条执行 `#print axioms`，并运行目录、链接、静态守卫与单元测试检查。
