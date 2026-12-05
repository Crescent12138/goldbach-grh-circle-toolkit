# Attribution Shard: `FiniteLayerCakeKit`

- **组件路径**：`lean/GoldbachCircleToolkit/FiniteLayerCakeKit.lean` 与 `lean/Examples/FiniteLayerCakeKitDemo.lean`。
- **性质与许可**：@CCCAUCHY 独立编写的纯 Mathlib Lean 4.36.0 通用有限组合恒等式模块，按 Apache-2.0 发布。零外部公理，仅依赖 `[propext, Classical.choice, Quot.sound]`。
- **内容**：有限层饼（尾和）恒等式 `sum_eq_sum_card_filter_lt`、其自然数加权形式 `sum_mul_eq_sum_sum_filter_lt`，以及「每层至多 `B` 个点则总质量至多 `n * B`」的定量推论 `sum_le_mul_of_forall_card_filter_le`。
- **与 Mathlib 的关系**：证明只组合 Mathlib 的 `Finset.card_filter`（基数转指示函数和）与 `Finset.sum_comm`（交换求和次序）；Mathlib 没有 `Finset` 版层饼恒等式。本模块不复制任何第三方源码。
- **查重记录**：在干净的 `origin/main`（`4b1e849`）工作树上用 `scripts/lemma_index.py related --file` 比对，3 条声明中只有 1 条达到 0.45，且最高分 0.49 命中 `TwistedPrimeSumGRH` 的 `corr_eq_pairs`（相关性和的双重计数），与本模块的层饼恒等式无陈述重叠。
- **生成与复核声明**：生成模型：gpt-6.2-astra。Harness：DeepSeek Harness，版本 unknown。人工复核范围：逐条核对定理陈述与证明脚本；目录、链接、静态守卫与单元测试本地通过；Lean 编译与 `#print axioms` 交由 PR 的 `pr-auto-gate` 在 CI 上执行。
