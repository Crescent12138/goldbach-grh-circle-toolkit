# Attribution Shard: `PackedConv32Kit`

- **组件路径**：[`lean/GoldbachCircleToolkit/PackedConv32Kit.lean`](../../lean/GoldbachCircleToolkit/PackedConv32Kit.lean)、[`lean/Examples/PackedConv32KitDemo.lean`](../../lean/Examples/PackedConv32KitDemo.lean)、[`docs/catalog.d/PackedConv32Kit.json`](../catalog.d/PackedConv32Kit.json)
- **性质与许可**：`@xiyveyveyve` 精简重构并推广的纯 Mathlib（v4.36.0）模块，Apache-2.0 许可，仅依赖标准三公理 `[propext, Classical.choice, Quot.sound]`，零 `sorry` 与外部公理。
- **核心能力**：
  1. 任意 `2^w` 基数打包字与位切片提取（`word_bound`、`word_bit_eq`、`repWord_bit`、`extractSliceWord_eq`）；
  2. 无循环 `32`-bit 并行上界批检 `word32AllLe` / `word32AllLe32768`，与奇偶拆道 64 位乘法求和 `sumPaired32` / `sumFast32`（避开深递归求和树在内核产生的千万级归约节点与内存峰值）；
  3. 分块剖面二叉验证 `checkChunksTree32_sound` 与分块卷积包络 `boundConv_le` / `boundSumConv_le`；
  4. 截断 `ZMod (2^(w*M))` 乘积同余（`evalWordZ_mul`）、有符号折叠提取（`signedLow_eq_emod`、`mod_mul_recover`）以及 `mod 8` / `mod 10` 四剩余类通道线性重构卷积（`walshMod8_packed_recover`、`crtMod10_packed_recover`）。
- **上游启发与致谢（已合入主干、非开放任务）**：`2^32` 打包、`signedLow` 截断恢复及四通道 `mod 8` / `mod 10` 线性组合卷积思路均整理自 `CGandGameEngineLearner/goldbach-proofs` **`main` 分支已验收合入（closed）**的上游成果，不涉及任何 `open` 或 `submitted` 状态任务：
  - `Task210bb614adf36e462009f5f5`（贡献者 `@bfvx`，commit [`5123536b1`](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/5123536b1a812728746fb6f761c936762f5b1506)，其中 `ModFourByteSpread` 位于 [`L12330`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/5123536b1a812728746fb6f761c936762f5b1506/lean/Conjectures/Cuts/Task210bb614adf36e462009f5f5.lean#L12330)、`ModFourPackedRank` 位于 [`L17687`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/5123536b1a812728746fb6f761c936762f5b1506/lean/Conjectures/Cuts/Task210bb614adf36e462009f5f5.lean#L17687)、`ModFourBlockConvolution` 位于 [`L23471`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/5123536b1a812728746fb6f761c936762f5b1506/lean/Conjectures/Cuts/Task210bb614adf36e462009f5f5.lean#L23471)）；
  - `Task53fc5fe67fa7bf4961ca015c`（贡献者 `@haor`，commit [`33a96042e`](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/33a96042ebdf20af3cadb90e20046b6cdd8c7920)）。
  本模块已完全解耦上游 `Conjectures.*` 依赖并抽象参数化，全部定理均以纯 Mathlib 从零独立重证。
- **模型、工具与人工复核**：生成模型 `Gemini4neon high`，Harness `Antigravity 2.37.0`；已逐项核对目录/归属/LF 规范，并在最终编辑完成后实跑 `.olean` 编译、全部 181 条声明的 `Lean.collectAxioms` 公理审计、`to_delivery_fragment.py` 交付片段审计、静态安全守卫与 306 项单元测试。
