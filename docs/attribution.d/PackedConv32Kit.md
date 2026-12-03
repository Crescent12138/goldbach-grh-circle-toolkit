# Attribution Shard: `PackedConv32Kit`

- **组件路径**：[`lean/GoldbachCircleToolkit/PackedConv32Kit.lean`](../../lean/GoldbachCircleToolkit/PackedConv32Kit.lean)、[`lean/Examples/PackedConv32KitDemo.lean`](../../lean/Examples/PackedConv32KitDemo.lean)、[`docs/catalog.d/PackedConv32Kit.json`](../catalog.d/PackedConv32Kit.json)
- **性质与许可**：`@xiyveyveyve` 精简重构并推广的纯 Mathlib（v4.36.0）模块，Apache-2.0 许可，仅依赖标准三公理 `[propext, Classical.choice, Quot.sound]`，零 `sorry` 与外部公理。
- **核心能力**：
  1. 任意 `2^w` 基数打包字与位切片提取（`word_bound`、`word_bit_eq`、`repWord_bit`、`extractSliceWord_eq`）；
  2. 无循环 `32`-bit 并行上界批检 `word32AllLe` / `word32AllLe32768`，与奇偶拆道 64 位乘法求和 `sumPaired32` / `sumFast32`（避开深递归求和树在内核产生的千万级归约节点与内存峰值）；
  3. 分块剖面二叉验证 `checkChunksTree32_sound` 与分块卷积包络 `boundConv_le` / `boundSumConv_le`；
  4. 截断 `ZMod (2^(w*M))` 乘积同余（`evalWordZ_mul`）、有符号折叠提取（`signedLow_eq_emod`、`mod_mul_recover`）以及 `mod 8` / `mod 10` 四剩余类通道线性重构卷积（`walshMod8_packed_recover`、`crtMod10_packed_recover`）。
- **上游启发与致谢**：`2^32` 打包四通道 `mod 8`/`mod 10` 线性组合及 `signedLow` 截断恢复思路参考自 `CGandGameEngineLearner/goldbach-proofs` 上游 `Task210bb614adf36e462009f5f5`（`ModFourPackedRank`、`ModFourByteSpread`、`ModFourBlockConvolution`）及其后续 `mod 8`/`mod 10` 扩展；本模块已完全解耦上游 `Conjectures.*` 依赖并抽象参数化，全部定理均以纯 Mathlib 从零独立重证。
- **辅助工具与人工复核**：由 Antigravity AI 助手辅助编写并重构，将按 `CONTRIBUTING.md` 校验清单运行 `main_guard.py`、`check_tool_catalog.py`、`unittest`、`to_delivery_fragment.py`、`check_links.py` 及 `verify.py` 完成全量编译与 `#print axioms` 审计。
