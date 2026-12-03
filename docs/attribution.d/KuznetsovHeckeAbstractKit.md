# Attribution Shard: `KuznetsovHeckeAbstractKit`

- **组件路径**：[`lean/GoldbachCircleToolkit/KuznetsovHeckeAbstractKit.lean`](../../lean/GoldbachCircleToolkit/KuznetsovHeckeAbstractKit.lean)、[`lean/Examples/KuznetsovHeckeAbstractKitDemo.lean`](../../lean/Examples/KuznetsovHeckeAbstractKitDemo.lean)、[`docs/catalog.d/KuznetsovHeckeAbstractKit.json`](../catalog.d/KuznetsovHeckeAbstractKit.json)
- **性质与许可**：`@ll3me` 原创纯 Mathlib Lean 4.36.0 模块（含对 Ramanujan 和基础引理的独立重写与吸收），Apache-2.0 许可，零外部公理（仅 `propext`、`Classical.choice`、`Quot.sound`）。
- **核心定理**：`fricke_phase`、`gamma0_relIndex_exact`、`hecke_square_by_index`、`watt_weighted_cauchy`、`kuznetsov_hecke_fourth_moment_assembly`、`oldform_fourth_moment_assembly`、`weil_divisor_head`、`weil_divisor_tail`。
- **上游来源与致谢**：文件内 `Ramanujan` 小节关于 Ramanujan 和乘性与素幂求值的思路参考上游 `CGandGameEngineLearner/goldbach-proofs`（Apache-2.0）中的 `RamanujanSumBasics` 与 `RamanujanSumBounds`，此处改为 `[0, q-1]` 剩余系并独立重写；其余 `Gamma0` 相对指标、Fricke 相位、Hecke 卷积、Watt 加权 Cauchy–Schwarz 与 Weil 除数界均为独立编写。
- **生成工具声明**：由 OpenAI Codex (GPT-5.4) 与 Antigravity 协同辅助生成并在锁定 Lean 4.36.0 + Mathlib 工具链下验证。
