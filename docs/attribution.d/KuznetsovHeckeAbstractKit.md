# Attribution Shard: `KuznetsovHeckeAbstractKit`

- **组件路径**：[`lean/GoldbachCircleToolkit/KuznetsovHeckeAbstractKit.lean`](../../lean/GoldbachCircleToolkit/KuznetsovHeckeAbstractKit.lean)、[`lean/Examples/KuznetsovHeckeAbstractKitDemo.lean`](../../lean/Examples/KuznetsovHeckeAbstractKitDemo.lean)、[`docs/catalog.d/KuznetsovHeckeAbstractKit.json`](../catalog.d/KuznetsovHeckeAbstractKit.json)
- **性质与许可**：`@ll3me` 原创纯 Mathlib Lean 4.36.0 模块（含对 Ramanujan 和除数展开/乘性引理的独立重写，并显式桥接至主干 `CongruenceVarianceCircleKit.ramanujanSum`），Apache-2.0 许可，零外部公理（仅 `propext`、`Classical.choice`、`Quot.sound`）。
- **核心定理与范围声明**：
  - `gamma0_relIndex_exact`（`q | z` 时的精确相对指标 `[Γ₀(q) : Γ₀(z)]`）、`fricke_phase`、`cR_eq_ramanujanSum`、`zero_frequency_eq_ramanujanSum`、`hecke_square_by_index`、`watt_weighted_cauchy`。
  - `kuznetsov_hecke_fourth_moment_assembly` 与 `oldform_fourth_moment_assembly` 仅形式化任意有限加权族（`FourthMomentData`）上的 Cauchy–Schwarz + 逐点上界与指标归一化步骤，不在此模块内建立与 Kuznetsov 迹公式或自守形式的解析连接。
  - `weil_divisor_head`、`weil_divisor_tail` 等仅形式化应用 Weil 界之后剩余的初等 gcd 除数和 $\sum_{c \le L} \sqrt{\gcd(A, c)}$ 与 $\sum_{L < c \le R} \sqrt{\gcd(A, c)} / c^{3/2}$ 的上界，本身不使用也不证明 Weil 的 Kloosterman 和估计。
- **上游来源与致谢**：文件内 `Ramanujan` 小节关于 Ramanujan 和除数展开与素幂求值的思路参考上游 `CGandGameEngineLearner/goldbach-proofs`（Apache-2.0）中的 `RamanujanSumBasics` 与 `RamanujanSumBounds`，此处改为 `[0, q-1]` 剩余系并独立重写，同时通过 `cR_eq_ramanujanSum` 与本仓既有 `CongruenceVarianceCircleKit.ramanujanSum` 建立等式桥接；其余 `Gamma0` 相对指标、Fricke 相位、Hecke 卷积、加权 Cauchy–Schwarz 与初等 gcd 除数和均为独立编写。
- **生成工具声明**：OpenAI GPT-5.4（`codex-cli 0.167.2`）与 Google Antigravity `2.37.0`（`agy 1.5.18`）协同辅助生成，并在锁定 Lean 4.36.0 + Mathlib 工具链下完成内核与 `leanchecker -v` 核验。
