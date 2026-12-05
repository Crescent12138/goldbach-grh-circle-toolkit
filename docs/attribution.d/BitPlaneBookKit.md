# Attribution Shard: `BitPlaneBookKit`

- **组件路径**：[`lean/GoldbachCircleToolkit/BitPlaneBookKit.lean`](../../lean/GoldbachCircleToolkit/BitPlaneBookKit.lean)、[`lean/Examples/BitPlaneBookKitDemo.lean`](../../lean/Examples/BitPlaneBookKitDemo.lean)
- **许可协议**：按本仓库 [Apache-2.0](../../LICENSE) 许可发布。
- **上游改编来源（Adapted）**：
  - 3-bit 对合 XOR 位面转置接口（`difference`、`low`、`high`、`Exchange`、`exchange`、`lift`、`swap`、`both`、`invol1`..`invol3`）、三层二叉树打包（`T0`..`T3`）与基础分页还原框架（`Book.last`、`Book.more`、`record`、`restore`、`certified`）**改编自** `CGandGameEngineLearner/goldbach-proofs` `main` 中已验收合并的上游证明文件 `lean/Conjectures/Cuts/Task063998f671e03177968767f3.lean`（Apache-2.0 许可，原作者 `@bfvx`，命名空间 `Bmor063998Pairs` / `Bmor063998Transposed`）。
- **原创扩展（Original）**：
  - 由 [@yxydw98](https://github.com/yxydw98) 独立设计并完成形式化证明：参数化掩码编码器 `BookCodec` 与倍增周期掩码 `repMask`/`periodicMask`（避免在工具库中硬编码大常数）、支持稀疏/部分尾页的 `Book.lastRaw`/`recordRaw`/`certifiedRaw`、前缀截断书等价性定理（`Book.truncate`、`congruent`、`front_record`、`front_recordRaw`、`masked_record`、`masked_recordRaw`）以及无下溢纯 `Nat` 2/4 路 Karatsuba 平方与乘法恒等式（`kar2_eq`、`sq2_eq`、`sq4_r3`、`mul4_r3`）。
- **模型与工具**：由 `Gemini 4 Neon`（`antigravity`）辅助提取、形式化及通过锁定 Lean `4.36.0` + Mathlib 工具链与标准公理核验；不包含任何未验收任务的证明内容。
