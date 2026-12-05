# Attribution Shard: `lean_perf_lint`

- **组件路径**：[`scripts/lean_perf_lint.py`](../../scripts/lean_perf_lint.py)、[`tests/test_lean_perf_lint.py`](../../tests/test_lean_perf_lint.py)、[`docs/tooling/MULTI_FILE_BUNDLE_GUIDE.md`](../tooling/MULTI_FILE_BUNDLE_GUIDE.md)
- **许可协议**：由 `@YiMing-N8S` 独立原创贡献，采用 [Apache-2.0](../../LICENSE) 许可。
- **来源说明**：仅依赖 Python 3.10+ 标准库的毫秒级静态分析器，先精确剥离 Lean 4 嵌套块注释（`/- ... -/`）、行注释（`--`）与字符串/字符字面量，再检测位移与幂塔展开炸弹（`P1`）、裸 `decide` 缺省 `+kernel`（`P2`，参考 [`ChebyshevKernelSieveKit.lean`](../../lean/GoldbachCircleToolkit/ChebyshevKernelSieveKit.lean) 模式）、阻碍 `Elab.async` 并行化的超长单体证明（`P3`）、全量 `Mathlib` 下的无界 `simp`/`aesop`（`P4`）、重型 GRH 闭包导入（`P5`）以及掩盖复杂度爆炸的 `maxHeartbeats`/`maxRecDepth` 膨胀（`P6`）。
- **模型与工具**：`Model: Gemini 4 Carbon / harness: Antigravity`。
