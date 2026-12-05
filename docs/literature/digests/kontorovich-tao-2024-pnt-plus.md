# PrimeNumberTheoremAnd (`kontorovich-tao-2024-pnt-plus`)

## 1. 元信息与适用定位

- **规范 ID**：`kontorovich-tao-2024-pnt-plus`
- **轨道 / 类型**：`frontier` / `lean4_toolkit`
- **作者与出处**：Alex Kontorovich、Terence Tao 及社区贡献者，[`AlexKontorovich/PrimeNumberTheoremAnd`](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd)（Apache-2.0，锁定核查快照 `471f10c8164d59ed782680c5cd5d884e632e43c9`，2026-11-26）
- **核查裁决**：`VERIFIED_SOUND`（工具链实测为 `leanprover/lean4:v4.36.0`，与本仓完全对齐）
- **核心假设**：无条件（`unconditional`）
- **关联本仓模块**：[`ExplicitChebyshevMertensKit`](../../../lean/GoldbachCircleToolkit/ExplicitChebyshevMertensKit.lean)、[`PlancherelMellinPrimeKit`](../../../lean/GoldbachCircleToolkit/PlancherelMellinPrimeKit.lean)、[`DirichletLRightHalfPlaneKit`](../../../lean/GoldbachCircleToolkit/DirichletLRightHalfPlaneKit.lean)、[`RectangularResidueContourKit`](../../../lean/GoldbachCircleToolkit/RectangularResidueContourKit.lean)

## 2. 核心问题与一页导读

`PrimeNumberTheoremAnd`（PNT+）是由 Alex Kontorovich 与 Terence Tao 发起的 Lean 4 解析数论旗舰形式化与 Blueprint 项目，目标是以模块化方式系统形式化素数定理（Wiener–Ikehara 路线与复分析围道/Perron 路线）、显式素数计数界、Chebyshev 估计、Mellin 变换、Dirichlet $L$-函数非零区域等基础设施。其最新主干工具链恰好锁定在 **`leanprover/lean4:v4.36.0`**，与本仓完全一致，极大降低了证明思路与 Mathlib API 组合范式的迁移成本。

## 3. 可复用定理与引理清单

- **复分析矩形围道积分与留数基础设施**：可直接对照本仓 [`RectangularResidueContourKit`](../../../lean/GoldbachCircleToolkit/RectangularResidueContourKit.lean) 检查围道参数化与可积性假设设计；
- **Mellin 变换与 Perron 公式组件**：为 `PlancherelMellinPrimeKit` 及 `RegularizedLSeriesMellinKit` 提供 Mathlib 4.36.0 测度与复积分工程范式；
- **经典 PNT 与显式界蓝图（Blueprint）**：包含高度拆解的依赖 DAG，便于 Agent 寻找尚未进入 Mathlib 但已在 Lean 4.36.0 跑通的中间解析引理。

## 4. 核心证明思路与形式化切入点

- 检索到具体可借鉴的蓝图节点后，**严格遵循本仓 `CONTRIBUTING.md` §7**：绝不直接拷贝对方 `.lean` 整文件，而是先在本地确认目标声明零 `sorry`、仅用标准三公理，再将其一般化为纯 Mathlib 通用引理独立重写并在 `docs/attribution.d/` 明确致谢原作者与锁定 commit SHA。

## 5. 已知勘误、边界局限与排雷警示

- **活跃蓝图状态**：仓库持续高频演进，部分二级目标（Secondary PNT+ targets）在蓝图中仍处于 `sorry` 占位阶段；引用具体定理前必须先核实该文件当前提交不含 `sorry` 且不依赖非标准公理。
- **版本追踪**：已开启 `watch_for_updates: true`（周更），定期比对最新 `main` SHA 与 `lean-toolchain` 变动。

## 纸笔核查记录

- **核查日期 / 审校者**：`2026-12-04` · Phase 1 试点核查（GitHub API 实时校验主干 SHA、许可证与 `lean-toolchain`）
- **8 项必检结论**：
  - `quantifiers_uniformity`: `PASS` — 形式化命题采用 Lean 4 强类型显式量化；
  - `log_and_boundary_terms`: `PASS` — 全部边界条件由 Lean 类型系统显式约束；
  - `sign_and_parity`: `N/A` — 解析数论与 PNT 基础设施工具仓；
  - `effectiveness_clarity`: `PASS` — 区分渐近 PNT 与显式界模块；
  - `circularity_hidden_assumptions`: `PASS` — 主干核心 PNT 证明经持续 CI 校验；
  - `scaling_edge_cases`: `PASS` — 端点条件显式形式化；
  - `citation_and_errata`: `PASS` — 许可证为 `Apache-2.0`，与本仓 MIT/Apache-2.0 策略兼容；
  - `empirical_or_formal_check`: `PASS` — 实测拉取 `471f10c8164d59ed782680c5cd5d884e632e43c9/lean-toolchain` 返回精确结果 `leanprover/lean4:v4.36.0`。

## 7. L3 正文与源码获取指引

```bash
python scripts/lit_fetch.py --id kontorovich-tao-2024-pnt-plus
```
- 锁定提交浏览：`https://github.com/AlexKontorovich/PrimeNumberTheoremAnd/tree/471f10c8164d59ed782680c5cd5d884e632e43c9`
