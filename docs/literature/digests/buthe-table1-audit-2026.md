# Büthe Table 1 — Transcription, Provenance Audit, and Composable Lean Interface Proposal (`buthe-table1-audit-2026`)

## 1. 元信息与适用定位

- **规范 ID**：`buthe-table1-audit-2026`
- **轨道 / 类型**：`frontier` / `dataset_table`
- **作者与出处**：goldbach-proofs-resources，[`goldbach-proofs-resources/buthe-table1-audit`](https://github.com/goldbach-proofs-resources/buthe-table1-audit)（回应上游讨论 [`#7876`](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/7876)，锁定提交 `e6ca75028c2ca713e2e65bd097c1cc29dc3aa11f`，2026-12-04）
- **核查裁决**：`VERIFIED_WITH_CAVEATS`（Büthe Table 1 全部 31 行的权威机器可读转写与四源溯源审计，精准堵死符号反转与 `drop 6/7` 两大高频坑；**重要警示：数值界源自外部计算日志而非 Lean 内核证明，且仓库根目录当前缺显式 `LICENSE` 文件**）
- **核心假设**：有限高度 RH 计算验证（`finite-rh`）与外部可信数值接口（`unconditional` 归约层）
- **关联本仓模块与文献**：[`ExplicitChebyshevMertensKit`](../../../lean/GoldbachCircleToolkit/ExplicitChebyshevMertensKit.lean)、[`ChebyshevKernelSieveKit`](../../../lean/GoldbachCircleToolkit/ChebyshevKernelSieveKit.lean)、[`WindowCorrectionKit`](../../../lean/GoldbachCircleToolkit/WindowCorrectionKit.lean) · 配套文献 [`buthe-2018-analytic-psi-explicit`](./buthe-2018-analytic-psi-explicit.md) 与 [`coh2357-2026-goldbach-094-cert`](./coh2357-2026-goldbach-094-cert.md)

## 2. 核心问题与一页导读

Büthe (2018) *Math. Comp.* 论文（[`buthe-2018-analytic-psi-explicit`](./buthe-2018-analytic-psi-explicit.md)）§6 Table 1 给出了区间 $[10^{10}, 1.024 \times 10^{19}]$ 上按二进区间 $[x, 2x]$ 划分的 `31` 行显式 Chebyshev $\psi$ 界，是 `goldbach.tech` 上游讨论 `#7876`（将 `L-goldbach-cut-592a088bd055a12a970a181b` 归约至尾表）的核心数据输入。

为防止人工抄表引入致命符号或切片错误，本组织仓系统完成了三件事：
1. **四源交叉核对的机器可读总表 `table1.tsv`**：共 31 行（表头 + 索引 `0..30`），对照 Math. Comp. 2018 论文印刷表、Büthe 2015 博士论文 Tabelle 4.1 及 DNB 公开存证的原始计算日志 `3973-data.zip`（含每行 `T1max`、`Nzeros`、`cpu_h`、`pieces`、`fmin`/`fmax`、`E1..E5` 完整字段）。
2. **确定性溯源审计脚本 `tools/buthe_audit.py`（exit 0）与 `audit.json`**。
3. **可组合逐行受信数值 Lean 接口设计（`DESIGN.md`）与单行收据原型（`receipts/row30.json`）**，并在提交 `e6ca7502` 中记录了两 PR 拆分决策与「上游 Jenkins 对任何公理 PR 均保持红灯」的实测结果。

## 3. 可复用定理与引理清单

- **逐行闭区间语义（全部 31 行）**：对每行 `(x, mLo, mHi)`（以整数百分位存储，即 $M^- = \text{mLo}/100$、$M^+ = \text{mHi}/100$），在**闭区间** $t \in [x, 2x]$ 上断言
  $$M^- \le \frac{t - \psi(t)}{\sqrt{t}} \le M^+,$$
  其中 $x \in \{10^{10}\cdot 2^i\,(0\le i\le 6),\; 10^{12}\cdot 2^i\,(0\le i\le 6),\; 10^{14}\cdot 2^i\,(0\le i\le 6),\; 10^{16}\cdot 2^i\,(0\le i\le 9)\}$，共 `7 + 7 + 7 + 10 = 31` 行，最末行覆盖至 $2x = 1.024 \times 10^{19}$。
- **两大必防转写陷阱（已固化进审计规则）**：
  1. **归一化符号陷阱**：口径是 **`(t - \psi(t))/\sqrt{t}`** 而非 `(\psi(t) - t)/\sqrt{t}`；符号取反会把 `mLo` 与 `mHi` 彻底对调（例如第 30 行 `x = 5.12e18` 处 `mLo = -83, mHi = 94`，若反号将把上界 `0.94` 误写成下界 `-0.94`）。
  2. **`drop 7` vs `drop 6` 行切片陷阱**：截取 $x \ge 10^{12}$ 的 `24` 行尾表对应 `rows.filter (x >= 10^12)` 即 **`drop 7`**（跳过索引 `0..6`，从索引 `7` 的 $x = 10^{12}$ 起）；误写为 `drop 6` 会多留索引 `6` 的 $x = 6.4 \times 10^{11}$，导致行数错成 `25` 行。

## 4. 核心证明思路与形式化切入点

1. **两层工程分离（与 [`coh2357-2026-goldbach-094-cert`](./coh2357-2026-goldbach-094-cert.md) 配套）**：
   - **纯数学归约层**：在无公理纯 Mathlib 环境下将下游 $\psi/\theta/\text{Mertens}$ 命题干净地参数化归约到逐行闭区间接口 `RowBound x mLo mHi`（可直接使用本仓 [`ExplicitChebyshevMertensKit`](../../../lean/GoldbachCircleToolkit/ExplicitChebyshevMertensKit.lean) 的 $\psi \to \theta$ 转移与 Mertens 收口定理）；
   - **受信数值数据层**：在平台规则尚未允许受信数值公理（Jenkins 对公理 PR 恒红）前，以独立的审计数据表与逐行收据保持边界绝对透明，绝不混入无条件核心模块。

## 5. 已知勘误、边界局限与排雷警示

- **非独立复算与非 Lean 内核证明**：Büthe 2018 论文、博士论文 Tabelle 4.1 与 `3973-data.zip` 均系原作者同一计算流水线产出（同源非独立复算），且全部 31 行数值目前均未在 Lean 4 内核中独立证毕；上游 CI 对任何引入公理的 PR 均自动标红。
- **缺少仓库 `LICENSE` 文件**：GitHub API 实测锁定提交 `e6ca75028c2ca713e2e65bd097c1cc29dc3aa11f` 下 `license: null`（根目录含 `DESIGN.md`、`README.md`、`ROUNDING.md`、`USAGE.md`、`table1.tsv` 等但无 `LICENSE` 文件）；下游集成或跨仓自动化分发前应推动原仓补全显式 MIT/Apache-2.0 许可。

## 纸笔核查记录

- **核查日期 / 审校者**：`2026-12-04` · Wave 3B 核查（GitHub API 实时校验提交 `e6ca75028c2ca713e2e65bd097c1cc29dc3aa11f`、`table1.tsv` 首尾行抽验 + `verify_batch_3b.py` 网格与符号实测）
- **GitHub API 与 Python 实测复算记录（`verify_batch_3b.py`）**：
  - 锁定提交：`e6ca75028c2ca713e2e65bd097c1cc29dc3aa11f`（日期 `2026-12-04T07:03:57Z`，`DECISION: record the two-PR structure and the measured fact that Jenkins stays red for any axiom PR`）；
  - `table1.tsv` 实测校验：总计 `32` 行（1 行表头 + 索引 `0..30` 共 `31` 行数据）；索引 `6` 为 `x = 640000000000, mLo = -66, mHi = 74, tail24 = 0`；索引 `7` 为 `x = 1000000000000, mLo = -80, mHi = 81, tail24 = 1`；索引 `30` 为 `x = 5120000000000000000, mLo = -83, mHi = 94, tail24 = 1`；
  - 网格与切片校验：`len(xs) = 31`，覆盖 $[1.000 \times 10^{10}, 1.024 \times 10^{19}]$；`drop 7` 精确得 `24` 行起始于 `1.000e+12`，`drop 6` 误得 `25` 行起始于 `6.400e+11`；
  - 小尺度符号口径抽验（$t \in [12, 10000]$）：对 $(t - \psi(t))/\sqrt{t}$ 逐整数及左极限扫描，得 $\min = -0.549805$（于右连续点 $t = 1627$），$\max = +0.851784$（于左极限 $t = 17^-$；注：右连续点 $t = 17$ 处为 $+0.164628$），$\max |\cdot| = 0.851784 \le 0.94$（`True`）。
- **8 项必检结论**：
  - `quantifiers_uniformity`: `PASS` — 明确指定闭区间 $t \in [x, 2x]$ 逐点量化；
  - `log_and_boundary_terms`: `PASS` — 31 行全区间拼接覆盖 $[10^{10}, 1.024 \times 10^{19}]$ 并含全部舍入误差列 `E1..E5`；
  - `sign_and_parity`: `PASS` — 严格锚定 `(t - psi(t))/sqrt(t)` 符号与 `drop 7` 尾表切片；
  - `effectiveness_clarity`: `PASS` — 精确整数百分位边界与逐行溯源日志参数全显式；
  - `circularity_hidden_assumptions`: `CAVEAT` — 受信数值边界依赖 Büthe 外部计算日志与 Platt 有限 RH 零点，尚未由 Lean 4 内核独立证明；
  - `scaling_edge_cases`: `PASS` — 显式检查第 6/7 行衔接点 $x = 6.4 \times 10^{11} \to 10^{12}$ 及第 30 行顶端 $2x = 1.024 \times 10^{19}$；
  - `citation_and_errata`: `CAVEAT` — 仓库根缺显式 `LICENSE` 文件（`license: null`）且属未同行评审工程数据审计仓；
  - `empirical_or_formal_check`: `PASS` — GitHub API 实测 `table1.tsv` 全部 31 行边界与 `verify_batch_3b.py` 网格/符号复算 100% 吻合。

## 7. L3 正文与源码获取指引

```bash
python scripts/lit_fetch.py --id buthe-table1-audit-2026
```
- 锁定提交浏览：`https://github.com/goldbach-proofs-resources/buthe-table1-audit/tree/e6ca75028c2ca713e2e65bd097c1cc29dc3aa11f`
- 上游讨论：`https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/7876`
