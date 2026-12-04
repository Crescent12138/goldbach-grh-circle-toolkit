# Formal Conjectures: An Open and Evolving Benchmark for Verified Discovery in Mathematics (`deepmind-2025-formal-conjectures`)

## 1. 元信息与适用定位

- **规范 ID**：`deepmind-2025-formal-conjectures`
- **轨道 / 类型**：`frontier` / `lean4_toolkit`
- **作者与出处**：Moritz Firsching、Paul Lezeau、Salvatore Mercuri、Miklós Z. Horváth、Yaël Dillies、Calle Sönne、Eric Wieser、Fred Zhang、Thomas Hubert、Blaise Agüera y Arcas、Pushmeet Kohli，[`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures)（Apache-2.0，锁定提交 `9eff2f0c9a99a20a3509096edee655025c1c44f1`，2026-12-04）及配套论文 [`arXiv:2605.13171v2`](https://arxiv.org/abs/2605.13171)（2026-11-11，24 页，NeurIPS 2026 Datasets and Benchmarks Track 录用）
- **核查裁决**：`VERIFIED_WITH_CAVEATS`（Apache-2.0 开放猜想形式化基准库，NeurIPS 2026 录用；**关键警示：库内命题有意带 `sorry`（绝非已证定理！）、存在无证明形式化偏差风险，且工具链为 `v4.33.1` 落后于本仓 `v4.36.0`**）
- **核心假设**：无条件（`unconditional`）
- **关联本仓模块**：[`audit_statements`](../../../scripts/audit_statements.py)、[`COMMUNITY_TOOLS_CATALOG`](../../tooling/COMMUNITY_TOOLS_CATALOG.md)、[`TASK_VERDICT_CHECKLIST`](../../TASK_VERDICT_CHECKLIST.md)

## 2. 核心问题与一页导读

随着自动定理证明器（ATP）与 AI 数学发现系统迅速发展，社区亟需一套覆盖前沿研究级数学的**标准 Lean 4 形式化命题基准库**。Google DeepMind 发起并联合 Mathlib 社区维护的 `Formal Conjectures` 收集并持续扩展了 **`7,559` 条 Lean 4 + Mathlib 形式化数学陈述**，按功能清晰划分为三大类：
- **`1,642` 条开放研究猜想**（尚无已知解答，用于数学证明发现）；
- **`2,923` 条已知解答问题**（用于自动形式化与证明复现评测）；
- **`2,994` 条支撑性陈述**（相关定义、特例与辅助命题）。

该仓库不仅用于冻结子集评测，还建立起「数学家撰写规范陈述 + AI 证明/反证反哺查错」的协同审计机制，并收录了大量数论（含哥德巴赫、Erdős 问题、素数分布等）标准 Mathlib 陈述写法范本。

## 3. 可复用定理与引理清单

- **✅ 可安全复用的价值（规范陈述范式与评测子集）**：
  - 权威 Mathlib 风格的数论猜想与开放问题类型签名范例（适合校验自定义新命题的 Mathlib 习语、类型选择与自然数/实数边界）；
  - 经 NeurIPS 2026 论文描述的冻结评测子集与多类基准结果。
- **⛔ 严禁误用的禁区（绝非已证定理库）**：
  - 库内几乎全部主目标陈述的证明体**有意为 `sorry`**（基准测试的是「能否证明/证伪这些开放猜想」），**绝对禁止将其中的任何声明当作已证定理、引理或公理导入哥德巴赫证明链**！

## 4. 核心证明思路与形式化切入点

1. **命题审计与防空真对照**：在向 `goldbach-proofs` 或本仓引入新命题陈述时，可参照 `formal-conjectures` 的陈述规范与本仓 [`scripts/audit_statements.py`](../../../scripts/audit_statements.py) 及 [`docs/TASK_VERDICT_CHECKLIST.md`](../../TASK_VERDICT_CHECKLIST.md)，排查自然数截断减法、空范围量化、奇偶条件遗漏等常见形式化失真。
2. **跨工具链移植注意**：仓库在 `2026-12-04` 锁定于 `leanprover/lean4:v4.33.1`，若需在本仓 `v4.36.0` 环境参照其中某个猜想陈述，须人工重审签名并适配 Mathlib 4.33 → 4.36 API 变动，严禁整文件照搬（亦符合 `CONTRIBUTING.md` §7）。

## 5. 已知勘误、边界局限与排雷警示

- **有意含 `sorry`**：本库是「开放猜想陈述基准库」，不是证明库；任何自动检索 Agent 读取本条目时须先检查目标文件证明状态，切勿被文件内的 `theorem` 关键字误导。
- **工具链版本落后**：实测 `lean-toolchain` 为 `leanprover/lean4:v4.33.1`，较本仓与上游 `goldbach-proofs` 的 `leanprover/lean4:v4.36.0` 低三个次版本，不可直接跨仓构建导入。
- **陈述忠实度（Formalisation Accuracy）风险**：仓库 README 专设 `Note on Formalisation Accuracy` 警示：在没有完整证明的前提下形式化猜想极易产生细微表述偏差（甚至可被自动证明器利用漏洞空真证明或反例击穿），必须经人工核对原始文献后再采用。

## 纸笔核查记录

- **核查日期 / 审校者**：`2026-12-04` · Wave 3B 核查（GitHub API 实时校验提交 `9eff2f0c9a99a20a3509096edee655025c1c44f1`、Apache-2.0、`lean-toolchain` + `arXiv:2605.13171v2` 官方摘要核对）
- **GitHub API 与 arXiv 实测核查记录**：
  - 锁定提交：`9eff2f0c9a99a20a3509096edee655025c1c44f1`（日期 `2026-12-04T03:28:00Z`，`feat(OEIS/54767): state the exact period of the Bell numbers modulo a prime (#8093)`）；
  - 许可证与工具链实测：SPDX `Apache-2.0`，`lean-toolchain` 精确返回 `leanprover/lean4:v4.33.1`（确认落后本仓 `v4.36.0`）；
  - 配套论文 `arXiv:2605.13171v2`（提交 2026-05-13，v2 修订 2026-11-11，24 页，Comments 明确标注 `Accepted at NeurIPS 2026 Datasets and Benchmarks Track`）；
  - 摘要条目加总核验：`1642`（开放猜想）`+ 2923`（已解问题）`+ 2994`（支撑陈述）`= 7559`（与总计 `7559` 精确一致）。
- **8 项必检结论**：
  - `quantifiers_uniformity`: `CAVEAT` — README 明确警示无证明形式化陈述可能含细微量化/语义偏差，须经人工或反例审计；
  - `log_and_boundary_terms`: `PASS` — 基准设计与统计分类清晰自洽（`1642 + 2923 + 2994 = 7559`）；
  - `sign_and_parity`: `N/A` — 跨领域开放数学陈述基准仓；
  - `effectiveness_clarity`: `N/A` — 评测基准与命题语料库；
  - `circularity_hidden_assumptions`: `CAVEAT` — 命题有意含 `sorry`，严禁误作已证引理导入；
  - `scaling_edge_cases`: `CAVEAT` — `leanprover/lean4:v4.33.1` 与本仓 `v4.36.0` 存在工具链版本差；
  - `citation_and_errata`: `PASS` — Apache-2.0 许可且论文已获 NeurIPS 2026 Datasets and Benchmarks Track 录用；
  - `empirical_or_formal_check`: `PASS` — GitHub API 实测提交 SHA、Apache-2.0、`lean-toolchain` 与 arXiv 统计总数全部精确核验通过。

## 7. L3 正文与源码获取指引

```bash
python scripts/lit_fetch.py --id deepmind-2025-formal-conjectures
```
- 锁定提交浏览：`https://github.com/google-deepmind/formal-conjectures/tree/9eff2f0c9a99a20a3509096edee655025c1c44f1`
- 配套论文源码：`https://arxiv.org/e-print/2605.13171`（v2, 2026-11-11, NeurIPS 2026）
