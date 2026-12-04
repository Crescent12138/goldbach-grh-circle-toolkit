# The Alpoge-Claude proof of the Riemann hypothesis explained for the Riemann zeta function (265 pp., v2) & An outline of the shortened proof (45 pp., v1.5) (`rubinstein-2026-alpoge-grh-exposition`)

## 1. 元信息与适用定位

- **规范 ID**：`rubinstein-2026-alpoge-grh-exposition`
- **轨道 / 类型**：`frontier` / `preprint`（**未经同行评审的 AI 辅助在研导读草稿，周更追踪**）
- **作者与出处**：Michael Rubinstein（University of Waterloo），官方项目主页 [`math.uwaterloo.ca/~mrubinst/alpoge_claude_grh/`](https://www.math.uwaterloo.ca/~mrubinst/alpoge_claude_grh/)（`zeta-paper_v2` 265 页，2026-11-22，自 11-21 的 164 页 v1 扩写；`rh-outline` v1.5 共 45 页，2026-11-27，均开放 PDF 与 LaTeX 源码）
- **核查裁决**：`VERIFIED_WITH_CAVEATS`（权威解析数论学者编写的实时拆解学习指南，但作者明示为 AI 辅助 work-in-progress 草稿，正文尚未逐条补全全部核心引理，最终数学效力依托 [`sernau-alpoge-2026-grh-lean`](./sernau-alpoge-2026-grh-lean.md)）
- **核心假设**：无条件（`unconditional`——对已内核证毕之 RH 形式化证明的阐释）
- **关联本仓障碍与模块**：[`B09-grh-pointwise-single-log-gap`](../../route_barriers_2026.json)、[`B11-beyond-grh-zero-conjectures`](../../route_barriers_2026.json) · [`GRH_EXPLICIT_BOUNDS.md`](../../GRH_EXPLICIT_BOUNDS.md)、[`DirichletLRightHalfPlaneKit.lean`](../../../lean/GoldbachCircleToolkit/DirichletLRightHalfPlaneKit.lean)、[`PlancherelMellinPrimeKit.lean`](../../../lean/GoldbachCircleToolkit/PlancherelMellinPrimeKit.lean)

## 2. 核心问题与一页导读

当 Levent Alpöge 与 Claude 于 2026 年 11 月 20 日释出 175,187 文件的 Lean 4 证明归档、以及 Luke Sernau 于 11 月 25 日发布精简版 `lsernau/grh-lean` 时，数学界最迫切的问题是：**这套机器通过但无人通读的形式化证明究竟用了什么数学论证？**

Michael Rubinstein 在独立使用 `lake comparator --paranoid` 对 `lsernau/grh-lean` 完成多内核核验的同时，迅速编写了两份开放 LaTeX 源码的数学导读草稿：
1. **长版详解 `zeta-paper_v2`（265 页，2026-11-22）**：将原证明在黎曼 $\zeta$ 函数（RH）上的核心推演翻译为人类解析数论语言，将主不等式 Main Inequality `(M)` 归约至 13 条明确编号的假设；
2. **短版精简大纲 `rh-outline` v1.5（45 页，2026-11-27）**：直接对照精简后的 `lsernau/grh-lean` 结构，在正文中完整给出 Steps 1–3 与 Steps 5–10 的散文证明，并对 Steps 4 与 Steps 11–14 给出清晰大纲。

## 3. 可复用定理与引理清单

- **`zeta-paper_v2`（265 页）核心归约链**：将针对黎曼 $\zeta(s)$ 的 RH 矛盾归约拆解为主不等式 `(M)` 与 13 条显式编号的中间算术/解析假设（注意：这 13 条假设在散文正文中**尚未逐条给出独立纸面证明**，仅提供结构定位与 Lean 对应关系）。
- **`rh-outline` v1.5（45 页）14 步路线图**：
  - **正文已写清证明的步骤**：Steps 1–3 与 Steps 5–10；
  - **正文仅给大纲、仍由 Lean 支撑的步骤**：Step 4 与 Steps 11–14。
- **独立复验日志**：滑铁卢主页同时记录了 2026-11-26 对 `lsernau/grh-lean` 执行 `lake comparator --paranoid` 并通过 6 个独立内核检验器的可复现核验过程，可直接作为下游工程信任链的审计文献。

## 4. 核心证明思路与形式化切入点

- **定位分工**：在阅读 2026 RH/GRH 文献族时，建议按「[`holtz-2026-rh-for-humans`](./holtz-2026-rh-for-humans.md)（6 页顶层思想）→ `rh-outline` v1.5（45 页精简证明 14 步结构）→ `zeta-paper_v2`（265 页细部展开）→ [`sernau-alpoge-2026-grh-lean`](./sernau-alpoge-2026-grh-lean.md)（Lean 4 内核真值源码）」的顺序由浅入深。
- **对本仓解析工具的启发**：其 Mellin 变换极点保留与大筛法/显式公式接口可与本仓 [`PlancherelMellinPrimeKit.lean`](../../../lean/GoldbachCircleToolkit/PlancherelMellinPrimeKit.lean) 及 [`DirichletLRightHalfPlaneKit.lean`](../../../lean/GoldbachCircleToolkit/DirichletLRightHalfPlaneKit.lean) 对照参考，但若需在 Lean 证明中直接调用 RH/GRH 结论，应直接引用上游 `New.Main` 而非重新形式化导读片段。

## 5. 已知勘误、边界局限与排雷警示

- **明确标注为 AI 辅助在研草稿**：Rubinstein 在项目页中明确声明文档借助了 AI 辅助翻译 Lean 证明并处于持续修订状态（`zeta-paper` 从 11-21 的 164 页 v1 一天内增至 265 页 v2；`rh-outline` 仍在 v1.5 迭代），因此归入 `HIGH_RISK_PREPRINT_OR_AI` 来源等级，**禁止将草稿中的未证假设或大纲步骤直接引用为独立同行评审纸面定理**。
- **仅覆盖 RH（$\zeta$ 函数）**：两份导读均聚焦于黎曼 $\zeta$ 函数特化；若研究涉及一般模 $N$ 的 Dirichlet $L$-函数（如哥德巴赫圆法主弧、扭曲素数和或 Li–Liu 谱方法中的 `LocalGRH(N)`），逻辑真值必须直接回溯至 [`sernau-alpoge-2026-grh-lean`](./sernau-alpoge-2026-grh-lean.md)。

## 纸笔核查记录

- **核查日期 / 审校者**：`2026-12-04` · Wave 2 Batch B 核查（滑铁卢大学开放 TeX/PDF 官方页面核对 + 与 `lsernau/grh-lean` 6 内核审计记录交叉对照）
- **核查发现**：
  - 核实全部 5 个官方开放访问链接（主页、`zeta-paper_v2.{pdf,tex}`、`rh-outline.{pdf,tex}`），零付费墙且提供原生 LaTeX 源码；
  - 严格区分草稿中「散文已证部分」（`rh-outline` Steps 1–3, 5–10）与「仅归约/大纲部分」（`zeta-paper_v2` 的 13 条编号假设及 `rh-outline` Steps 4, 11–14），确认其诚实声明逻辑闭环最终依托 `lsernau/grh-lean`；
  - 判定为 `VERIFIED_WITH_CAVEATS`（`unrefereed: true`，`provenance_tier: "HIGH_RISK_PREPRINT_OR_AI"`），开启每周版本监控。
- **8 项必检结论**：
  - `quantifiers_uniformity`: `CAVEAT` — 导读正文对 13 条假设及 Steps 4, 11–14 仅作大纲/归约，完整一致性量化须查 Lean 源码；
  - `log_and_boundary_terms`: `CAVEAT` — 细部技术估计尚未全部在散文草稿中逐行证毕；
  - `sign_and_parity`: `N/A` — RH 证明导读，非筛法奇偶估计；
  - `effectiveness_clarity`: `PASS` — 属定性 RH 阐释，未做虚构显式常数声称；
  - `circularity_hidden_assumptions`: `PASS` — 明确标清哪些步骤在正文已证、哪些依赖 Lean 归档，无隐瞒；
  - `scaling_edge_cases`: `CAVEAT` — 在研草稿仍在快速迭代中，须跟踪后续新版；
  - `citation_and_errata`: `CAVEAT` — 非同行评审个人主页草稿且含 AI 辅助整理；
  - `empirical_or_formal_check`: `PASS` — 作者本人同步完成了 `lsernau/grh-lean` 的 6 检查器 `lake comparator --paranoid` 独立机器核验。

## 7. L3 正文与源码获取指引

```bash
python scripts/lit_fetch.py --id rubinstein-2026-alpoge-grh-exposition --source-kind latex_src --out .cache/literature --download
```
- 项目主页与内核复验说明：`https://www.math.uwaterloo.ca/~mrubinst/alpoge_claude_grh/`
- 265 页 v2 源码 / PDF：`https://www.math.uwaterloo.ca/~mrubinst/alpoge_claude_grh/zeta-paper_v2.tex` · `zeta-paper_v2.pdf`
- 45 页大纲 v1.5 源码 / PDF：`https://www.math.uwaterloo.ca/~mrubinst/alpoge_claude_grh/rh-outline.tex` · `rh-outline.pdf`
