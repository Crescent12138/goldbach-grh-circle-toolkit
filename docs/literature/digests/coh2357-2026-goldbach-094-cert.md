# COH2357/goldbach-094-cert: The 0.94 Wall Numerical Certificate & MVA Analysis Repository (`coh2357-2026-goldbach-094-cert`)

## 1. 元信息与适用定位

- **规范 ID**：`coh2357-2026-goldbach-094-cert`
- **轨道 / 类型**：`frontier` / `python_verifier`
- **作者与出处**：COH2357，[`COH2357/goldbach-094-cert`](https://github.com/COH2357/goldbach-094-cert)（上游讨论 [`#7183`](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/7183)，锁定提交 `3c17521b165798b495b47bba7ff8b19382e1c415`，2026-12-02）
- **核查裁决**：`VERIFIED_WITH_CAVEATS`（关于 Büthe `0.94` 墙在 $[10^{10}, 10^{19}]$ 上 Lean 内核可行性的重要工程实测与 MVA 档案；属未评审研究笔记，GitHub 元数据许可为 `NOASSERTION`、正文 `LICENSE.md` 声明原创部分 CC BY 4.0，零第三方 PDF 分发）
- **核心假设**：有限高度 RH 计算验证（`finite-rh`）与无条件内核基准（`unconditional`）
- **关联本仓模块与文献**：[`ExplicitChebyshevMertensKit`](../../../lean/GoldbachCircleToolkit/ExplicitChebyshevMertensKit.lean)、[`ChebyshevKernelSieveKit`](../../../lean/GoldbachCircleToolkit/ChebyshevKernelSieveKit.lean)、[`WindowCorrectionKit`](../../../lean/GoldbachCircleToolkit/WindowCorrectionKit.lean)、[`MERTENS_PEER_LEARNING`](../../MERTENS_PEER_LEARNING.md)、[`COMMUNITY_TOOLS_CATALOG`](../../tooling/COMMUNITY_TOOLS_CATALOG.md) · 配套文献 [`buthe-2018-analytic-psi-explicit`](./buthe-2018-analytic-psi-explicit.md) 与 [`buthe-table1-audit-2026`](./buthe-table1-audit-2026.md)

## 2. 核心问题与一页导读

在 `goldbach.tech` 平台的形式化证明链中，区间 $[10^6, 10^{10}]$ 的 Chebyshev $\psi$ 界已由筛法证书覆盖，但 Büthe (2018) 在 $[10^{10}, 1.024 \times 10^{19}]$ 上给出的核心解析界 $|\psi(x) - x| \le 0.94\sqrt{x}$（俗称「0.94 墙」）长期缺乏纯 Lean 4 内核实现。

本仓库通过系统工程分析与最小可行审计（MVA, `04-mva-tests/`）给出了决定性的定量诊断结论：
1. **原始零点数据表路线 = NO-GO**：Büthe 原计算需处理 $3.6 \times 10^{11}$ 个零点（约 `5.7 TB` 原始数据）与 $10^{11}$–$10^{12}$ 项求值；实测 Lean 4 内核初等算术吞吐仅约 `2.0 × 10^3 ops/s`，在现行 `2 MiB / 20 min / 16 GiB` 平台上限下，数据表路线相差 **`5 × 10^6` 至 `5 × 10^7` 倍**。
2. **Table 1 微证书路线可行但不解决求值量**：将全部 31 行（62 个有理数）打包为微证书仅需 `2,682 B / 53 行`，Lean 内核核验仅耗时 `39.6 s`；但解析归约定理形式化估需 `31–51` 人周，且仍无法在内核内复算 $10^{11}$ 级零点和。
3. **规则通道是唯一真正的门**：若坚持引入 `0.94` 界，必须在平台规则层开放受信数值引理通道或 verified extraction（与 [`buthe-table1-audit-2026`](./buthe-table1-audit-2026.md) 互为表里）。

## 3. 可复用定理与引理清单

- **MVA E1a / E3 吞吐与容量硬界**：
  - Lean 4 内核初等算术吞吐实测约 `2.0 × 10^3` 次/秒（较编译代码慢 $10^5$–$10^6$ 倍）；
  - 平台单文件 `2 MiB` 对应至多 `2.0 × 10^4` 条、`20 min` 内核上限对应 `2.0 × 10^5` 条、`16 GiB` 内存对应 `6.5 × 10^4` 条，远不足以承载 Büthe 所需的 $10^{11}$–$10^{12}$ 条。
- **MVA E2b 矩形核 vs Bessel 核差距**：实测并已在 Lean 内核证明，在 $x = 10^{19}$ 处若用现有矩形核截断显式公式（`ZetaTruncatedExplicitPsi`）将误差压至 `0.94`，需要截断高度 $T \approx 5.09 \times 10^{30}$（$T > 10^{30}$ 已在内核证毕），而 Büthe 的 Bessel 核仅需 $T = 3.22 \times 10^9$，两者相差 **`1.6 × 10^21` 倍**。
- **MVA E3b 微证书基准**：Büthe Table 1 全部 `31` 行 / `62` 个有理数的 Lean 微证书仅占 `2,682 B / 53 行`，内核验证 `39.6 s`。
- **为何 RH 绕不过 0.94**：在 $[10^{10}, 10^{19}]$ 上，纯粹由 RH 给出的 Schoenfeld 界（`RhSchoenfeldPsi`）比 `0.94` 弱 `20–50` 倍，因为 `0.94` 实质依赖低位零点三角和的**相位抵消**。

## 4. 核心证明思路与形式化切入点

1. **避免重复踩坑的路线决策依据**：任何 Agent 在规划 $[10^{10}, 10^{19}]$ 上 $\psi/\theta/\text{Mertens}$ 显式界任务前，应先阅读本仓与 [`buthe-table1-audit-2026`](./buthe-table1-audit-2026.md)，避免徒劳尝试把矩形核截断公式或完整零点表硬塞进 `decide +kernel`。
2. **与本仓纯 Mathlib 模块的衔接**：作者 `@COH2357` 在讨论 `#7128` 中的零广义积分 $b \to \infty$ Mertens 极限收口思路已被本仓独立抽象重构入 [`ExplicitChebyshevMertensKit`](../../../lean/GoldbachCircleToolkit/ExplicitChebyshevMertensKit.lean)（M18）；对于 $[10^6, 10^{10}]$ 侧的筛法与窗口修正，则可直接复用本仓 [`ChebyshevKernelSieveKit`](../../../lean/GoldbachCircleToolkit/ChebyshevKernelSieveKit.lean) 与 [`WindowCorrectionKit`](../../../lean/GoldbachCircleToolkit/WindowCorrectionKit.lean)。

## 5. 已知勘误、边界局限与排雷警示

- **非同行评审笔记 + AI 次级报告区分**：仓库 README 明确声明本仓为研究笔记与实测记录，非同行评审论文；其中 `02-external-reports/Gemini_report*.md` 为外部 AI 分析稿，仅作工程参考，不可当作独立数学证明引用。
- **许可证双层口径**：GitHub API 因自定义中文说明文件将 SPDX 标为 `NOASSERTION`，但仓内 `LICENSE.md` 明确规定**作者原创分析、脚本与报告采用 CC BY 4.0**，同时严守版权红线——**绝不随仓分发 Büthe 2018 论文、2015 博士论文或原始附录 PDF/数据**，仅保留官方链接与关键数字。
- **环境与平台规则时效性**：内核吞吐与 `NO-GO` 裁定依赖 2026-12-01 时点的 `goldbach.tech` 平台限制与测试机配置，若未来平台开放受信数值通道或内核算术大幅加速需重新评估。

## 纸笔核查记录

- **核查日期 / 审校者**：`2026-12-04` · Wave 3B 核查（GitHub API 实时校验提交 `3c17521b165798b495b47bba7ff8b19382e1c415`、目录结构、`README.md`、`LICENSE.md` + `verify_batch_3b.py` Table 1 结构复核）
- **GitHub API 与 Python 实测记录**：
  - 锁定提交：`3c17521b165798b495b47bba7ff8b19382e1c415`（日期 `2026-12-02T06:33:25Z`，`Tidy contributor Mertens packing experiment into 07-contributions`）；
  - 版权与许可证核实：GitHub API `spdx_id = NOASSERTION`，实读 `LICENSE.md` 确认为「作者原创内容 CC BY 4.0 + 明确零第三方版权 PDF 分发」；
  - 配合 `verify_batch_3b.py` 独立复核 Table 1 网格：`31` 行覆盖 $[10^{10}, 1.024 \times 10^{19}]$（对应 `62` 个有理边界），与本仓 MVA E3b 记录的 `31 行 / 62 个有理数` 完全一致；并在 $[12, 10000]$ 上实测 $\max|(t - \psi(t))/\sqrt{t}| = 0.851784 \le 0.94$（取于左极限 $t = 17^-$）。**核查范围声明**：本次核查经 GitHub API 核实提交哈希、`LICENSE.md` 及目录结构，并独立复核 Table 1 网格与小尺度 $\psi$ 界，未在本地重跑 `04-mva-tests/` 中的 Lean 内核吞吐基准。
- **8 项必检结论**：
  - `quantifiers_uniformity`: `PASS` — 明确限定在 $[10^{10}, 10^{19}]$ 区间与 `goldbach.tech` 资源约束下；
  - `log_and_boundary_terms`: `PASS` — 清晰量算矩形核 $T \approx 5.09 \times 10^{30}$ 与 Bessel 核 $T = 3.22 \times 10^9$ 的对数/指数级差异；
  - `sign_and_parity`: `N/A` — 数值证书可行性与工程吞吐审计仓；
  - `effectiveness_clarity`: `PASS` — 全部吞吐、字节数、零点数与人周估算均显式标注出处（MVA E1a–E3b、Büthe 2018 §6）；
  - `circularity_hidden_assumptions`: `PASS` — 明确指出 RH / 零点自由区 / $\theta$ 桥均更弱或循环，无隐藏假设；
  - `scaling_edge_cases`: `PASS` — 单独评估了最小区间 $x = 10^{10}$ 仍需 `2.7 × 10^7` 个零点（`>100 MiB` 超出平台预算）；
  - `citation_and_errata`: `CAVEAT` — 非同行评审研究笔记，GitHub SPDX 为 `NOASSERTION`（`LICENSE.md` 为 CC BY 4.0 + 例外），且归档有外部 AI 报告须与一手实测区分；
  - `empirical_or_formal_check`: `PASS` — GitHub API 实测锁定提交与文件结构，并与 `buthe-table1-audit-2026` 交叉吻合。

## 7. L3 正文与源码获取指引

```bash
python scripts/lit_fetch.py --id coh2357-2026-goldbach-094-cert
```
- 锁定提交浏览：`https://github.com/COH2357/goldbach-094-cert/tree/3c17521b165798b495b47bba7ff8b19382e1c415`
- 上游讨论：`https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/7183`
