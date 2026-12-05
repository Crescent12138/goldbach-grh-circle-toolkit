# Does a Trivially True Predicate Invalidate a Kernel-Checked Proof? An Independent Build and Dependency Audit of the Alpoge Lean Archive for the Riemann Hypothesis (`schiller-2026-alpoge-lean-audit`)

## 1. 元信息与适用定位

- **规范 ID**：`schiller-2026-alpoge-lean-audit`
- **轨道 / 类型**：`frontier` / `preprint`（**未经同行评审的 2026-11-27 形式化验证审计预印本，31 页**）
- **作者与出处**：Eryk Schiller，[`arXiv:2611.37492v1`](https://arxiv.org/abs/2611.37492)（2026-11-27，31 页）
- **核查裁决**：`VERIFIED_WITH_CAVEATS`（独立复现了原始 175,187 文件 Alpöge Lean 归档的构建与公理审计，并准确厘清了「中间平凡谓词 vs 闭定理真值」的逻辑边界；但未评审且工程复用应转向精简版 [`sernau-alpoge-2026-grh-lean`](./sernau-alpoge-2026-grh-lean.md)）
- **核心假设**：无条件（`unconditional`——形式化构建与类型论可靠性审计）
- **关联本仓模块**：[`JUNK_VALUES.md`](../../JUNK_VALUES.md)、[`JunkValueKit.lean`](../../../lean/GoldbachCircleToolkit/JunkValueKit.lean)、[`audit_statements.py`](../../../scripts/audit_statements.py)、[`decentralized_verifier.py`](../../../scripts/decentralized_verifier.py)

## 2. 核心问题与一页导读

2026 年 11 月 20 日 Levent Alpöge 发布含 175,187 个文件的原始 RH Lean 归档后，社区（特别是 Nielsen）指出：该证明依赖路径上的某些中间几何谓词实际上退化为常量谓词 `True`（或带有平凡/退化见证对象），由此引发争论——**这样的「空壳/平凡中间谓词」是否会让整个内核验证通过的 RH 证明失效？**

Eryk Schiller 在 31 页独立审计报告 `arXiv:2611.37492` 中从工程复现与数理逻辑两方面给出明确回答：
1. **独立源码构建与公理复验**：在锁定工具链与 Mathlib 缓存下独立重建整个 175,187 文件归档，复现构建与公理审计命令，确认顶层定理 `RiemannHypothesis` 仅依赖标准 Mathlib 三公理 `[propext, Classical.choice, Quot.sound]`；
2. **信任边界的逻辑澄清**：只要最终顶层定理 `RiemannHypothesis` 的**陈述本身忠实表达数学命题**且不依赖任何自定义/未证公理，证明过程内部哪怕引入退化为 `True` 的中间辅助谓词（例如 AI 探索过程中遗留的死支、冗余包装或平凡中间接口），在可靠类型论内核下**绝不会破坏最终闭定理的逻辑真实性**——它仅说明该中间概念本身没有承载原以为的几何内容，因而损害人类可读性与中间引理的独立语义复用价值。

## 3. 可复用定理与引理清单

- **形式化验证信任边界准则（方法论原则）**：
  - **有效情形（中间谓词退化）**：若闭定理 `⊢ T`（无外部假前提）由可靠内核在标准公理下证毕，即使中间辅助定义 `P x := True` 退化，最终结论 `T` 仍为真（中间定义仅为证明草稿中的可消除弯路）；
  - **致命失效情形（陈述本身退化，对照本仓 [`JUNK_VALUES.md`](../../JUNK_VALUES.md)）**：若**顶层陈述** `T` 本身包含自定义错误定义、发散 `∑'` / 无 `MemLp` 守卫积分等 Mathlib 垃圾值（J1D/J3）或空真区间（V1/V2），导致前提 `H` 恒假或目标 `T` 恒真，则即使内核通过、公理洁净，证明也毫无数学意义！
- **可复现审计脚本与依赖图检查流程**：记录了针对超大规模 Lean 工程的完整构建、公理打印与传递依赖遍历方法，可与本仓 [`decentralized_verifier.py`](../../../scripts/decentralized_verifier.py) 的离线沙箱 + `loadExts := false` 纯内核回放协议对照参考。

## 4. 核心证明思路与形式化切入点

- **与本仓陈述卫生体系的精确互补**：
  - 本仓 [`audit_statements.py`](../../../scripts/audit_statements.py) 与 [`JunkValueKit.lean`](../../../lean/GoldbachCircleToolkit/JunkValueKit.lean) 负责把守「**顶层定理陈述忠实性**」（杜绝 `L-goldbach-li-liu-spectral-norm-region` 或 `Ratios` 族那样因前提垃圾值被空真反驳/证明）；
  - Schiller 本文负责把守「**证明内部冗杂/平凡中间定义不污染闭定理结论**」的逻辑判准，避免社区在面对 AI 辅助超长形式化证明时将「可读性缺陷」误判为「内核证明失效」。

## 5. 已知勘误、边界局限与排雷警示

- **审计版本时效性**：本文针对 2026-11-20 的 175,187 文件原始归档；2026-11-25 发布的精简版 [`sernau-alpoge-2026-grh-lean`](./sernau-alpoge-2026-grh-lean.md)（794 模块，6 独立检查器核验）在工程与可读性上已全面取代原始庞大归档。
- **防止误用本文结论替垃圾值陈述辩护**：本文论证仅适用于「无未证假前提的忠实闭定理」；对于**条件定理** `H → C`，如果前提 `H` 内部因垃圾值变成 `False`（或目标范围为空集），证明完全无效，必须按 [`JUNK_VALUES.md`](../../JUNK_VALUES.md) 标为编码故障而非有效数学证明。

## 纸笔核查记录

- **核查日期 / 审校者**：`2026-12-04` · Wave 2 Batch B 核查（`arXiv:2611.37492v1` 元数据核对 + 与本仓 `docs/JUNK_VALUES.md`、`docs/audits/2026-12-02-junk-value-audit.md` 及 `scripts/decentralized_verifier.py` 交叉审校）
- **逻辑核查要点**：
  - 核实逻辑推理（归约消除原理）：在直觉主义/经典高阶依赖类型论（CIC）中，若 `⊢ P` 且 `P ⊢ T`（其中 `T` 不含 `P` 且无额外公理），则令 `P := True` 仅等价于证明不曾真正使用 `P` 的非平凡信息，必然已通过另一条闭合路径独立证出 `T`；因此 `P := True` 逻辑上**不可能**推导出假命题 `T`（除非内核本身不健全）；
  - 反向边界核实：若换成 `H_bad → C`（条件命题）且 `H_bad` 因 `tsum_eq_zero_of_not_summable` / `integral_undef` 退化为 `False`，则 `False → C` 平凡成立却与数学无关——两者在逻辑结构上截然相反，不可混为一谈。
- **8 项必检结论**：
  - `quantifiers_uniformity`: `PASS` — 严格区分顶层陈述 `RiemannHypothesis` 与中间辅助谓词的作用域；
  - `log_and_boundary_terms`: `N/A` — 形式化工程与逻辑审计论文，不含解析不等式；
  - `sign_and_parity`: `N/A` — 非筛法/奇偶性文献；
  - `effectiveness_clarity`: `PASS` — 构建与公理审计命令清晰可复现；
  - `circularity_hidden_assumptions`: `PASS` — 独立确认标准三公理闭包与可靠内核信任边界；
  - `scaling_edge_cases`: `PASS` — 准确界定中间退化见证与顶层陈述失真的逻辑差异；
  - `citation_and_errata`: `CAVEAT` — 未经同行评审的 2026-11-27 预印本，审计对象已被 11-25 精简版 `lsernau/grh-lean` 在实用层面替代；
  - `empirical_or_formal_check`: `PASS` — 独立完成 175,187 文件归档构建与公理核验，并与本仓 `JUNK_VALUES.md` 准则一致对齐。

## 7. L3 正文与源码获取指引

```bash
python scripts/lit_fetch.py --id schiller-2026-alpoge-lean-audit --source-kind latex_src --out .cache/literature --download
```
- 官方源码 / PDF：`https://arxiv.org/e-print/2611.37492` · `https://arxiv.org/pdf/2611.37492.pdf`
