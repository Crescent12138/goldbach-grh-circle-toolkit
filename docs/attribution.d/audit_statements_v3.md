# Attribution Shard: `audit_statements_v3`

- **组件路径**：[`scripts/audit_statements.py`](../../scripts/audit_statements.py) 的规则 V3（`scan_analytic_support`）、[`docs/JUNK_VALUES.md`](../JUNK_VALUES.md) 的 "Analytic weights with compact support (V3)" 一节与规则表、[`tests/test_audit_statements.py`](../../tests/test_audit_statements.py) 的 `AnalyticCompactSupportTests`
- **性质与许可**：`@JasperHuwww` 独立原创的标准库 Python 实现，Apache-2.0 许可；在本仓已合入的 `audit_statements.py`（#110）之上增加一条规则，复用其陈述解析。
- **思路来源**：陷阱本身记录在 goldbach-frontier 失败路线台账的 [F-LEAN-001](https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier/blob/b9a1090c996159da138958e0939535a836e49d63/ledger/LEDGER-FAILED-ROUTES.md#f-lean-001)（钉住提交 `b9a1090c996159da138958e0939535a836e49d63`，Apache-2.0，NOTICE 署名 "goldbach-frontier, Copyright 2026 the authors"；台账未经审稿）：当前 Mathlib 中 `ContDiff ℝ ⊤` 表示实解析，紧支实解析函数只能为零。本仓只借用这一事实，规则的匹配方式与代码为新写。
- **数学依据**：Mathlib 的 `ContDiff (n : WithTop ℕ∞)`、记号 `ω = (⊤ : WithTop ℕ∞)` 与 `∞ = ((⊤ : ℕ∞) : WithTop ℕ∞)`（`Mathlib/Analysis/Calculus/ContDiff/FTaylorSeries.lean`），以及 `ContDiff.analyticOnNhd`、`contDiff_omega_iff_analyticOnNhd`（`Mathlib/Analysis/Calculus/ContDiff/Defs.lean`）；解析函数的唯一性定理与 Liouville 定理是标准结果。
- **模型与工具声明**：代码、测试与文档由 Claude Opus 5.5（Claude Code）在 `@JasperHuwww` 指导下生成；误报测量在本仓主线 85a2164 与 goldbach-proofs b86361a08 上完成，6 条命中逐条人工核对。
