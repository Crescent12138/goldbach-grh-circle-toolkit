# 知识二次蒸馏、四层分类与上游高频引理挖掘工具 (`distill_knowledge.py`)

本工具面向 `goldbach-proofs-resources/goldbach-grh-circle-toolkit` 提供三项**纯确定性、零大模型推理**的知识治理与扫库能力：

1. **四层架构 × 六大领域分类引导（`L0–L3 × 6 Domains`）**：
   - 将仓库全部形式化模块划分为 `L0_HYGIENE_GUARD`（退化值与守卫）、`L1_GENERAL_MATHLIB`（**零哥猜耦合、全 Lean 4 社区通用的分析/谱论/凸优化/组合引理**）、`L2_NUMBER_THEORY_CIRCLE_SIEVE`（解析数论、圆法与筛法）与 `L3_CONDITIONAL_GRH_FRONTIER`（GRH 条件显式界）；
   - 严格遵循仓库单一事实源（SSOT，`CONTRIBUTING.md` §4.1）约定：定量指标、声明计数与 `0–100` 价值分仅写入机器可读索引 [`knowledge_distillation_index.json`](../knowledge_distillation_index.json)（仓库内提交的基线默认不传 `--upstream`，确保仅凭本仓即可确定性复现），而人类与 Agent 导航页 [`TOOLKIT_TAXONOMY_AND_DISTILLATION.md`](../TOOLKIT_TAXONOMY_AND_DISTILLATION.md) 保持无硬编码计数的选型引导表，彻底避免并发 PR 数字漂移。

2. **内部探索记录二次蒸馏与信噪比分级**：
   - 自动扫描 `docs/attempts/*.md` 与 `research_handoff/reports/*.md` 及其配套子目录中的 `.lean` / `.py` 复现文件；
   - 按四项客观证据打分（配套静态无 `sorry` 归约源码 `0–35`〔注：离线扫描仅判定不含 `sorry`/`admit` 占位符，`lean_kernel_verified=false`，复用前仍须在本地编译核验〕、定量常数赤字/壁垒测算 `0–30`、与任务编号及工具模块的明确关联 `0–20`、结构化结论紧密度与 `sorry` 惩罚 `0–15`），划分为 `GOLD`、`SILVER`、`BRONZE` 与 `NEEDS_FORMAL_ANCHOR`（低信噪比记录，建议优先重写或补充无 `sorry` 归约/定量边界），提炼为单行可检索障碍卡。

3. **上游 `goldbach-proofs` 高频重复纯 Mathlib 引理挖掘（`mine-upstream`）**：
   - **保密与防剧透设计（`ATTRIBUTION.md` §4）**：默认**仅扫描非切题主干模块**（自动跳过 `Conjectures/Cuts/*`），输出摘要自动记录 `upstream_commit`、`toolkit_commit` 及完整阈值参数，且默认隐藏文件路径行号与原始题面片段；仅在维护者对本地已验收上游快照做离线排查时可显式传入 `--include-cuts` / `--include-signatures`。
   - **项模式证明与 `let` 绑定精确截断**：内置 `extract_decl_statement` 深度扫描器，严格在下一顶层命令前截断，精确区分类型内部的 `let x := v; ...` / `let x := v in ...` 绑定与声明自身的项模式证明 `:= term` 或策略证明 `:= by ...`，确保两种证明风格的等价引理在 `ci_pr_gate.alpha_canonical_type` 下稳定聚入同一簇。
   - **去重统计口径**：输出同时给出 `reproved_in_distinct_files`（跨不同 `.lean` 文件去重计数，每个文件至多计 `1` 次）与 `total_occurrences`（总匹配声明数）。

---

## 内部同目录模块依赖说明

`scripts/distill_knowledge.py` 直接组合复用本仓 `scripts/` 下四个标准库模块（重构下列模块公开函数签名时请同步跑 `tests/test_distill_knowledge.py`）：

| 依赖模块 | 调用接口 | 用途 |
| :--- | :--- | :--- |
| `scripts/audit_statements.py` | `strip_comments`, `scan_statement`, `HIGH` | 剥离注释与过滤空洞/高危退化值命题 |
| `scripts/ci_pr_gate.py` | `alpha_canonical_type`, `detect_structural_tautology` | 约束变量 $\alpha$-归一化类型签名与结构重言式过滤 |
| `scripts/lemma_index.py` | `blank_comments`, `used_names`, `bounded_ranges`, `git_commit` | 行号对齐去注释、局部定义引用检测、有界玩具区间过滤与 Git 提交读取 |
| `scripts/snapshot_rankings.py` | `compute_snapshot`, `_load_catalog_entries` | 模块入度、无界定理占比与基础排名计算 |

---

## 常用命令

```bash
# 1. 生成可复现的本仓四层分类导览与二次蒸馏索引（不依赖外部上游目录）
python scripts/distill_knowledge.py distill \
  --root . \
  --json-out docs/knowledge_distillation_index.json \
  --md-out docs/TOOLKIT_TAXONOMY_AND_DISTILLATION.md

# 2. 离线挖掘上游非切题模块跨 >= 4 个不同文件重复手证的纯 Mathlib 引理簇
python scripts/distill_knowledge.py mine-upstream \
  --root . \
  --upstream /path/to/goldbach-proofs \
  --min-files 4 \
  --top 25
```
