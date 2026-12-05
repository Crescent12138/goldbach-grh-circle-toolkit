# Visio-Vanitas/lean-prune-tools: Compiled .olean Dead-Module Pruner & SQLite Import-Graph Tools (`visio-vanitas-2026-lean-prune-tools`)

## 1. 元信息与适用定位

- **规范 ID**：`visio-vanitas-2026-lean-prune-tools`
- **轨道 / 类型**：`frontier` / `lean4_toolkit`
- **作者与出处**：Visio-Vanitas，[`Visio-Vanitas/lean-prune-tools`](https://github.com/Visio-Vanitas/lean-prune-tools)（Apache-2.0，锁定提交 `a694df355bd35c3fe4c03363df04bc904a71d767`，2026-11-25）
- **核查裁决**：`VERIFIED_WITH_CAVEATS`（Apache-2.0 许可与本仓完全兼容，零第三方依赖 Python 3.9+ 架构并宣称附带 `Init`-only 零 `sorry` Lean 4 正确性证明；属未评审工程工具仓，本次核查仅经 GitHub API 与 README 核实提交、许可与目录结构，未在本地编译 `Soundness.lean` 或运行 `unittest`）
- **核心假设**：无条件（`unconditional`）
- **关联本仓模块**：[`prune_decls`](../../../scripts/prune_decls.py)、[`inline_imports`](../../../scripts/inline_imports.py)、[`minify_lean`](../../../scripts/minify_lean.py)、[`COMMUNITY_TOOLS_CATALOG`](../../tooling/COMMUNITY_TOOLS_CATALOG.md)

## 2. 核心问题与一页导读

大型多智能体协作 Lean 4 形式化仓库（动辄数万个 `.lean` 模块与海量社区 PR）在长期迭代后极易积累死模块、冗余传递导入、悬挂 `open` 命名空间与孤儿分支。单靠正则文本搜索删模块极易误删因 `open`/`export`/`scoped` 或宏展开间接引用的依赖。

`lean-prune-tools` 以**零第三方 Python 依赖（仅用 Python 3.9+ 标准库）**提供两套高可靠工程包：
1. **`olean-prune/`**：直接解析编译产物 `.olean` / `.olean.private` 的声明级常量依赖图，计算覆盖硬依赖边、`text-ref`、`open`/`export`（含 `NS (a b)`、`hiding`、`renaming`）、`scoped` 声明与零常量模块的依赖闭不动点，并配有书面推导文档（`DERIVATION_AND_REVIEW.md`）与**纯核心 `Init`-only、零 `sorry` 的 Lean 4 机器验证正确性证明（`olean-prune/Soundness.lean`）**。
2. **`import-index/`**：通过 `git cat-file --batch` 将数万份 `src/**/*.lean`（约 61k 文件在数秒内导入、增量 `sync < 0.5s`）流式写入 SQLite，提供毫秒级反向依赖锥（`rev`）、环检测（`cycle`）、不动点孤儿剥离（`peel --check-symbols`）与 PR 分支差异审计（`audit-diff`）。

## 3. 可复用定理与引理清单

- **`olean-prune/Soundness.lean`（核心 Lean `Init`-only，零 `sorry`）**：形式化证明在声明常量图与传递 `public import` 拼接规则下，不动点闭包裁剪保留全部可达依赖且不引入悬挂项目导入。
- **常量图剪枝流水线（`olean-prune/`）**：`Dump.lean` / `extract.py` / `load.py` / `reach.py`（按模块哈希增量提取） → `closeD.py`（依赖闭不动点） → `del_dead2.py`（安全拼接传递 `public import` 并过滤上游已删模块） → `apply_relax.py`（安全裁剪死 `open` 符号） → `split.py` / `pipeline.py`（依赖闭切分与基于标准库 Clopper–Pearson 抽检的 `quickcheck.py`）。
- **毫秒级导入图索引器（`import-index/`）**：SQLite 图查询 + `big_pr_hunter.py` 结构清理扫描器 + `strip_planner.py` 重构规划器。

## 4. 核心证明思路与形式化切入点

1. **与本仓交付脚本的互补分工**：
   - 本仓 [`scripts/prune_decls.py`](../../../scripts/prune_decls.py)、[`scripts/inline_imports.py`](../../../scripts/inline_imports.py) 与 [`scripts/minify_lean.py`](../../../scripts/minify_lean.py) 聚焦于**单文件/单任务交付片段**的声明瘦身、单文件内联与体积压榨（满足上游 `local_check_proof` 与单文件上限）；
   - `lean-prune-tools` 则聚焦于**全仓数万模块规模**的 `.olean` 死模块批量清理、传递导入拼接与分支级导入图审计，两者一微观一宏观、精准互补。
2. **形式化工程范式借鉴**：其「Python 标准库工程实现 + `Init`-only 零 `sorry` 抽象正确性模型 + `unittest` 全覆盖」模式非常适合指导本仓后续形式化构建/剪枝脚本的高可信演进。

## 5. 已知勘误、边界局限与排雷警示

- **Lean 版本二进制格式敏感性**：`olean-prune` 依赖 `.olean` / `.olean.private` 导出器与 Lean 4 语法特性（如 `public import`、`scoped`），当上游或本仓跨越 Lean 4 大版本时，必须先执行 `python3 -m unittest discover` 并重新验证 `Dump.lean` 与 `Soundness.lean`。
- **仅作外部工具调用**：遵循本仓 `CONTRIBUTING.md` §7，绝不将第三方仓库脚本或 Lean 文件镜像提交入本仓，按需在独立工作目录检出锁定提交 `a694df355bd35c3fe4c03363df04bc904a71d767` 使用。

## 纸笔核查记录

- **核查日期 / 审校者**：`2026-12-04` · Wave 3B 核查（GitHub API 实时校验锁定提交 `a694df355bd35c3fe4c03363df04bc904a71d767`、Apache-2.0 许可与双包结构文档）
- **GitHub API 实测核查记录**：
  - 锁定提交：`a694df355bd35c3fe4c03363df04bc904a71d767`（日期 `2026-11-25T10:41:19Z`，`fix: check remote ancestor direction in import-index and filter out-of-tree lakefile roots`）；
  - 许可证核实：SPDX `Apache-2.0`（完全兼容本仓 Apache-2.0 / MIT 开源边界）；
  - 包结构与文档核实：确认包含 `olean-prune/`（含 `DERIVATION_AND_REVIEW.md`、`Soundness.lean`、`closeD.py`、`del_dead2.py`、`apply_relax.py`、`quickcheck.py`）与 `import-index/`（README 报告 SQLite 流式索引约 61k 文件秒级入库、`<0.5s` 增量同步），两者均配 `unittest` 测试目录。**核查范围声明**：本次核查仅经 GitHub API 核实提交哈希、许可证与目录/README 内容，未在本地克隆编译 `Soundness.lean` 或运行 `python3 -m unittest discover`。
- **8 项必检结论**：
  - `quantifiers_uniformity`: `PASS` — 仓库文档与 `Soundness.lean` 设计目标针对图剪枝不变式做全称建模；
  - `log_and_boundary_terms`: `N/A` — 静态分析与图剪枝工程工具，不涉及解析数论渐近项；
  - `sign_and_parity`: `N/A` — 工程工具仓；
  - `effectiveness_clarity`: `PASS` — 零外部依赖 Python 3.9+ 标准库，结构清晰透明；
  - `circularity_hidden_assumptions`: `PASS` — 正确性模型声明仅依赖核心 `Init`（使用前仍须本地编译核验 `#print axioms`）；
  - `scaling_edge_cases`: `PASS` — 文档显式处理 `open`/`export` 重命名与隐藏、`scoped` 声明、零常量模块、环依赖及上游已删模块；
  - `citation_and_errata`: `CAVEAT` — 非同行评审工程工具仓（虽具明确 `Apache-2.0` 许可证且提交记录已修复 `import-index` 远端祖先方向与树外 `lakefile` 根路径边界 bug）；
  - `empirical_or_formal_check`: `CAVEAT` — GitHub API 实测锁定提交、Apache-2.0 许可与双包目录结构一致，但尚未在本仓环境本地执行 `Soundness.lean` 编译与 `unittest` 套件。

## 7. L3 正文与源码获取指引

```bash
python scripts/lit_fetch.py --id visio-vanitas-2026-lean-prune-tools
```
- 锁定提交浏览：`https://github.com/Visio-Vanitas/lean-prune-tools/tree/a694df355bd35c3fe4c03363df04bc904a71d767`
