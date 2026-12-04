# 零推理确定性 PR 自动门禁与 JEV 查重规范 (`ci_pr_gate.py` & `pr-auto-gate.yml`)

本文档定义 `goldbach-proofs-resources/goldbach-grh-circle-toolkit` 的**零大模型推理（Zero-LLM Reasoning）自动化审核门禁**。核心目标是将常规数学分片与文档分片 PR 的安全、防注水、防重复与 Lean 4 纯内核验算**100% 下沉为确定性程序与经典特征辅助（JEV）**，使轻量级脚本或低参数弱模型仅需核对单一布尔/枚举字段即可完成确认合入，把高阶算力与核心维护者精力解放到社区扫库与数学知识整理上。

---

## 一、六道确定性门禁流水线（`evaluate`）

每次 PR 提交（或本地执行 `python scripts/ci_pr_gate.py evaluate`）按序运行以下 6 道纯确定性检查：

| 门禁编号 | 检查内容 | 拦截级别 |
| :--- | :--- | :--- |
| `G1_STATIC_SECURITY` | 在内存中直接加载**受信基线分支（`trusted-base`）**的 `.github/scripts/main_guard.py` 扫描候选树（零磁盘改写、严格 LF 换行）；拦截双向/零宽隐形字符（Trojan Source `CVE-2021-42574`）、符号链接与 Lean 元编程/宏覆盖（`elab`、`macro`、`syntax`、`run_elab`、`@[command_elab]`、`Qq`）。 | 任一命中直接 `BLOCKED_DETERMINISTIC_FAIL` |
| `G2_LANE_TRIAGE` | 基于双树 SHA-256 精确对比（完全规避 Git 中文路径八进制转义问题），将变更划分为四条确定性通道：`SAFE_DOC_SHARD`、`SAFE_MATH_SHARD`、`RESEARCH_HANDOFF`、`PRIVILEGED_INFRA`（含 `.github/`、`scripts/`、`skills/`、`tests/`、治理根文件及任何既有文件删除）。 | 非安全分片通道强制标记 `ESCALATE_TO_HUMAN_OWNER` |
| `G3_GOVERNANCE_AND_TESTS` | 调用受信基线的 `check_tool_catalog.py`、`check_links.py`、`verify.discover_ordered_modules`（拦截循环依赖）以及隔离环境下的全量 `python -m unittest`（自动重置 `GIT_CONFIG_COUNT=0`）。 | 任一失败直接 `BLOCKED_DETERMINISTIC_FAIL` |
| `G4_MATH_QUALITY_AND_DEDUP` | **JEV 非 LLM 经典数学质量与查重辅助**（毫秒级、零 Token）：<br>1. `audit_statements.py` 空洞定理硬拦截（`V1`、`V2`、`P1`、`J13`）及结构重言式拦截（`True` 结论、`False` 前提、前提原样复读结论、`X = X` 自反式）；<br>2. 拦截纯有限常数区间玩具模块（`TOY_ONLY_MODULE`）、缺少 `Examples` 调用见证或目录分片的新模块，以及跨 `GoldbachCircleToolkit` / `TwistedPrimeSumGRH` / `Examples` 的导出限定名冲突（`#162`；CI 侧跑静态限定名扫描以控制内存峰值，本地全量内核同环境合编可通过 `python verify.py --project <lean_dir> --coexistence-check` 显式开启）；<br>3. **$\alpha$-归一化 AST 精确判重**（重命名约束变量或混用 `(h : P)` 与 `P →` 均精确命中）+ **IDF 加权 Token 2/3-gram 余弦近重复预警**（`>= 0.80` 告警，新模块大比例高度雷同直接拦截）。 | 空洞/重言式/精确重复/跨模块重名/玩具模块直接拦截；高危退化值与近重复输出结构化告警 |
| `G5_LEAN_KERNEL_REPLAY` | 自动计算变更 `.lean` 模块的**最小增量拓扑闭包**（采用分片示例 `lean/Examples/<Kit>Demo.lean` 的新增模块仅需编译 2 个文件），执行 `lean --json`（对变更文件要求**零编译 warning**）、**纯内核 `Lean.importModules (trustLevel := 0) (loadExts := false)` + `Core.CoreM.toIO (Lean.collectAxioms)`**（彻底免疫 `#print axioms` 宏伪造），以及 `leanchecker -v` 独立 C++ 内核重放。 | 编译报错、产生 warning、含非标准公理或 `leanchecker` 失败均直接拦截 |
| `G6_MERGE_CLEAN` | 通过 `git merge-tree --write-tree` 预检与 `main` 的无冲突可合并性。 | 存在冲突直接 `BLOCKED_DETERMINISTIC_FAIL` |

---

## 二、弱模型 / 轻量级值守脚本「三行铁律」操作规程（Zero-Reasoning SOP）

任何值守脚本或弱模型读取 CI 产出的摘要卡片（`$GITHUB_STEP_SUMMARY` 或 `pr-gate-verdict.json`）时，**严禁自行阅读代码推演放行理由**，严格只看 `FINAL_DECISION` 与 `WEAK_MODEL_CAN_APPROVE_AND_MERGE`：

1. **`FINAL_DECISION == "READY_TO_CONFIRM_MERGE"` 且 `WEAK_MODEL_CAN_APPROVE_AND_MERGE == true`**：
   - 含义：仅触碰安全的数学分片或文档分片，且静态安全、单测、反注水、查重与纯内核 Lean 重放全部通过。
   - 动作：**允许直接点击 Approve 并 Merge**。
2. **`FINAL_DECISION == "ESCALATE_TO_HUMAN_OWNER"`（`WEAK_MODEL_CAN_APPROVE_AND_MERGE == false`）**：
   - 含义：全量检查已通过，但触碰了 `.github/`、`scripts/`、`skills/`、`CODEOWNERS` 或删除了既有文件。
   - 动作：**严禁自动合并**，转交人类组织 `Owner` 复核确认。
3. **`FINAL_DECISION == "BLOCKED_DETERMINISTIC_FAIL"`（或 `"PENDING_LEAN_KERNEL_CI"`）**：
   - 含义：确定性门禁未通过（或本地尚未挂载 Lean 环境、需等待云端 `pr-auto-gate` 跑完）。
   - 动作：**严禁批准**；若为 `BLOCKED_DETERMINISTIC_FAIL`，直接原样粘贴 `Blocking Deterministic Issues` 列表退回作者修复。

---

## 三、命令行用法

```bash
# 1. 本地对比受信基线目录与候选工作树（仅跑静态 + 单测 + JEV 查重）
python scripts/ci_pr_gate.py evaluate --base-root /path/to/main --pr-root /path/to/pr

# 2. 本地连同 Lean 4.36.0 纯内核公理审计 + leanchecker -v 一起跑完
python scripts/ci_pr_gate.py evaluate \
  --base-root /path/to/main \
  --pr-root /path/to/pr \
  --lean-project /path/to/goldbach-proofs/lean \
  --json-out pr-gate-verdict.json \
  --fail-on-blocked

# 3. 按 PR 编号直接拉取隔离工作树校验（内置 TOCTOU 提交漂移保护）
python scripts/ci_pr_gate.py evaluate --pr 161 --fail-on-blocked

# 4. 零 Token 扫描全仓待处理 PR 队列并计算无冲突连续合并批次
python scripts/ci_pr_gate.py queue
```
