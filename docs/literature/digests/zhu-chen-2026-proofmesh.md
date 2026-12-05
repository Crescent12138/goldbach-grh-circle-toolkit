# zhu-chen/ProofMesh: Microservice-style Logical Agent Cluster for Collaborative Lean 4 Theorem Proving (`zhu-chen-2026-proofmesh`)

## 1. 元信息与适用定位

- **规范 ID**：`zhu-chen-2026-proofmesh`
- **轨道 / 类型**：`frontier` / `lean4_toolkit`（多 Agent 协作证明编排与验证基础设施）
- **作者与出处**：`zhu-chen`，[`zhu-chen/ProofMesh`](https://github.com/zhu-chen/ProofMesh)（MIT 许可，`v2.12.0`，锁定提交 `21045d8799387f4d1877716b165783d6d5c18c1d`，2026-12-04）
- **核查裁决**：`VERIFIED_WITH_CAVEATS`（MIT 许可完全兼容，纯 Python 3.11+ 标准库零运行时依赖架构与 SQLite WAL 闭合子引理 DAG 状态机设计严谨；属活跃工程基础设施，本次仅经 GitHub API 核查源码结构与文档，未在本地部署运行服务或执行 `pytest`）
- **核心假设**：无条件（`unconditional`，工具本身不引入数学公理，强制通过 Lean 内核与 `#print axioms` 审计）
- **关联本仓模块**：[`ProofMesh`](../../tooling/TOOLKIT_GUIDE.md)、[`COMMUNITY_TOOLS_CATALOG`](../../tooling/COMMUNITY_TOOLS_CATALOG.md)、[`AGENT_TOOL_WORKFLOWS`](../../tooling/AGENT_TOOL_WORKFLOWS.md)、[`DECENTRALIZED_VERIFICATION_SPEC`](../../tooling/DECENTRALIZED_VERIFICATION_SPEC.md)、[`assemble_module`](../../../scripts/assemble_module.py)、[`check_guards`](../../../scripts/check_guards.py)

## 2. 核心问题与一页导读

面向大型 Lean 4 形式化项目（尤其是 [`CGandGameEngineLearner/goldbach-proofs`](https://github.com/CGandGameEngineLearner/goldbach-proofs) 等多参与者、分时接力推进的长链证明），传统单机脚本难以解决「异步交接上下文丢失、多智能体重复踩坑、半成品草稿污染主干与公理越权」等工程痛点。

`ProofMesh` 以**零外部运行时依赖（纯 Python 3.11+ 标准库）**构建了一套轻量级微服务式逻辑 Agent 集群：
- **闭合子引理 DAG 黑板（SQLite WAL + `BEGIN IMMEDIATE`）**：每条任务维护递归可拆分的闭合子命题树，节点认领实行滚动租约（初始 600s 活动窗口 + 1500s 常规租期）、幂等 `submission_id` 断线重放保护与失败负缓存（`negative_cache`）；
- **按角色分权的 MCP 工具契约**：支持 HTTP 与 stdio 双通道接入 51 种 AI 编程客户端，Prover/Planner/Admin 分层隔离，允许先提交带已检骨架（`skeleton.py`）的拆解方案再由下一班接力证毕叶节点；
- **独立沙箱验证与命名空间单文件拼装**：在事务锁外调用 Docker/bwrap L1 沙箱验证单节点与 `#print axioms` 公理审计，待叶节点全部 `VERIFIED` 后自动拼装为单一可交付 Lean 文件并触发 L2 容器全文件预检；
- **原生 Goldbach 题库适配**：内置 `proofmesh/goldbach*.py`、`proofmesh-goldbach-sync`、`proofmesh-import-gap` 及 PR `#64` 新增的 `goldbach-kproof-advanced-verifier` 模块。

## 3. 可复用能力与核心组件清单

| 组件 / 入口 | 源码位置 | 核心工程能力 |
| :--- | :--- | :--- |
| **SQLite WAL 黑板与租约状态机** | `proofmesh/db.py`, `service.py`, `admission.py` | 闭合子引理 DAG 持久化、`OPEN -> LEASED -> VERIFIED/DECOMPOSED -> MERGED` 状态机、幂等回执与失败负缓存 |
| **MCP 契约与骨架拆解器** | `proofmesh/rpc.py`, `mcp_stdio.py`, `skeleton.py` | HTTP/stdio 统一 MCP 参数契约、孔识别与胶水生成、51 种客户端配置生成器（`clients.py`，令牌不落盘） |
| **沙箱验证池与公理守卫** | `proofmesh/guard.py`, `certificates.py`, `export_signatures.lean` | 拦截 `sorry`/占位符/越权公理、分布式验证池、可选 `--metacognition` 监控层 |
| **Goldbach 专项桥接** | `proofmesh/goldbach*.py` | 题库同步（`goldbach_sync.py`）、网关/主机协同（`goldbach_gateway.py`, `goldbach_host.py`）与高级 kproof 验证提交通道 |

## 4. 核心工程思路与本仓互补定位

1. **与本仓单机脚本套件的分工互补**：
   - 本仓 [`scripts/assemble_module.py`](../../../scripts/assemble_module.py)、[`scripts/check_guards.py`](../../../scripts/check_guards.py)、[`scripts/to_delivery_fragment.py`](../../../scripts/to_delivery_fragment.py) 与 [`DECENTRALIZED_VERIFICATION_SPEC.md`](../../tooling/DECENTRALIZED_VERIFICATION_SPEC.md) 聚焦单仓库/单机高可信离线拼装、剪枝与公理守卫；
   - `ProofMesh` 补齐了**多用户/多 Agent 跨会话异步接力、MCP 远程调度、实时看板与失败负缓存**层，且在本仓 [`docs/tooling/TOOLKIT_GUIDE.md`](../../tooling/TOOLKIT_GUIDE.md) 场景 F 及 [`docs/catalog.d/ProofMesh.json`](../../catalog.d/ProofMesh.json) 中已有官方集成说明。

## 5. 已知勘误、边界局限与排雷警示

- **高频活跃迭代**：仓库在 `2026-12-04` 当日仍在合并主干 PR（PR `#64`），线上协同前务必锁定特定 commit SHA 或发布版本（如 `v2.12.0`），并运行仓库自带 `pytest` 与 `proofmesh doctor && proofmesh smoke-test`。
- **安全与沙箱边界**：多人公开部署时务必开启 L1 Docker/bwrap 沙箱隔离及配额/鉴权控制（参见 `docs/OPERATIONS_AND_DEPLOYMENT.md` 与 `tests/test_v28_p0_security_2_4.py`、`test_v29_p0_security_1_3_5.py`、`test_v210_sandbox_guard.py`），切勿以 `--verifier-backend mock` 误当真实 Lean 内核证明。
- **版权与零镜像原则**：MIT 开源工具；遵循本仓 `CONTRIBUTING.md`，仅保留外部索引与集成说明，不拷贝代码入仓。

## 纸笔核查记录

- **核查日期 / 审校者**：`2026-12-04` · Wave 4B 工程工具核查（GitHub API 实时检验 `zhu-chen/ProofMesh@21045d879938`）
- **GitHub API 实测核查记录**：
  - 锁定提交：`21045d8799387f4d1877716b165783d6d5c18c1d`（`2026-12-04T12:09:36Z`，`Merge pull request #64 from zhu-chen/feat/goldbach-kproof-advanced-verifier`）；
  - 许可证与包元数据核实：`pyproject.toml` 与 GitHub API 均确认 `MIT` 许可、版本 `2.12.0`、`requires-python = ">=3.11"`、`dependencies = []`（纯标准库，开发依赖仅 `pytest>=8.0`）；
  - 代码规模核实：94 个 `.py` 文件、2 个 `.lean` 文件（`proofmesh/export_signatures.lean` 与基准测试 `LONG-B/contract.lean`）、50 个测试文件（覆盖 MCP/合并器、沙箱守卫、安全 P0、多 Planner 调度、Goldbach 同步与真实回放等）。
  - **核查范围声明**：本次核查仅经 GitHub API 核实了锁定提交 SHA、MIT 许可证、`pyproject.toml`、`README.md`、`docs/ARCHITECTURE.md` 与仓库文件/测试清单，**未在本地克隆部署 ProofMesh 服务端、Docker/bwrap 沙箱或运行 `pytest` 套件**。
- **8 项必检结论**：
  - `quantifiers_uniformity`: `N/A` — 协作调度与验证工程工具，不涉及数学命题量词；
  - `log_and_boundary_terms`: `N/A` — 工程工具仓；
  - `sign_and_parity`: `N/A` — 工程工具仓；
  - `effectiveness_clarity`: `PASS` — 纯 Python 3.11+ 标准库零运行时依赖，状态机与事务协议文档清晰；
  - `circularity_hidden_assumptions`: `PASS` — 最终证明必须经真实 Lean 内核编译与 `#print axioms` 公理审计（须防误用 `mock` 演示后端）；
  - `scaling_edge_cases`: `PASS` — 架构显式处理并发认领锁竞争、租约超时回收、断线幂等重放、编译期续租与配额限流；
  - `citation_and_errata`: `CAVEAT` — 非同行评审工程仓且高频演进，使用须锁定 commit SHA；
  - `empirical_or_formal_check`: `CAVEAT` — GitHub API 核实了提交、MIT 许可、依赖清单与 50 份测试模块存在，但未在本机部署集群或实际执行 `pytest`。

## 7. L3 正文与源码获取指引

- 锁定提交浏览：`https://github.com/zhu-chen/ProofMesh/tree/21045d8799387f4d1877716b165783d6d5c18c1d`
- 本仓接入指南：[`docs/tooling/TOOLKIT_GUIDE.md`](../../tooling/TOOLKIT_GUIDE.md) · [`docs/tooling/COMMUNITY_TOOLS_CATALOG.md`](../../tooling/COMMUNITY_TOOLS_CATALOG.md)
