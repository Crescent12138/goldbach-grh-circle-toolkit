# 官方化正规维护、三级分拣与防注入治理路线图（Roadmap v1.1）

本文档定义工具库正规化协作与防投毒治理路线，围绕**零容忍反提示词注入安全底线、大小模型三级分拣审核、并发 PR 零冲突解耦、以及不可变冷备与 15 分钟无损回滚**四大支柱建设。

---

## 一、仓库迁移、命名空间契约与分层权限

1. **零断链迁移原则**：迁移至官方组织时使用 GitHub 原生 `Transfer repository` 保留旧地址 HTTP/Git 301 重定向；迁移后通过 `python scripts/check_links.py` 校验仓内相对链接零断链。
2. **Lean 包名稳定契约**：顶层命名空间保持 `GoldbachCircleToolkit.*`（通用纯 Mathlib 基础库）与 `TwistedPrimeSumGRH.*` 稳定不变，保障下游交付片段与讨论代码兼容。
3. **分层权限（L1–L4）**：外部贡献者走 Fork PR（L1）；协作者与核心维护者负责分拣与日常审核（L2/L3）；`.github/`、`verify.py`、`AGENTS.md`、`SECURITY.md` 等门禁治理层由 Gate Owner（L4）终审把关。

---

## 二、三级问题分拣机制（大小模型 + CI/CD + 人工协同）

按改动面自动将 PR 分拣为三级，避免所有事务都堆积给大模型或单一维护者：

| 分拣等级 | 覆盖范围 | 准入策略与协作分工 |
| :--- | :--- | :--- |
| **Tier-L（文档与 Skill 整理）** | `docs/*.md` 研究笔记、索引、`skills/*/SKILL.md` 文案 | **小模型可独立快审**：强制通过反注入/反隐形字符/链接检查后，对非关键排版从宽快速放行。 |
| **Tier-M（标准纯 Mathlib 模块与工具）** | `lean/GoldbachCircleToolkit/*.lean`、独立离线 `scripts/*.py`、`research_handoff/` | **强制走确定性 CI/CD + 真内核门禁**：Stage-A 离线门禁 + `audit_statements.py` 垃圾值排查 + Stage-B Lean `4.36.0` 编译、`Lean.collectAxioms` 全量常量核验与 `leanchecker -v` 重放。 |
| **Tier-H（门禁基建与复杂功能）** | `.github/`、`verify.py`、安全脚本、联网逻辑、跨模块架构需求 | **统一走人工终审**：机器完成反注入与回归测试预检后，升级由核心架构师 / Owner 人工审核。 |

详细执行提示词与回执模板见 [`AI_CODE_AUDIT_PROMPT.md`](./AI_CODE_AUDIT_PROMPT.md)。

---

## 三、并发 PR 零冲突架构演进（Zero-Conflict SSOT）

针对高并发 Lean 模块投稿引发的共享文件尾部冲突，分步消除手工同步热点：

1. **取消文档硬编码总计数（已落地）**：禁止在 `README.md`、`ATTRIBUTION.md`、`docs/` 手写模块数、声明数、示例数，统一以源码树与 `docs/tool_catalog.json` 为单一事实源。
2. **无锁 Git 基线签名核验（本分支落地）**：`scripts/check_api_signatures.py --base-ref origin/main` 直接在内存中读取 Git 基线校核公开定理签名只增不改，**不向仓库提交静态 `.lock.json` 大文件**，新增模块零锁冲突。
3. **`verify.py` 自动全量枚举公理（配合 `#146`）**：编译后由 Lean 元程序自动枚举模块全部常量调用 `Lean.collectAxioms`，移除 `verify.py` 中手工维护的 `AUDIT_DECLS` 列表。
4. **下一阶段模块化分片（P1 规划）**：将共享 `lean/Examples.lean` 与 `docs/tool_catalog.json` 支持 `lean/Examples/<Kit>Demo.lean` 与 `docs/catalog.d/<Kit>.json` 单文件投递（自动聚合校验），使新增一个纯 Mathlib 模块做到 **100% 独立文件新增、并发合入零冲突**。

---

## 四、防提示词注入、防投毒与 15 分钟无损回滚 SOP

### 1. 五道硬安全防线（零容忍）
- **防直接/间接提示词注入与外带病毒**：`main_guard.py` 全仓拦截隐形双向控制符与 Unicode Tag 字符（`U+E0000..U+E007F`）、HTML 隐藏注释指令、伪造控制标签、覆盖系统规则暗语、Base64 可执行 Data URI，以及 `skills/` 内的远程追踪图片外带。
- **防暗改定理签名 / 塞入永假前提**：`scripts/check_api_signatures.py` 校核公开声明归一化类型签名及外围 `section`/`namespace` 的 `variable (...)` 假设哈希；未经 `[BREAKING-API]` 审批严禁篡改或删除既有定理。
- **防 Mathlib 垃圾值假命题**：结合 `JunkValueKit` 与 `scripts/audit_statements.py` 拦截发散级数 `=0`、无 `MemLp`/`Integrable` 守卫的 $L^2$ 积分 `=0`、除零与自然数截断减法等全函数未定义域陷阱。
- **防未结算剧透污染**：`main_guard.py` 拦截 `lean/` 下的 `Task*`/`Cut*`/`Refute*` 题面文件与代码级 `Conjectures.*` 引用。
- **防门禁自修改**：`.github/` 与核心检查脚本受 `CODEOWNERS` 与分支规则集保护，禁止推送者自审自合。

### 2. 离线冷备与 15 分钟应急回滚（零 `force-push`）
- **确定性 Bundle 冷备**：里程碑复验后运行 `python scripts/create_backup_bundle.py --out <external_backup_dir>` 生成含全部分支/标签的 `.bundle` 与 `SHA-256` 清单（支持 `--verify-manifest` 校验）。
- **应急回滚四步法**：暂停合入 → 对照最近已核验基线定位受影响提交 → 提交正向 `git revert -m 1 <merge_sha>` PR 并补回归单测 → 发布受影响 Commit 区间勘误说明。
