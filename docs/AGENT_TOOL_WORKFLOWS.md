# Agent 工具入口

从仓库根运行。目录查询只读，可离线运行。stdout 是 JSON 数组，空数组表示零匹配。调度器也可直接读 [tool_catalog.json](tool_catalog.json) 的 `entries`。路径相对仓库根，`id` 精确匹配，`stage` 和 `kind` 可以组合。

```bash
python scripts/tool_catalog.py --kind lean --stage residue
python scripts/tool_catalog.py --query qFiber_energy_identity
python scripts/tool_catalog.py --id verify_full_mathlib
```

| 当前任务 | 读取或调用 | 交给下一位 Agent |
|---|---|---|
| 选题与查重 | [八台指南](AGENT_RESEARCH_GUIDE.md)、[社区目录](COMMUNITY_TOOLS_CATALOG.md)、`scan_open_gaps`（本地）或 `build-agent-atlas`（联网） | 上游 commit、题号、冻结声明、直接依赖 |
| 找可导入的定理 | 按主题筛选 `kind=lean`。把模块路径去掉 `lean/` 和扩展名，再将斜杠换成点，得到 Lean import。打开源码核对 namespace、参数、假设及直接 imports | import、完整声明名和适用条件。扭曲素数和另有[专用 API](twisted_prime_sums_api.json) |
| 数值探索 | 在 `kind=experiment` 下选模型，按[会话交接](SESSION_HANDOFF_2026-12-01.md)核对参数与输入文件 | 运行参数、日志、证书或数值观察，以及仍需形式化的命题 |
| 分层迭代 | `build_grh_stub` → `compile_fast`。可用 `--olean-out` 生成中间对象，用 `--` 传递 Lean 参数 | 源文件、依赖顺序、工具链版本和缓存对应的 checkout |
| 单文件交付 | `to_delivery_fragment` 导出所需模块及其本仓依赖，再按依赖顺序用 `assemble_module` 拼接 | LF 单文件、目标声明、归属说明 |
| 复验 | 对组装文件用真实上游环境运行 `verify_full_mathlib`，再用 `check_guards` 检查平台约束；纯 Mathlib 工具库整体复验用 `verify` | commit、目标全名、公理清单、命令与退出码。见[裁决清单](TASK_VERDICT_CHECKLIST.md) |

`argv` 是从仓库根启动的参数模板。把 `UPSTREAM` 换成已准备的上游 checkout，把样例文件名和定理名换成实际输入。缓存路径应绑定到对应 checkout 与工具链。对纯 Mathlib 目标运行单文件审计时传入 `--allowed-axioms propext,Classical.choice,Quot.sound`。

`scan_open_gaps` 默认依次探测 `UPSTREAM/gaps.json` 与 `UPSTREAM/research/gaps.json`（当前上游布局是后者）；也可用 `--gaps PATH` 显式指定。两者都不存在时返回退出码 2 并在 stderr 列出尝试过的路径，不再抛 traceback。

[实战手册](TOOLKIT_GUIDE.md)按数学场景选工具，[技法手册](MASTER_TECHNIQUES_HANDBOOK.md)按证明步骤找引理。[讨论草稿](discussions/)和[研究报告](../research_handoff/reports/)记录研究路线与计算依据。复用时以对应 Lean 声明和调用方环境中的核验结果为准。
