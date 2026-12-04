# 单文件分片投递规范（Zero-Conflict Drop-in Sharding）

为消除多分支并发提交 Lean 模块、脚本与文档时在共享文件尾部产生的合并冲突，工具库支持**完全向后兼容的单文件分片投递目录**。新增一个模块或工具时，贡献者可直接新增独立分片文件，**无需编辑任何共享总表文件**。

---

## 一、四类单文件分片目录

| 原共享文件（易产生并发冲突，新 PR 勿追加） | 零冲突分片投递路径（一组件一独立文件） | 自动发现与校验机制 |
| :--- | :--- | :--- |
| [`docs/tool_catalog.json`](../tool_catalog.json) | `docs/catalog.d/<CatalogId>.json` | `scripts/tool_catalog.py`、`scripts/check_tool_catalog.py`、`scripts/plan_fragments.py` 与 `scripts/to_delivery_fragment.py` 自动按文件名排序合并读取；强制校验文件名 `<CatalogId>.json` 与条目 `"id"` 完全一致且全局无重名。 |
| [`lean/Examples.lean`](../../lean/Examples.lean) | `lean/Examples/<ModuleName>Demo.lean` | `verify.py` 的 `discover_ordered_modules()` 在构建完全部 `GoldbachCircleToolkit.*` 模块后，自动发现并编译 `lean/Examples/*.lean`；`.github/scripts/main_guard.py` 与 `scripts/audit_statements.py` 对其实行与核心层一致的守卫与陈述审计。 |
| [`ATTRIBUTION.md`](../../ATTRIBUTION.md) | `docs/attribution.d/<CatalogId>.md` | 独立记录该组件的原创性质、许可证、生成模型声明与上游文献致谢，并由 `scripts/check_links.py` 自动纳入相对链接检查。 |
| [`docs/attempts/README.md`](../attempts/README.md) | `docs/attempts/index.d/YYYY-MM-DD-<slug>.md` | 研究尝试记录与负结果改用独立索引卡片（见 [`docs/attempts/index.d/README.md`](../attempts/index.d/README.md)），不再向共享总表尾部追加行；由 `scripts/check_links.py` 自动校验相对链接。 |

### 冻结的共享热点文件与命名空间防冲突约定

- **禁止在新模块 / 新工具 / 新尝试 PR 中追加以下共享总表**：`lean/Examples.lean`、`docs/tool_catalog.json`、`ATTRIBUTION.md`、`README.md`、`docs/attempts/README.md`、`docs/tooling/COMMUNITY_TOOLS_CATALOG.md`、`docs/tooling/TOOLKIT_GUIDE.md`（仅允许在专门的文档纠错或总览整理 PR 中修改）。
- **扩充已有旧模块的例外规则**（当被扩充模块的历史条目仍在 `docs/tool_catalog.json` 且原示例在 `lean/Examples.lean`）：
  - 新增示例依然必须放入独立分片 `lean/Examples/<ModuleName>Demo.lean`（**禁止改动 `lean/Examples.lean`**）；
  - 新增归属说明放入 `docs/attribution.d/<CatalogId>.md`（注明原模块创建者及本次新增部分）；
  - 目录更新二选一：**就地更新** `docs/tool_catalog.json` 中该既有条目的 `symbols`/`references`/`summary`，或在同一 PR 内将该单条条目迁移至 `docs/catalog.d/<CatalogId>.json`（禁止两端保留重复 `"id"`）。
- **共享内部 Python 辅助脚本登记规则**：`scripts/check_tool_catalog.py` 对 `scripts/*.py` 执行反向完备性检查且 `schema_version: 1` 固定支持 `lean` / `cli` / `experiment` / `document` 四类 `kind`。新增无独立 CLI 入口的共享辅助模块（如 `scripts/lean_project.py`）时，请同样新增 `docs/catalog.d/<id>.json`，使用 `"kind": "cli"` 与占位 `"argv": ["python", "scripts/<name>.py", "--help"]`，并在 `"summary"` 中标明为共享辅助模块。
- **防止 Lean 语义冲突**：新模块如包含短通用名（如 `omega3`、`phase`、`ramanujanSum`、`eChar`），请封装在模块专属子命名空间（如 `namespace GoldbachCircleToolkit.MyNewKit`）下，或直接复用/桥接主干已有定义，避免与根命名空间 `GoldbachCircleToolkit` 中的其他模块发生联合导入冲突。

---

## 二、零冲突新增纯 Mathlib 模块的标准文件清单

配合 `verify.py` 自动声明公理枚举后，新增一个纯 Mathlib 模块 `MyNewKit` 仅需在 PR 中**纯新增以下 4 个互不共享的文件**（修改已有文件数为 `0`）：

1. `lean/GoldbachCircleToolkit/MyNewKit.lean` — 模块本体（纯 `Mathlib`，严格 LF）；
2. `lean/Examples/MyNewKitDemo.lean` — 独立端到端调用示例（`import GoldbachCircleToolkit.MyNewKit`）；
3. `docs/catalog.d/MyNewKit.json` — 单个 JSON 对象（字段契约与 `docs/tool_catalog.json` 内单条记录完全一致）：
   ```json
   {
     "id": "MyNewKit",
     "kind": "lean",
     "stage": "sieve-linnik",
     "summary": "一句话说明模块功能",
     "path": "lean/GoldbachCircleToolkit/MyNewKit.lean",
     "symbols": ["main_theorem_name"],
     "references": ["docs/attribution.d/MyNewKit.md"],
     "import": "GoldbachCircleToolkit.MyNewKit",
     "imports": ["Mathlib"]
   }
   ```
4. `docs/attribution.d/MyNewKit.md` — 归属、许可证与模型/工具声明卡片。

---

## 三、本地自检命令

提交前在仓库根目录运行以下命令，确认全部退出码为 `0`：

```bash
python .github/scripts/main_guard.py
python scripts/check_tool_catalog.py
python scripts/tool_catalog.py --id MyNewKit
python scripts/plan_fragments.py --module MyNewKit
python scripts/check_links.py
python -m unittest discover -s tests
```
