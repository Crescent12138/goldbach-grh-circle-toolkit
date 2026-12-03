# 单文件分片投递规范（Zero-Conflict Drop-in Sharding）

为消除多分支并发提交 Lean 模块、脚本与文档时在共享文件尾部产生的合并冲突，工具库支持**完全向后兼容的单文件分片投递目录**。新增一个模块或工具时，贡献者可直接新增独立分片文件，**无需编辑任何共享总表文件**。

---

## 一、三类单文件分片目录

| 原共享文件（易产生并发冲突） | 零冲突分片投递路径（一工具一独立文件） | 自动发现与校验机制 |
| :--- | :--- | :--- |
| [`docs/tool_catalog.json`](../tool_catalog.json) | `docs/catalog.d/<CatalogId>.json` | `scripts/tool_catalog.py`、`scripts/check_tool_catalog.py`、`scripts/plan_fragments.py` 与 `scripts/to_delivery_fragment.py` 自动按文件名排序合并读取；强制校验文件名 `<CatalogId>.json` 与条目 `"id"` 完全一致且全局无重名。 |
| [`lean/Examples.lean`](../../lean/Examples.lean) | `lean/Examples/<ModuleName>Demo.lean` | `verify.py` 的 `discover_ordered_modules()` 在构建完全部 `GoldbachCircleToolkit.*` 模块后，自动发现并编译 `lean/Examples/*.lean`；`.github/scripts/main_guard.py` 对其实行与核心层一致的零 `sorry` / 零元编程静态守卫。 |
| [`ATTRIBUTION.md`](../../ATTRIBUTION.md) | `docs/attribution.d/<CatalogId>.md` | 独立记录该组件的原创性质、许可证、生成模型声明与上游文献致谢，并由 `scripts/check_links.py` 自动纳入相对链接检查。 |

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
