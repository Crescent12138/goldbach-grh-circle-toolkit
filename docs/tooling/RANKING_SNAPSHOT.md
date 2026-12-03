# 工具库模块周期性引用与效用分级快照规范（`scripts/snapshot_rankings.py`）

本文档说明周期性客观引用快照工具 [`scripts/snapshot_rankings.py`](../../scripts/snapshot_rankings.py) 的核验口径、评分轴与防注水/防误判机制。

## 1. 调用方式

```bash
# 结合上游 goldbach-proofs 检出执行完整声明签名比对，输出 Markdown 排行榜
python scripts/snapshot_rankings.py --upstream ../goldbach-proofs --format markdown

# 指定前沿路线储备模块豁免归档标记，并保存 JSON 快照供下一周期两轮比对
python scripts/snapshot_rankings.py --upstream ../goldbach-proofs \
  --exempt-frontier PositiveSpectralExcessKit \
  --out-json rankings.json --out-md rankings.md
```

## 2. 四维评分模型与防虚高/防注水设计

1. **上游实战核实复用（`0–50` 分，零裸词重名误报）**
   - 早期按裸标识符分词扫描时，容易将通用辅助引理或 Mathlib 同名引理（如 `mul_conj`、`conj_conj`、`phase_add`、`norm_phase`）误计为工具库引用。
   - 现复用 `scripts/lemma_index.py` 的 `scan_module` 解析器，仅统计三类**可核实复用**：
     - `direct_imports`：显式 `import GoldbachCircleToolkit.<Mod>` / `TwistedPrimeSumGRH.<Mod>` 或带完整工具库命名空间前缀的调用；
     - `statement_copies`：上游 `Conjectures.*` 模块中包含与工具库模块**同名且归一化定理陈述完全一致**的主定理（登记于 `tool_catalog.json` `symbols`），或命中该模块至少 $\max(2, \lceil 0.25 N \rceil)$ 条独有公开定理陈述；
     - `copy_importers`：在 `Conjectures.*` 中显式 `import` 上述已核实拷贝模块的下游模块。
2. **仓内依赖入度（`0–20` 分）**
   - 统计 `lean/GoldbachCircleToolkit/*` 与 `lean/TwistedPrimeSumGRH/*` 内部 `import` 有向无环图的被依赖次数。
3. **非注水定理多样性（`0–20` 分）**
   - 仅统计公开定理中**互不重复且非有界常数区间（经 `lemma_index.bounded_ranges` 过滤）的归一化类型签名个数**及可复用局部定义个数；**完全不按源码行数、策略长度或重复别名定理数加分**。
4. **陈述与目录规范度（`0–10` 分）**
   - 检查严格 `LF` 换行、离线目录登记、`Examples` 调用示例覆盖，并直接调用 `scripts/audit_statements.py` 的 `statements_in_file` + `scan_statement` 对全部公开定理执行 `HIGH` / `MEDIUM` 垃圾值与空真区间审计（`JunkValueKit` 因专门陈述垃圾值约定而豁免）。

## 3. 五级分层与前沿路线储备豁免

- **等级划分**：`S`（多处上游核实复用或高复用核心底座）、`A`（已有上游核实复用或仓内多模块依赖）、`B`（陈述审计零高危且定理多样性完整）、`C`（基础可用模块）、`D`（连续两期零上游复用且零仓内被依赖、多样性偏低的归档候选）。
- **前沿路线豁免（`frontier_exempt`）**：为新开辟数学路线预先沉淀的基础设施尚未产生上游引用属正常现象。可在目录条目中设置 `"frontier_exempt": true` 或在命令行传入 `--exempt-frontier <MODULE_ID ...>`，脚本将其标注为 `前沿储备豁免` 而非归档候选。
