# 精华文献与前沿数学工具库操作手册（Agent & Maintainer Guide）

本手册说明如何在 `goldbach-grh-circle-toolkit` 中使用与维护 [`docs/literature/`](../literature/README.md) 知识库。全部核心脚本仅依赖 **Python 3.10+ 标准库**，离线只读（除显式传入 `--download` 的 `lit_fetch.py` 外零联网）。

---

## 1. 下游证明 Agent 标准三阶检索流程

| 阶段 | 命令 | 目的与 Token 纪律 |
| :--- | :--- | :--- |
| **L1 索引筛选** | `python scripts/lit_index.py --domain parity-barrier --brief` | 以每条 ~40 token 扫描全部已核查文献，快速定位候选 `canonical_id`；默认自动屏蔽 `rejected.d/` 与未核查队列 |
| **L2 摘要精读** | `python scripts/lit_index.py --id chen-1973-large-even-integer --show-digest` | 读取精确数学陈述、假设前提、常数有效性、勘误警示与 `## 纸笔核查记录`，确认是否真正需要该文献 |
| **L3 按需获取** | `python scripts/lit_fetch.py --id helfgott-2013-ternary-goldbach --out .cache/literature --download` | 仅在确需核对完整证明细节时拉取原生 LaTeX / 开放 PDF 到 `.cache/literature/`（已忽略提交），并校验 SHA-256 |

常用组合查询：
```bash
# 按本仓障碍 ID 反查相关文献
python scripts/lit_index.py --barrier B06-marked-unmarked-cancellation --brief

# 按本仓 Lean 模块反查上游理论与显式常数表
python scripts/lit_index.py --module ExplicitChebyshevMertensKit --brief

# 排查某篇外部预印本是否已被本仓纸笔核查拒收排雷
python scripts/lit_index.py --include-rejected --query "0712.2381" --brief

# 实时统计总库规模（SSOT，禁止在文档手写硬编码总数）
python scripts/lit_index.py --stats
```

---

## 2. 维护者多会话增量扩库 SOP（10–20 篇/批次）

1. **查状态与过期项**：
   ```bash
   python scripts/lit_index.py --stats
   python scripts/lit_index.py --stale-days 14 --brief
   ```
2. **搜索前防重（Query Ledger）**：
   ```bash
   python scripts/lit_dedup.py --check-query --source arxiv --query "ti:Goldbach AND cat:math.NT" --date-from 2026-11-01 --date-to 2026-12-04
   ```
3. **入库前跨三池去重（`index.d` + `rejected.d` + `crawl_queue.d`）**：
   ```bash
   python scripts/lit_dedup.py --candidates work/raw.json --out-new work/new.json --out-matches work/matches.json
   ```
   - `VERSION_UPDATE_CANDIDATE`（检测到更高数字版号，如 `arXiv v2 -> v3` 或更新 Zenodo 记录号）：更新原 `<canonical_id>.json` 的 `lifecycle.versions[]` 与 `latest_version`，切勿新建重复条目；
   - `VERSION_REVIEW_NEEDED`（存在离线无法排序的版本差异，如不同 Git commit SHA 或预印本与期刊版名差异）：人工确认新旧方向后再决定是否更新，避免误回退；
   - `EXACT_IDENTIFIER_DUPLICATE`（含同版/更旧版如 `v1 <= v2`，或命中 `rejected` 池）：直接跳过，避免重复审核或版本回退；
   - `FUZZY_HIGH_DUPLICATE` / `FUZZY_REVIEW_NEEDED`：人工核对中俄英法德音译与预印本转期刊合并。
4. **图片扫描版 PDF 处理**：
   - 先核查是否存在 arXiv TeX、ar5iv、EuDML/Numdam 干净版；
   - 确需 OCR 时在仓外离线工作台使用 MinerU / olmOCR / 多模态 VLM 分级识别，对关键常数表做双引擎 Diff；
   - 凡进入 `digests/*.md` 的核心定理与常数必须完成**原图裁剪对照 + Python 数值抽验**。
5. **强制 8 项纸笔核查与分级落盘**：
   - 依据 [`docs/literature/SCHEMA.md`](../literature/SCHEMA.md) 逐项核对量词一致性、对数边界项、符号与奇偶屏障、有效性、循环论证、量纲缩放、引用保真与勘误、数值/代码抽验；
   - 通过者落盘 `docs/literature/index.d/<id>.json` + `docs/literature/digests/<id>.md`；
   - 未通过者落盘 `docs/literature/rejected.d/<id>.json`；
   - 更新本次 `docs/literature/state/query_ledger.d/<batch>.json` 与对应平台 `docs/literature/state/watermarks.d/<source>.json`。
6. **提交前全量离线验收（仅触碰 `docs/literature/`，直通 `SAFE_DOC_SHARD`）**：
   ```bash
   python .github/scripts/main_guard.py
   python scripts/check_tool_catalog.py
   python scripts/check_literature.py
   python scripts/check_links.py
   python -m unittest discover -s tests
   ```

---

## 3. 非营利与开源许可说明

本工具库坚持**绝对非营利公益学术研究**原则；原创检索/校验脚本、索引结构、独立数学摘要与纸笔核查单采用 **MIT 协议**（与本仓 Apache-2.0 协议单向兼容），严禁将受版权保护的 PDF、扫描书籍全文或第三方源码镜像提交到仓库中。完整归属见 [`docs/attribution.d/LiteratureKnowledgeBase.md`](../attribution.d/LiteratureKnowledgeBase.md)。
