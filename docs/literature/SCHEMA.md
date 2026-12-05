# 精华文献与前沿数学工具库 Schema 与纸笔核查规范

本规范定义 `docs/literature/` 下全部机器可读分片与人工/Agent 核查单的字段契约，由 [`scripts/check_literature.py`](../../scripts/check_literature.py) 离线强制校验。

---

## 1. 零冲突分片目录布局

| 路径 | 职责 | 通道分类（`ci_pr_gate.py`） |
| :--- | :--- | :--- |
| `docs/literature/index.d/<canonical_id>.json` | **L1 轻量索引分片**（一文献一文件，供 Agent 快速检索，仅含已通过纸笔核查的条目） | `SAFE_DOC_SHARD` |
| `docs/literature/digests/<canonical_id>.md` | **L2 结构化精华摘要 + 纸笔核查单**（与 `index.d/` 严格 1:1 对应） | `SAFE_DOC_SHARD` |
| `docs/literature/rejected.d/<canonical_id>.json` | **隔离排雷台账**（未通过纸笔核查的错误/伪证/撤稿文献，防重复搜集与误用） | `SAFE_DOC_SHARD` |
| `docs/literature/state/watermarks.d/<source-or-batch>.json` | 各数据源基线配置（`<source>.json`）及按轮次追加的零冲突水位线分片（`<batch>.json`，含 `sources` 映射，`lit_index.py` 按最新 UTC 时间戳胜出合并） | `SAFE_DOC_SHARD` |
| `docs/literature/state/query_ledger.d/<batch>.json` | 历史已执行检索式账本（防多会话重复搜索同一检索空间） | `SAFE_DOC_SHARD` |
| `docs/literature/state/crawl_queue.d/<batch>.json` | 候选待审核队列（未核查，对下游证明 Agent 默认不可见） | `SAFE_DOC_SHARD` |
| `docs/literature/checks/verify_batch_*.py` | 对应各轮次 L2 摘要中 `## 纸笔核查记录` 的独立可复跑纯标准库 Python 数值/代数验算脚本 | 独立可复跑检查脚本 |

**规范 ID 命名规则（`<canonical_id>`）**：
- 仅允许小写 ASCII 字母、数字与连字符：`^[a-z0-9][a-z0-9-]{2,80}$`；
- 推荐格式：`<first-author-surname>-<year>-<short-slug>`（例如 `chen-1973-large-even-integer`、`lichtman-2026-binary-chowla`、`kontorovich-tao-2024-pnt-plus`）；
- 文件名 `<canonical_id>.json` 必须与 JSON 内部 `"id"` 字段完全一致。

---

## 2. L1 索引分片契约（`docs/literature/index.d/<id>.json`）

必填顶层字段：

- `schema_version`: 整数 `1`
- `id`: 字符串，与文件名 stem 严格一致
- `track`: `"classic"` 或 `"frontier"`（见 [`TAXONOMY.json`](./TAXONOMY.json)）
- `resource_type`: 见 `TAXONOMY.json#resource_types`
- `title`: 非空字符串（可附 `title_alt`: 字符串数组，记录中文/俄文/曾用标题）
- `authors`: 非空字符串数组
- `year`: 整数（`1742 <= year <= 2100`）
- `language`: BCP-47 短码（如 `"en"`, `"zh"`, `"ru"`, `"fr"`, `"de"`）
- `venue`: 出版刊物、预印本平台或开源仓库名称
- `identifiers`: 对象（所有出现的非空键在全库 `index.d/` + `rejected.d/` 范围内必须唯一）：
  - `doi`（小写且无 `https://doi.org/` 前缀）
  - `arxiv_base`（剥离 `vN` 后缀，如 `"2611.28392"` 或 `"math/0401001"`）
  - `zbl`、`mr`、`openalex`、`s2`、`eudml`、`numdam`
  - `zenodo_concept_doi`（Zenodo 条目优先填 Concept DOI 以跨版本归并）、`zenodo_record_id`
  - `aixiv_id`、`hal_id`、`isbn`、`github_repo`（规范化为 `"owner/repo"`）
- `taxonomy`: 对象
  - `domains`: 非空数组，元素必须属于 `TAXONOMY.json#domains`
  - `methods`: 非空数组，元素必须属于 `TAXONOMY.json#methods`
  - `hypotheses`: 非空数组，元素必须属于 `TAXONOMY.json#hypotheses`
  - `constants_effective`: 布尔值或 `null`（明确标注常数是否有效；纯理论/工具仓可为 `null`）
  - `related_barriers`: 字符串数组，元素必须是 [`docs/route_barriers_2026.json`](../route_barriers_2026.json) 中真实存在的障碍/靶点 ID
  - `related_toolkit_modules`: 字符串数组，元素必须是本仓 `docs/tool_catalog.json` / `docs/catalog.d/` 中真实存在的条目 ID
- `one_line_takeaway`: 一句话中文或双语精炼结论（`lit_index.py --brief` 展示用）
- `key_results`: 非空字符串数组，概括核心定理/显式界/工具能力
- `digest_path`: 仓库相对路径，固定为 `"docs/literature/digests/<id>.md"`，且文件必须存在
- `audit`: 强制纸笔核查对象
  - `status`: 仅允许 `"VERIFIED_SOUND"`、`"VERIFIED_WITH_CAVEATS"`、`"PARTIAL_TOOL_ONLY"`、`"SUPERSEDED"`（严禁出现 `"QUARANTINED_ERRONEOUS"` 或 `"PENDING_AUDIT"`）
  - `provenance_tier`: 属于 `TAXONOMY.json#provenance_tiers`
  - `unrefereed`: 布尔值（未经过同行评审的预印本/个人笔记必须为 `true`）
  - `audited_at`: `YYYY-MM-DD`
  - `auditor`: 字符串（明确写清人工与模型/Harness 角色）
  - `summary`: 非空字符串，概括纸笔核查核心发现
  - `caveats`: 字符串数组（当 `status` 为 `VERIFIED_WITH_CAVEATS` 或 `PARTIAL_TOOL_ONLY` 时必须非空）
  - `checklist`: 对象，必须完整包含 8 项必检键，取值为 `"PASS"` / `"CAVEAT"` / `"FAIL"` / `"N/A"`
- `acquisition`: L3 正文/源码获取对象
  - `access`: 属于 `TAXONOMY.json#access_levels`
  - `text_provenance`: 属于 `TAXONOMY.json#text_provenance_values`
  - `preferred_source`: 字符串（匹配 `sources` 中某条 `kind` 或 `"bibliographic_only"`）
  - `sources`: 数组，每项含 `kind`（`latex_src` / `oa_pdf` / `eudml_pdf` / `zenodo_pdf` / `aixiv_record` / `github_repo` / `ocr_mirror_md` / `publisher_doi`）、`url`、可选 `sha256`、`pinned_commit`、`notes`
  - `copyright_note`: 非空字符串，明示版权与不违规镜像原则
- `lifecycle`: 版本与更新追踪对象
  - `latest_version`: 字符串（如 `"arXiv:2610.20242v2"`、`"1973-published"`、`"commit:471f10c8"`）
  - `versions`: 数组，记录版本演进（合并 arXiv `v1→v2`、预印本→期刊、Zenodo 新版，不新建重复条目）
  - `superseded_by`: 字符串数组（可为空；若 `audit.status == "SUPERSEDED"` 则必须非空）
  - `last_checked_at`: `YYYY-MM-DD`
  - `watch_for_updates`: 布尔值（Track B 活跃预印本与 GitHub 仓设为 `true`）
  - `update_cadence`: 可选 `"weekly"` / `"monthly"` / `"static"`
- `crawl_state`: 引文滚雪球防重对象
  - `refs_expanded`: 布尔值
  - `cited_by_watermark`: `YYYY-MM-DD` 或 `null`

---

## 3. L2 精华摘要与纸笔核查单契约（`docs/literature/digests/<id>.md`）

每份 L2 文档必须使用严格 LF 行尾，且必须包含以下标准二级标题（其中 `## 纸笔核查记录` 为 `check_literature.py` 强制门禁项）：

```markdown
# <标题> (`<canonical_id>`)

## 1. 元信息与适用定位
## 2. 核心问题与一页导读
## 3. 可复用定理与引理清单
## 4. 核心证明思路与形式化切入点
## 5. 已知勘误、边界局限与排雷警示
## 纸笔核查记录
## 7. L3 正文与源码获取指引
```

**强制诚实性要求**：
- 对 `PARTIAL_TOOL_ONLY` 条目，第 3 节必须显式分栏标清「✅ 经核查可安全复用的独立引理/恒等式/脚本」与「⛔ 未证或存疑的主结论（禁止当作已证定理引用）」。
- 对来源于扫描图片 PDF OCR 的定理，第 6 节必须注明原图核对页码与数值/量纲抽验记录。

---

## 4. 隔离排雷台账契约（`docs/literature/rejected.d/<id>.json`）

所有纸笔核查判定为 `QUARANTINED_ERRONEOUS` 的文献（含致命逻辑错误、撞上已知奇偶/GRH 屏障、引用幻觉、作者已撤稿或空洞形式化）统一落盘于 `rejected.d/<id>.json`，**不进入 `index.d/`**，必填字段：

- `schema_version`: `1`
- `id`: 字符串（与文件名一致，且不与 `index.d/` 冲突）
- `track`: `"classic"` 或 `"frontier"`
- `title`, `authors`, `year`, `venue`
- `identifiers`: 同 L1（确保 `lit_dedup.py` 与 `check_literature.py` 跨池防重）
- `audit`:
  - `status`: 固定为 `"QUARANTINED_ERRONEOUS"`
  - `provenance_tier`: 属于 `TAXONOMY.json#provenance_tiers`
  - `audited_at`: `YYYY-MM-DD`
  - `auditor`: 字符串
  - `rejection_reasons`: 非空字符串数组（写清具体缺陷位置：页码/引理号/方程号/撤稿声明）
  - `related_barriers`: 关联的 `route_barriers_2026.json` ID 数组
  - `checklist`: 8 项核查表（至少 1 项为 `"FAIL"`）
- `re_audit_trigger`: 说明仅在何种条件下允许重新审核（例如作者发布实质性新版本修复原缺陷）

---

## 5. 扫描图片 PDF 处理、非营利原则与版权红线

1. **非营利与 MIT 协议边界**：本子系统坚持**严格非营利公益学术定位**；原创脚本、Schema、独立摘要与纸笔核查单以 **MIT 协议**开源发布（完全兼容本仓 Apache-2.0 主协议），所有被引文献与第三方开源仓的著作权仍归原作者与出版方所有。
2. **禁止提交大文件与版权原文**：仓库严格遵守 `main_guard.py` 单文件 `≤ 10 MiB` 与版权合规红线，绝不将扫描 PDF、整书 OCR 全文或第三方 `.lean` 镜像提交进 Git。
3. **优先原生源**：获取 L3 文本时按 `arXiv TeX e-print → 干净数字版/HTML → 历史数字图书馆 (EuDML/Numdam) → 分级数学 OCR (MinerU / olmOCR / VLM)` 顺序降级。
4. **关键常量双校验**：所有通过 OCR 提取的显式界常数或表格，在写入 L2 摘要前必须完成原页裁剪视觉核对 + Python 独立数值抽验。
