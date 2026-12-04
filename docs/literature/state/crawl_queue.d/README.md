# Candidate Crawl Queue Shards (`docs/literature/state/crawl_queue.d/`)

本目录存放**已抓取、已通过 `lit_dedup.py` 去重，但尚未完成纸笔核查的候选队列分片**（`<YYYY-MM-DD>-<topic_slug>.json`）。

> **强制隔离规则**：
> - `scripts/lit_index.py` 默认**绝不读取**本目录，确保下游证明 Agent 看不到未经纸笔核查的候选文献；
> - `scripts/lit_dedup.py` 在去重时**会同步扫描**本目录（连同 `index.d/` 与 `rejected.d/`），防止多个会话重复排队同一篇待审文献；
> - 一旦候选完成纸笔核查，将其迁入 `index.d/` + `digests/`（通过）或 `rejected.d/`（隔离），并从待审队列标记 `status: "processed"`。
