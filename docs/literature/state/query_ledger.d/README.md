# Query Ledger Shards (`docs/literature/state/query_ledger.d/`)

本目录按工作批次存放**已执行检索式记录**（`<YYYY-MM-DD>-<batch_slug>.json`），用于多会话防重：在发起新一轮抓取前，先运行 `scripts/lit_dedup.py --check-query` 确认目标检索空间（平台 + 检索式 + 起止日期）尚未被穷尽，避免跨会话重复抓取同一区间。

单条批次记录示例：
```json
{
  "schema_version": 1,
  "batch_id": "2026-12-04-phase1-pilot",
  "executed_at_utc": "2026-12-04T07:20:00Z",
  "queries": [
    {
      "source": "arxiv",
      "query": "id_list:1312.7748,1511.02032,2405.20552,2610.20242,2611.28392",
      "date_from": "2013-01-01",
      "date_to": "2026-12-04",
      "exhausted": true,
      "raw_hits": 5,
      "promoted_ids": ["helfgott-2013-ternary-goldbach", "buthe-2018-analytic-psi-explicit"]
    }
  ]
}
```
