# `docs/attempts/index.d/` — 零冲突尝试记录分片索引

为消除并发研究记录 PR 同时在 `docs/attempts/README.md` 表格尾部追加行导致的合并冲突，新增尝试记录**不要再修改 `docs/attempts/README.md`**，改为在本目录下新建一张独立索引卡片：

- **文件命名**：`docs/attempts/index.d/YYYY-MM-DD-<slug>.md`（与正文 `docs/attempts/YYYY-MM-DD-<slug>.md` 同名，仅小写 ASCII、数字与连字符，避免大小写冲突）。
- **卡片模板**：

```markdown
| 日期 | 任务 / 主题 | 状态 | 记录 |
| :--- | :--- | :--- | :--- |
| 2026-12-04 | `L-goldbach-...`（简述） | 未完成，已释放 / 负结果 | [2026-12-04-slug.md](../2026-12-04-slug.md) |
```

- **合规提醒**：仅记录已公开或已释放且不含未验收题面/完整证明剧透的负结果与归约分析（见 [`ATTRIBUTION.md`](../../../ATTRIBUTION.md) 第 4 节）。
