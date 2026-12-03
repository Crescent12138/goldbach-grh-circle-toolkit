# Attribution Shard: `DROPIN_SHARDING`

- **组件路径**：[`docs/tooling/DROPIN_SHARDING.md`](../tooling/DROPIN_SHARDING.md)、[`scripts/tool_catalog.py`](../../scripts/tool_catalog.py)、[`scripts/check_tool_catalog.py`](../../scripts/check_tool_catalog.py)
- **性质与许可**：`@YiMing-N8S` 原创工程规范与标准库分片加载实现，Apache-2.0 许可。
- **架构参考**：借鉴 Nixpkgs `pkgs/by-name` 与 Linux `/etc/*.d` 单文件分片注册模式，消除高并发 PR 在单一目录与示例文件尾部的合并冲突。
