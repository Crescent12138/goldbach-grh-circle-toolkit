# Attribution Shard: `bundle_packager`

- **组件路径**：[`scripts/bundle_packager.py`](../../scripts/bundle_packager.py)、[`tests/test_bundle_packager.py`](../../tests/test_bundle_packager.py)、[`docs/tooling/MULTI_FILE_BUNDLE_GUIDE.md`](../tooling/MULTI_FILE_BUNDLE_GUIDE.md)
- **许可协议**：由 `@YiMing-N8S` 独立原创贡献，采用 [Apache-2.0](../../LICENSE) 许可。
- **来源说明**：面向 `goldbach-proofs#8181` 多文件证明 Bundle 的纯 Python 3.10+ 标准库校验、确定性打包（`schema_version: 2` 清单与可复现 `.tar.gz`）及基于 Lean 4 证明无关性（Proof Irrelevance）的零 `sorry`、零 `axiom` `Cut` 蕴涵并行接口拆分工具（`stub-interfaces`，仅供本地预检）。同时结合 4,000–8,000 行 `.olean` 冷启动反序列化开销阈值给出分片与单文件策略提示。
- **模型与工具**：`Model: Gemini 4 Carbon / harness: Antigravity`。
