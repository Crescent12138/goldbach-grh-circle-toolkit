# Attribution Shard: `CERT_TOOLS`

- **组件路径**：[`scripts/cert_tools.py`](../../scripts/cert_tools.py)、[`tests/test_cert_tools.py`](../../tests/test_cert_tools.py)、[`docs/catalog.d/cert_tools.json`](../catalog.d/cert_tools.json)
- **性质与许可**：`dyluns` 独立重写的工程脚本，Apache-2.0 许可；不包含上游源码。
- **来源致谢**：打包格式与 `valid` 判定来自上游 `CGandGameEngineLearner/goldbach-proofs` 的 `Conjectures/Cuts/Taskbae69ead3f01988b1d051b0c.lean`。该文件的证书辅助定义是 `private`、跨文件不可复用，本脚本按格式约定独立实现，未拷贝其源码。
- **负结果**：链式 `extend_tail` 在约 8 段触发递归深度上限、放开后 OOM；少数大 numeral 的单文件编译（244 分钟）超出 desk 的 30 分钟源码编译上限。两条均为本地实测。
