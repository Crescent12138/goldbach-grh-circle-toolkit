# Attribution Shard: `desk_capacity`

- **组件路径**：[`scripts/desk_capacity.py`](../../scripts/desk_capacity.py)、[`tests/test_desk_capacity.py`](../../tests/test_desk_capacity.py)
- **本次变更性质与许可**：PR #238 对仓库既有脚本作独立 bug 修复；本次归属仅涵盖 Decimal 区间跨度的精确计算及对应回归测试，不重新认定既有工具的历史作者。按仓库 Apache-2.0 许可发布。
- **来源**：精度上限边界修订采纳了 [qwaszx28int-netizen 对 PR #238 的审查建议](https://github.com/goldbach-proofs-resources/goldbach-grh-circle-toolkit/pull/238#pullrequestreview-6183742947)；未引入第三方代码、论文或外部实现。
- **模型与工具**：Codex desktop app (GPT-6.1Sol)，本机配置标识为 `gpt-6.1-sol`；应用版本未核实。
- **复核**：已完成独立 agent 只读 diff 审查；人工复核待维护者进行。Lean 公理项不适用。
