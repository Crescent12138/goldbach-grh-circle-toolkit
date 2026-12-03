# Attribution Shard: `CI_PR_GATE`

- **组件路径**：[`scripts/ci_pr_gate.py`](../../scripts/ci_pr_gate.py)、[`docs/tooling/PR_AUTO_GATE.md`](../tooling/PR_AUTO_GATE.md)、[`tests/test_ci_pr_gate.py`](../../tests/test_ci_pr_gate.py)
- **性质与许可**：`@YiMing-N8S` 独立原创实现，Apache-2.0 许可。
- **复用与致谢**：内部调用本仓已合入组件 `audit_statements.py`、`lemma_index.py`（`@JasperHuwww` 等维护者贡献）与 `decentralized_verifier.py`（`@YiMing-N8S`）；`.github/ci-lean-env/` 锁定清单对齐上游 `CGandGameEngineLearner/goldbach-proofs` 的 Lean `v4.36.0` 与 Mathlib 基线版本。
