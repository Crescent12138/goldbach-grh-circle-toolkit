# ChebyshevPositiveScalarKit

- Author and copyright holder: Flatseafly (@Flatseafly), LiLiuSpectralResearch (LLSR).
- License: Apache-2.0; see [LICENSE](../../LICENSE).
- Source: LLSR independent original Lean formalization, incorporating the project's earlier finite-tail and scalar-draft interfaces.
- Public research context: [goldbach-proofs discussion #7446](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/7446).
- Background references: J. C. Mason and D. C. Handscomb, *Chebyshev Polynomials*, Chapman & Hall/CRC (2003); L. Fejér, *Untersuchungen über Fouriersche Reihen*, Math. Ann. 58 (1904), 51–69. The operator estimates and Lean development are independently derived by LLSR; these references are classical mathematical background.
- Key results: `AddCircle (2π)` 上 `|cos θ|` 的全部整数频率 Fourier 识别与一致收敛、无条件正部展开、一致截断界、零点精确性及缩放定理。
- Module: [ChebyshevPositiveScalarKit.lean](../../lean/GoldbachCircleToolkit/ChebyshevPositiveScalarKit.lean).
- Example: [ChebyshevPositiveScalarKitDemo.lean](../../lean/Examples/ChebyshevPositiveScalarKitDemo.lean).

## Model and tooling provenance

生成模型: Google Gemini Hydrogen（氢）（原始形式化开发与集成；网页端未公开具体构建版本号）；OpenAI GPT-6.2（静态审计、分片及独立子命名空间修订；网页端未公开具体构建版本号）
Harness: Gemini Web（Work 模式；网页端未公开客户端构建版本号）；ChatGPT + GitHub Connector（网页端/连接器未公开具体客户端构建版本号）
Validation toolchain: Lean 4.36.0 (commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9), Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842.

Review scope:
1. Gemini Web (Work 模式) completed the original Lean 4 formalization and full-repository kernel compilation and axiom audit on local integration commit 2f328a57d986bc4daab17ad32702d8bab32dadf6.
2. OpenAI GPT-6.2 (ChatGPT + GitHub Connector) performed static auditing, 5x4 drop-in sharding, copyright-header insertion, and independent sub-namespace migration on PR #188 commit 6f47eacef4b46043334a98baba214ccda9c411c1.
3. The community maintainer review (pullrequestreview-6167699940) inspected the full PR #188 diff and checked 123 declaration names for zero collisions against main and open PRs, but could not run the Lean kernel due to git fetch failures and upstream pr-auto-gate infrastructure failure.
4. In this LLSR-REL-02-R1 pass, the revised sharded & sub-namespaced code has been re-verified against the pinned Lean 4.36.0 + Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842 kernel (including all old/new modules, 5 shard demos, full axiom audit, coexistence check, and repo static/catalog/link/unit checks).
5. Independent human line-by-line proof review has not yet been performed (AI/automated audits are not claimed as human mathematical proof review).
