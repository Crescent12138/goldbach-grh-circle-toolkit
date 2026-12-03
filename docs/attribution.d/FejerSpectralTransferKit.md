# FejerSpectralTransferKit

- Author and copyright holder: Flatseafly (@Flatseafly), LiLiuSpectralResearch (LLSR).
- License: Apache-2.0; see [LICENSE](../../LICENSE).
- Source: LLSR independent original Lean formalization.
- Public research context: [goldbach-proofs discussion #7446](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/7446).
- Background references: J. C. Mason and D. C. Handscomb, *Chebyshev Polynomials*, Chapman & Hall/CRC (2003); L. Fejér, *Untersuchungen über Fouriersche Reihen*, Math. Ann. 58 (1904), 51–69. The operator estimates and Lean development are independently derived by LLSR; these references are classical mathematical background.
- Key results: 奇权重和 `h_m` 桥接、`cfc` 与有限 Chebyshev 算子和一致性、非交换滤波乘积扰动及双侧 Fejér 谱认证。
- Module: [FejerSpectralTransferKit.lean](../../lean/GoldbachCircleToolkit/FejerSpectralTransferKit.lean).
- Example: [FejerSpectralTransferKitDemo.lean](../../lean/Examples/FejerSpectralTransferKitDemo.lean).

## Model and tooling provenance

生成模型: Gemini (original development and integration; exact historical model version not recorded); OpenAI GPT-6.2 (namespace and sharding revision).

Harness: Gemini Linux x86_64 sandbox (exact historical client version not recorded); ChatGPT with GitHub connector (client/connector version not exposed). Original validation toolchain: Lean 4.36.0, Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842.

Review scope: original full-repository verification is recorded for local integration commit 2f328a57d986bc4daab17ad32702d8bab32dadf6. The maintainer review of the original PR inspected the diff and checked name collisions; it could not run the Lean gate. This revision mechanically relocates declarations and integration files and adds examples; its Lean kernel validation remains pending. Independent human line-by-line mathematical proof review has not been confirmed.
