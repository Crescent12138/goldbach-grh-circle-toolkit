# ChebyshevPositiveApproximationKit

- Author and copyright holder: Flatseafly (@Flatseafly), LiLiuSpectralResearch (LLSR).
- License: Apache-2.0; see [LICENSE](../../LICENSE).
- Source: LLSR independent original Lean formalization.
- Public research context: [goldbach-proofs discussion #7446](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/7446).
- Background references: J. C. Mason and D. C. Handscomb, *Chebyshev Polynomials*, Chapman & Hall/CRC (2003); L. Fejér, *Untersuchungen über Fouriersche Reihen*, Math. Ann. 58 (1904), 51–69. The operator estimates and Lean development are independently derived by LLSR; these references are classical mathematical background.
- Key results: 一般复 Hilbert 空间 CFC 正部逼近、接入非交换稳定性与偶数矩 Gram 的双侧 Loewner 认证，以及有限矩误差传播。
- Module: [ChebyshevPositiveApproximationKit.lean](../../lean/GoldbachCircleToolkit/ChebyshevPositiveApproximationKit.lean).
- Example: [ChebyshevPositiveApproximationKitDemo.lean](../../lean/Examples/ChebyshevPositiveApproximationKitDemo.lean).

## Model and tooling provenance

生成模型: Gemini (original development and integration; exact historical model version not recorded); OpenAI GPT-6.2 (namespace and sharding revision).

Harness: Gemini Linux x86_64 sandbox (exact historical client version not recorded); ChatGPT with GitHub connector (client/connector version not exposed). Original validation toolchain: Lean 4.36.0, Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842.

Review scope: original full-repository verification is recorded for local integration commit 2f328a57d986bc4daab17ad32702d8bab32dadf6. The maintainer review of the original PR inspected the diff and checked name collisions; it could not run the Lean gate. This revision mechanically relocates declarations and integration files and adds examples; its Lean kernel validation remains pending. Independent human line-by-line mathematical proof review has not been confirmed.
