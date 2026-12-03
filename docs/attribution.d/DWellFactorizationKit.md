# Attribution Shard: `DWellFactorizationKit`

- **组件路径**：[`lean/GoldbachCircleToolkit/DWellFactorizationKit.lean`](../../lean/GoldbachCircleToolkit/DWellFactorizationKit.lean)、[`lean/Examples/DWellFactorizationKitDemo.lean`](../../lean/Examples/DWellFactorizationKitDemo.lean)、[`docs/catalog.d/DWellFactorizationKit.json`](../catalog.d/DWellFactorizationKit.json)
- **性质与许可**：`@ll3me` 独立原创纯 Mathlib Lean 4.36.0 模块，Apache-2.0 许可，零外部公理（仅 `propext`、`Classical.choice`、`Quot.sound`）。
- **范围声明（真实性边界）**：
  - 前半部分（`greedy_two_bucket_factorization`、`greedy_three_bucket_factorization`、`third_bucket_fallback`、`pascadi_reserved_factors`、`pascadi_small_third`、`pascadi_anatomy_factorization`）形式化了 `IsDWellLE` 素因子表的真实组合分解定理。
  - 后半部分（`khPenalty`、`uKH`、`ℓKH`、`khWing`、`ℓKH₃`、`wattOldformLoss` 等及其求值/上界定理 `khEnvelope_max_eq`、`wattOldformLoss_eval_two_thirds`、`wattOldformLoss_le_seven_sixtyfourths`、`wattOldformLoss_lt_iff_gt`）**仅在 Lean 中校验手写分段线性指数公式的代数等价与优化算术**，不形式化这些公式由 Kuznetsov 迹公式、Hecke 理论、Watt 均值定理或素数分布水平推出的解析证明。
- **文献与致谢**：
  - H. Iwaniec, *A new form of the error term in the linear sieve*, Acta Arith. 37 (1980), 307–320（二桶良可分解拆分）。
  - J. D. Lichtman (with an appendix by S. Drappeau), *Primes in arithmetic progressions to large moduli, and Goldbach beyond the square-root barrier*, arXiv:2309.08522 (2023), §§5–6, Lemma 6.3, Lemma 6.4, Proposition 6.5。
  - A. Pascadi, *On the exponents of distribution of primes and smooth numbers*, arXiv:2505.00653 (2025), Proposition 3.5, §5.2 eq. (5.8), Lemmas 5.6–5.8, Proposition 5.9。
  - N. Watt, *Kloosterman sums and a mean value for Dirichlet polynomials*, J. Number Theory 53 (1995), 179–210（双端点旧形式指数模型动机）。
- **生成工具声明**：OpenAI GPT-5.4（`codex-cli 0.167.2`）与 Google Antigravity `2.37.0`（`agy 1.5.18`）协同辅助生成，并在锁定 Lean 4.36.0 + Mathlib 工具链下完成内核与 `leanchecker -v` 核验。
