# Attribution Shard: `RegularizedLSeriesMellinKit`

- **组件路径**：[`lean/GoldbachCircleToolkit/RegularizedLSeriesMellinKit.lean`](../../lean/GoldbachCircleToolkit/RegularizedLSeriesMellinKit.lean)、[`lean/Examples/RegularizedLSeriesMellinDemo.lean`](../../lean/Examples/RegularizedLSeriesMellinDemo.lean)
- **来源与许可**：
  - 原始代码是 OpenAI `openai/math` 的 `lean/OAI/NumberTheory/PrimeGaps/`（revision `f5702854040e97fa7675c21ba37a9608f5f92dd3`，Apache-2.0），源模块为 `DirichletGrowth` 与 `MellinSmoothing`，命名空间 `OAI.LargePrimeGaps`。
  - 我们取用的是上游 `CGandGameEngineLearner/goldbach-proofs` 中的 vendored 版本，文件 `lean/Conjectures/Cuts/Task99e80d58f6e0903252cdff36.lean`。
  - 该簇在上游 33 个文件中被重复手证（#175 候选 B）。
- **改动**：
  - 重新组织并改名，放入独立命名空间 `GoldbachCircleToolkit.RegularizedLSeriesMellin`。
  - 推广：
    - Abel 求和对所有 `s` 成立，并改用实数截断，去掉 `f 0 = 0` 的旁条件；
    - 系数界从 `1` 放宽到任意 `C`；
    - 周期和界推广到任意半赋范加法群；
    - 特征和界从 `q + 1` 改进为 `q`；
    - 删去冗余假设。
  - 新增 8 个示例。
- **与 PR #184 的关系**：#184（`@waw129420-tech`）的 `DirichletSeriesAbelTailKit` 提供基础的 Abel 恒等式和部分和界。本包是它的互补部分，主体是正则化延拓、截断界、小幂增长、Riesz 逆 Mellin 公式与特征和。两者的命名空间不同，可以同时导入。
- **生成工具**：claude-opus-5-5 / Claude Code 2.1.335，提交者 `@ElixirTradingSystem`，以 Apache-2.0 许可发布。
