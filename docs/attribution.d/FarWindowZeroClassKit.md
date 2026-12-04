# Attribution Shard: `FarWindowZeroClassKit`

- **组件路径**：`lean/GoldbachCircleToolkit/FarWindowZeroClassKit.lean`（305 行）、`lean/Examples/FarWindowZeroClassKitDemo.lean`。
- **性质与许可**：@ElixirTradingSystem 独立编写的纯 Mathlib Lean 4.36.0 模块，按 Apache-2.0 发布；只 `import Mathlib`。
- **内容**：远窗零类判据。设 `P = αX³ + βX² + γX + ν` 为整系数三次多项式，窗口 `[X, X + L]` 满足导数支配条件

  `4|3αX + β|·L² + 4|α|·L³ < |P'(X)|`（`P'(X) = 3αX² + 2βX + γ`），

  则对任意环境上界 `M` 与**任意密度**的 `A ⊆ [X, X + L]`，冻结母题集 `MSet P M A` 为空：`mother_zero_of_far_window`；另有把假设写成 `|P'(X)|` 的等价形式 `mother_zero_of_far_window_deriv`。机制是单点 Taylor 展开：令 `aᵢ = X + uᵢ`、`bⱼ = X + vⱼ`（`0 ≤ uᵢ, vⱼ ≤ L`），`ΣP(a) = ΣP(b)` 化为整数线性关系 `P'(X)·Δ₁ + (3αX + β)·Δ₂ + α·Δ₃ = 0`，而 `|Δ₂| ≤ 4L²`、`|Δ₃| ≤ 4L³`，且 `Δ₁ ≠ 0 ⟹ |Δ₁| ≥ 1`。
- **与 CDW 及上游 issue 的关系（边界声明）**：本模块**不涉及** Cushman–Demeter–Wu, _Near optimal three-fold additive energy bound for points on convex curves_, arXiv:2608.12316（CDW）的任何结论，也不给出 CDW 意义上的能量界；它是一条独立的「窗口内母题计数为 0」判据。与 [`CGandGameEngineLearner/goldbach-proofs#7953`](https://github.com/CGandGameEngineLearner/goldbach-proofs/issues/7953) 的关系仅是「换一条 cut」的一个候选：本模块给的是「窗口内计数恒为 0」，**不是** #7953 要的 `n^{s−1}` 增长型界，也不提供它缺的 set-form / integral-form Weyl 不等式。**本 PR 不关闭 #7953，不作任何「已解决」声明。**
- **来源与查重**：独立编写，未拷贝第三方源码。与仓内既有工具的关系与差异：
  - 仓内窗口类工具 `FareySobolevKit.short_window_sobolev_envelope`、`WindowCorrectionKit.window_correction_le`、`PartialSummationKit.windowCount` 都是素数和/PTE 型的解析工具，不是「八坐标母题计数在三次窗口上恒为 0」的判据。
  - `DirichletMomentParityReductionKit.oddChar_symmetric_window_vanish` 是特征对称窗消没，机制与对象均不同。
  - 检索证据：全量检索 `far window`、`farWindow`、`window zero`、`zero class`、`motif` 命中 0 条；`window` 的命中全部落在上述解析工具。原工作目录中的 `FarWindow_expanded.lean` 另有一个把 `MSet` 内联的提交用包装定理，属某个具体题目的专用物，按 `CONTRIBUTING.md` 第 0 节「离开具体题目还成立吗」**未纳入**本通用模块。
- **公开声明计数（口径）**：本模块手写 **public `theorem`/`lemma` 共 8 条**（2 条 `theorem` + 6 条 `lemma`）。口径 = 文件顶层（含其子命名空间）的 `theorem` 与 `lemma` 声明，**不含 `private`**（本模块有 1 条 `private lemma core_bound`，已排除），**不含 `def`/`abbrev`/`structure`/`instance`**。若把 1 个 `def`（`MSet`）与 1 个 `abbrev` 也算上，则公开声明总数为 10 条。合计口径由树派生，本分片不写死四个模块的合计值。
- **生成与复核声明**：生成模型：`deepseek-flash`；Harness：DeepSeek Harness（版本 unknown）。人工/代理复核范围：核对两个主定理的陈述、窗口条件与静态守卫；逐行证明复核未做。本地证据：

  ```text
  lean --json -R lean -o build/GoldbachCircleToolkit/FarWindowZeroClassKit.olean \
      lean/GoldbachCircleToolkit/FarWindowZeroClassKit.lean
  → EXIT=0，warning=0

  lean --json -R lean -o build/Examples/FarWindowZeroClassKitDemo.olean \
      lean/Examples/FarWindowZeroClassKitDemo.lean
  → EXIT=0，warning=0（demo 取 P = X³、X = 10、L = 1、A = ∅，实际算出 124 < 300 的窗口条件）
  ```

  说明：为满足确定性 PR 门「零 Lean 编译器告警」的要求，两个 `fun (x11 : Fin 4) => A` 的未用 lambda binder 改为 `_`、`core_bound` 的未用假设 `hL0` 改为 `_hL0`。两者都只是 binder 名，不属于陈述内容，数学表述逐字未变。

  公理审计：本模块 **8 条** public `theorem`/`lemma` 全部只依赖 `[propext, Classical.choice, Quot.sound]` 及其子集，`EXIT=0`。四个模块的逐条审计清单与合计口径见 PR 描述。
