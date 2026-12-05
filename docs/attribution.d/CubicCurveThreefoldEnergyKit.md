# Attribution Shard: `CubicCurveThreefoldEnergyKit`

- **组件路径**：`lean/GoldbachCircleToolkit/CubicCurveThreefoldEnergyKit.lean`（340 行）、`lean/Examples/CubicCurveThreefoldEnergyKitDemo.lean`。
- **性质与许可**：@ElixirTradingSystem 独立编写的纯 Mathlib Lean 4.36.0 模块，按 Apache-2.0 发布；唯一依赖是仓内 `GoldbachCircleToolkit.CubicLayerDivisorKit`。
- **内容**：三次曲线二维三重能量（CDW 定理三次情形）。主定理 `cubic_curve_threefold_energy_le`：对任意整系数三次 `P` 与任意 `ε > 0`，存在 `C > 0`，使任意 `M ≥ 2`、任意 `A ⊆ [1, M]` 满足

  `#{(x, y) ∈ (A³)² : Σx = Σy ∧ ΣP(x) = ΣP(y)} ≤ C · M^ε · |A|³`

  证明只用层除子引擎：按层 `(Σx, ΣP(x))` 分层，每层纤维以 `2τ(|G(0)|) + 3|A| + |A|` 界住，再用显式除数界收口。
- **「CDW」这个名字的精确出处（他人结论，非本模块自创）**：本模块所说的「CDW 定理」指
  **Adam Cushman, Ciprian Demeter, Shukun Wu, _Near optimal three-fold additive energy bound for points on convex curves_, arXiv:2608.12316 [math.CA]**（v1 2026-08-12 / v3 2026-08-24；DOI [`10.48550/arXiv.2608.12316`](https://doi.org/10.48550/arXiv.2608.12316)）。该文主结论：对有限 `X ⊂ ℝ` 与严格凸 `f`，令 `γ(t) = (t, f(t))`，则

  `J₃(γ(X)) = #{(x₁,…,x₆) ∈ X⁶ : Σ_{i=1..3} γ(xᵢ) = Σ_{i=4..6} γ(xᵢ)} ≪_ε |X|^{3+ε}`。

  **本模块与该文的准确关系（不夸大）**：CDW 给的是凸曲线上的抽象 `≪_ε` 界；本模块给的是**三次曲线**（`deg P = 3`）上的自足初等证明，形式为显式 `∃ C > 0`、`ε` 只进 `M^ε`。两者处理的是同一个数学对象（双条件 3-vs-3 计数），但**证明机制完全不同**（CDW 用解耦 / 行列式方法；本模块用层恒等式 + 整除结构 + 纤维计数），因此本模块是**独立的另一条证明**，且**不拷贝** CDW 的任何证明文本。本模块**不声称**「首次证明」、**不声称**「替代 CDW」、**不声称**「加强 CDW 的定理」——两者的常数形式与适用陈述都不同。
- **上游 issue（相关，但不关闭、不解决）**：[`CGandGameEngineLearner/goldbach-proofs#7953`](https://github.com/CGandGameEngineLearner/goldbach-proofs/issues/7953) —— *[diagnosis] polynomial-* family: arbitrary-subset support needs integral-form Weyl (sup form is false); 5 computations + 1 counterexample*。该 issue 的 `polynomial-*` 族与本模块的计数同型；**但 #7953 缺的是 set-form / integral-form Weyl 不等式，本 PR 没有提供它**，#7953 §7 的 `M^{1/2}n^{1/2}` 缺口依然存在。本模块只是该族装配里可复用的一个组件，**本 PR 不关闭 #7953，也不作任何「已解决」声明**。
- **来源与查重**：独立初等证明，未拷贝第三方源码。与仓内既有工具的关系与差异：
  - `PolynomialEnergyKit.vinogradov2DEnergy_three_le` 也是「双条件 3-vs-3」，但第二条件是 `Σu² = Σv²`，即**二次曲线**；本模块处理**严格三次曲线**的 `ΣP(u) = ΣP(v)`，二次结果不能推出三次情形。
  - `PolynomialMomentBarrierKit.quadEnergy` 是单条件 `Σu² = Σv²` 的能量；`PolynomialEnergyKit.polyEnergy_three_le` 与 `WeylDifferencingHuaKit.hua_cubic_eighth_moment` 是**单条件** `ΣP(x) = ΣP(y)` 的 `E₃` / 八阶矩，均不含「`Σx = Σy` 且 `ΣP(x) = ΣP(y)`」的双条件三次计数。
  - 检索证据：全量检索 `threefold`、`triple_fixed`、`energy`、`cubic`、`sixth|eighth`，未命中三次曲线双条件能量（`cubic` 只命中 `WeylDifferencingHuaKit.hua_cubic_eighth_moment` 与低阶优控文档）。
  - 文献查重（可复核）：在 `lean/` + `docs/` 上检索 `Cushman`、`Demeter`、`Shukun`、`2608.12316`、`convex curve`、`three-fold`，**除本分片这一段自身之外 0 命中**；`CDW` 的命中全部来自本 PR 自己的 `J3CDW` 命名空间与本段的文献引用。即：**仓内既没有 CDW 的 Lean 形式化，也没有它的摘录**，本模块不依赖、也不引用该文的机器形式化（它不存在），只把该文作为「同一数学结论的文献出处」标注于此。
- **公开声明计数（口径）**：本模块手写 **public `theorem`/`lemma` 共 1 条**（`cubic_curve_threefold_energy_le`）。口径 = 文件顶层（含其子命名空间）的 `theorem` 与 `lemma` 声明，**不含 `private`**，**不含 `def`/`abbrev`/`structure`/`instance`**（本模块这四类均为 0）。合计口径由树派生，本分片不写死四个模块的合计值。
- **生成与复核声明**：生成模型：`deepseek-flash`；Harness：DeepSeek Harness（版本 unknown）。人工/代理复核范围：核对主定理陈述、依赖链与静态守卫；逐行证明复核未做，真值以编译与公理审计为准。本地证据：

  ```text
  lean --json -R lean -o build/GoldbachCircleToolkit/CubicCurveThreefoldEnergyKit.olean \
      lean/GoldbachCircleToolkit/CubicCurveThreefoldEnergyKit.lean
  → EXIT=0，warning=0

  lean --json -R lean -o build/Examples/CubicCurveThreefoldEnergyKitDemo.olean \
      lean/Examples/CubicCurveThreefoldEnergyKitDemo.lean
  → EXIT=0，warning=0（demo 在 P = X³、ε = 1 上端到端调用主定理）
  ```

  公理审计：`cubic_curve_threefold_energy_le` 依赖集合为 `[propext, Classical.choice, Quot.sound]`（`#print axioms` 输出原文见 PR 描述），`EXIT=0`。
