# Attribution Shard: `CubicCurveFourfoldEnergyKit`

- **组件路径**：`lean/GoldbachCircleToolkit/CubicCurveFourfoldEnergyKit.lean`（313 行）、`lean/Examples/CubicCurveFourfoldEnergyKitDemo.lean`。
- **性质与许可**：@ElixirTradingSystem 独立编写的纯 Mathlib Lean 4.36.0 模块，按 Apache-2.0 发布；依赖仓内 `CubicLayerDivisorKit` 与 `CubicCurveThreefoldEnergyKit`。
- **内容**：三次曲线二维四重能量。核心是精确纤维恒等式 `J4_le_sq_mul_J3`：四重层系统的每个解拆成「一个自由坐标 + 平移层上的三重解」，故

  `#{(x, y) ∈ (A⁴)² : Σx = Σy ∧ ΣP(x) = ΣP(y)} ≤ |A|² · #{(x, y) ∈ (A³)² : Σx = Σy ∧ ΣP(x) = ΣP(y)}`；

  主定理 `two_dim_quad_energy_le`：对任意整系数三次 `P` 与任意 `ε > 0`，存在 `C > 0`，使任意 `M ≥ 2`、任意 `A ⊆ [1, M]` 满足同一双条件 4-vs-4 计数 `≤ C · M^ε · |A|⁵`。配套给出 `J4_eq_sum_sq`、`J3_eq_sum_sq`、`quadBig_eq` 等把该计数改写成纤维平方和的引理。
- **「CDW」这个名字的精确出处（他人结论，非本模块自创）**：本模块是同一 CDW 问题的四重伴随件，所指的 CDW 论文是
  **Adam Cushman, Ciprian Demeter, Shukun Wu, _Near optimal three-fold additive energy bound for points on convex curves_, arXiv:2608.12316 [math.CA]**（v1 2026-08-12 / v3 2026-08-24；DOI [`10.48550/arXiv.2608.12316`](https://doi.org/10.48550/arXiv.2608.12316)），其主结论是凸曲线上 `J₃(γ(X)) ≪_ε |X|^{3+ε}`（三重，不是四重）。**本模块的四重结论 `J4 ≤ |A|²·J3` 与 `two_dim_quad_energy_le` 不是 CDW 论文的定理**，而是本 PR 自己在这条装配形状上做的精确恒等式与推论；本模块**不声称**「CDW 的四重情形」、**不声称**「首次给出四重界」——它与 CDW 的关系仅是「同一双条件计数族的四重版本，且其降阶形状与 #7953 §6 的 `J₄ ≤ n²J₂` 相同」。
- **上游 issue（相关，但不关闭、不解决）**：[`CGandGameEngineLearner/goldbach-proofs#7953`](https://github.com/CGandGameEngineLearner/goldbach-proofs/issues/7953) —— *[diagnosis] polynomial-* family: arbitrary-subset support needs integral-form Weyl (sup form is false); 5 computations + 1 counterexample*。`J4_le_sq_mul_J3` 与 #7953 §6 用的 `J₄ ≤ n²J₂` 是同一装配形状（放掉一个自由坐标 + 平移层），本模块把它在**双条件**版本上做成了精确恒等式；但 **#7953 缺的 set-form / integral-form Weyl 不等式本 PR 没有提供**，**本 PR 不关闭 #7953，也不作任何「已解决」声明**。
- **来源与查重**：独立编写，未拷贝第三方源码。与仓内既有工具的关系与差异：
  - `PolynomialEnergyKit.vinogradov2DEnergy_two_le` 给出双条件 **2-vs-2（二次曲线）** 的 `≤ 2|A|²`；`PolynomialMomentBarrierKit.quadEnergy` 是单条件 `Σu² = Σv²` 的能量；`ArithmeticDivisorConstantsKit.hadamard_quad_fibre_card_le` 是 `Fin 4` 元组在三个对称条件 `(Σ, Σ², Σ³)` 下的纤维界。三者都不是本文的「双条件（`Σ` 与 `ΣP`）三次曲线 4-vs-4」计数。
  - `PolynomialMomentBarrierKit.collisionCount_eq_sum_fiber_sq` 是一般碰撞计数的纤维平方分解，本模块的 `J4_eq_sum_sq` / `J3_eq_sum_sq` 是它在四重层系统上的具体实例化。本模块第 201-203 行用到的 `collisionCount` **不再由 `CubicLayerDivisorKit` 重复声明**，而是直接来自 `PolynomialMomentBarrierKit`（经 `CubicLayerDivisorKit` 传递导入）。
  - 检索证据：全量检索 `J4`、`quadEnergy`、`hadamard_quad`、`energy`，未命中三次曲线双条件四重能量与 `J₄ ≤ |A|²J₃` 关系。
- **公开声明计数（口径）**：本模块手写 **public `theorem`/`lemma` 共 12 条**（1 条 `theorem` + 11 条 `lemma`）。口径 = 文件顶层（含其子命名空间 `Quad2D`）的 `theorem` 与 `lemma` 声明，**不含 `private`**（本模块无 `private` 声明），**不含 `def`/`abbrev`/`structure`/`instance`**。若把 10 个 `def` 也算上，则公开声明总数为 22 条。合计口径由树派生，本分片不写死四个模块的合计值。
- **生成与复核声明**：生成模型：`deepseek-flash`；Harness：DeepSeek Harness（版本 unknown）。人工/代理复核范围：核对 `J4_le_sq_mul_J3` 与主定理陈述、依赖链与静态守卫；逐行证明复核未做。本地证据：

  ```text
  lean --json -R lean -o build/GoldbachCircleToolkit/CubicCurveFourfoldEnergyKit.olean \
      lean/GoldbachCircleToolkit/CubicCurveFourfoldEnergyKit.lean
  → EXIT=0，warning=0

  lean --json -R lean -o build/Examples/CubicCurveFourfoldEnergyKitDemo.olean \
      lean/Examples/CubicCurveFourfoldEnergyKitDemo.lean
  → EXIT=0，warning=0（demo 同时调用 J4_le_sq_mul_J3 与主定理，P = X³、ε = 1）
  ```

  公理审计：本模块 **12 条** public `theorem`/`lemma` 全部只依赖 `[propext, Classical.choice, Quot.sound]` 及其子集，`EXIT=0`。四个模块的逐条审计清单与合计口径见 PR 描述。
