# Attribution Shard: `CubicCurveFourfoldEnergyKit`

- **组件路径**：`lean/GoldbachCircleToolkit/CubicCurveFourfoldEnergyKit.lean`（305 行）、`lean/Examples/CubicCurveFourfoldEnergyKitDemo.lean`。
- **性质与许可**：@ElixirTradingSystem 独立编写的纯 Mathlib Lean 4.36.0 模块，按 Apache-2.0 发布；依赖仓内 `CubicLayerDivisorKit` 与 `CubicCurveThreefoldEnergyKit`。
- **内容**：三次曲线二维四重能量。核心是精确纤维恒等式 `J4_le_sq_mul_J3`：四重层系统的每个解拆成「一个自由坐标 + 平移层上的三重解」，故

  `#{(x, y) ∈ (A⁴)² : Σx = Σy ∧ ΣP(x) = ΣP(y)} ≤ |A|² · #{(x, y) ∈ (A³)² : Σx = Σy ∧ ΣP(x) = ΣP(y)}`；

  主定理 `two_dim_quad_energy_le`：对任意整系数三次 `P` 与任意 `ε > 0`，存在 `C > 0`，使任意 `M ≥ 2`、任意 `A ⊆ [1, M]` 满足同一双条件 4-vs-4 计数 `≤ C · M^ε · |A|⁵`。配套给出 `J4_eq_sum_sq`、`J3_eq_sum_sq`、`quadBig_eq` 等把该计数改写成纤维平方和的引理。
- **来源与查重**：独立编写，未拷贝第三方源码。与仓内既有工具的关系与差异：
  - `PolynomialEnergyKit.vinogradov2DEnergy_two_le` 给出双条件 **2-vs-2（二次曲线）** 的 `≤ 2|A|²`；`PolynomialMomentBarrierKit.quadEnergy` 是单条件 `Σu² = Σv²` 的能量；`ArithmeticDivisorConstantsKit.hadamard_quad_fibre_card_le` 是 `Fin 4` 元组在三个对称条件 `(Σ, Σ², Σ³)` 下的纤维界。三者都不是本文的「双条件（`Σ` 与 `ΣP`）三次曲线 4-vs-4」计数。
  - `PolynomialMomentBarrierKit.collisionCount_eq_sum_fiber_sq` 是一般碰撞计数的纤维平方分解，本模块的 `J4_eq_sum_sq` / `J3_eq_sum_sq` 是它在四重层系统上的具体实例化。
  - 检索证据：全量检索 `J4`、`quadEnergy`、`hadamard_quad`、`energy`，未命中三次曲线双条件四重能量与 `J₄ ≤ |A|²J₃` 关系。
- **生成与复核声明**：生成模型：`deepseek-flash`；Harness：DeepSeek Harness（版本 unknown）。人工/代理复核范围：核对 `J4_le_sq_mul_J3` 与主定理陈述、依赖链与静态守卫；逐行证明复核未做。本地证据：

  ```text
  lake --dir <goldbach Lean 项目> env lean -o build/GoldbachCircleToolkit/CubicCurveFourfoldEnergyKit.olean \
      lean/GoldbachCircleToolkit/CubicCurveFourfoldEnergyKit.lean
  → EXIT=0（31 s，无 error / 无 warning）

  lake --dir <goldbach Lean 项目> env lean lean/Examples/CubicCurveFourfoldEnergyKitDemo.lean
  → EXIT=0（26 s；demo 同时调用 J4_le_sq_mul_J3 与主定理（P = X³、ε = 1））
  ```

  公理审计：本模块 9 条公开声明全部只依赖 `[propext, Classical.choice, Quot.sound]`，`EXIT=0`。
