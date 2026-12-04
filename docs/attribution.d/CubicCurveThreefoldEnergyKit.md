# Attribution Shard: `CubicCurveThreefoldEnergyKit`

- **组件路径**：`lean/GoldbachCircleToolkit/CubicCurveThreefoldEnergyKit.lean`（329 行）、`lean/Examples/CubicCurveThreefoldEnergyKitDemo.lean`。
- **性质与许可**：@ElixirTradingSystem 独立编写的纯 Mathlib Lean 4.36.0 模块，按 Apache-2.0 发布；唯一依赖是仓内 `GoldbachCircleToolkit.CubicLayerDivisorKit`。
- **内容**：三次曲线二维三重能量（CDW 定理三次情形）。主定理 `cubic_curve_threefold_energy_le`：对任意整系数三次 `P` 与任意 `ε > 0`，存在 `C > 0`，使任意 `M ≥ 2`、任意 `A ⊆ [1, M]` 满足

  `#{(x, y) ∈ (A³)² : Σx = Σy ∧ ΣP(x) = ΣP(y)} ≤ C · M^ε · |A|³`

  证明只用层除子引擎：按层 `(Σx, ΣP(x))` 分层，每层纤维以 `2τ(|G(0)|) + 3|A| + |A|` 界住，再用显式除数界收口。
- **来源与查重**：独立初等证明，未拷贝第三方源码。与仓内既有工具的关系与差异：
  - `PolynomialEnergyKit.vinogradov2DEnergy_three_le` 也是「双条件 3-vs-3」，但第二条件是 `Σu² = Σv²`，即**二次曲线**；本模块处理**严格三次曲线**的 `ΣP(u) = ΣP(v)`，二次结果不能推出三次情形。
  - `PolynomialMomentBarrierKit.quadEnergy` 是单条件 `Σu² = Σv²` 的能量；`PolynomialEnergyKit.polyEnergy_three_le` 与 `WeylDifferencingHuaKit.hua_cubic_eighth_moment` 是**单条件** `ΣP(x) = ΣP(y)` 的 `E₃` / 八阶矩，均不含「`Σx = Σy` 且 `ΣP(x) = ΣP(y)`」的双条件三次计数。
  - 检索证据：全量检索 `threefold`、`triple_fixed`、`energy`、`cubic`、`sixth|eighth`，未命中三次曲线双条件能量（`cubic` 只命中 `WeylDifferencingHuaKit.hua_cubic_eighth_moment` 与低阶优控文档）。
- **生成与复核声明**：生成模型：`deepseek-flash`；Harness：DeepSeek Harness（版本 unknown）。人工/代理复核范围：核对主定理陈述、依赖链与静态守卫；逐行证明复核未做，真值以编译与公理审计为准。本地证据：

  ```text
  lake --dir <goldbach Lean 项目> env lean -o build/GoldbachCircleToolkit/CubicCurveThreefoldEnergyKit.olean \
      lean/GoldbachCircleToolkit/CubicCurveThreefoldEnergyKit.lean
  → EXIT=0（37 s，无 error / 无 warning）

  lake --dir <goldbach Lean 项目> env lean lean/Examples/CubicCurveThreefoldEnergyKitDemo.lean
  → EXIT=0（26 s，demo 在 P = X³、ε = 1 上端到端调用主定理）
  ```

  公理审计：`cubic_curve_threefold_energy_le` 依赖集合为 `[propext, Classical.choice, Quot.sound]`（`#print axioms` 输出原文见 PR 描述），`EXIT=0`。
