# Attribution Shard: `CubicLayerDivisorKit`

- **组件路径**：`lean/GoldbachCircleToolkit/CubicLayerDivisorKit.lean`（1472 行）、`lean/Examples/CubicLayerDivisorKitDemo.lean`。
- **性质与许可**：@ElixirTradingSystem 独立编写的纯 Mathlib Lean 4.36.0 模块，按 Apache-2.0 发布。依赖为 `Mathlib` + 仓内 `GoldbachCircleToolkit.ArithmeticDivisorConstantsKit`（见下「去重」）。
- **内容**：整系数三次曲线的层内整除引擎。把层条件（`Σx = S`、`ΣP(x) = t`）在代换 `u = a + b`、`w = a − b` 下化为精确恒等式 `(3αu + 2β)(u² − w²) = 4(P(u) + ν + P(S − u) − t)`，于是整数 `z := 3αu + 2β` 整除与坐标无关的层常数 `G(0)`（`z_dvd_G0`）；由此得到纤维计数 `fiber_z_le_two`、`fiber_nonzero_part_le_4tau`、`fiber_card_le_3n`、`fiber_E_part_le_n`、退化层计数 `G0zero_tuples_le` / `E_card_le`，以及逐点 `M^ε` 形式 `tau_bound_pointwise` / `fiber_nonzero_bound_pointwise`。引擎可脱离能量结论单独复用：任意三次曲线的层/纤维计数都可直接消费这些界。
- **来源与查重**：本模块是三项独立工作（层恒等式、`z | G(0)` 整除结构、纤维分类计数）的自洽重写，未拷贝第三方整文件。与仓内既有工具的关系与差异：
  - `QuadraticStructuralDecompKit.heavy_divisor_fiber_peeling` / `PolynomialMomentBarrierKit.divisor_split_card` 是对**任意集合**做的重除数纤维剥离与分拆；本模块处理的是**三次曲线固定层常数 `G(0)`** 的除子结构，两者对象不同。
  - 检索证据：对 `lean/`、`docs/`、`README.md` 全量检索 `layer`、`divisib`、`threefold`、`G(0)`、`far window`、`tau_max` 等关键词，未命中本模块的三类内容（`layer` 仅命中 LP 弱对偶文档，`threefold` 仅命中 `hadamardTriple` 的 Hadamard 变换）。
- **去重（已套用）**：原始工作文件里 `τ(n) ≤ C·n^ε` 有 140 行自足重证（`tauRpow_*` 三个辅助引理 + `divisor_card_rpow`）。审查发现仓内 `ArithmeticDivisorConstantsKit.divisor_card_le_rpow` 与本工作给出的是**同一陈述、同一显式常数形式**，故**整段删除**，改为 `import GoldbachCircleToolkit.ArithmeticDivisorConstantsKit` 加 2 行包装 `divisor_card_rpow`（仅为适配参数顺序，不重证）。这是本 PR 唯一一处确认「已有等价内容」的候选片段，未作为新内容提交。
- **生成与复核声明**：生成模型：`deepseek-flash`；Harness：DeepSeek Harness（版本 unknown）。人工/代理复核范围：逐条核对公开声明陈述、导入集合与静态守卫；**未逐行重读 1400 行证明内部**，其真值以编译与公理审计为准。本地证据（Lean 4.36.0 + 锁定 Mathlib；先编译所依赖的仓内 `ArithmeticDivisorConstantsKit`），命令与退出码：

  ```text
  lake --dir <goldbach Lean 项目> env lean -o build/GoldbachCircleToolkit/ArithmeticDivisorConstantsKit.olean \
      lean/GoldbachCircleToolkit/ArithmeticDivisorConstantsKit.lean      → EXIT=0（31 s）

  lake --dir <goldbach Lean 项目> env lean -o build/GoldbachCircleToolkit/CubicLayerDivisorKit.olean \
      lean/GoldbachCircleToolkit/CubicLayerDivisorKit.lean              → EXIT=0（68 s，无 error / 无 warning）

  lake --dir <goldbach Lean 项目> env lean lean/Examples/CubicLayerDivisorKitDemo.lean
                                                                        → EXIT=0（24 s）
  ```

  公理审计（对四个新模块的公开声明 `#print axioms`，共 48 条，本模块占 31 条）：
  `EXIT=0`，可见公理集只有 `[propext, Classical.choice, Quot.sound]` 及其子集 `[propext, Quot.sound]`。
