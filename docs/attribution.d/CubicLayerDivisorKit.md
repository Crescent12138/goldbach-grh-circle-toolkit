# Attribution Shard: `CubicLayerDivisorKit`

- **组件路径**：`lean/GoldbachCircleToolkit/CubicLayerDivisorKit.lean`（1489 行）、`lean/Examples/CubicLayerDivisorKitDemo.lean`。
- **性质与许可**：@ElixirTradingSystem 独立编写的纯 Mathlib Lean 4.36.0 模块，按 Apache-2.0 发布。依赖为 `Mathlib` + 仓内 `GoldbachCircleToolkit.ArithmeticDivisorConstantsKit` + 仓内 `GoldbachCircleToolkit.PolynomialMomentBarrierKit`（均见下「去重」）。
- **内容**：整系数三次曲线的层内整除引擎。把层条件（`Σx = S`、`ΣP(x) = t`）在代换 `u = a + b`、`w = a − b` 下化为精确恒等式 `(3αu + 2β)(u² − w²) = 4(P(u) + ν + P(S − u) − t)`（`J3CDW.layer_identity`），于是整数 `z := 3αu + 2β` 整除与坐标无关的层常数 `G(0)`（`J3CDW.z_dvd_G0`）；由此得到纤维计数 `fiber_z_le_two`、`fiber_nonzero_part_le_4tau`、`fiber_card_le_3n`、`fiber_E_part_le_n`、退化层计数 `G0zero_tuples_le` / `E_card_le`，以及逐点 `M^ε` 形式 `tau_bound_pointwise` / `fiber_nonzero_bound_pointwise`。引擎可脱离能量结论单独复用：任意三次曲线的层/纤维计数都可直接消费这些界。
- **端到端 demo**：`lean/Examples/CubicLayerDivisorKitDemo.lean` 现在**直接调用本模块的三个主定理**（不再只调用复用来的除数界）：
  1. `cubicLayerDivisorLayerIdentityDemo` —— 在 `P = X³`、层 `(S, t) = (6, ΣP)`、三元组 `(1, 2, 3)` 上实例化 `J3CDW.layer_identity`；
  2. `cubicLayerDivisorZDvdG0Demo` —— 把上一条喂给 `J3CDW.z_dvd_G0`，得到具体整除式 `9 ∣ G0val (X³) 6 36`（`G(0) = 19440`）；
  3. `cubicLayerDivisorFiberCardDemo` —— 对任意整系数三次 `P`、任意 `A ⊆ ℕ` 与任意层标签实例化 `J3CDW.fiber_card_le_3n`（`(Fiber P A (S,t)).card ≤ 3·|A|`）。
- **「CDW」这个名字的精确出处（他人结论，非本模块自创）**：本模块头部与 catalog 里说的「difference-weight (CDW) problem 的三次情形」指
  **Adam Cushman, Ciprian Demeter, Shukun Wu, _Near optimal three-fold additive energy bound for points on convex curves_, arXiv:2608.12316 [math.CA]**（v1 2026-08-12 / v3 2026-08-24；DOI [`10.48550/arXiv.2608.12316`](https://doi.org/10.48550/arXiv.2608.12316)）。该文主结论：对有限 `X ⊂ ℝ` 与严格凸 `f`，`γ(t) = (t, f(t))`，

  `J₃(γ(X)) = #{(x₁,…,x₆) ∈ X⁶ : Σ_{i=1..3} γ(xᵢ) = Σ_{i=4..6} γ(xᵢ)} ≪_ε |X|^{3+ε}`。

  **本模块与该文的准确关系（不夸大）**：CDW 证明的是凸曲线上的抽象 `≪_ε` 界（解耦 / 行列式方法）；本模块给的是**三次曲线**上的自足初等证明组件（层恒等式 + 整除结构 + 纤维计数），形式为显式 `∃ C > 0`、`ε` 只进 `M^ε`。本模块**不拷贝** CDW 的证明文本，**不声称**「首次证明」、**不声称**「替代或加强 CDW 的定理」；`CubicCurveThreefoldEnergyKit.cubic_curve_threefold_energy_le` 才是本 PR 里与 CDW 陈述对应的那一条，本模块只是它的引擎。
- **上游 issue（相关，但不关闭、不解决）**：[`CGandGameEngineLearner/goldbach-proofs#7953`](https://github.com/CGandGameEngineLearner/goldbach-proofs/issues/7953) —— *[diagnosis] polynomial-* family: arbitrary-subset support needs integral-form Weyl (sup form is false); 5 computations + 1 counterexample*。本模块的层/纤维计数可在该族装配里复用（把「整除」推进到「固定层常数 `G(0)` 的除子并给出可数纤维界」），**但 #7953 缺的 set-form / integral-form Weyl 不等式本 PR 没有提供**，#7953 §7 的 `M^{1/2}n^{1/2}` 缺口依然存在。**本 PR 不关闭 #7953，也不作任何「已解决」声明**。
- **来源与查重**：本模块是三项独立工作（层恒等式、`z | G(0)` 整除结构、纤维分类计数）的自洽重写，未拷贝第三方整文件。与仓内既有工具的关系与差异：
  - `QuadraticStructuralDecompKit.heavy_divisor_fiber_peeling` / `PolynomialMomentBarrierKit.divisor_split_card` 是对**任意集合**做的重除数纤维剥离与分拆；本模块处理的是**三次曲线固定层常数 `G(0)`** 的除子结构，两者对象不同。
  - 检索证据（去重关键词表）：对 `lean/`、`docs/`、`README.md` 全量检索 `layer`、`divisib`、`divisor`、`fibre`/`fiber`、`collision`/`collisionCount`、`threefold`/`triple`、`convex curve`、`chord`、`cubic`、`energy`、`Hua`、`sixth`/`eighth`、`window`、`shift`、`G0`、`tau`。`layer` 仅命中 LP 弱对偶文档，`threefold` 仅命中 `hadamardTriple` 的 Hadamard 变换，`G(0)` 无命中。
- **去重（已套用）**：原工作文件里有两段与 main 既有内容重复，均**删除并改为复用**，不重证：
  1. `τ(n) ≤ C·n^ε` 原有 140 行自足重证（`tauRpow_*` 三个辅助引理 + `divisor_card_rpow`）。审查发现仓内 `ArithmeticDivisorConstantsKit.divisor_card_le_rpow` 与之**同一陈述、同一显式常数形式**，故整段删除，改为 `import GoldbachCircleToolkit.ArithmeticDivisorConstantsKit` 加 2 行包装 `divisor_card_rpow`（仅为适配参数顺序，不重证）。
  2. `collisionCount`（本文件第 2 部分）原为**本模块自己重新声明**，与 main 的 `PolynomialMomentBarrierKit.collisionCount`（`lean/GoldbachCircleToolkit/PolynomialMomentBarrierKit.lean:29-31`，命名空间 `GoldbachCircleToolkit`，© Crescent12138）**除 docstring 语言外逐字符相同**。现按 `docs/tooling/DROPIN_SHARDING.md` 「短通用名直接复用/桥接」的要求：**删掉重复的 `def`**，改为 `import GoldbachCircleToolkit.PolynomialMomentBarrierKit` 并直接复用（本模块命名空间 `GoldbachCircleToolkit.CubicLayerDivisor` 嵌套于 `GoldbachCircleToolkit`，命名空间扩展即可解析，**无需额外桥接**）。本模块只保留自己的按第一坐标纤维的展开式 `collisionCount_eq_sum`（与 main 的 `collisionCount_eq_sum_fiber_sq` 展开方向不同，是不同标识符、不同陈述）。为此去重关键词表已**补入 `collision` / `collisionCount`**。
- **公开声明计数（口径）**：本模块手写 **public `theorem`/`lemma` 共 30 条**（1 条 `theorem` + 29 条 `lemma`）。口径 = 文件顶层（含其子命名空间 `J3CDW`）的 `theorem` 与 `lemma` 声明，**不含 `private`**（本模块无 `private` 声明），**不含 `def`/`abbrev`/`structure`/`instance`**。若把 `def` 也算上（本模块 13 个 `def`，`collisionCount` 去重后已从 14 降为 13），则公开声明总数为 43 条。合计口径由树派生，本分片不写死四个模块的合计值。
- **生成与复核声明**：生成模型：`deepseek-flash`；Harness：DeepSeek Harness（版本 unknown）。人工/代理复核范围：逐条核对公开声明陈述、导入集合与静态守卫；**未逐行重读** 1481 行证明内部，其真值以编译与公理审计为准。本地证据（Lean 4.36.0 + 锁定 Mathlib `fc4f59e`；按仓库 G5 门的同一命令形状 `lean --json -R lean -o <build>/<mod>.olean <src>`，依赖先于下游）：见 PR #249 的「验证命令与结果」一节，五个编译单元与四个 demo 均 `EXIT=0` 且 `warning=0`。

  公理审计：对本模块 **30 条** public `theorem`/`lemma` 逐条 `#print axioms`，`EXIT=0`；可见公理集只有 `[propext, Classical.choice, Quot.sound]` 及其子集 `[propext, Quot.sound]`。四个模块的逐条审计清单与合计口径见 PR 描述。
