# E4IntegralCollisionKit

**性质**：独立原创的纯 Mathlib 模块（非改编）。把「八阶矩积分 ↔ 碰撞计数」的桥接与两个初等下界打包成一个可复用的 Kit。
**许可**：Apache-2.0（见 [LICENSE](../../LICENSE)）。
**核验状态**：Lean 4.36.0 + 锁定 Mathlib（`fc4f59e`）编译通过，`exit 0`，编译器 `warning` 计数 0；纯内核审计只允许 `propext` / `Classical.choice` / `Quot.sound`。

[模块](../../lean/GoldbachCircleToolkit/E4IntegralCollisionKit.lean) · [示例](../../lean/Examples/E4IntegralCollisionKitDemo.lean) · [目录条目](../catalog.d/E4IntegralCollisionKit.json) · [许可证](../../LICENSE)

## 一、内容

对 `P : ℤ[X]` 与有限集 `A ⊆ ℕ`，记 `S_{P,A}(α) = Σ_{a∈A} e(αP(a))`、`E₄(P,A) = ∫₀¹ ‖S_{P,A}(α)‖⁸ dα`。模块证明

* `E4_eq_card`：`E₄(P,A) = #{(u,v) ∈ A⁴ × A⁴ : sval u = sval v}` —— 八阶矩**精确等于** `P`-和的碰撞计数；
* `E4_ge_pow_four`：`n⁴ ≤ E₄`；
* `E4_ge_cauchy`：`n⁸ / ((8H+1)M³) ≤ E₄`（`A ⊆ [1,M]`、`P` 次数 3、`H` = 系数绝对值和）；
* `E4_pointwise_lower`：`c(P)·(n⁴ + n⁸/M³) ≤ E₄`，`c(P) = 1/(2(8H+1))`；
* `B1_lower`：上述逐集合下界的**平均版**，无条件成立（对 `[1,M]` 的所有 `n` 元子集取算术平均，常数只依赖 `H`）。

证明路线完全初等：`‖z‖⁸ = (z·z̄)⁴` → `Finset.sum_pow'` 把 `S⁴`、`(S̄)⁴` 展开到 `A⁴` → 相乘得 `Σ_{u,v} e((sval u − sval v)α)` → 逐项用正交性积分 → 还原为碰撞集基数。

## 二、复用与去重（本 PR 两个 Kit 的关键词检索表）

检索面：`lean/GoldbachCircleToolkit/*.lean`（`main` 上 **76** 个模块；本 PR 新增 2 个后工作树为 78 个，检索时排除这两个新文件），词边界匹配，大小写按标注。结果如下（本表同时覆盖 `QuarticSquareMod12Kit` 的关键词，两份归属卡片共享同一张表）。

| 关键词 | `main` 上命中 | 结论 |
| :--- | :--- | :--- |
| `integral` | 33 处，散在 `OscillatoryIntegralSmoothingKit`、`RectangularResidueContourKit`、`RegularizedLSeriesMellinKit` 等 | 均为各自主题的积分估计/表示，**没有**「指数和八阶矩 = 碰撞计数」这一恒等式；本模块的 `E4_eq_card` 在 `main` 上无对应陈述 |
| `collision` | 7 处，集中在 `PolynomialMomentBarrierKit`（`collisionCount` 系列）、`QuadraticStructuralDecompKit`、`WeylDifferencingHuaKit` | **确实重叠**：本模块不再重复定义碰撞计数及其纤维平方和分解，改为直接复用 `PolynomialMomentBarrierKit.collisionCount` 与 `collisionCount_eq_sum_fiber_sq`；原 B1 开发里的重复副本已删除（见下） |
| `eighth` | 词边界 **0** 处；作为**子串**出现在 `WeylDifferencingHuaKit.hua_cubic_eighth_moment`（2 处） | 该处是 Hua 型八阶矩**上界**（`∫₀¹‖S_P‖⁸ ≤ const·L⁵`），与本模块的**精确恒等式**方向相反、命题不同；本模块不复用也不扩展它。`E4` 记号本身在 `main` 上无同名符号（见下行） |
| `moment` | 82 处（`ChebyshevKernelSieveKit`、`WeylDifferencingHuaKit`、`LargeValuesRankinSieveKit` 等） | 这些是矩估计/矩不等式；`main` 上的 `hua_cubic_eighth_moment` 是**有界**（`≤ C·L⁵`）的 Hua 型估计，与本模块的**精确恒等式**不是同一命题 |
| `E4` | 0 处（区分大小写、词边界） | 无同名符号；`E4`、`E4set`、`sval4`、`Ssum` 全放在子命名空间 `GoldbachCircleToolkit.E4IntegralCollision` 下，不会与根命名空间其它模块联合导入冲突 |
| `mod12` | 0 处 | `QuarticSquareMod12Kit` 独占 |
| `quartic` | 6 处（`LinnikMechanism2Mod3Kit`、`LowDegreeMajorantKit`） | 均为四次多项式的其它性质（主项/Linnik 机制），不涉及 `z⁴ ≡ z² (mod 12)` |
| `square` | 36 处（`LinearProgramPackingDualityKit` 7、`TotientReciprocalTailKit` 5、`JunkValueKit`/`KloostermanDispersionKit` 各 3 等） | `PolynomialSquareCongruenceKit` 讲的是「多项式值之和模 q² 同余 ⇒ 自变量之和模 q² 同余」（一般 `q`、需要导数与 `q` 互素）；本 Kit 是**固定模 12、逐点**的幂同余及其加性推论，假设与结论都不同，且未复用其内部的仿射展开。其余为平方和/平方函数等无关用法 |
| `twelve` | 0 处 | `QuarticSquareMod12Kit` 独占 |

去重的具体动作：

1. **合并三份自研源文件**：`B1_Defs`、`B1_Integral`、`B1_Lower` 三份文件里有两份完整重复的相位基础设施（`efun` 及其 10 条引理）。合并后只保留一份副本。
2. **删掉与 `main` 重复的引理**：原开发里的 `collisionCard_eq_sum_fiber_sq` 与 `PolynomialMomentBarrierKit.collisionCount_eq_sum_fiber_sq` 是同一个命题，本模块直接调用后者的现成版本，本地副本删除。
3. **桥接而非重证**：`integral_efun` 不再重跑导数计算，而是经桥接引理 `efun_eq_eChar`（`efun k α = eChar (k·α)`）复用 `ContinuousParsevalTrigKit` 已有的 `ContinuousParseval.integral_eChar_int_unit`。
4. **删除只服务于反向上界的辅助物**：源文件末尾「上界」一节（`tupleSet_mono`/`E4set_mono`/`E4_mono`/`E4set_card_le_pow_eight`/`E4_le_pow_eight`/`B1avg_le_pow_eight`/`B1_upper_of_pointwise` 以及两个目标命题的 `def`）只用于一个**本 Kit 不包含**的上界目标，全部移出。
5. **编译器告警清零**：合并时把两处 `simpa` 收紧为 `simp`；`card_image_le` 中未被证明体使用的 binder `hM` 改名为 `_hM`（陈述中的假设保持不变）。

## 三、生成模型与工具声明

```
生成模型: deepseek-flash
Harness: DeepSeek Harness
```

- 代码、证明搬迁与门禁执行由上述工具生成/驱动。
- **人工复核范围**（提交者执行）：核对三个源文件的行号切片与合并结果的对应关系；逐条核对 `lean --json` 的告警/错误计数（0/0）与退出码；核对纯内核审计输出只含 `propext` / `Classical.choice` / `Quot.sound`；核对 8 个改动文件清单与各门禁退出码。**证明正文的逐行数学复核留给代码评审**，本卡片不作「已逐行复核证明」的声明。

## 四、出处与文献边界

本模块**不引用、也不转述**任何文献结论：全部证明只用 Mathlib 的初等工具（`Finset.sum_pow'`、区间积分换元/线性、`sq_sum_le_card_mul_sum_sq` 形式的柯西–施瓦茨、`Int.card_Icc`）。因此本 PR 不涉及 H–W、CMW 一类文献结论；卡片不把它们改写成自己的结果，也不声称与之等价。若后续需要把八阶矩估计与文献对照，应在单独 PR 中给出精确出处（作者、年份、期刊/arXiv 编号、定理号）。

复用的**仓内**内容（非文献）已在文件头与上表逐一标注：`PolynomialMomentBarrierKit`（碰撞计数的纤维平方和）与 `ContinuousParsevalTrigKit`（加性特征的正交性）。

## 五、边界声明

- `E4_eq_card` 是**恒等式**，两个下界是**初等**界；本 Kit **没有**证明任何指数和上界猜想，也**不声称已解决**与圆法/哥德巴赫相关的任何开放问题。
- `B1_lower` 的常数只依赖 `H`，对 `n`、`M` 没有 `M^ε` 增益；这不是最优估计，也不构成对上界的改进。
- 所有结论均为无条件结论，不依赖任何未证假设。
