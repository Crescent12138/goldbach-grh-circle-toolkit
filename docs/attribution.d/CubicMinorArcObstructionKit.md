# CubicMinorArcObstructionKit

**性质**：独立原创的纯 Mathlib 模块（非改编）。把一个「次弧上确界不可 A-一致控制」的可证内核打包成可复用 Kit。
**许可**：Apache-2.0（见 [LICENSE](../../LICENSE)）。
**校验状态**：Lean 4.36.0 + 锁定 Mathlib（`fc4f59e`）编译通过，`exit 0`，编译器 `warning` 计数 0；纯内核 `#print axioms` 审计只含 `propext` / `Classical.choice` / `Quot.sound`。

[模块](../../lean/GoldbachCircleToolkit/CubicMinorArcObstructionKit.lean) · [示例](../../lean/Examples/CubicMinorArcObstructionKitDemo.lean) · [目录条目](../catalog.d/CubicMinorArcObstructionKit.json) · [许可](../../LICENSE)

## 一、内容

取 `P(X) = X³`、`t = 8/9`（模 1 意义下的 `−1/9`），记

`K_A(t) = ∑_{a∈A} e(t·P(a))`，`e(x) = exp(2πi x)`。

模块证明：

* `cube_mod_nine`：`n³ % 9 = 0 ∨ n³ % 9 = 1 ∨ n³ % 9 = 8`（先 `Nat.pow_mod` 归约到 `n % 9`，再对 9 个剩余类 `interval_cases`）；
* `eight_cube_mod_nine`：`(8n³) % 9 ∈ {0, 1, 8}` —— 相位 `2π·8a³/9` 实际看到的形状；
* `cos_eight_cube_eq`：`cos(2π·8a³/9) = cos(2π·((8a³) % 9)/9)`（`8a³ = 9q + r` 后由 `Real.cos_add_int_mul_two_pi` 消去整圈）；
* `cos_two_pi_div_nine_le_cos`：对 `r ∈ {0,1,8}` 有 `cos(2πr/9) ≥ cos(2π/9)`（`r=0` 给 `1`；`r=1` 给自身；`r=8` 由 `cos(2π − 2π/9) = cos(2π/9)`）；
* `cos_two_pi_div_nine_pos`：`0 < cos(2π/9)`，故障碍常数是真正的正数；
* `re_exp_cube` / `cos_two_pi_div_nine_le_re_exp_cube`：逐项 `Re e(8a³/9) ≥ cos(2π/9)`；
* `norm_cubicWeylSum_eight_ninths_ge`（主定理）：

  ```lean
  theorem norm_cubicWeylSum_eight_ninths_ge (A : Finset ℕ) :
      ‖∑ a ∈ A, Complex.exp (2 * Real.pi * Complex.I * 8 * (a : ℂ) ^ 3 / 9)‖
        ≥ Real.cos (2 * Real.pi / 9) * (A.card : ℝ)
  ```

* `cos_two_pi_div_nine_le_ratio`：非空 `A` 的归一化形式 `‖K_A(8/9)‖ / |A| ≥ cos(2π/9)`。

证明路线完全初等：残类 → 逐项余弦 → 求和下界 → `Complex.re_le_norm`。没有任何解析估计或未证假设。

## 二、复用与去重（本 Kit 关键词检索表）

检索面：`lean/**/*.lean`（`main` = `fbedd47`，92 个 `GoldbachCircleToolkit` 模块 + 41 个 `Examples` 分片），词边界匹配，检索时排除本 PR 的两个新文件。

| 关键词 | `main` 上命中 | 结论 |
| :--- | :--- | :--- |
| `minor-arc` | 43 处 / 13 文件（`WeilDispersionKit` 8、`WeylDifferencingHuaKit` 7、`LinnikZeroDiagMajorantKit` 6 等） | 全部是**衰减核、移位-提升、或次弧上界**（如 `weyl_quadratic_minor_arc_bound`、`minorArc_shift_lift`、`small_q_minorArc_scale`，以及 `AnalyticTricksKit` 的 `g δ t = 1/(δ + ‖t‖)` 核）。**没有**任何「固定有理点上对一切 `A` 的**下界**」 |
| `obstruction` | 11 处 / 6 文件（`LowDegreeMajorantKit` 4「origin obstruction」、`WeilDispersionKit` 2「q²-coset obstruction」、`TriangularMobiusCancellationKit` 2「telescoping obstruction」） | 三条都是**别的**障碍：原点邻域障碍、`q²`-陪集障碍、望远镜符号障碍。均未涉及「次弧 sup 不能被 `A`-一致控制」，也都不给 `8/9` 处常数 |
| `cubic` | 95 处 / 15 文件（`CubicCurveThreefoldEnergyKit` 16、`CubicCurveFourfoldEnergyKit` 16、`CubicLayerDivisorKit` 15 等） | 均为三次**能量/分层/结构分解**（3-vs-3、4-vs-4、除数引擎）。**没有** `8/9` 处的逐点取模下界 |
| `eight-ninths` / `8/9` | **0 处**（除本 PR 两个新文件） | `main` 上不存在该有理点上的结论 |
| `cube-residue`（`n³ mod 9`） | `% 9` 在 `lean/` 下 **0 处**（除本文件）；`\bnine\b` 仅 1 处 = `Examples/PolynomialSquareCongruenceKitDemo.lean:5`「integers congruent to one modulo nine」，讲的是**平方和**，不是立方剩余 | 立方剩余 `{0,1,8}` 在 `main` 上是新的；`PolynomialSquareCongruenceKit` 的一般 `q` 同余也不覆盖本 Kit 的固定模 9 逐点结论 |
| `sup` | 88 处 / 33 文件（`FareySobolevKit` 10 等） | 多为 sup 范数/上确界记号，**没有**「次弧 sup 障碍」这一陈述 |

`scripts/lemma_index.py related --file`（索引 = `main` @ `fbedd47`，139 模块 / 2113 条 public 定理）：

* 默认阈值 `0.45` 下 **0 / 10 条**草稿声明命中，即默认查重门通过；
* **最高分 0.45**：`GoldbachCircleToolkit.Kuznetsov.exceptional_cos_lower`
  （`√2/2 ≤ cos(πν) ∧ 0 < √2/2`，`KuznetsovHeckeAbstractKit`）——共享符号仅 `cos, pi, ℝ`，**数学内容无关**（它对 `ν ∈ [−1/4, 1/4]` 给常数 `√2/2`，不涉及指数和、不涉及 `8/9`、不涉及立方）；
* 次高：`0.38` `E4IntegralCollision.efun_arg_re`、`0.37` `TwistedGRHResidue.exp_eq_ex`、`0.36` `TwistedGRH.norm_cexp_real_I` —— 都只是「`Re`/`exp`/`‖·‖` 的**记法**共现」，均为恒等式或模长公式，没有一条是和的模下界；
* 主定理 `norm_cubicWeylSum_eight_ninths_ge` 的最高分仅 `0.26`（`TwistedGRHResidue.abel_bound`，Abel 分部求和**上界**，方向相反）；
* 概念上最近的邻居（`cos_two_pi_div_nine_le_ratio` 得 `0.25`）：`ExplicitChebyshevMertensKit.missing_zero_class_fourier_peak_nat`
  （`{d ≥ 2} {P} (hmiss : ∀ n∈P, ¬ d∣n) : ∃ h ∈ Ico 1 d, P.card/(d−1) ≤ ‖∑ n∈P, rationalPhase d h n‖`）。
  两者都形如「`|A|` 的常数倍 ≤ `‖∑ phase‖`」，但**本质不同**：那条是**存在某个频率 `h`**（对缺失剩余类的集合做平均/鸽笼），本 Kit 是**固定频率 `8/9` 对一切 `A`**，且靠的是立方剩余的代数结构而非缺失类计数。本 Kit 不调用它、也不推广它。

**去重结论**：无重复。本 Kit 的陈述（固定点 `8/9`、一切 `A`、常数 `cos(2π/9)`）在 `main` 上无对应；`related` 默认门 0/10 通过。

## 三、生成模型与工具声明

```
生成模型: deepseek-flash
Harness: DeepSeek Harness
```

- 代码、证明与门禁执行由上述工具生成/驱动。
- **人工复核范围**（提交者执行）：核对主定理逐字类型与任务要求一致；核对 `#print axioms` 三条公理白名单；核对 4 个改动文件的 LF/BOM/禁用 token；核对各门禁退出码。
- **证明正文的逐行数学复核留给代码评审**，本卡片不作「已逐行复核」的声明。

## 四、出处与文献边界

本模块**不引用、也不转述**任何文献结论：全部证明只用到 Mathlib 的初等工具（`Nat.pow_mod`、`Nat.div_add_mod`、`Real.cos_add_int_mul_two_pi`、`Real.cos_two_pi_sub`、`Real.cos_pos_of_mem_Ioo`、`Complex.exp_ofReal_mul_I`、`Complex.re_le_norm`、`Complex.re_sum`）。

因此本 PR 不涉及 Vinogradov / Weyl / Hua 型文献结论，也不声称与之等价；若后续需要把「次弧 sup 障碍」与文献中的 major/minor arc 分解对照，应在单独 PR 中给出精确出处（作者、年份、期刊/arXiv 编号、定理号）。

## 五、边界声明

- 主定理是**无条件、一切 `A` 成立**的初等下界；它**没有**证明任何指数和上界猜想，也**不声称解决**与圆法/哥德巴赫相关的任何开放问题。
- 本 Kit 证明的是**障碍方向的可行性内核**：`‖K_A(8/9)‖ ≥ cos(2π/9)·|A|`。它说明「想在次弧上对所有 `A` 一致地把高峰吸收进小分母主弧」这条路走不通，但**不**等价于任何「某条路线不可能」的元定理（后者需要额外把「一致吸收」形式化定义出来），也不给出任何 `o(|A|)` 或 `o(1)` 结论。
- 常数 `cos(2π/9) ≈ 0.7660` 是**取 `Re` 得到的下界**，对具体集合一般不最优（如 `A = {3,6,…,3m}` 时比值恰为 `1`）。本 Kit 不声称它是最好常数。
- 所有结论均无条件，不依赖任何未证假设。
