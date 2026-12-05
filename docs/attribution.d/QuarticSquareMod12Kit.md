# QuarticSquareMod12Kit

**性质**：独立原创的纯 Mathlib 模块（非改编）。形式化了一条此前只有纸面/数值验证的初等观察：[未形式化] → 已形式化。
**许可**：Apache-2.0（见 [LICENSE](../../LICENSE)）。
**核验状态**：Lean 4.36.0 + 锁定 Mathlib（`fc4f59e`）编译通过，`exit 0`，编译器 `warning` 计数 0；纯内核审计只允许 `propext` / `Classical.choice` / `Quot.sound`。

[模块](../../lean/GoldbachCircleToolkit/QuarticSquareMod12Kit.lean) · [示例](../../lean/Examples/QuarticSquareMod12KitDemo.lean) · [目录条目](../catalog.d/QuarticSquareMod12Kit.json) · [许可证](../../LICENSE)

## 一、内容

* `pow_four_eq_pow_two_mod_twelve`：对一切整数 `z`，`z⁴ ≡ z² [ZMOD 12]`（等价的整除形式 `twelve_dvd_pow_four_sub_pow_two`：`12 ∣ z⁴ − z²`）；
* `sum_pow_four_modEq_sum_pow_two`：同余对任意有限和成立，`Σ zᵢ⁴ ≡ Σ zᵢ² [ZMOD 12]`；
* `sum_pow_two_sub_sum_pow_two_dvd_twelve`：**三元推论** —— 若 `Σ_{i<3} zᵢ⁴ = Σ_{i<3} zᵢ′⁴`，则 `12 ∣ Σ zᵢ² − Σ zᵢ′²`；
* `rpow_eighth_lt_iff_ne_zero`：**大差条件判空** —— 若 `h` 是 12 的非零倍数且 `M < 12⁸`，则「`M^(1/8) < h`」与「`h ≠ 0`」等价。也就是说，在 `M < 12⁸` 的范围内，「大差」假设自动被任何非零差满足，该条件不排除任何非零解；只有 `M ≥ 12⁸` 时它才是真限制。

证明只用 `ZMod 12`：把 `ℤ` 上的断言搬到 `ZMod 12`，12 个剩余类一次有限检查（`decide`，内核可检验，不走原生编译求值），再用 `ZMod.intCast_eq_intCast_iff` 搬回 `ℤ`。`M^(1/8) < 12` 一侧用 `Real.rpow_lt_rpow_iff` 与 `Real.pow_rpow_inv_natCast`，另一侧用 `12 ∣ h`、`h ≠ 0 ⇒ 12 ≤ h`。

示例文件里给了一个**真实的四次幂碰撞**：`2⁴ + 4⁴ + 7⁴ = 3⁴ + 6⁴ + 6⁴ = 2673`，而两边的平方和之差恰为 `−12` —— 说明结论是紧的（最小非零 12 的倍数）。

## 二、复用与去重（本 PR 两个 Kit 的关键词检索表）

检索面：`lean/GoldbachCircleToolkit/*.lean`（`main` 上 **76** 个模块；本 PR 新增 2 个后工作树为 78 个，检索时排除这两个新文件），词边界匹配，大小写按标注。

| 关键词 | `main` 上命中 | 结论 |
| :--- | :--- | :--- |
| `mod12` | 0 处 | 本 Kit 独占；`main` 上没有任何模 12 的幂同余陈述 |
| `quartic` | 6 处（`LinnikMechanism2Mod3Kit`、`LowDegreeMajorantKit`） | 均为四次多项式的其它性质（主项控制、Linnik 机制），与本模块的逐点幂同余无关；本模块不复用也不扩展它们 |
| `square` | 36 处（`LinearProgramPackingDualityKit` 7、`TotientReciprocalTailKit` 5、`JunkValueKit`/`KloostermanDispersionKit` 各 3 等） | `PolynomialSquareCongruenceKit`（#253）是对**一般** `q` 的多项式值之和模 `q²` 同余等价性，需要「导数与 `q` 互素」；本 Kit 是**固定模 12、逐点、无假设**的幂同余 + 加性推论。命题、假设、证明方式都不同，也没有 import 该模块 |
| `twelve` | 0 处 | 本 Kit 独占 |
| `integral` | 33 处（`OscillatoryIntegralSmoothingKit`、`RectangularResidueContourKit` 等） | 与本模块无关；本模块没有任何积分陈述 |
| `collision` | 7 处（`PolynomialMomentBarrierKit` 的 `collisionCount` 系列等） | 本模块不定义、也不复用碰撞计数；它只把「四次幂和相等」这个**碰撞约束**翻译成模 12 信息（在文档与示例里说明用途，代码上不依赖） |
| `eighth` | 词边界 **0** 处；作为**子串**出现在 `WeylDifferencingHuaKit.hua_cubic_eighth_moment`（2 处） | 该处是 Hua 型八阶矩**上界**；本模块的 `1/8` 次幂只出现在 `rpow_eighth_lt_iff_ne_zero` 的判空准则里，与八阶矩无关，也不复用该陈述 |
| `moment` | 82 处（`ChebyshevKernelSieveKit`、`WeylDifferencingHuaKit` 等） | 均为矩估计；与「12 的倍数 ⇒ 大于 `M^(1/8)`」这一判空准则无关 |
| `E4` | 0 处（区分大小写、词边界） | 本模块不使用 `E4` 记号；同 PR 的 `E4IntegralCollisionKit` 把 `E4`、`E4set` 等放在各自子命名空间下 |

与 #253 `PolynomialSquareCongruenceKit` 的关系（同一批贡献里最需要交代的一条）：那个模块的结论形如「在某剩余类上导数与 `q` 互素时，和值模 `q²` 同余 ⇔ 自变量和模 `q²` 同余」，是**一般模数**下的**等价性**；本模块是**模 12**下的**单向整除**推论，且不需要互素假设（`z⁴ − z² = z²(z²−1)`，模 12 直接逐类验证）。两者既无陈述重叠，也无 import 关系。

## 三、生成模型与工具声明

```
生成模型: deepseek-flash
Harness: DeepSeek Harness
```

- 观察本身来自提交方此前的纸面/数值验证（`[未形式化]` 状态）；本 PR 补齐了 Lean 证明与端到端示例。
- **人工复核范围**（提交者执行）：核对 `z⁴ ≡ z² (mod 12)` 对 `z ∈ [−200, 200]` 的逐点数值复核（无违例）与 12 个剩余类表；核对编译告警/错误计数（0/0）与退出码；核对纯内核审计输出。**证明正文的逐行数学复核留给代码评审**。

## 四、出处与文献边界

本模块**不引用、也不转述**任何文献结论：`z⁴ ≡ z² (mod 12)` 是直接可验证的初等事实（`z` 模 12 的 12 个类逐一检查，或 `z²(z−1)(z+1)` 的因子分析），`M^(1/8)` 一侧只用 `Real` 的单调性。因此不涉及 H–W、CMW 一类文献；若后续要与文献中的「大差/间隙」条件对照，应另开 PR 给出精确出处（作者、年份、期刊/arXiv 编号、定理号），不得把文献结论改写成自己的。

## 五、边界声明

- 本 Kit 只给出一条**模 12 的初等同余**及其**判空准则**，**不声称已解决**任何与哥德巴赫/圆法相关的开放问题。
- `rpow_eighth_lt_iff_ne_zero` 的等价性**只在 `M < 12⁸` 且 `h` 为 12 的倍数时成立**；超出这个范围，`M^(1/8) < h` 是真限制，不能当作自动成立。
- 该准则只说明「某类大差条件不空」，**不**给出这类差的存在性、计数或渐近。
