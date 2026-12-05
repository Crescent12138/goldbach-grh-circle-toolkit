# CubicDiffLayerFiberKit

**性质**：独立原创的纯 Mathlib 模块（非改编；由本仓外部的一次内部开发中两个已机器验证的文件 `QCore` / `QDSum2` 精简重写而来，见第四节「出处」）。
**许可**：Apache-2.0（见 [LICENSE](../../LICENSE)）。
**核验状态**：Lean 4.36.0 + 锁定 Mathlib（`fc4f59e`）编译通过，`exit 0`，编译器 `warning` 计数 0；纯内核审计只允许 `propext` / `Classical.choice` / `Quot.sound`。

[模块](../../lean/GoldbachCircleToolkit/CubicDiffLayerFiberKit.lean) · [示例](../../lean/Examples/CubicDiffLayerFiberKitDemo.lean) · [目录条目](../catalog.d/CubicDiffLayerFiberKit.json) · [许可证](../../LICENSE)

## 一、内容

对 `P : ℤ[X]`（`P = α·X³ + β·X² + γ·X + δ`）与四元组 `u = (a, b, c, d) ∈ A⁴`，记交错差分 `Qdiff P u = P(a) − P(b) − P(c) + P(d)`，并记**差层计数**

```
Qcard P A U l = #{(a,b,c,d) ∈ A⁴ : a − b = c − d,  c − d ∈ U,  P(a) − P(b) − P(c) + P(d) = l}
```

（`a − b = c − d` 即 `a + d = b + c`：这是加性能量的"差层"，与 `PolynomialMomentBarrierKit` 的碰撞计数 / `E4IntegralCollisionKit` 的八阶矩是**不同**的对象——那里的核是 `P`-和相等，这里的核是 `P` 的交替差分取定值。）

模块证明：

* `cubic_factor`：`a − b = c − d` 时
  `P(a)−P(b)−P(c)+P(d) = (c−d)·(b−d)·(3α(2d+(c−d)+(b−d)) + 2β)` —— **三因子分解**（`γ`、`δ` 两项消掉：左端对"加一个仿射函数"不变）；
* `Qdiff_eq_factor`：上式的四元组版，记 `u = c−d`、`v = b−d`、`j = d` 即 `l = u·v·(3α(2j+u+v)+2β)`；
* `j_unique_on_fiber`：**纤维唯一性** —— `α ≠ 0`、`l ≠ 0` 时，固定 `(u, v)` 后 `j`（从而整个四元组）至多一解；
* `qU_zero_le`：**退化层** `q_U(0) ≤ 3|A|²`（三种退化 `c = d`、`b = d`、"线性因子为零"各自注入 `A × A`）；
* `qU_le_tau`：**一般层** `l ≠ 0` 时 `q_U(l) ≤ 4·τ(|l|)²`，`τ(m) = m.divisors.card`（纤维映射 `x ↦ (c−d, b−d)` 单射，两个坐标都是 `l` 的有符号约数）；
* `qU_le_rpow`：`∀ ε > 0, ∃ C > 0, q_U(l) ≤ C·|l|^ε`（`l ≠ 0`）；
* `qU_le_M_rpow`：`|l| ≤ 4BM³`、`B, M ≥ 1` 时 `∃ C > 0, q_U(l) ≤ C·M^η`（取 `δ = η/6`，用上一条的 `2δ = η/3` 与 `(4BM³)^{η/3} = (4B)^{η/3}·M^η`）。

## 二、复用而非重复：`τ` 界来自本仓现有模块

`τ(m) ≤ C_δ·m^δ` **不在本模块中重证**。`main` 上已有的
`GoldbachCircleToolkit.ArithmeticDivisorConstantsKit.divisor_card_le_rpow`
（`{δ : ℝ} (hδ : 0 < δ) : ∃ C, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → (n.divisors.card : ℝ) ≤ C * n ^ δ`）
的陈述与本仓外部的 `L1_Tau` 中那条逐字同形，因此本 Kit **只贡献把它转录到差层计数上的那一步**（`4·τ(|l|)²` ⟹ `|l|^ε` ⟹ `M^η`），并 `import` 该模块复用其结论。这与本仓 `CubicLayerDivisorKit` 的处理方式一致（它同样只 `re-state`、不重证，见其模块头 `Provenance` 段落）。

因此本模块的 `imports` 为 `["Mathlib", "GoldbachCircleToolkit.ArithmeticDivisorConstantsKit"]`，**不是** `["Mathlib"]`——这是刻意为之：若在此另证一遍 `τ` 界，`G4` 的 `[EXACT_DUPLICATE_THEOREM]`（α-规范化后逐字同形）会判重复。

## 三、去重：`main` 上的关键词检索表与 `lemma_index related` 结果

检索面：`lean/GoldbachCircleToolkit/*.lean`（`main` = `fbedd47`，**92** 个模块；本 PR 后工作树为 94 个）。匹配方式：**词边界**（`(?<![A-Za-z0-9_])kw(?![A-Za-z0-9_])`），**大小写不敏感**，在全文本（含注释）上计数，故数字偏大、偏保守。

| 关键词 | `main` 上命中 | 结论 |
| :--- | ---: | :--- |
| `cubic` | 33（`CubicLayerDivisorKit` 10、`CubicCurveThreefoldEnergyKit` 6、`CubicCurveFourfoldEnergyKit` 5、`FarWindowZeroClassKit` 3 等） | 都是三次曲线的**其它**层结构（CDW 三层和 / 能量），没有一处是"`a−b=c−d` 差层的交错差分计数" |
| `diff` | 5（`FejerSamplingKit` 2、`FiniteSelbergKernelKit` 2、`LinnikZeroDiagMajorantKit` 1） | 均为差分算子/差商，与本模块的"差层"无关；`Qdiff`、`Pdiff` 在 `main` 上 **0** 命中 |
| `fiber` | 213（`CubicLayerDivisorKit` 64、`CubicCurveThreefoldEnergyKit` 53、`FiniteCosetSpectralKit` 30 等） | **主题最接近的一族**，其中 `CubicLayerDivisorKit` 数的是"和层"（`x+y+z=S`、`P(x)+P(y)+P(z)=t`）上三元组的纤维，发射端是层常数 `G(0)`，界为 `4τ(|G(0)|)`；本模块数的是**四元组**在"差层"上的纤维，发射端是层值 `l`，界为 `4τ(|l|)²`。二者的层恒等式不同（`(3αu+2β)(u²−w²) = 4(P(u)+ν+P(S−u)−t)` vs `s·(b−d)·(3α(b+s+d)+2β)`），陈述不能互相替换 |
| `tau` | 9（`CubicLayerDivisorKit` 3、`ArithmeticDivisorConstantsKit` 2、`QuadraticStructuralDecompKit` 2 等） | 都是 `τ` 的**上界/重数**用法；本模块的 `qU_le_tau` 把它接到差层计数上，`main` 上没有该陈述 |
| `divisor` | 102（`ZetaZeroDensityKit` 10、`OscillatoryIntegralSmoothingKit` 9、`PolynomialEnergyKit` 8 等） | 除数函数的分析/解析用途；本模块只用 `Nat.divisors` 做**组合计数**，且 `divisor_card_le_rpow` 已在 `main`（见第二节，直接复用） |
| `layer` | 17（`CubicLayerDivisorKit` 9、`TotientReciprocalTailKit` 3 等） | 同 `fiber` 行说明：`CubicLayerDivisorKit` 的 "layer" 是和层，本模块是差层 |
| `collision` | 18（`E4IntegralCollisionKit` 10、`PolynomialMomentBarrierKit` 3 等） | 那些是 `P`-**和**碰撞计数（`sval u = sval v`）与碰撞能量；本模块**不**触碰碰撞计数，也不 `import` 那两个模块（核不同：交替差分取定值 vs `P`-和相等） |

`python scripts/lemma_index.py related --file lean/GoldbachCircleToolkit/CubicDiffLayerFiberKit.lean`
（索引 = `lemma_index.py build <main fbedd47>`，`fbedd47` 上 139 模块 / 2113 条公开定理）给出：

| 版本 | 查询条数（公开定理） | 最高相关度 | 命中项 |
| :--- | ---: | ---: | :--- |
| 调整前（`sdivSet_card_le` 为 public） | 16 | **0.603** | `ArithmeticDivisorConstantsKit.hadamard_triple_card_le_of_ne_zero`（共享词：`divisors` / `natabs` / `card` / `finset` / `ℤ`；陈述是"Hadamard 三元组纤维 ≤ 8τ"，与本条"有符号约数集 ≤ 2τ"不是同一命题） |
| **调整后（当前）** | **14** | **0** | **无**（14 条公开定理在 `--min-score 0.45` 下全部 0 命中） |

调整动作：`sdivSet_card_le` 与 `int_eq_natAbs_or_neg` 降为 `private`（它们是 §6 注入论证的内部计数，不属于对外结论面）；内容未删、仍在本模块内证明并被 `qU_le_tau` 使用。公开复用面从 `mem_sdivSet` 起算，见 [模块](../../lean/GoldbachCircleToolkit/CubicDiffLayerFiberKit.lean) 的 §4 注释。

此外：

* `references` 里的示例文件是本模块的**端到端** demo：7 个 `theorem …Demo` 分别调用 `cubic_factor`、`j_unique_on_fiber`、`qU_zero_le`、`qU_le_tau`、`qU_le_rpow`、`qU_le_M_rpow`（六条主结论全部被调用），不是重述常量；
* 未与 `FiniteLayerCakeKit`、`PolynomialMomentBarrierKit`、`E4IntegralCollisionKit`、`CubicLayerDivisorKit`、`CubicCurveThreefoldEnergyKit`、`CubicCurveFourfoldEnergyKit`、`FarWindowZeroClassKit`、`QuarticSquareMod12Kit` 中的任何一个共享陈述或 import。

## 四、出处

本模块的代数核心（三因子恒等式、`(u,v)` 纤维唯一性、两条计数界）来自本仓外部的一次内部差层开发中两个**已机器验证**的文件：

| 源文件 | 行数 | 编译 | 搬入本模块的内容 |
| :--- | ---: | :--- | :--- |
| `QCore.lean` | 136 | `exit 0` | `cubic_factor`、`Qdiff_eq_factor`、`j_unique_on_fiber` |
| `QDSum2.lean` | 378 | `exit 0` | `qU_zero_le` 的三种退化链、`qU_le_tau` 的注入论证、`sdivSet` 及两条内部辅助 |

**未搬入**（按"只打包通用部分"的要求裁掉）：

1. 该开发的**题面层**：`Dset` / `Dcard` / `Pdiff` 与 `Dcard_zero_eq_sumColl`（`D(0)` 与 `P`-和碰撞计数 `E₃` 的逐字同一）——它服务的是一个具体的 Goldbach 型能量接口，不是通用工具；
2. 分析层（`H_s` / `K_A` 相关、`integral_HsqK`、`pointwise6`、`card_NZ_eq_sum`）；
3. `L1_Tau.lean` 中的 `τ(m) ≤ C_δ·m^δ` 证明（**已在 `main` 的 `ArithmeticDivisorConstantsKit` 中**，改为 import 复用，见第二节）；
4. `P.natDegree = 3 → ∃ α≠0, P = CαX³+…` 形态的"三次正规化"引理：`main` 的 `CubicLayerDivisorKit.eq_cubic_of_natDegree_eq_three` 已是同一命题（`p = C (p.coeff 3) * X^3 + …` 的系数形式），故本 Kit 不重述，接受 `hP` 作为假设。

本模块**不是**改编自任何第三方仓库，未复制 MIT/Apache-2.0 上游源码，因此不附带外部版权声明；仓内复用的 `ArithmeticDivisorConstantsKit` 已在该文件头与其（历史总表内的）[目录条目](../tool_catalog.json) 中登记。

## 五、生成模型与工具声明

```
生成模型: deepseek-flash
Harness: DeepSeek Harness
```

- Lean 代码的搬迁/重写、门禁执行与回执归档由上述工具生成与驱动。
- **人工复核范围**（提交者执行）：核对两个源文件到本模块的对应切片；逐条核对 `lean --json` 的告警/错误计数（0/0）与退出码；核对纯内核审计输出只含 `propext` / `Classical.choice` / `Quot.sound`；核对 `docs/catalog.d` 的 `symbols` 与源码声明同序；核对 `lemma_index related` 的相关度数字。**证明正文的逐行数学复核留给代码评审**，本卡片不作"已逐行复核证明"的声明。

## 六、边界声明

- 四条计数结论（`qU_zero_le`、`qU_le_tau`、`qU_le_rpow`、`qU_le_M_rpow`）都是**无条件**的组合/代数结论，不依赖任何未证假设（无 RH 类条件、无平台任务陈述、不引用任何 `Conjectures` 命名空间的模块）。
- `qU_le_M_rpow` 的常数依赖 `η` 与 `B`（来自除数界的常数与本层的盒高），**不是**对 `M` 的显式常数；本 Kit 不给出最优常数。
- 本 Kit **没有**证明任何指数和上界、加性能量估计或与圆法/哥德巴赫相关的命题，也**不声称已解决任何开放问题**；它只是一个可复用的差层纤维计数引擎。
- `qU_le_tau` 中 `τ` 只以 `Nat.divisors` 的基数出现，未做解析估计；`qU_le_rpow` / `qU_le_M_rpow` 的"精确性"与除数界相同，属**初等**界，不是最优。
