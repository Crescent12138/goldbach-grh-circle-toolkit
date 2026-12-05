# BinomialDescFactorialRatioKit

**性质**：本 PR 独立编写的纯 Mathlib Lean 4.36.0 模块（不复制任何第三方源码、不改编上游代码），按 Apache-2.0 发布（见 [LICENSE](../../LICENSE)）。
**校验状态**：锁定 Mathlib（`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`）下编译通过，编译器 `warning = 0`、`error = 0`、`exit 0`；8 条声明的纯内核公理足迹均为 `[propext, Classical.choice, Quot.sound]`。

[模块](../../lean/GoldbachCircleToolkit/BinomialDescFactorialRatioKit.lean) · [示例](../../lean/Examples/BinomialDescFactorialRatioKitDemo.lean) · [目录条目](../catalog.d/BinomialDescFactorialRatioKit.json) · [许可证](../../LICENSE)

## 一、内容

对 `0 ≤ j ≤ n ≤ M` 的二项式—下降阶乘比值恒等式及其推论。按源码声明顺序：

1. `mul_choose_pred_pred`：`a, b > 0` 时 `a * C(a - 1, b - 1) = b * C(a, b)`，即 `Nat.add_one_mul_choose_eq` 的换元（`(a, b) = (n + 1, k + 1)`）形式；归纳步只需要这一条乘法恒等式。
2. `descFactorial_mul_pow_le`：`(n)_j * M ^ j ≤ (M)_j * n ^ j`（`j ≤ n ≤ M`，逐因子 `(n - i) * M ≤ (M - i) * n`）。
3. `choose_sub_eq_choose_mul_ratio`：**主恒等式（无除法、无阶乘）** `C(M - j, n - j) * (M)_j = C(M, n) * (n)_j`，其中 `(x)_j = x.descFactorial j`。证明是对 `j` 的归纳，每一步都是乘法：Pascal 步用第 1 条，`Nat.descFactorial_succ` 展开两侧的下降阶乘；**不出现 `Nat.factorial`、不出现除法、没有 `0 !` 边界**。
4. `choose_sub_mul_pow_le`：`C(M - j, n - j) * M ^ j ≤ C(M, n) * n ^ j`（把第 2 条与第 3 条相乘后约去正的 `(M)_j`），即比值界的分母通分版。
5. `choose_sub_eq_choose_mul_div_ratio`：`ℚ` 上的精确比值形式 `C(M - j, n - j) = C(M, n) * ((n)_j / (M)_j)`，也就是 `C(M - j, n - j) = C(M, n) * ρ_j`。
6. `descFactorial_ratio_le_pow`：**用途 1 的比值形式** `ρ_j = (n)_j / (M)_j ≤ (n / M) ^ j`（`ℝ`）。
7. `choose_sub_le_choose_mul_div_pow`：**用途 1 的主推论** `C(M - j, n - j) ≤ C(M, n) * (n / M) ^ j`（`ℝ`）。
8. `card_filter_powersetCard_mul_pow_le`：**用途 2 的子集计数接口**：对有限集 `t`（`#t = M`）与固定 `j` 元子集 `s ⊆ t`，`t` 的 `n` 元子集中包含 `s` 的个数为 `C(M - j, n - j)`（`Finset.card_filter_powersetCard_subset`），于是 `#{u ∈ t.powersetCard n | s ⊆ u} * M ^ j ≤ C(M, n) * n ^ j`；除以 `C(M,n)` 即"随机 `n` 元子集包含固定 `j` 元子集的概率 ≤ (n/M)^j"。

**两个用途（模块 docstring 中同样写明）**：

1. **比值形式**：`(n - i) / (M - i) ≤ n / M`（`i ≤ n ≤ M`）逐因子相乘得 `ρ_j ≤ (n / M)^j`，从而 `C(M - j, n - j) ≤ C(M, n) * (n / M)^j`。
2. **子集平均 ↔ 加权和**：把 `n` 元子集上的平均按"用到的点数 `j`"展开成加权和时，权重恰是 `ρ_j`（第 8 条的计数给出），与独立模型（每点以概率 `n / M` 保留）的逐项比较因此退化为逐项 `ρ_j ≤ (n / M)^j`。

## 二、Mathlib 已有引理清单（先利用，不重复发明）

本模块**直接使用**的 Mathlib 引理：

| 引理 | 用途 |
| :--- | :--- |
| `Nat.add_one_mul_choose_eq` | 第 1 条的来源，主恒等式归纳步的 Pascal 乘法步 |
| `Nat.descFactorial_succ` | 展开 `(x)_{j+1} = (x - j) * (x)_j` |
| `Nat.descFactorial_eq_prod_range` | 把下降阶乘写成 `∏ i ∈ range j, (x - i)` |
| `Nat.descFactorial_pos` | `(M)_j > 0`（约分与除法分母非零） |
| `Finset.prod_le_prod`、`Finset.prod_mul_distrib`、`Finset.prod_const` | 逐因子比较与乘积重排 |
| `Nat.sub_mul`、`Nat.sub_le_sub_left`、`Nat.le_of_mul_le_mul_right` | 单因子不等式与自然数约分 |
| `Finset.card_filter_powersetCard_subset` | 第 8 条的精确计数 |
| `le_div_iff₀`、`div_le_div_iff₀`、`mul_div_assoc`、`pow_pos` | 实数/有理数的除法与幂 |

Mathlib 中**存在但本模块未采用**的等价或相邻路线：

- `Nat.choose_mul`（`n.choose k * k.choose s = n.choose s * (n - s).choose (k - s)`，`s ≤ k`）+ `Nat.descFactorial_eq_factorial_mul_choose`（`n.descFactorial k = k ! * n.choose k`）**可以**在消去 `j !` 之后得到第 3 条，三行即可——本模块**如实说明**这一点；
- `Nat.choose_succ_right_eq`（`n.choose (k + 1) * (k + 1) = n.choose k * (n - k)`）与 `Nat.choose_mul_succ_eq` 是 Pascal 的其它乘法形式；
- `Nat.descFactorial_le_pow`（`n.descFactorial k ≤ n^k`）、`Nat.choose_le_pow`、`Nat.choose_le_descFactorial`、`Nat.descFactorial_mul_descFactorial`、`Nat.factorial_mul_descFactorial` 是已有的单项界。

**Mathlib 中没有的（本 Kit 的增量）**：

1. 把"比值恒等式"打包成**无除法、无阶乘的纯乘法陈述**，并给出**不用阶乘的归纳证明**（只用乘法 Pascal 步）；
2. 比值界 `ρ_j ≤ (n / M) ^ j` 与二项式界 `C(M - j, n - j) ≤ C(M, n) * (n / M) ^ j`（含 `ℕ` 的通分版与 `ℚ` 的精确版）；
3. 与 `Finset.card_filter_powersetCard_subset` 拼接的**子集计数 / 子集平均接口**（随机 `n` 元子集包含固定 `j` 元子集的概率 ≤ `(n / M) ^ j`）。

## 三、复用与去重

在干净 `main`（`fbedd47a6fc6a419edba66390f44d3a93c1e1390`）worktree 上：

- `python scripts/lemma_index.py build . --out main-index.json.gz` → `indexed 139 modules ..., 2113 public ... theorems ... at fbedd47a...`；
- `python scripts/lemma_index.py related main-index.json.gz --file lean/GoldbachCircleToolkit/BinomialDescFactorialRatioKit.lean` → **0 of 8 draft declarations have a related result scoring ≥ 0.45**；
- 降低门槛到 `--min-score 0` 后，最高分 **0.40** 命中 `GoldbachCircleToolkit.ChebyshevKernelSieve.log_term_nonneg`（共享记号仅 `≤`、`^`、`pow`、`ℝ`、`ℕ`；陈述是 `0 ≤ 2 * (1/(2k+1)) * (1/(2a+1))^(2k+1)`，与本模块无陈述重叠）。

`main` 上 `descFactorial` / `choose` 相关命中（`grep`，全仓 `lean/`）：

- `WeylDifferencingHuaKit` 用 `descFactorial` 表示前向差分的首项系数 `lc(Δ_h P) = k.descFactorial j * (∏ h_i) * lc(P)`；
- 上游指数和模块的 `S_formula` 用 `(Nat.descFactorial 5 k : ℝ) / 120` 与 `Nat.choose 5 j` 作闭式展开（与比值恒等式无关）；
- `E4IntegralCollisionKit` 的 `B1avg` 用 `M.choose n` 作 `n` 元子集平均的分母（只用 `C(M,n)` 本身，没有比值、没有界）；
- `PolynomialEnergyKit` 用 `i.choose k` 作多项式系数与 `Nat.choose_succ_self_right`。

→ 以上均为**使用** `Nat.choose` / `Nat.descFactorial` 的具体断言，没有一条陈述"`C(M - j, n - j)` 与 `C(M, n) * ρ_j` 的比值恒等式"或其界；本模块与它们无 import 关系、无陈述重叠。**未在 `main` 上发现重复。**

## 四、生成与复核声明

```
生成模型: deepseek-flash
Harness: DeepSeek Harness
```

- **人工复核范围**（提交方执行）：逐条核对 8 条定理的陈述与证明脚本；核对 `main` 上的去重检索（`lemma_index.py related` + `grep`）；核对静态守卫、目录一致性与链接检查的退出码；核对公理足迹打印输出。**证明正文的逐行数学复核留给代码评审。**
- 示例文件 `lean/Examples/BinomialDescFactorialRatioKitDemo.lean` 端到端调用本模块的主定理、界与子集计数接口（含 `C(7,1) * (10)_3 = 5040 = C(10,4) * (4)_3`、`7 ≤ 13.44`、5 元子集包含 `{0,1}` 的计数 `120` 等具体数值），不是重述常量。

## 五、边界声明

- 本模块只给出**组合恒等式与初等不等式**（二项式系数、下降阶乘、子集计数），**不声称解决任何开放问题**，也不涉及任何公开任务题面、评分或未验收内容。
- 推论 `C(M - j, n - j) ≤ C(M, n) * (n / M) ^ j` 只在 `j ≤ n ≤ M` 下成立（前提已写进每条定理）；`M = 0` 时该式退化为 `j = n = 0` 的 `1 ≤ 1`，证明中单独处理。
- 本模块不引用任何文献结论，不使用任何外部公理；常量只来自 Mathlib。
