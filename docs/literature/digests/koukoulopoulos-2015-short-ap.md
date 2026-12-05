# Primes in short arithmetic progressions (`koukoulopoulos-2015-short-ap`)

## 1. 元信息与适用定位

- **规范 ID**：`koukoulopoulos-2015-short-ap`
- **轨道 / 类型**：`classic` / `journal_paper`
- **作者与出处**：Dimitris Koukoulopoulos，*International Journal of Number Theory* 11 (2015), no. 5, 1499–1521（DOI [`10.1142/s1793042115400035`](https://doi.org/10.1142/s1793042115400035)，[`arXiv:1405.6592v2`](https://arxiv.org/abs/1405.6592)，21 页）
- **核查裁决**：`VERIFIED_SOUND`（IJNT 2015 正式发表经典，几乎所有模与窗口下的 $x^{1/6+\varepsilon}$ 渐近与 $x^{1/15+\varepsilon}$ 存在性界严谨无误；使用时须严守双重「几乎所有」量词与非有效常数边界）
- **核心假设**：无条件（`unconditional`）
- **关联本仓障碍与模块**：[`B13-kloosterman-fractions-and-level-gt-half`](../../route_barriers_2026.json) · [`ArithProgCircleKit`](../../../lean/GoldbachCircleToolkit/ArithProgCircleKit.lean)、[`ApBlockSieveTrimKit`](../../../lean/GoldbachCircleToolkit/ApBlockSieveTrimKit.lean)、[`CongruenceVarianceCircleKit`](../../../lean/GoldbachCircleToolkit/CongruenceVarianceCircleKit.lean)、[`LargeValuesRankinSieveKit`](../../../lean/GoldbachCircleToolkit/LargeValuesRankinSieveKit.lean)

## 2. 核心问题与一页导读

经典的短区间素数定理在逐点意义下受限于零点密度估计：Huxley (1972) 达到 $h > x^{7/12+\varepsilon}$，即使在 2024 年 Guth–Maynard 突破 Ingham 障碍后逐点指数也仅推进至 $h > x^{17/30+\varepsilon}$。而在众多圆法、高阶矩与共享窗口剩余类质量问题中，我们只需要**对绝大多数模 $q \le Q$ 与绝大多数区间起点 $y \le x$** 控制短区间 $(y, y+h]$ 内各既约等差数列 $a \pmod q$ 的素数分布。

本文无条件证明：只要 $h > x^{1/6+\varepsilon}$ 且 $Q$ 满足关于 $h, x$ 的显式上界，则对绝大多数模 $q \le Q$ 与绝大多数 $y \le x$，每个既约等差数列 $a \pmod q$ 在 $(y, y+h]$ 内均获得渐近预期数量的素数；若仅要求每个既约剩余类包含**至少一个素数**，窗口与模长条件可进一步放宽至 $1 \le Q^2 \le h / x^{1/15+\varepsilon}$。上游 `goldbach-proofs` 已在 `CubicSharedWindowResidueMass` 中直接引用本文（见 [`COMMUNITY_TOOLS_CATALOG.md`](../../tooling/COMMUNITY_TOOLS_CATALOG.md)）。

## 3. 可复用定理与引理清单

- **渐近短等差数列定理**：对 $h > x^{1/6+\varepsilon}$ 及满足显式上界条件的 $Q$，除极少数例外模 $q \le Q$ 与极少数例外起点 $y \le x$ 外，每个既约类 $a \pmod q$ 满足
  $$\psi(y + h; q, a) - \psi(y; q, a) \sim \frac{h}{\varphi(q)}.$$
- **存在性短等差数列定理**：在更短窗口与更大模长范围 $1 \le Q^2 \le h / x^{1/15+\varepsilon}$ 内，对绝大多数 $q \le Q$ 与绝大多数 $y \le x$，每个既约剩余类 $a \pmod q$ 在 $(y, y+h]$ 中均至少含有一个素数。
- **与本仓模块的对应**：本仓 [`ArithProgCircleKit`](../../../lean/GoldbachCircleToolkit/ArithProgCircleKit.lean)、[`ApBlockSieveTrimKit`](../../../lean/GoldbachCircleToolkit/ApBlockSieveTrimKit.lean) 与 [`CongruenceVarianceCircleKit`](../../../lean/GoldbachCircleToolkit/CongruenceVarianceCircleKit.lean) 提供等差数列一致 Vaughan Type-I、分块筛裁剪及模方差框架；[`LargeValuesRankinSieveKit`](../../../lean/GoldbachCircleToolkit/LargeValuesRankinSieveKit.lean) 则覆盖零点密度与大值对偶底层工具。

## 4. 核心证明思路与形式化切入点

1. **零点密度与均值方差耦合**：将短区间等差数列误差按 Dirichlet 特征展开为 $L$-函数非平凡零点和，通过对 $y \le x$ 取均方并结合对 $q \le Q$ 求和，利用大筛法、Halász–Montgomery 大值估计与零点密度界大幅削减高零点贡献，从而将逐点 $7/12$（或 $17/30$）瓶颈骤降至几乎所有情形下的 $1/6$。
2. **从渐近到存在性的筛法下压**：在存在性定理中不强求精确主项渐近，利用加权筛/零点排斥控制例外窗口与模长，使临界指数进一步下压至 $1/15$（对模长给出 $Q^2 \le h / x^{1/15+\varepsilon}$）。
3. **形式化切入点**：短区间等差数列二阶方差对 $y$ 的 Plancherel / Gallagher 转化与本仓 [`FejerSamplingKit`](../../../lean/GoldbachCircleToolkit/FejerSamplingKit.lean)、[`CongruenceVarianceCircleKit`](../../../lean/GoldbachCircleToolkit/CongruenceVarianceCircleKit.lean) 高度契合，可先独立形式化从特征方差到大多数 $(y, q)$ 例外集上界的抽象归约步。

## 5. 已知勘误、边界局限与排雷警示

- **严防量词越界**：本文所有 $x^{1/6+\varepsilon}$ 与 $x^{1/15+\varepsilon}$ 指数均严格受「大多数模 $q \le Q$ 且大多数 $y \le x$」双重几乎所有量词约束，**绝不能在固定单点 $y$ 或固定单个目标模 $q$（如固定 $q = N$ 的强哥猜归约，关联 [`B13-kloosterman-fractions-and-level-gt-half`](../../route_barriers_2026.json)）处直接调用**。
- **非有效常数**：所有 $\ll_\varepsilon$ 隐含常数与可能存在的 Siegel 零点相关常数均非显式有效（`constants_effective: false`）。
- **无已知重大勘误**：`arXiv:1405.6592v2`（2015-10-19，21 页）为 IJNT 最终出版版。

## 纸笔核查记录

- **核查日期 / 审校者**：`2026-12-04` · Wave 3B 核查（IJNT 2015 DOI `10.1142/s1793042115400035` + `arXiv:1405.6592v2` 官方元数据核对 + `verify_batch_3b.py` 指数对照与经验窗口抽验）
- **Python 实测复算结果（`verify_batch_3b.py`）**：
  - **短区间指数精确有理对照**：
    - Huxley (1972) 逐点界：`7/12 = 0.583333`；
    - Guth–Maynard (2024) 逐点界：`17/30 = 0.566667`；
    - Koukoulopoulos (2015) 几乎所有 $(y, q)$ 渐近界：`1/6 = 0.166667`（较 Huxley 节省 `5/12 = 0.416667`，较 Guth–Maynard 节省 `2/5 = 0.400000`）；
    - Koukoulopoulos (2015) 几乎所有 $(y, q)$ 存在性界（$Q = 1$）：`1/15 = 0.066667`。
  - **经验短窗口既约类全覆盖抽验**（$x = 100{,}000$，$h = 500$，抽样 `99` 个窗口 $(y, y+500]$）：对 $q \in \{3, 4, 5, 6, 8, 12\}$，全部既约剩余类在 `99/99 (100.0%)` 窗口中均至少命中 1 个素数。
- **8 项必检结论**：
  - `quantifiers_uniformity`: `PASS` — 清晰区分「大多数 $q \le Q$ 与大多数 $y \le x$」与逐点界，并给出 $Q$ 关于 $h, x$ 的显式约束；
  - `log_and_boundary_terms`: `PASS` — $\varepsilon$ 幂次吸收对数因子且无边界歧义；
  - `sign_and_parity`: `N/A` — 素数在等差数列中的分布定理；
  - `effectiveness_clarity`: `CAVEAT` — $\varepsilon$-依赖隐含常数非显式有效；
  - `circularity_hidden_assumptions`: `PASS` — 完全无条件；
  - `scaling_edge_cases`: `PASS` — 明确区分渐近区间 $h > x^{1/6+\varepsilon}$ 与存在性区间 $1 \le Q^2 \le h/x^{1/15+\varepsilon}$；
  - `citation_and_errata`: `PASS` — IJNT 2015 正式发表并匹配 `arXiv:1405.6592v2`（DOI `10.1142/s1793042115400035`）；
  - `empirical_or_formal_check`: `PASS` — 指数精确有理对照及经验短窗口覆盖率实测全通，且上游 `CubicSharedWindowResidueMass` 已引用。

## 7. L3 正文与源码获取指引

```bash
python scripts/lit_fetch.py --id koukoulopoulos-2015-short-ap --source-kind latex_src --out .cache/literature --download
```
- 官方源码：`https://arxiv.org/e-print/1405.6592`（v2, 2015-10-19, 21 页）
- 出版方 DOI：`https://doi.org/10.1142/s1793042115400035`
