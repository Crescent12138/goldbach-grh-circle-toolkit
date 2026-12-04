# Approximate formulas for some functions of prime numbers (`rosser-schoenfeld-1962-prime-formulas`)

## 1. 元信息与适用定位

- **规范 ID**：`rosser-schoenfeld-1962-prime-formulas`
- **轨道 / 类型**：`classic` / `journal_paper`
- **作者与出处**：J. Barkley Rosser, Lowell Schoenfeld，*Illinois Journal of Mathematics* 6 (1962), 64–94（`Zbl 0122.05001`）
- **核查裁决**：`VERIFIED_WITH_CAVEATS`（全部显式不等式经 Python 全跳点扫描核验成立，但分段起点阈值如 $17, 113, 285, 286$ 极度紧致且单双侧不对称）
- **核心假设**：无条件（依赖早期有限高度黎曼零点检验 `finite-rh`），**全显式有效常数**（`constants_effective: true`）
- **关联本仓模块**：[`ExplicitChebyshevMertensKit`](../../../lean/GoldbachCircleToolkit/ExplicitChebyshevMertensKit.lean)、[`ChebyshevKernelSieveKit`](../../../lean/GoldbachCircleToolkit/ChebyshevKernelSieveKit.lean)、[`WindowCorrectionKit`](../../../lean/GoldbachCircleToolkit/WindowCorrectionKit.lean)、[`ArithmeticDivisorConstantsKit`](../../../lean/GoldbachCircleToolkit/ArithmeticDivisorConstantsKit.lean)、[`PartialSummationKit`](../../../lean/GoldbachCircleToolkit/PartialSummationKit.lean)、[`MERTENS_PEER_LEARNING`](../../MERTENS_PEER_LEARNING.md)

## 2. 核心问题与一页导读

Rosser 与 Schoenfeld（1962）是显式素数分布（Explicit Prime Number Theory）最常被引用的经典参考手册。作者将有限高度黎曼零点验证（Lehmer 零点表）、无条件显式零点自由区、Chebyshev 显式公式与 Stieltjes / Abel 分部求和整合为一套自洽的数值不等式体系，一次性给出了素数计数函数 $\pi(x)$、Chebyshev 函数 $\theta(x), \psi(x)$、第 $n$ 个素数 $p_n$ 以及 Mertens 倒数和 $\sum_{p \le x} 1/p$ 与乘积 $\prod_{p \le x}(1 - 1/p)$ 的全显式上下界。

在形式化工程中，本文公式常被用作中低段锚点与显式界基准；其 Abel 分部求和转移机制直接对应本仓 [`ExplicitChebyshevMertensKit`](../../../lean/GoldbachCircleToolkit/ExplicitChebyshevMertensKit.lean) 与 [`PartialSummationKit`](../../../lean/GoldbachCircleToolkit/PartialSummationKit.lean)。

## 3. 可复用定理与引理清单

- **素数计数函数 $\pi(x)$ 显式上下界**：
  $$\frac{x}{\log x} < \pi(x) \quad (x \ge 17), \qquad \pi(x) < 1.25506\,\frac{x}{\log x} \quad (x > 1).$$
  其中上界常数 `1.25506` 在 $x = 113$ 处几乎取等（$\pi(113)\log(113)/113 = 1.25505871\dots$）。
- **Chebyshev 函数 $\theta(x), \psi(x)$ 全局线性上界**：
  $$\theta(x) < 1.01624\,x \quad (x > 0), \qquad \psi(x) < 1.03883\,x \quad (x > 0).$$
  其中 $\psi(x)/x$ 的全局峰值同样取于 $x = 113$（`1.03882058...`）；$\theta(x)/x$ 的大范围峰值更接近 $1$，在后续 Rosser–Schoenfeld (1975) 与 Schoenfeld (1976) 中进一步收紧。
- **Mertens 素数倒数和显式误差界**：
  记 Meissel–Mertens 常数 $B = M_0 = \gamma + \sum_p (\log(1 - 1/p) + 1/p) \approx 0.2614972128\dots$，则
  $$\log\log x + B - \frac{1}{2(\log x)^2} < \sum_{p \le x} \frac{1}{p} \quad (x > 1), \qquad \sum_{p \le x} \frac{1}{p} < \log\log x + B + \frac{1}{2(\log x)^2} \quad (x \ge 286).$$
  合写双侧界 $\left|\sum_{p \le x} 1/p - \log\log x - B\right| \le \frac{1}{2(\log x)^2}$ 严格要求 **$x \ge 286$**。
- **Mertens 乘积显式误差界**：
  记 $\gamma \approx 0.5772156649\dots$，则
  $$\frac{e^{-\gamma}}{\log x}\left(1 - \frac{1}{2(\log x)^2}\right) < \prod_{p \le x}\left(1 - \frac{1}{p}\right) \quad (x \ge 285), \qquad \prod_{p \le x}\left(1 - \frac{1}{p}\right) < \frac{e^{-\gamma}}{\log x}\left(1 + \frac{1}{2(\log x)^2}\right) \quad (x > 1).$$

## 4. 核心证明思路与形式化切入点

1. **分部求和统一框架**：先从有限高度零点 + 显式公式得到 $\theta(x) - x$ 与 $\psi(x) - x$ 的分段误差包络，再通过 Riemann–Stieltjes 积分（Abel 分部求和）把 $\theta(x)$ 的误差统一传递至 $\pi(x)$、$\sum_{p \le x} 1/p$ 与 $\prod_{p \le x}(1 - 1/p)$，最后用小区间逐素数检验封口。
2. **与本仓工具的精确衔接**：
   - [`ExplicitChebyshevMertensKit`](../../../lean/GoldbachCircleToolkit/ExplicitChebyshevMertensKit.lean) 已以纯 Mathlib 形式化 `primeRecipSumIoc_abel_eq`、`mertens_absolute_from_div_log_envelope` 与 `strictSupportSum_bounds_iff_endpoints`（将连续区间 $[a,b]$ 的阶跃函数检验严格化简为有限跳点与端点检验）；
   - [`ArithmeticDivisorConstantsKit`](../../../lean/GoldbachCircleToolkit/ArithmeticDivisorConstantsKit.lean) 的 `mertensPrimeSeries_summable` 保证了 $B = M_0$ 定义级数的绝对收敛性。

## 5. 已知勘误、边界局限与排雷警示

- **高危边界 1（$x = 17$ 与 $x = 286$ 不可松动）**：
  - $\pi(x) > x/\log x$ 在 $x = 17^-$ 处严格失败（$6 < 17/\log 17 = 6.000254$）；
  - $\sum_{p \le x} 1/p \le \log\log x + B + \frac{1}{2(\log x)^2}$ 在 $x = 285$ 处严格失败（`0.01584922 > 0.01564914`），精确穿越点位于 $x \approx 285.33$，因此整数起效点必须写 $x \ge 286$；
  - 对应 Mertens 乘积下界在 $x = 284$ 处失败（`-0.01608885 < -0.01566862`），起效于 $x \ge 285$。
- **高危边界 2（$x = 113$ 处的刀尖裕度）**：`1.25506` 与 `1.03883` 分别仅比 $x = 113$ 处的真实值高出 `1.3e-6` 与 `9.4e-6`；在 Lean 数值封口中必须以足够高的区间精度（如 `ChebyshevKernelSieveKit` 的 64-bit 网格）处理 $x = 113$ 附近。
- **现代高精度替代边界**：当任务目标为 $x \ge 10^{15}$ 上 $O(10^{-6}/\log x)$ 级 Mertens 误差（详见本仓 [`MERTENS_PEER_LEARNING`](../../MERTENS_PEER_LEARNING.md)）时，1962 的 $\frac{1}{2(\log x)^2}$ 常数过宽，须结合 `buthe-2018-analytic-psi-explicit`、Axler (2018)、BKLNW (2021) 或 `schoenfeld-1976-chebyshev-bounds`（RH）。

## 纸笔核查记录

- **核查日期 / 审校者**：`2026-12-04` · Wave 2 Batch A 纸笔核查（zbMATH `Zbl 0122.05001` + `verify_batch_a.py` 在 $[2, 300{,}000]$ 全部整数左右极限扫描）
- **8 项必检结论**：
  - `quantifiers_uniformity`: `PASS` — 各项显式界均给出明确的区间量词（$x > 0$ / $x > 1$ / $x \ge 17$ / $x \ge 285$ / $x \ge 286$）；
  - `log_and_boundary_terms`: `CAVEAT` — 单侧与双侧阈值存在明显不对称，且 $17^-$、$285$、$113$ 极紧，引用时必须逐字核对起效下限；
  - `sign_and_parity`: `PASS` — 全部正负号与左右极限方向完全自洽；
  - `effectiveness_clarity`: `PASS` — 全部常数完全显式有效；
  - `circularity_hidden_assumptions`: `PASS` — 显式标明小高度零点验证输入，无隐含 RH；
  - `scaling_edge_cases`: `CAVEAT` — 素数跳点左极限（如 $17^-$）与紧邻素数后（$283 \to 285$）为最坏边界，已逐点检验；
  - `citation_and_errata`: `PASS` — 主定理经后续 Rosser–Schoenfeld (1975) 与 Schoenfeld (1976) 延续强化，无推翻性错误；
  - `empirical_or_formal_check`: `PASS` — `verify_batch_a.py` 对 $[2, 300{,}000]$ 全跳点左右极限实测：
    - $\pi(x) > x/\log x$：最后失败点 `(17, left)`（$6 \le 6.000254$），$x \ge 17$ 违例数 `0`；
    - $\max \pi(x)\log(x)/x = 1.25505871$（取于 $x = 113$，严格小于 `1.25506`）；
    - $\max \theta(x)/x = 0.99880670$（$[2, 300{,}000]$ 内取于 $x = 230{,}393$，严格小于 `1.01624`）；
    - $\max \psi(x)/x = 1.03882058$（取于 $x = 113$，严格小于 `1.03883`）；
    - Mertens 倒数和：下界在 $[2, 300{,}000]$ 零违例；上界最后失败点 $x = 285.00$（`diff = 0.01584922 > 0.01564914`），$x = 285.50$ 起通过（`0.01553916 <= 0.01563944`），$x \ge 286$ 最大归一化比值 `0.974407`（取于 $286^-$）；
    - Mertens 乘积：上界零违例；下界最后失败点 $x = 284$（`-0.01608885 < -0.01566862`），$x \ge 286$ 最大归一化比值 `0.951170`（取于 $286^-$）。

## 7. L3 正文与源码获取指引

- zbMATH 书目页：`https://zbmath.org/0122.05001`（*Illinois J. Math.* 6 (1962), 64–94）。
- 查询获取计划：`python scripts/lit_fetch.py --id rosser-schoenfeld-1962-prime-formulas`（非营利 MIT/Apache-2.0 兼容独立摘要，不镜像原始 PDF）。
- 本仓关联指南：[`docs/MERTENS_PEER_LEARNING.md`](../../MERTENS_PEER_LEARNING.md) 与 [`lean/GoldbachCircleToolkit/ExplicitChebyshevMertensKit.lean`](../../../lean/GoldbachCircleToolkit/ExplicitChebyshevMertensKit.lean)。
