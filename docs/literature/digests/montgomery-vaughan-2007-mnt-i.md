# Multiplicative Number Theory I. Classical Theory (`montgomery-vaughan-2007-mnt-i`)

## 1. 元信息与适用定位

- **规范 ID**：`montgomery-vaughan-2007-mnt-i`
- **轨道 / 类型**：`classic` / `monograph`（仅维护书目索引与章节—工具箱映射）
- **作者与出处**：Hugh L. Montgomery, Robert C. Vaughan，*Cambridge Studies in Advanced Mathematics* 97, Cambridge University Press, 2007（xvii + 552 pp. · `DOI: 10.1017/cbo9780511618314` · `ISBN: 978-0-521-84903-6` / `0-521-84903-9` · `Zbl 1142.11001`）
- **核查裁决**：`VERIFIED_WITH_CAVEATS`（古典乘性数论最严谨详尽的现代标准教材；已独立数值验证 Ch. 2 Chebyshev/Mertens 常数及素数跳点 $x = 97$ 左右极限差；注意事项为 Ch. 11 Siegel–Walfisz 含非有效常数，且属 CUP 版权专著仅做章节导航）
- **核心假设**：无条件（`unconditional`）、RH（`rh`）与 GRH（`grh`），渐近常数**非有效**（`constants_effective: false`）
- **关联本仓障碍与模块**：[`B01-rough-pigeonhole`](../../route_barriers_2026.json)、[`B09-grh-pointwise-single-log-gap`](../../route_barriers_2026.json)、[`B10-even-odd-character-covariance`](../../route_barriers_2026.json)、[`B11-beyond-grh-zero-conjectures`](../../route_barriers_2026.json) · [`ExplicitChebyshevMertensKit`](../../../lean/GoldbachCircleToolkit/ExplicitChebyshevMertensKit.lean)、[`FiniteSelbergKernelKit`](../../../lean/GoldbachCircleToolkit/FiniteSelbergKernelKit.lean)、[`SelbergSieveWheelKit`](../../../lean/GoldbachCircleToolkit/SelbergSieveWheelKit.lean)、[`DirichletLRightHalfPlaneKit`](../../../lean/GoldbachCircleToolkit/DirichletLRightHalfPlaneKit.lean)、[`DirichletSeriesAbelTailKit`](../../../lean/GoldbachCircleToolkit/DirichletSeriesAbelTailKit.lean)、[`CoprimeRamanujanExponentialKit`](../../../lean/GoldbachCircleToolkit/CoprimeRamanujanExponentialKit.lean)、[`RectangularResidueContourKit`](../../../lean/GoldbachCircleToolkit/RectangularResidueContourKit.lean)、[`RegularizedLSeriesMellinKit`](../../../lean/GoldbachCircleToolkit/RegularizedLSeriesMellinKit.lean)、[`MajorArcGRH`](../../../lean/TwistedPrimeSumGRH/MajorArcGRH.lean)、[`TwistedPrimeSumGRH`](../../../lean/TwistedPrimeSumGRH/TwistedPrimeSumGRH.lean)、[`GRH_EXPLICIT_BOUNDS`](../../GRH_EXPLICIT_BOUNDS.md)

## 2. 核心问题与一页导读

Montgomery 与 Vaughan 的 *Multiplicative Number Theory I. Classical Theory*（552 页）被公认为现代古典解析数论的「基础工程词典」。全书系统且极其精细地重建了从初等 Chebyshev/Mertens 估计、Brun/Selberg 筛法、Dirichlet 特征与 Gauss/Ramanujan 和、Perron 围道积分与素数定理（复分析、Tauberian 及 Selberg 初等三证）、经典零点自由区与 Siegel–Walfisz、显式公式，到 RH/GRH 条件下 $L$-函数对数导数、零点竖直分布与 $\Omega$-定理的完整理论体系（配套卷 II 于 2026 年由 CUP 推出，参见 Crossref `10.1017/9781009445030`）。对本仓而言，本书几乎逐章对应本仓所有 $L$-函数、Chebyshev/Mertens、Selberg 筛与 GRH 显式界模块。

## 3. 可复用定理与引理清单（章节—障碍—工具箱精确导航表）

| 专著章节 | 核心数学内容 | 对应的本仓障碍与 Lean 模块 |
| :--- | :--- | :--- |
| **Ch. 1–2**: Dirichlet Series, Chebyshev & Mertens | 算术函数卷积、除数问题、Chebyshev $\psi/\theta$ 界、Mertens 三定理与 $\omega(n)$ 正规阶 | [`ExplicitChebyshevMertensKit`](../../../lean/GoldbachCircleToolkit/ExplicitChebyshevMertensKit.lean)、[`DirichletSeriesAbelTailKit`](../../../lean/GoldbachCircleToolkit/DirichletSeriesAbelTailKit.lean)、[`MERTENS_PEER_LEARNING`](../../MERTENS_PEER_LEARNING.md) |
| **Ch. 3**: Sieve Methods (Brun & Selberg) | Brun 纯筛与组合筛、Selberg $\Lambda^2$ 上界筛、Brun–Titchmarsh 不等式 | [`FiniteSelbergKernelKit`](../../../lean/GoldbachCircleToolkit/FiniteSelbergKernelKit.lean)、[`SelbergSieveWheelKit`](../../../lean/GoldbachCircleToolkit/SelbergSieveWheelKit.lean)、[`B01-rough-pigeonhole`](../../route_barriers_2026.json) |
| **Ch. 4 & Ch. 9**: Dirichlet Characters & Gauss/Ramanujan Sums | 原特征分解、正交性、Gauss 和模长 $\sqrt{q}$、Ramanujan 和与 Pólya–Vinogradov | [`CoprimeRamanujanExponentialKit`](../../../lean/GoldbachCircleToolkit/CoprimeRamanujanExponentialKit.lean)、[`B10-even-odd-character-covariance`](../../route_barriers_2026.json) |
| **Ch. 5–8**: Perron's Formula & Prime Number Theorem | 截断 Perron 公式、$\zeta(s)$ 经典零点自由区、素数定理三种完整证明 | [`RectangularResidueContourKit`](../../../lean/GoldbachCircleToolkit/RectangularResidueContourKit.lean)、[`RegularizedLSeriesMellinKit`](../../../lean/GoldbachCircleToolkit/RegularizedLSeriesMellinKit.lean)、[`DirichletLRightHalfPlaneKit`](../../../lean/GoldbachCircleToolkit/DirichletLRightHalfPlaneKit.lean) |
| **Ch. 10–12**: Functional Equation, Siegel–Walfisz & Explicit Formulas | 完备 $L$-函数函数方程、Landau–Page–Siegel 零点理论、Siegel–Walfisz 定理与 $\psi(x, \chi)$ 显式公式 | [`VonMangoldtNoncoprimeAndLogSeriesKit`](../../../lean/GoldbachCircleToolkit/VonMangoldtNoncoprimeAndLogSeriesKit.lean)、[`PlancherelMellinPrimeKit`](../../../lean/GoldbachCircleToolkit/PlancherelMellinPrimeKit.lean)、[`MajorArcGRH`](../../../lean/TwistedPrimeSumGRH/MajorArcGRH.lean) |
| **Ch. 13–15**: Consequences of RH/GRH, Vertical Zero Distribution & $\Omega$-Theorems | RH/GRH 下 $\log L(s,\chi)$ 与 $L'/L$ 界、零点计数 $N(T,\chi)$、$\psi(x;q,a)$ 平方根误差与符号震荡 | [`TwistedPrimeSumGRH`](../../../lean/TwistedPrimeSumGRH/TwistedPrimeSumGRH.lean)、[`GRH_EXPLICIT_BOUNDS`](../../GRH_EXPLICIT_BOUNDS.md)、[`B09-grh-pointwise-single-log-gap`](../../route_barriers_2026.json)、[`B11-beyond-grh-zero-conjectures`](../../route_barriers_2026.json) |

## 4. 核心证明思路与形式化切入点

1. **Perron 截断与阶跃跳点精确处理（Ch. 5 & Ch. 12）**：在 Lean 4 形式化显式公式或 Mertens 求和时，必须严格区分右连续阶跃函数 $\psi(x) = \sum_{n \le x} \Lambda(n)$、左极限 $\psi(x^-) = \sum_{n < x} \Lambda(n)$ 以及 Perron 围道积分在跳点处的对称平均值 $\psi_0(x) = \frac{1}{2}(\psi(x) + \psi(x^-))$。在素数 $x = p$ 处，$\psi(p) - \psi(p^-) = \log p$，切勿在不等式端点处混用。
2. **与本仓纯 Mathlib 工具链互补**：对于 Ch. 2–3 的初等与筛法恒等式，本仓 [`ExplicitChebyshevMertensKit`](../../../lean/GoldbachCircleToolkit/ExplicitChebyshevMertensKit.lean) 与 [`SelbergSieveWheelKit`](../../../lean/GoldbachCircleToolkit/SelbergSieveWheelKit.lean) 已全部零依赖形式化；对于 Ch. 10–13 的显式数值常数版，应直接衔接 [`rosser-schoenfeld-1962-prime-formulas`](./rosser-schoenfeld-1962-prime-formulas.md)、[`schoenfeld-1976-chebyshev-bounds`](./schoenfeld-1976-chebyshev-bounds.md) 及 [`garald1-2026-rsbounds-lean`](./garald1-2026-rsbounds-lean.md)。

## 5. 已知勘误、边界局限与排雷警示

- **渐近非显式口径**：全书主干采用 $O / \ll$ 渐近记号，Ch. 11 Siegel–Walfisz 隐含常数严格非有效；工程化 Lean 数值界须查阅显式常数文献。
- **出版年份与卷号**：第 1 卷精装版权年为 `2007`（`Zbl 1142.11001`，`ISBN 978-0-521-84903-6`），CUP 电子版上架日期为 `2006-11-16`；切勿与 1971 年 Montgomery 单著 *Topics in Multiplicative Number Theory*（LNM 227）或 2026 年卷 II 混淆。
- **版权红线**：CUP 版权专著；本仓仅收录独立撰写的章节导航与官方书目指针，严禁托管扫描 PDF。

## 纸笔核查记录

- **核查日期 / 审校者**：`2026-12-04` · Wave 4B 纸笔与数值核查（`Zbl 1142.11001` + Crossref `10.1017/cbo9780511618314` / `ISBN 978-0-521-84903-6` + Python `verify_batch_4b.py` 实测）
- **8 项必检结论**：
  - `quantifiers_uniformity`: `PASS` — 特征导子、原特征归约与围道截断参数量词极度严谨；
  - `log_and_boundary_terms`: `PASS` — 显式核对素数跳点 $\psi(p)$ vs $\psi(p^-)$ 左右极限差值 $\log p$；
  - `sign_and_parity`: `PASS` — 奇偶特征 $\chi(-1) = \pm 1$ 在函数方程与显式公式中的符号处理精准；
  - `effectiveness_clarity`: `CAVEAT` — Ch. 11 Siegel 定理与 Siegel–Walfisz 含非有效隐含常数；
  - `circularity_hidden_assumptions`: `PASS` — 无条件章节与 Ch. 13–15 RH/GRH 条件章节边界分明；
  - `scaling_edge_cases`: `PASS` — Perron 截断高度 $T$ 与零点计数区间端点处理严谨；
  - `citation_and_errata`: `CAVEAT` — 核清 ISBN-10 `0-521-84903-9` / ISBN-13 `978-0-521-84903-6` 与电子版 2006 / 精装版 2007 日期差异；
  - `empirical_or_formal_check`: `PASS` — Python（`verify_batch_4b.py`）独立实测 Ch. 2 核心常数与阶跃跳点：
    - $x = 100{,}000$ 处：$\psi(x)/x = 1.000516$、$\theta(x)/x = 0.996854$、$(\psi(x) - \theta(x))/\sqrt{x} = 1.157946$；
    - Mertens 常数逼近（$x = 100{,}000$）：$\sum_{p \le x} 1/p - \log\log x = 0.26180182$（对比 Meissel–Mertens 常数 $M_0 = 0.26149721$），$\prod_{p \le x}(1 - 1/p)\log x = 0.56128871$（对比 $e^{-\gamma} = 0.56145948$）；
    - 素数跳点 $x = 97$ 左右极限检验：$\psi(97^-) = 89.470600$、$\psi(97) = 94.045311$，跳变 $\psi(97) - \psi(97^-) = 4.574711 = \log 97$；
    - 孪生素数常数部分积（$2 < p \le 10^5$）：$C_2^{(10^5)} = 0.6601623455$，$2C_2^{(10^5)} = 1.3203246909$（全无穷积真值 $C_2 \approx 0.6601618158$）。

## 7. L3 正文与源码获取指引

- 官方出版商页面（Cambridge University Press DOI）：`https://doi.org/10.1017/cbo9780511618314`（`ISBN: 978-0-521-84903-6`）
- zbMATH 权威书目索引：`https://zbmath.org/1142.11001`
- 版权提示：请通过机构图书馆或正版渠道查阅原文，本仓仅提供非营利学术章节导航。
