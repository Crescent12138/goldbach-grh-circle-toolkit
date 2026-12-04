# Analytic Number Theory (`iwaniec-kowalski-2004-ant-monograph`)

## 1. 元信息与适用定位

- **规范 ID**：`iwaniec-kowalski-2004-ant-monograph`
- **轨道 / 类型**：`classic` / `monograph`
- **作者与出处**：Henryk Iwaniec, Emmanuel Kowalski，*AMS Colloquium Publications* Vol. 53, American Mathematical Society, Providence, RI, 2004（xii + 615 pp. · `Zbl 1059.11001` · `ISBN: 0-8218-3633-1`）
- **核查裁决**：`VERIFIED_WITH_CAVEATS`（现代解析数论百科总纲，与本仓绝大多数圆法/特征/Kloosterman/Kuznetsov 模块一一对应；但全书采用非有效渐近 $O/\ll$ 口径、存在作者勘误表且属版权专著仅收录章节导航）
- **核心假设**：无条件（`unconditional`）及 GRH 专题章节（`grh`），常数**非有效**（`constants_effective: false`）
- **关联本仓障碍与模块**：[`B09-grh-pointwise-single-log-gap`](../../route_barriers_2026.json)、[`B10-even-odd-character-covariance`](../../route_barriers_2026.json)、[`B13-kloosterman-fractions-and-level-gt-half`](../../route_barriers_2026.json) · [`CoprimeRamanujanExponentialKit`](../../../lean/GoldbachCircleToolkit/CoprimeRamanujanExponentialKit.lean)、[`DirichletLRightHalfPlaneKit`](../../../lean/GoldbachCircleToolkit/DirichletLRightHalfPlaneKit.lean)、[`KloostermanDispersionKit`](../../../lean/GoldbachCircleToolkit/KloostermanDispersionKit.lean)、[`KuznetsovHeckeAbstractKit`](../../../lean/GoldbachCircleToolkit/KuznetsovHeckeAbstractKit.lean)、[`WeilDispersionKit`](../../../lean/GoldbachCircleToolkit/WeilDispersionKit.lean)、[`MajorArcGRH`](../../../lean/TwistedPrimeSumGRH/MajorArcGRH.lean)、[`MajorArcSingular`](../../../lean/TwistedPrimeSumGRH/MajorArcSingular.lean)、[`CongruenceVarianceCircleKit`](../../../lean/GoldbachCircleToolkit/CongruenceVarianceCircleKit.lean)、[`MASTER_TECHNIQUES_HANDBOOK.md`](../../MASTER_TECHNIQUES_HANDBOOK.md)

## 2. 核心问题与一页导读

Iwaniec–Kowalski (2004) 是现代解析数论的百科级标准参考书（共 26 章，615 页），以统一的公理化视角打通了古典素数分布、特征与 $L$-函数、大筛法与双线性形式、有限域指数和（Weil / Kloosterman）、Vaughan 与 Linnik 素数分解、自守形式与 Kuznetsov 迹公式、Bombieri–Vinogradov 均值定理以及 Hardy–Littlewood 圆法与哥德巴赫问题。对 `goldbach-grh-circle-toolkit` 而言，本书是最权威的底层概念与定理总索引地图。

## 3. 可复用定理与引理清单（章节—工具箱精确导航表）

| 专著章节（经目录核对） | 核心数学主题与经典定理 | 对应的本仓 Lean 模块 / 文档 |
| :--- | :--- | :--- |
| **Ch. 1–2**: Arithmetic Functions; Elementary Theory of Prime Numbers | Dirichlet 卷积、$\Lambda/\mu$ 恒等式、Chebyshev 初等素数定理 | [`ExplicitChebyshevMertensKit`](../../../lean/GoldbachCircleToolkit/ExplicitChebyshevMertensKit.lean)、[`MoebiusLogDivisorsKit`](../../../lean/GoldbachCircleToolkit/MoebiusLogDivisorsKit.lean) |
| **Ch. 3**: Characters (§3.2–3.4) | Dirichlet 原特征、正交性、Gauss 和与 Ramanujan 和 | [`CoprimeRamanujanExponentialKit`](../../../lean/GoldbachCircleToolkit/CoprimeRamanujanExponentialKit.lean)、[`KloostermanDispersionKit`](../../../lean/GoldbachCircleToolkit/KloostermanDispersionKit.lean) |
| **Ch. 5**: Classical Analytic Theory of $L$-functions (§5.3–5.9) | 零点计数、零点自由区、显式公式、Siegel 定理与 GRH 推论 | [`DirichletLRightHalfPlaneKit`](../../../lean/GoldbachCircleToolkit/DirichletLRightHalfPlaneKit.lean)、[`RectangularResidueContourKit`](../../../lean/GoldbachCircleToolkit/RectangularResidueContourKit.lean)、[`MajorArcGRH`](../../../lean/TwistedPrimeSumGRH/MajorArcGRH.lean) |
| **Ch. 7**: Bilinear Forms and the Large Sieve | 双线性形式对偶原理与算术/加性大筛法不等式 | [`CongruenceVarianceCircleKit`](../../../lean/GoldbachCircleToolkit/CongruenceVarianceCircleKit.lean)、[`LargeValuesRankinSieveKit`](../../../lean/GoldbachCircleToolkit/LargeValuesRankinSieveKit.lean) |
| **Ch. 11–12**: Sums over Finite Fields; Character Sums | Weil 界、Kloosterman 和、Pólya–Vinogradov 与 Burgess 特征和界 | [`WeilDispersionKit`](../../../lean/GoldbachCircleToolkit/WeilDispersionKit.lean)、[`KloostermanDispersionKit`](../../../lean/GoldbachCircleToolkit/KloostermanDispersionKit.lean) |
| **Ch. 13**: Sums over Primes (§13.2–13.5) | Vinogradov 方法、Linnik 恒等式、Vaughan 恒等式与素数指数和 | [`VinogradovReciprocalKit`](../../../lean/GoldbachCircleToolkit/VinogradovReciprocalKit.lean)、[`WeylDifferencingHuaKit`](../../../lean/GoldbachCircleToolkit/WeylDifferencingHuaKit.lean) |
| **Ch. 16**: Sums of Kloosterman Sums (§16.4–16.6) | Poincaré 级数、Maass 形式、Kuznetsov 迹公式与 Kloosterman 和均值 | [`KuznetsovHeckeAbstractKit`](../../../lean/GoldbachCircleToolkit/KuznetsovHeckeAbstractKit.lean)、[`HyperbolicLaplacianKit`](../../../lean/GoldbachCircleToolkit/HyperbolicLaplacianKit.lean) |
| **Ch. 17**: Primes in Arithmetic Progressions (§17.2–17.4) | 双线性等差分布、Bombieri–Vinogradov 与 Barban–Davenport–Halberstam 定理 | [`ArithProgCircleKit`](../../../lean/GoldbachCircleToolkit/ArithProgCircleKit.lean)、[`CongruenceVarianceCircleKit`](../../../lean/GoldbachCircleToolkit/CongruenceVarianceCircleKit.lean) |
| **Ch. 19–20**: The Goldbach Problem; The Circle Method | 不完全 $\Lambda_b$ 函数、Vinogradov 三素数定理、Kloosterman 圆法与 $\delta$-符号 | [`MajorArcSingular`](../../../lean/TwistedPrimeSumGRH/MajorArcSingular.lean)、[`FareySobolevKit`](../../../lean/GoldbachCircleToolkit/FareySobolevKit.lean)、[`MASTER_TECHNIQUES_HANDBOOK.md`](../../MASTER_TECHNIQUES_HANDBOOK.md) |

## 4. 核心证明思路与形式化切入点

1. **公理化与模块化抽象**：本书将解析数论各分支统一提炼为可组合的黑盒接口（例如 Ch. 5 的一般 $L$-函数公理族、Ch. 7 的双线性范数对偶、Ch. 19 用不完全 $\Lambda_b$ 与三线性处理三素数问题），非常契合 Lean 4 按独立 Kit 分层形式化的工程范式。
2. **从本书向显式文献的桥梁**：建议先用本书定位定理骨架与依赖链，随后对需要显式数值常数的环节按需切换到专项显式文献（例如 $\psi/\theta$ 接 [`buthe-2018-analytic-psi-explicit`](./buthe-2018-analytic-psi-explicit.md) / [`fiori-kadiri-swidinsky-2023-psi`](./fiori-kadiri-swidinsky-2023-psi.md)，显式圆法接 [`helfgott-2012-minor-arcs`](./helfgott-2012-minor-arcs.md) / [`helfgott-2013-major-arcs`](./helfgott-2013-major-arcs.md)）。

## 5. 已知勘误、边界局限与排雷警示

- **渐近非有效常数**：本书 Ch. 5（Siegel 定理与零点自由区）、Ch. 17（Bombieri–Vinogradov）及 Ch. 19（三素数定理）均含非有效隐含常数 $O/\ll$，不可直接当作显式数值界引入有限区间验证证明。
- **勘误与符号归一化核对**：由于篇幅庞大（615 页），作者在个人主页维护有专门的勘误表，更正若干印刷符号、因子 $2\pi$ 或指标笔误；将书中 Gauss 和、Kloosterman 和或 Kuznetsov 积分核转写为 Lean 定义前，务必独立验证边界与归一化常数。
- **版权与非营利红线**：AMS Colloquium Publications Vol. 53 受严格出版版权保护；本仓绝不镜像、托管或链接任何非官方扫描 PDF，仅保存独立撰写的章节导航与官方出版商/zbMATH 指针。

## 纸笔核查记录

- **核查日期 / 审校者**：`2026-12-04` · Wave 3A 纸笔与章节对照核查（`Zbl 1059.11001` / `ISBN 0-8218-3633-1` + 目录逐章核实 + 与本仓 Lean 4 模块映射核验）
- **8 项必检结论**：
  - `quantifiers_uniformity`: `PASS` — 各章定理假设与隐含常数依赖下标（如 $\ll_{\varepsilon, A}$）交代清晰；
  - `log_and_boundary_terms`: `PASS` — 显式公式与圆法主次弧阶数完备；
  - `sign_and_parity`: `PASS` — 特征奇偶性、奇异级数及三素数问题均无误用；
  - `effectiveness_clarity`: `CAVEAT` — 全书以渐近 $O/\ll$ 为主，Ch. 5/17/19 涉及 Siegel 定理故非有效，已显式标注；
  - `circularity_hidden_assumptions`: `PASS` — 严格区分无条件结果与 GRH（§5.7–5.8）条件结果；
  - `scaling_edge_cases`: `PASS` — 多尺度截断与双线性区间参数交代清楚；
  - `citation_and_errata`: `CAVEAT` — 已标注作者维护的勘误表与公式归一化复核义务；
  - `empirical_or_formal_check`: `N/A` —  encyclopedic 参考专著；书中核心有限恒等式（如 Ramanujan 和、Gauss 和、Pólya–Vinogradov、Kloosterman 乘性与平方和、Kuznetsov 抽象相位等）已在本仓对应 Lean 4 模块中以纯 Mathlib 形式化验证。

## 7. L3 正文与源码获取指引

- 官方出版商页面（AMS Bookstore）：`https://bookstore.ams.org/coll-53`
- 官方书目索引（zbMATH）：`https://zbmath.org/1059.11001`（`ISBN: 0-8218-3633-1`）
- 版权提示：请通过机构图书馆或官方正版途径查阅原文，本仓严格遵守非营利学术合规红线，不提供任何第三方扫描镜像。
