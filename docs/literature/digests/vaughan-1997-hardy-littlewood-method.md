# The Hardy-Littlewood Method (`vaughan-1997-hardy-littlewood-method`)

## 1. 元信息与适用定位

- **规范 ID**：`vaughan-1997-hardy-littlewood-method`
- **轨道 / 类型**：`classic` / `monograph`（仅维护书目索引与章节—工具箱映射）
- **作者与出处**：Robert C. Vaughan，*Cambridge Tracts in Mathematics* 125, Cambridge University Press, 2nd ed., 1997（vii + 232 pp. · `DOI: 10.1017/cbo9780511470929` · `ISBN: 978-0-521-57347-4` · `Zbl 0868.11046`）
- **核查裁决**：`VERIFIED_WITH_CAVEATS`（圆法最精炼权威的标准教材第 2 版，已用 Python 零误差独立复算 Ch. 3 核心 Vaughan 恒等式；注意事项在于 Ch. 3 哥猜主弧沿用非有效 Siegel–Walfisz 定理，且属 CUP 版权专著仅做章节导航）
- **核心假设**：无条件（`unconditional`），常数**非有效**（`constants_effective: false`）
- **关联本仓障碍与模块**：[`B09-grh-pointwise-single-log-gap`](../../route_barriers_2026.json)、[`B12-green-tao-and-moments`](../../route_barriers_2026.json)、[`P01-lemma-M-liouville-prime-multipliers`](../../route_barriers_2026.json) · [`FareySobolevKit`](../../../lean/GoldbachCircleToolkit/FareySobolevKit.lean)、[`VinogradovReciprocalKit`](../../../lean/GoldbachCircleToolkit/VinogradovReciprocalKit.lean)、[`WeylDifferencingHuaKit`](../../../lean/GoldbachCircleToolkit/WeylDifferencingHuaKit.lean)、[`ArithProgCircleKit`](../../../lean/GoldbachCircleToolkit/ArithProgCircleKit.lean)、[`PrescribedResiduePacketsAC`](../../../lean/GoldbachCircleToolkit/PrescribedResiduePacketsAC.lean)、[`CongruenceVarianceCircleKit`](../../../lean/GoldbachCircleToolkit/CongruenceVarianceCircleKit.lean)、[`MASTER_TECHNIQUES_HANDBOOK`](../../MASTER_TECHNIQUES_HANDBOOK.md)

## 2. 核心问题与一页导读

R. C. Vaughan 的 *The Hardy-Littlewood Method*（第 2 版，CTM 125，232 页）是学习与形式化 Hardy–Littlewood 圆法的黄金标准教材。相比 1981 年第 1 版，第 2 版保留了极其精炼的 Waring 问题与哥德巴赫问题核心章节，并增补了 Wooley 光滑数高效差分（efficient differencing）新章。对本仓哥德巴赫形式化任务而言，**第 3 章（Goldbach's Problem）**是最直接的蓝本：它用 Vaughan 本人 1977 年发明的组合恒等式（[`vaughan-1977-trigonometric-sums`](./vaughan-1977-trigonometric-sums.md)）一举取代 Vinogradov 1937 年繁琐的双线性筛法，一站式导出无条件素数指数和次弧估计、Vinogradov 三素数定理以及无条件几乎所有偶数二元哥猜定理 $E(X) \ll_A X / (\log X)^A$。

## 3. 可复用定理与引理清单（章节—障碍—工具箱精确导航表）

| 专著章节（第 2 版） | 核心数学内容 | 对应的本仓障碍、文献与 Lean 模块 |
| :--- | :--- | :--- |
| **Ch. 2**: Weyl's Inequality and Hua's Lemma | Weyl 差分法、Weyl 指数和不等式、Hua 引理（$2^k$ 阶矩）与倒数和引理 | [`WeylDifferencingHuaKit`](../../../lean/GoldbachCircleToolkit/WeylDifferencingHuaKit.lean)、[`VinogradovReciprocalKit`](../../../lean/GoldbachCircleToolkit/VinogradovReciprocalKit.lean) |
| **Ch. 3**: Goldbach's Problem | **Vaughan 恒等式**、无条件素数指数和次弧估计（Thm 3.1）、三素数定理（Thm 3.2）与**几乎所有偶数二元哥猜** $E(X) \ll_A X (\log X)^{-A}$ | [`PrescribedResiduePacketsAC`](../../../lean/GoldbachCircleToolkit/PrescribedResiduePacketsAC.lean)、[`ArithProgCircleKit`](../../../lean/GoldbachCircleToolkit/ArithProgCircleKit.lean)、[`CongruenceVarianceCircleKit`](../../../lean/GoldbachCircleToolkit/CongruenceVarianceCircleKit.lean)、[`estermann-1938-goldbach-almost-all`](./estermann-1938-goldbach-almost-all.md)、[`van-der-corput-1937-goldbach-presque-tous`](./van-der-corput-1937-goldbach-presque-tous.md) |
| **Ch. 4**: Major Arcs & Singular Series / Integral | 主弧局部近似、Ramanujan 和展开、奇异级数欧拉积与奇异积分 | [`FareySobolevKit`](../../../lean/GoldbachCircleToolkit/FareySobolevKit.lean)、[`CoprimeRamanujanExponentialKit`](../../../lean/GoldbachCircleToolkit/CoprimeRamanujanExponentialKit.lean)、[`MajorArcGRH`](../../../lean/TwistedPrimeSumGRH/MajorArcGRH.lean) |
| **Ch. 5 & Ch. 12**: Vinogradov Mean Value & Wooley's Method | Vinogradov 均值定理（$p$-adic 迭代）与第 2 版新增的 Wooley 光滑数 $G(k)$ 上界 | [`PolynomialEnergyKit`](../../../lean/GoldbachCircleToolkit/PolynomialEnergyKit.lean)、[`MASTER_TECHNIQUES_HANDBOOK`](../../MASTER_TECHNIQUES_HANDBOOK.md) |

## 4. 核心证明思路与形式化切入点

1. **Ch. 3 Vaughan 恒等式的标准形式**：对参数 $U, V \ge 1$ 与一切 $n > U$，
   $$\Lambda(n) = \sum_{\substack{d \mid n \\ d \le V}} \mu(d)\log\frac{n}{d} - \sum_{\substack{m d r = n \\ m \le U,\; d \le V}} \Lambda(m)\mu(d) - \sum_{\substack{m k = n \\ m > U,\; k > V}} \Lambda(m)\!\left(\sum_{\substack{d \mid k \\ d \le V}} \mu(d)\right).$$
   前两项为线性（Type I）和，直接用几何级数求和与 Vinogradov 倒数和估计；第三项为双线性（Type II）和，以 Cauchy–Schwarz + 倒数和控制，给出经典次弧界（Thm 3.1）：当 $|\alpha - a/q| \le q^{-2}$、$(a, q) = 1$ 时，
   $$\sum_{n \le X} \Lambda(n)\, e(\alpha n) \ll (\log X)^4 \bigl(X q^{-1/2} + X^{4/5} + X^{1/2} q^{1/2}\bigr).$$
2. **与本仓模块的精准对接**：本仓 [`PrescribedResiduePacketsAC`](../../../lean/GoldbachCircleToolkit/PrescribedResiduePacketsAC.lean) 已形式化模 $q$ 精确 Vaughan 恒等式，[`VinogradovReciprocalKit`](../../../lean/GoldbachCircleToolkit/VinogradovReciprocalKit.lean) 已用纯 `AddCircle 1` 球堆积法零依赖证完 Vinogradov 倒数和引理，[`WeylDifferencingHuaKit`](../../../lean/GoldbachCircleToolkit/WeylDifferencingHuaKit.lean) 覆盖 Ch. 2 全次数 Weyl–Hua 差分。

## 5. 已知勘误、边界局限与排雷警示

- **Ch. 3 常数非有效**：Ch. 3 在主弧采用对数高度 $q \le (\log N)^B$ 配合 Siegel–Walfisz，故三素数阈值 $N_0$ 与二元例外集常数均非有效；显式常数版本须移步 [`helfgott-2012-minor-arcs`](./helfgott-2012-minor-arcs.md)、[`helfgott-2013-major-arcs`](./helfgott-2013-major-arcs.md) 或 [`calr3-2026-ternary-goldbach-lean`](./calr3-2026-ternary-goldbach-lean.md)。
- **版权与非营利红线**：Cambridge University Press 版权专著；本仓仅维护书目索引、章节映射与独立数值验算记录，绝不镜像扫描件或原文。

## 纸笔核查记录

- **核查日期 / 审校者**：`2026-12-04` · Wave 4B 纸笔与数值核查（`Zbl 0868.11046` + Crossref `10.1017/cbo9780511470929` / `ISBN 978-0-521-57347-4` + Python `verify_batch_4b.py` 实测）
- **8 项必检结论**：
  - `quantifiers_uniformity`: `PASS` — 第 2 版各章量词、次弧有理逼近条件 $(a,q)=1$ 与参数平衡严格清晰；
  - `log_and_boundary_terms`: `PASS` — 核对确认 Vaughan 恒等式三项分解要求 $n > U$（$n \le U$ 项归入 Type 0 单独处理）以及第三项的负号符号；
  - `sign_and_parity`: `PASS` — 奇异级数 $\mathfrak{S}_2(N), \mathfrak{S}_3(N)$ 的 2-adic 因子精确区分奇偶；
  - `effectiveness_clarity`: `CAVEAT` — Ch. 3 哥猜主弧使用 Siegel–Walfisz，隐含常数非有效；
  - `circularity_hidden_assumptions`: `PASS` — 教材自洽无条件展开，无循环依赖；
  - `scaling_edge_cases`: `PASS` — $U = V = X^{2/5}$ 最优平衡给出 $X^{4/5}$ 项，清晰对应 Thm 3.1；
  - `citation_and_errata`: `PASS` — 核清 1997 第 2 版（CTM 125, `ISBN 978-0-521-57347-4`, `DOI 10.1017/cbo9780511470929`）与 1981 第 1 版（CTM 80）的出版差异；
  - `empirical_or_formal_check`: `PASS` — Python（`verify_batch_4b.py`）独立实测验证 Ch. 3 Vaughan 恒等式：在 $U = V = 30$ 上遍历全部 $31 \le n \le 5{,}000$，最大偏差 $\max_{31 \le n \le 5000} |\Lambda(n) - (T_1(n) + T_2(n) + T_3(n))| = 3.553 \times 10^{-15}$（机器浮点零误差）。

## 7. L3 正文与源码获取指引

- 官方出版商页面（Cambridge University Press DOI）：`https://doi.org/10.1017/cbo9780511470929`（`ISBN: 978-0-521-57347-4`）
- zbMATH 权威书目索引：`https://zbmath.org/0868.11046`
- 版权提示：请通过机构图书馆或正版渠道查阅原文，本仓仅提供非营利学术章节导航。
