# A new explicit formula in the additive theory of primes with applications I. The explicit formula for the Goldbach and Generalized Twin Prime Problems (`pintz-2018-explicit-formula-goldbach`)

## 1. 元信息与适用定位

- **规范 ID**：`pintz-2018-explicit-formula-goldbach`
- **轨道 / 类型**：`classic` / `preprint`
- **作者与出处**：János Pintz，[`arXiv:1804.05561`](https://arxiv.org/abs/1804.05561)（2018-04-16 提交；应用篇 Part II 为 `arXiv:1804.09084`）
- **核查裁决**：`VERIFIED_WITH_CAVEATS`（高水平宽主弧显式公式的重要技术预印本，直接启发 `goldbach-proofs` 中的 `WideMajorAllHeightFarZeroRemoval`；但系未评审渐近预印本，隐含常数非有效，且无法绕开单点二元哥猜 `B09` 屏障）
- **核心假设**：无条件（`unconditional`，配合零点密度估计）及 GRH 条件分析（`grh`），常数**非有效**（`constants_effective: false`）
- **关联本仓障碍与模块**：[`B09-grh-pointwise-single-log-gap`](../../route_barriers_2026.json)、[`B11-beyond-grh-zero-conjectures`](../../route_barriers_2026.json) · [`MajorArcGRH`](../../../lean/TwistedPrimeSumGRH/MajorArcGRH.lean)、[`MajorArcDesk`](../../../lean/TwistedPrimeSumGRH/MajorArcDesk.lean)、[`MajorArcSingular`](../../../lean/TwistedPrimeSumGRH/MajorArcSingular.lean)、[`TwistedPrimeSumGRH`](../../../lean/TwistedPrimeSumGRH/TwistedPrimeSumGRH.lean)、[`RectangularResidueContourKit`](../../../lean/GoldbachCircleToolkit/RectangularResidueContourKit.lean)、[`DirichletLRightHalfPlaneKit`](../../../lean/GoldbachCircleToolkit/DirichletLRightHalfPlaneKit.lean)

## 2. 核心问题与一页导读

在二元哥德巴赫猜想与广义孪生素数问题的圆法研究中，传统主弧仅敢取到较低模长 $Q \le (\log N)^A$（受 Siegel–Walfisz 制约）或需以粗暴的零点自由区截断。Pintz (2018) 构造了一个**高水平主弧显式公式**：允许将主弧模长 $Q$ 推升至远超经典范围，并把二元哥德巴赫表示数与广义孪生素数计数的整个主弧贡献直接精确写为「奇异级数主项 + Dirichlet $L$-函数低位非平凡零点的显式求和 + 可控截断余项」。该公式在 Part II (`arXiv:1804.09084`) 中大幅推进了哥猜例外集 $E(X)$ 的上界，同时清晰揭示了宽主弧与次弧之间的权衡边界。

## 3. 可复用定理与引理清单

- **高水平主弧显式公式（二元哥猜与广义孪生素数）**：对光滑或截断加权的二元哥德巴赫表示数 $R_2(N)$（及移位素数对 $p_1 - p_2 = 2k$），在主弧水平 $Q$ 远大于 $(\log N)^A$ 时，主弧积分可显式表为
  $$R_{\mathfrak{M}}(N) = \mathfrak{S}(N)\,N - \sum_{\substack{q \le Q \\ \chi \bmod q}} \sum_{\rho_\chi \in \mathcal{Z}(Q, T)} (\text{显式零点权重与奇异因子}) \cdot N^{\rho_\chi} + O(\text{可控误差}),$$
  其中 $\mathcal{Z}(Q, T)$ 为导子 $\le Q$、虚部 $|\gamma| \le T$ 的低位零点集合，同时显式分离可能的 Siegel 例外零点贡献。
- **宽主弧零点剔除机制**：当已知特定矩形区域或远端无零点（或假定 GRH）时，可把主弧误差直接归约到低位零点分布与大值密度估计上；这一结构直接对应上游 `goldbach-proofs` 中的 `WideMajorAllHeightFarZeroRemoval` 模块。

## 4. 核心证明思路与形式化切入点

1. **高水平主弧的特征展开与围道移位**：在模 $q \le Q$ 的每个主弧上将素数指数和展开为原特征扭曲素数和，利用 Perron/光滑 Mellin 围道积分把每个扭曲素数和写为极点主项加零点残数和，再对 $a \bmod q$ 与 $q \le Q$ 求和整理为算术奇异系数。
2. **对本仓与上游形式化的启示**：
   - 本仓 [`RectangularResidueContourKit`](../../../lean/GoldbachCircleToolkit/RectangularResidueContourKit.lean) 与 [`DirichletLRightHalfPlaneKit`](../../../lean/GoldbachCircleToolkit/DirichletLRightHalfPlaneKit.lean) 提供了矩形围道残数提取与 $L$-函数右半平面估计的基础构件；
   - [`MajorArcGRH`](../../../lean/TwistedPrimeSumGRH/MajorArcGRH.lean)、[`MajorArcDesk`](../../../lean/TwistedPrimeSumGRH/MajorArcDesk.lean) 与 [`MajorArcSingular`](../../../lean/TwistedPrimeSumGRH/MajorArcSingular.lean) 提供了圆法主弧奇异级数与积分装配模板，可承接宽主弧化推广。

## 5. 已知勘误、边界局限与排雷警示

- **不能解决单点二元哥猜（`B09` 硬性壁垒）**：即便将本文公式与全 GRH 联用，推高主弧水平 $Q$ 虽然压低了次弧测度或改写了主弧误差表达，但对单个固定大偶数 $N$，主弧零点求和与次弧 $L^2$ 估计之间的权衡仍严格撞上 [`B09-grh-pointwise-single-log-gap`](../../route_barriers_2026.json)（余项 $O(N\log N)$ 距主项 $\mathfrak{S}(N)N$ 恰好差一个 $\log N$ 因子）；本文的真正威力释放于关于 $N$ 取平均的**例外集 $E(X)$**（Part II `arXiv:1804.09084`）以及有界间隙/几乎所有偶数问题。
- **未评审预印本与非有效常数**：`arXiv:1804.05561` 为未正式期刊评审的渐近型预印本，隐含 $O/\ll$ 常数（尤其涉及 Siegel 零点排除与零点密度时）均非有效，不可直接提取显式数值阈值。

## 纸笔核查记录

- **核查日期 / 审校者**：`2026-12-04` · Wave 3A 纸笔核查（`arXiv:1804.05561` 元数据核对 + 与 `B09`/`B11` 障碍台账及 `goldbach-proofs` 宽主弧接口结构审查）
- **8 项必检结论**：
  - `quantifiers_uniformity`: `PASS` — 主弧水平 $Q$、零点截断高度 $T$ 及偶数 $N$ 区间量词交代清楚；
  - `log_and_boundary_terms`: `PASS` — 明确分离主项、低位零点求和、Siegel 零点项与截断余项；
  - `sign_and_parity`: `PASS` — 二元奇异级数 $\mathfrak{S}(N)$ 在偶数 $N$ 处为正、奇数处为零，奇偶逻辑自洽；
  - `effectiveness_clarity`: `CAVEAT` — 渐近 $O/\ll$ 表达，无条件分支常数非有效；
  - `circularity_hidden_assumptions`: `PASS` — 诚实面对主次弧权衡与单点 `B09` 瓶颈，未夸大为单点强哥猜证明；
  - `scaling_edge_cases`: `PASS` — 涵盖二元哥猜与广义孪生素数两种移位结构；
  - `citation_and_errata`: `CAVEAT` — 未评审 arXiv 预印本，核心例外集应用在配套 Part II (`arXiv:1804.09084`)；
  - `empirical_or_formal_check`: `N/A` — 纯渐近显式公式框架，无独立有限数值常数表可做点态检验；其宽主弧远端除零架构已被上游 `goldbach-proofs` (`WideMajorAllHeightFarZeroRemoval`) 与本仓围道/主弧模块部分承接。

## 7. L3 正文与源码获取指引

- 拉取原生 arXiv LaTeX 源码（推荐，零 OCR 误差）：
  ```bash
  python scripts/lit_fetch.py --id pintz-2018-explicit-formula-goldbach --source-kind latex_src --out .cache/literature --download
  ```
- 官方页面：`https://arxiv.org/abs/1804.05561`（配套应用篇 Part II：`https://arxiv.org/abs/1804.09084`）。
