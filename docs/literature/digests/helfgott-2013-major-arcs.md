# Major arcs for Goldbach's problem (`helfgott-2013-major-arcs`)

## 1. 元信息与适用定位

- **规范 ID**：`helfgott-2013-major-arcs`
- **轨道 / 类型**：`classic` / `preprint`（弱哥德巴赫猜想完全证明的主弧核心配套稿）
- **作者与出处**：H. A. Helfgott，[`arXiv:1305.2897`](https://arxiv.org/abs/1305.2897)（2013-05-13 初稿，v4 2014-04，与次弧篇 [`helfgott-2012-minor-arcs`](./helfgott-2012-minor-arcs.md) 及总装篇 [`helfgott-2013-ternary-goldbach`](./helfgott-2013-ternary-goldbach.md) 配套）
- **核查裁决**：`VERIFIED_WITH_CAVEATS`（显式主弧圆法的工程典范、全常数有效，但属多版本 arXiv 配套预印本且无条件性依赖 Platt 外部有限 GRH 区间算术证书）
- **核心假设**：无条件（依赖 Platt 对 Dirichlet $L$-函数的有限高度 GRH 区间算术验证 `finite-rh`），**全显式有效常数**（`constants_effective: true`）
- **关联本仓障碍与模块**：[`B09-grh-pointwise-single-log-gap`](../../route_barriers_2026.json) · [`MajorArcGRH`](../../../lean/TwistedPrimeSumGRH/MajorArcGRH.lean)、[`MajorArcDesk`](../../../lean/TwistedPrimeSumGRH/MajorArcDesk.lean)、[`MajorArcSingular`](../../../lean/TwistedPrimeSumGRH/MajorArcSingular.lean)、[`TwistedPrimeSumGRH`](../../../lean/TwistedPrimeSumGRH/TwistedPrimeSumGRH.lean)、[`PlancherelMellinPrimeKit`](../../../lean/GoldbachCircleToolkit/PlancherelMellinPrimeKit.lean)、[`OscillatoryIntegralSmoothingKit`](../../../lean/GoldbachCircleToolkit/OscillatoryIntegralSmoothingKit.lean)、[`MAJOR_ARCS_GRH.md`](../../MAJOR_ARCS_GRH.md)

## 2. 核心问题与一页导读

在圆法处理三素数哥德巴赫问题时，主弧部分需对小分母有理点 $a/q$ 附近的素数指数和 $S_\eta(\alpha) = \sum_n \Lambda(n) e(\alpha n)\eta(n/x)$ 给出极高精度的无条件显式渐近式。传统做法依赖 Dirichlet $L$-函数的无条件零点自由区与 Siegel 零点排除，所产阈值远超 $10^{1000}$。Helfgott (2013) 的关键战略转向是**彻底以有限高度 GRH 计算验证取代经典零点自由区**：调用 David Platt 对奇模 $q \le 300{,}000$、偶模 $q \le 150{,}000$ 全部 Dirichlet $L$-函数低位零点的区间算术验证，并设计带高斯/抛物柱面平滑核的 Mellin 显式公式，在 $x \ge 10^{27}$ 尺度上将主弧误差压至主项的极小比例，成功为弱哥猜完全证明闭环打通主弧通道。

## 3. 可复用定理与引理清单

- **平滑素数指数和的主弧显式逼近**：对 $\alpha = a/q + \delta/x$（$(a,q)=1$，$q$ 落入 Platt 有限 GRH 覆盖范围且 $|\delta|$ 有界），将 $S_\eta(\alpha)$ 经特征正交性拆为主特征主项 $\frac{\mu(q)}{\varphi(q)}\widehat{\eta}(\delta/x)x$ 加上非主特征的零点显式误差和，给出全显式误差上界。
- **高斯型平滑核与抛物柱面函数（Parabolic Cylinder Functions）Mellin 估计**：对 $\eta(t)$ 选用高斯衰减权核，导出其 Mellin 变换沿临界线 $\Re(s)=1/2$ 的显式指数衰减界，大幅削减高位零点尾项对误差常数的贡献。
- **截断奇异级数与主弧积分显式下界**：在 $q \le q_0$（$q_0 = 300{,}000$ 奇模 / $150{,}000$ 偶模）上证明三素数主弧积分给出正的主项，且剩余 $q > q_0$ 奇异级数尾项严格受控。

## 4. 核心证明思路与形式化切入点

1. **特征展开与有限 GRH 显式公式**：将 $e(an/q)$ 展开为模 $q$ 原特征 Gauss 和与 $\sum \Lambda(n)\chi(n)e(\delta n/x)\eta(n/x)$，再借 Mellin 反演把加权素数和转化为对 $L'/L(s,\chi)$ 的围道积分与非平凡零点求和。
2. **Platt 有限高度 GRH 证书分界**：高度 $|\gamma| \le H_q$ 的零点全部在 $\Re(\rho)=1/2$ 上（由 Platt 区间算术证书保证），高度 $|\gamma| > H_q$ 的零点则被高斯核 Mellin 变换的快速衰减压死。
3. **本仓 Lean 形式化直接对应**：
   - 本仓 [`MajorArcGRH`](../../../lean/TwistedPrimeSumGRH/MajorArcGRH.lean)（`norm_Wm_sub_TI`, `SP_Ico_eq`）、[`MajorArcDesk`](../../../lean/TwistedPrimeSumGRH/MajorArcDesk.lean)（`deskArcs_disjoint`, `major_arc_integral_prime_gen`）与 [`MajorArcSingular`](../../../lean/TwistedPrimeSumGRH/MajorArcSingular.lean)（`singular_sum_eq`, `mq_sq_cq`）以全 GRH 为输入实现了与本文同构的显式主弧流水线；
   - [`PlancherelMellinPrimeKit`](../../../lean/GoldbachCircleToolkit/PlancherelMellinPrimeKit.lean) 与 [`OscillatoryIntegralSmoothingKit`](../../../lean/GoldbachCircleToolkit/OscillatoryIntegralSmoothingKit.lean) 提供了光滑核 Mellin/振荡积分的可复用 Lean 构件。

## 5. 已知勘误、边界局限与排雷警示

- **配套多版本演进**：`arXiv:1305.2897` 历经 v1–v4 修订，部分具体权核选择与常数在总装篇 [`helfgott-2013-ternary-goldbach`](./helfgott-2013-ternary-goldbach.md) (`arXiv:1312.7748`) 及后续 *Annals of Mathematics Studies* 专著修订稿中进一步收紧，引用具体数值常数时须指明版本号并与 `1312.7748` 核对。
- **外部区间算术证书依赖**：本文无条件成立依赖 David Platt 对 $q \le 300{,}000$（奇）/ $150{,}000$（偶）的外部区间算术零点验证；该部分属于 HPC 数值证书而非纯 Lean 4 内核定理（在 2026 GRH 形式化语境下可用全 GRH 接口直接绕过有限截断）。
- **不可突破二元强哥猜次弧壁垒（`B09`）**：本文极强地解决了主弧估计，但在二元哥猜 $\int S(\alpha)^2 e(-N\alpha)\,d\alpha$ 中，无论主弧多精确，单点次弧 $L^2$ 估计在 GRH 下仍差一个 $\log N$ 因子（[`B09-grh-pointwise-single-log-gap`](../../route_barriers_2026.json)）。

## 纸笔核查记录

- **核查日期 / 审校者**：`2026-12-04` · Wave 3A 纸笔与数值核查（`arXiv:1305.2897` 元数据核对 + 与 `helfgott-2013-ternary-goldbach` / `MajorArcGRH` / `calr3/ternary-goldbach` 交叉对照 + Python 奇异级数尾项复算）
- **8 项必检结论**：
  - `quantifiers_uniformity`: `PASS` — 明确区分奇模 $q \le 300{,}000$ 与偶模 $q \le 150{,}000$ 的有效域与偏频 $|\delta|$ 范围；
  - `log_and_boundary_terms`: `PASS` — 高斯/抛物柱面平滑核显式控制 Mellin 边界与主特征极点项；
  - `sign_and_parity`: `PASS` — 奇偶模主弧分离与三素数奇异级数正性自洽；
  - `effectiveness_clarity`: `PASS` — 全常数显式有效；
  - `circularity_hidden_assumptions`: `PASS` — 清晰界定 Platt 有限 GRH 计算验证输入，无循环依赖；
  - `scaling_edge_cases`: `PASS` — 面向 $x \ge 10^{27}$ 区间设计，与素数阶梯下界（$8.875\times 10^{30}$）大幅重叠；
  - `citation_and_errata`: `CAVEAT` — 多版本 arXiv 配套预印本（v1–v4），须联动 `1205.5252` 与 `1312.7748` 核对最终选用的权核与常数；
  - `empirical_or_formal_check`: `CAVEAT` — 底层有限 GRH 依赖 Platt 外部计算报告（本仓 `MajorArcGRH`/`MajorArcDesk`/`MajorArcSingular` 已形式化 GRH 下的同构显式主弧管道；外部社区项目 `calr3/ternary-goldbach` 已排入 Wave 4 队列待独立审阅）；Python (`verify_batch_3a.py`) 独立复算 Platt 奇模截断 $q_0 = 300{,}000$ 处的奇异级数典型收敛余项：
    - 奇素数截断乘积 $\prod_{2 < p \le 300{,}000} (1 + 1/(p-1)^2) = 1.4132096506$；
    - 超过 $q_0 = 300{,}000$ 的剩余素数尾项量级 $\approx 1/(q_0 \log q_0) = 2.643\times 10^{-7}$，验证了在 $300{,}000$ 截断即可保证极高主弧奇异级数精度。

## 7. L3 正文与源码获取指引

- 拉取原生 arXiv LaTeX 源码（推荐，零 OCR 误差）：
  ```bash
  python scripts/lit_fetch.py --id helfgott-2013-major-arcs --source-kind latex_src --out .cache/literature --download
  ```
- 官方页面：`https://arxiv.org/abs/1305.2897`；配套阅读 [`helfgott-2012-minor-arcs`](./helfgott-2012-minor-arcs.md) 与 [`helfgott-2013-ternary-goldbach`](./helfgott-2013-ternary-goldbach.md)。
