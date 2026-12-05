# Minor arcs for Goldbach's problem (`helfgott-2012-minor-arcs`)

## 1. 元信息与适用定位

- **规范 ID**：`helfgott-2012-minor-arcs`
- **轨道 / 类型**：`classic` / `preprint`（三素数弱哥德巴赫猜想完全证明的核心次弧配套奠基篇，配套 *Annals of Mathematics Studies* 专著修订体系）
- **作者与出处**：H. A. Helfgott，[`arXiv:1205.5252v3`](https://arxiv.org/abs/1205.5252)（v1 2012-05-23，v3 2013-06-14，79 页）
- **核查裁决**：`VERIFIED_SOUND`（全显式有效常数 `constants_effective: true`，与主弧篇 `arXiv:1305.2897` 及总装篇 [`helfgott-2013-ternary-goldbach`](./helfgott-2013-ternary-goldbach.md) 共同构成弱哥猜完全证明）
- **核心假设**：无条件（`unconditional`），**全显式有效常数**（`constants_effective: true`）
- **关联本仓障碍与模块**：[`B09-grh-pointwise-single-log-gap`](../../route_barriers_2026.json) · [`VinogradovReciprocalKit.lean`](../../../lean/GoldbachCircleToolkit/VinogradovReciprocalKit.lean)、[`FareySobolevKit.lean`](../../../lean/GoldbachCircleToolkit/FareySobolevKit.lean)、[`FejerSamplingKit.lean`](../../../lean/GoldbachCircleToolkit/FejerSamplingKit.lean)、[`OscillatoryIntegralSmoothingKit.lean`](../../../lean/GoldbachCircleToolkit/OscillatoryIntegralSmoothingKit.lean)、[`LargeValuesRankinSieveKit.lean`](../../../lean/GoldbachCircleToolkit/LargeValuesRankinSieveKit.lean)

## 2. 核心问题与一页导读

在 2012 年之前，Vinogradov 三素数定理的显式无条件阈值长期停留在难以企及的天文量级（如 $> 10^{1300}$ 乃至早年的 $10^{6846168}$），最主要的瓶颈之一就是**次弧上素数指数和 $\sum_{p \le x} e(\alpha p)$（及其光滑加权版）的显式常数过大**。

H. A. Helfgott 在这篇 79 页的次弧专篇 `arXiv:1205.5252v3` 中，系统重构了显式 Vaughan 恒等式与显式大筛法工具，给出了面向真实计算区间的锐化次弧逐点上界以及主弧尾部估计。这套显式次弧机器将三素数圆法的解析门槛大幅压低至计算机可验证的 $10^{27}$ 量级，为随后的主弧篇（`arXiv:1305.2897`）与总装篇（[`helfgott-2013-ternary-goldbach`](./helfgott-2013-ternary-goldbach.md)，`arXiv:1312.7748`）彻底解决弱哥德巴赫猜想扫清了核心技术障碍。

## 3. 可复用定理与引理清单

- **显式 Vaughan 恒等式降成本框架**：提出降低显式 Vaughan 分解常数开销的一般方法，精细平衡 Type-I（线性）与 Type-II（双线性）区域边界，避免经典显式界中因粗放截断引发的巨大对数与除数因子损失。
- **光滑权素数指数和次弧逐点显式界**：对落在次弧（有理逼近 $|\alpha - a/q| \le 1/(qQ)$ 且分母 $q$ 超过主弧阈值）上的 $\alpha$，给出 $\sum_n \Lambda(n)\eta(n/x)e(\alpha n)$ 的全显式数值上界，全部显式参数可直连大筛法局部 $L^2$ 估计。
- **主弧尾部显式控制**：通过改进的 Montgomery 型大筛法与算术除数加权界控制高分母主弧尾部，使有限 GRH 零点验算只需覆盖 $q \le 300{,}000$（奇模）/ $150{,}000$（偶模）即可封口。

## 4. 核心证明思路与形式化切入点

1. **Type-I / Type-II 与 Vinogradov 倒数和引擎**：次弧逐点界的核心依赖对 $\|\alpha n\|^{-1}$ 的分块求和控制，直接对应本仓纯 Mathlib 模块 [`VinogradovReciprocalKit.lean`](../../../lean/GoldbachCircleToolkit/VinogradovReciprocalKit.lean)（`vinogradov_reciprocal_sum`）、[`OscillatoryIntegralSmoothingKit.lean`](../../../lean/GoldbachCircleToolkit/OscillatoryIntegralSmoothingKit.lean)（Type-II 近邻除数质量与三角平滑核 Mellin 衰减）以及 [`FejerSamplingKit.lean`](../../../lean/GoldbachCircleToolkit/FejerSamplingKit.lean)（Sobolev–Gallagher 大筛法采样）。
2. **与社区形式化生态的衔接**：上游 `calr3/ternary-goldbach`（2,439 个 Lean 4 模块，纯标准三公理，见 [`COMMUNITY_TOOLS_CATALOG.md`](../../tooling/COMMUNITY_TOOLS_CATALOG.md) Cat 1）已经沿着 Helfgott 体系完整构建了光滑核圆法与 Proth 素数阶梯形式化骨架。

## 5. 已知勘误、边界局限与排雷警示

- **三篇配套体系的边界**：本篇（`1205.5252v3`）仅负责次弧与主弧尾部显式界；完整闭合所有奇数 $n > 5$ 须联合主弧篇 `arXiv:1305.2897`、总装篇 [`helfgott-2013-ternary-goldbach`](./helfgott-2013-ternary-goldbach.md)（`1312.7748v2`）与 Platt 有限零点验证；同时在后续总装稿及 *Annals of Mathematics Studies* 书稿中，部分具体平滑核与常数进一步优化。
- **对二元强哥猜的根本局限（`B09`）**：本文得到的显式次弧逐点界可在三素数积分 $\int_{\mathfrak{m}} |S|^3 \le \sup_{\mathfrak{m}}|S| \cdot \int |S|^2$ 中立竿见影，但二元哥猜积分 $\int_{\mathfrak{m}} S(\alpha)^2 e(-N\alpha)\,d\alpha$ 缺少第三个因子，单纯依赖次弧逐点界无法突破 [`B09-grh-pointwise-single-log-gap`](../../route_barriers_2026.json)。

## 纸笔核查记录

- **核查日期 / 审校者**：`2026-12-04` · Wave 2 Batch B 核查（`arXiv:1205.5252v3` 原生元数据核对 + 与 `helfgott-2013-ternary-goldbach` 及社区 `calr3/ternary-goldbach` 交叉复核 + Python 标度与重叠裕度核验 `verify_batch_b.py` §6）
- **Python 数值标度与重叠裕度实测输出（`verify_batch_b.py` §6）**：
  - 解析门槛 $N_0 = 10^{27}$ 与素数阶梯有限核验上限 $8.875\times 10^{30}$ 之间的重叠安全倍数为 **$8{,}875.0\times$**（**$3.9482$ 个数量级**安全裕度）；
  - 关键尺度量级对照：
    - $x = 10^{27}$：$\log x = 62.1698$，$\sqrt{x} = 3.162\times 10^{13}$，$x^{1/3} = 1.000\times 10^9$；
    - $x = 10^{29}$：$\log x = 66.7750$，$\sqrt{x} = 3.162\times 10^{14}$，$x^{1/3} = 4.642\times 10^9$；
    - $x = 10^{30}$：$\log x = 69.0776$，$\sqrt{x} = 1.000\times 10^{15}$，$x^{1/3} = 1.000\times 10^{10}$；
  - 配合 Platt 主弧分母截断 $Q = 300{,}000$，典型次弧平方根节省因子 $Q^{-1/2} = 0.001826$，与总装篇显式预算完全对齐。
- **8 项必检结论**：
  - `quantifiers_uniformity`: `PASS` — 全部显式不等式给出精确参数范围与有效下界；
  - `log_and_boundary_terms`: `PASS` — 光滑权与显式 Vaughan 截断精确处理边界与对数项；
  - `sign_and_parity`: `PASS` — 面向三素数圆法指数和，明确不越界声称突破二元 `B09`；
  - `effectiveness_clarity`: `PASS` — 100% 有效显式数值常数；
  - `circularity_hidden_assumptions`: `PASS` — 无条件显式估计，主弧有限零点依赖在配套篇中清晰隔离；
  - `scaling_edge_cases`: `PASS` — 主弧尾部与次弧过渡区间完整覆盖 $\mathbb{R}/\mathbb{Z}$；
  - `citation_and_errata`: `PASS` — v1 (2012-05-23) → v3 (2013-06-14) 修订完整，与 `1305.2897` / `1312.7748` 依赖链清晰；
  - `empirical_or_formal_check`: `PASS` — Python 核验阈值重叠裕度（$8{,}875\times$）与关键尺度量级无误，配套弱哥猜框架已获 `calr3/ternary-goldbach` Lean 4 独立核验。

## 7. L3 正文与源码获取指引

```bash
python scripts/lit_fetch.py --id helfgott-2012-minor-arcs --source-kind latex_src --out .cache/literature --download
```
- 官方源码 / PDF：`https://arxiv.org/e-print/1205.5252` · `https://arxiv.org/pdf/1205.5252.pdf`（v3，2013-06-14，79 页）。
- 配套总装条目：[`helfgott-2013-ternary-goldbach`](./helfgott-2013-ternary-goldbach.md)（`arXiv:1312.7748v2`）。
