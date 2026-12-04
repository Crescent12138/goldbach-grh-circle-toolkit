# Every odd number greater than 1 is the sum of at most five primes (`tao-2014-five-primes`)

## 1. 元信息与适用定位

- **规范 ID**：`tao-2014-five-primes`
- **轨道 / 类型**：`classic` / `journal_paper`
- **作者与出处**：Terence Tao，*Mathematics of Computation* 83 (2014), no. 286, 997–1038（[`arXiv:1201.6656`](https://arxiv.org/abs/1201.6656)）
- **核查裁决**：`VERIFIED_WITH_CAVEATS`（无条件全显式五素数定理严谨成立；但主结论已由 Helfgott 2013 进一步强化至三素数，且全区间封闭依赖多段外部计算验证输入）
- **核心假设**：无条件（依赖有限高度 RH 检验 `finite-rh` 与外部有限计算验证），**全显式有效常数**（`constants_effective: true`）
- **关联本仓模块**：[`FareySobolevKit`](../../../lean/GoldbachCircleToolkit/FareySobolevKit.lean)、[`VinogradovReciprocalKit`](../../../lean/GoldbachCircleToolkit/VinogradovReciprocalKit.lean)、[`FejerSamplingKit`](../../../lean/GoldbachCircleToolkit/FejerSamplingKit.lean)、[`OscillatoryIntegralSmoothingKit`](../../../lean/GoldbachCircleToolkit/OscillatoryIntegralSmoothingKit.lean)、[`PrescribedResiduePacketsAC`](../../../lean/GoldbachCircleToolkit/PrescribedResiduePacketsAC.lean)

## 2. 核心问题与一页导读

在 Helfgott（2013）彻底解决弱哥德巴赫猜想前夕，Terence Tao（2012 预印本 / 2014 *Math. Comp.* 正式发表）无条件证明了**每个大于 $1$ 的奇数都是至多五个素数之和**（从而每个大于 $1$ 的整数是至多六个素数之和，无条件改进了 Ramaré 1995 的偶数六素数定理与 Kaniecki 1995 的 RH 条件五素数定理，将 Shnirelman 常数无条件压至 $6$）。

本文最重要的遗产不仅在于五素数定理本身，更在于为**中等尺度全显式圆法**建立了一整套现代化技术范式：通过采用具有有界 $L^1$ 范数的光滑权（取代尖锐截断的 Dirichlet 核）、精细优化 Vaughan 双线性拆分参数与结合大筛/广义显式公式，成功把显式次弧估计一路向下推至可与 Richstein（$4\cdot 10^{14}$）及 Ramaré–Saouter 短区间素数定理对接的区间，成为 Helfgott（2013）三素数完全证明的直接技术跳板。

## 3. 可复用定理与引理清单

- **Theorem 1.1（无条件五素数定理）**：
  对一切奇数 $N > 1$，$N$ 可表为至多五个素数之和。
  推论：对一切偶数 $N \ge 4$，$N$ 可表为至多六个素数之和（对 $N - 3$ 或 $N - 2$ 施用定理）。
- **核心可复用技术 · 光滑核显式次弧素数指数和估计**：
  在主次弧圆法中引入分段光滑/卷积权函数 $\eta(n/N)$，把锐截断 Dirichlet 核 $\int_0^1 |D_N(\alpha)|\,d\alpha \asymp \frac{4}{\pi^2}\log N$ 的对数损失压平至 $O(1)$（例如 Fejér 核严格满足 $\|F_N\|_1 = 1$），并系统给出显式 Vaughan Type-I/II 常数优化方案。
- **区间拼接架构**：
  将全体奇数 $N > 1$ 分为四段封口：
  1. $1 < N \le 4\cdot 10^{14}$：直接由 Richstein 二元哥猜验证补 $2$ 或 $3$；
  2. $4\cdot 10^{14} < N \le 8.7\times 10^{36}$：由 Ramaré–Saouter 短区间素数存在性与小偶数归纳降阶；
  3. $8.7\times 10^{36} < N \le \exp(3100)$：本文核心全显式光滑圆法 + van de Lune–Wedeniwski 有限 RH 验证（至 $3.29\times 10^9$）；
  4. $N > \exp(3100)$：直接调用 Liu–Wang (2002) 显式三素数定理（表为三素数之和即已足）。

## 4. 核心证明思路与形式化切入点

1. **从五素数降维到「双素数和的 $L^1$/$L^2$ 能量 + 单次弧上界」**：
   五个素数对应圆周积分 $\int_0^1 S(\alpha)^5 e(-N\alpha)\,d\alpha$，其三次剩余幂允许将次弧贡献拆为 $(\sup_{\mathfrak{m}} |S(\alpha)|)^3 \cdot \int_0^1 |S(\alpha)|^2\,d\alpha$（或更优的 $L^4$ 能量结合），大幅降低对单次弧节省常数和主弧零点验证高度的要求。
2. **形式化切入点**：
   - 本仓 [`OscillatoryIntegralSmoothingKit`](../../../lean/GoldbachCircleToolkit/OscillatoryIntegralSmoothingKit.lean) 的紧支撑 Bartlett/三角平滑核 `triSmoothMellin_eq_closed_form` 与 [`FejerSamplingKit`](../../../lean/GoldbachCircleToolkit/FejerSamplingKit.lean) 的 `fejer_identity`、`circlePoly_measure_sampling` 直接服务于光滑核 $L^1$ 控与大筛步骤；
   - [`PrescribedResiduePacketsAC`](../../../lean/GoldbachCircleToolkit/PrescribedResiduePacketsAC.lean) 与 [`VinogradovReciprocalKit`](../../../lean/GoldbachCircleToolkit/VinogradovReciprocalKit.lean) 承载核心 Vaughan 拆分与有理逼近倒数和估计。

## 5. 已知勘误、边界局限与排雷警示

- **后续更强结果覆盖主结论**：所有奇数 $N > 5$ 表为**三素数之和**已由 Helfgott (2013, `helfgott-2013-ternary-goldbach`) 完全证明；在需要最紧加性素数个数结论时应优先引用 Helfgott，但本文的光滑圆法显式常数方法仍值得独立借鉴。
- **外部计算依赖链**：全区间封闭依赖四项外部显式/计算成果（Richstein $4\cdot 10^{14}$、van de Lune–Wedeniwski 有限 RH $3.29\times 10^9$、Ramaré–Saouter 短区间素数、Liu–Wang $\exp(3100)$），若直接形式化全证明须逐一替换为 Lean 可验前提或 `New.grh` / `calr3` 阶梯。
- **小奇数精确措辞**：定理断言的是「**至多**五个素数（at most five primes）」。因为五个奇素数之和至少为 $5 \times 3 = 15$，对 $N \in \{3, 5, 7, 9, 11, 13\}$ 均无法写成五个奇素数之和（例如 $3 = 3$，$13 = 3 + 5 + 5 = 2 + 2 + 2 + 2 + 5$），形式化陈述切勿遗漏「at most」或把边界写成 $N > 1$ 上精确五个奇素数。

## 纸笔核查记录

- **核查日期 / 审校者**：`2026-12-04` · Wave 2 Batch A 纸笔核查（`arXiv:1201.6656` / *Math. Comp.* 83 (2014) + `verify_batch_a.py` 小奇数表法奇偶检验与平滑核 $L^1$ 范数对比）
- **8 项必检结论**：
  - `quantifiers_uniformity`: `PASS` — 覆盖全部奇数 $N > 1$，四段区间衔接无漏洞；
  - `log_and_boundary_terms`: `PASS` — 光滑核消去 Dirichlet 核对数增长，各段端点显式对接；
  - `sign_and_parity`: `PASS` — 「至多五个素数」准确涵盖 $3, 5, 7, 9, 11, 13$ 等小奇数边界；
  - `effectiveness_clarity`: `PASS` — 全部常数完全显式有效；
  - `circularity_hidden_assumptions`: `CAVEAT` — 全区间封口链式调用多项外部计算与文献输入（Richstein、有限 RH、Ramaré–Saouter、Liu–Wang），已明示；
  - `scaling_edge_cases`: `PASS` — $N = 13$ vs $N = 15$ 奇素数五项和边界核验清晰；
  - `citation_and_errata`: `CAVEAT` — 主界已被 `helfgott-2013-ternary-goldbach`（三素数）进一步强化，正文无实质勘误；
  - `empirical_or_formal_check`: `PASS` — `verify_batch_a.py` 独立复算实测：
    - 穷举检验全部奇数 $3 \le N \le 2001$：满足「至多 5 个素数之和」违例数 `0`；满足「恰好 5 个奇素数之和」在 $15 \le N \le 2001$ 违例数 `0`，而在 $N = 13$ 处为 `False`（验证最小 5 奇素数和确为 $15$）；
    - 光滑核 vs 锐截断核 $L^1$ 范数对比（20,000 点中点积分）：
      - $N = 50$：$\|D_N\|_1 = 2.8599$ vs $\|F_N\|_1 = 1.000000$；
      - $N = 200$：$\|D_N\|_1 = 3.4187$ vs $\|F_N\|_1 = 1.000000$；
      - $N = 1000$：$\|D_N\|_1 = 4.0761$（渐近增长 $\frac{4}{\pi^2}\log N + O(1)$）vs $\|F_N\|_1 = 1.000000$（恒为 $1$），直观验证平滑核在显式圆法中的对数节省机制。

## 7. L3 正文与源码获取指引

- 拉取原生 LaTeX 源码（零 OCR 误差）：
  ```bash
  python scripts/lit_fetch.py --id tao-2014-five-primes --source-kind latex_src --out .cache/literature --download
  ```
- 官方 arXiv 入口：`https://arxiv.org/abs/1201.6656`（PDF：`https://arxiv.org/pdf/1201.6656.pdf`；正式发表于 *Math. Comp.* 83 (2014), 997–1038；本仓非营利 MIT/Apache-2.0 兼容独立摘要，不镜像原 PDF）。
