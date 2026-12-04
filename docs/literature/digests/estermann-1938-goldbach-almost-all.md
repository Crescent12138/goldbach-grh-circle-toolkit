# On Goldbach's problem: proof that almost all even positive integers are sums of two primes (`estermann-1938-goldbach-almost-all`)

## 1. 元信息与适用定位

- **规范 ID**：`estermann-1938-goldbach-almost-all`
- **轨道 / 类型**：`classic` / `journal_paper`
- **作者与出处**：Theodor Estermann，*Proceedings of the London Mathematical Society* (2) 44 (1938), 307–314（`DOI: 10.1112/plms/s2-44.4.307` · `Zbl 64.0126.05`）
- **核查裁决**：`VERIFIED_WITH_CAVEATS`（无条件二元哥猜「几乎所有偶数成立」的 8 页经典范本；注意事项为主弧依赖 Siegel–Walfisz 导致常数严格非有效，且 $Q(n)$ 定义包含平凡边界正偶数 $n = 2$）
- **核心假设**：无条件（`unconditional`），常数**非有效**（`constants_effective: false`）
- **关联本仓障碍与模块**：[`B09-grh-pointwise-single-log-gap`](../../route_barriers_2026.json)、[`B12-green-tao-and-moments`](../../route_barriers_2026.json) · [`FareySobolevKit`](../../../lean/GoldbachCircleToolkit/FareySobolevKit.lean)、[`VinogradovReciprocalKit`](../../../lean/GoldbachCircleToolkit/VinogradovReciprocalKit.lean)、[`CongruenceVarianceCircleKit`](../../../lean/GoldbachCircleToolkit/CongruenceVarianceCircleKit.lean)、[`PlancherelMellinPrimeKit`](../../../lean/GoldbachCircleToolkit/PlancherelMellinPrimeKit.lean)

## 2. 核心问题与一页导读

1923 年 Hardy 与 Littlewood（[`hardy-littlewood-1923-partitio-iii`](./hardy-littlewood-1923-partitio-iii.md)）在 GRH 下证明几乎所有偶数可表为两素数之和（$E(X) \ll_\varepsilon X^{1/2+\varepsilon}$）。1937 年 Vinogradov（[`vinogradov-1937-three-primes`](./vinogradov-1937-three-primes.md)）发明无条件双线性素数指数和估计、攻克充分大奇数三素数定理之后，**van der Corput (1937)**（[`van-der-corput-1937-goldbach-presque-tous`](./van-der-corput-1937-goldbach-presque-tous.md)）、**Chudakov (1937/1938)** 与 **Estermann (1938)** 三人几乎同时独立证明了**无条件**二元哥猜例外集上界：对任意 $\alpha > 0$，
$$Q(n) = O_\alpha\!\left(\frac{n}{(\log n)^\alpha}\right).$$
Estermann 仅用 8 页篇幅将「主弧 Siegel–Walfisz + 次弧 Vinogradov $L^\infty$ 界 + Bessel/Parseval $L^2$ 均方方差压制例外集」塑造成教科书级的标准证明结构（参见 Vaughan 专著 Ch. 3 [`vaughan-1997-hardy-littlewood-method`](./vaughan-1997-hardy-littlewood-method.md)）。

## 3. 可复用定理与引理清单

1. **主定理（无条件几乎所有偶数二元哥猜）**：令 $Q(n)$ 表示不超过 $n$ 且不能写成两个素数之和的正偶数个数，则对任意固定的 $\alpha > 0$，存在（非有效）常数 $C_\alpha > 0$ 使得
   $$Q(n) \le C_\alpha \frac{n}{(\log n)^\alpha}\qquad (n \ge 2).$$
2. **圆法 $L^2$-Parseval 例外集压缩模板**：设 $S(\alpha) = \sum_{p \le N} (\log p)\, e(\alpha p)$，将 $[0,1]$ 拆为主弧 $\mathfrak{M}$（$q \le (\log N)^B$）与次弧 $\mathfrak{m}$。设主弧贡献为 $M(n) = \mathfrak{S}_2(n)\, n + O(n (\log n)^{-A})$，则由 Parseval 恒等式
   $$\sum_{n \le N} \bigl|r_\Lambda(n) - M(n)\bigr|^2 \le \int_{\mathfrak{m}} |S(\alpha)|^4 \, d\alpha \le \Bigl(\sup_{\alpha \in \mathfrak{m}} |S(\alpha)|\Bigr)^2 \int_0^1 |S(\alpha)|^2 \, d\alpha \ll_B \frac{N^3}{(\log N)^{2C - 1}},$$
   再结合偶数的奇异级数一致正下界 $\mathfrak{S}_2(2k) \ge 2 C_2 > 1.32$ 与 Markov/Chebyshev 不等式，立即推出 $r_\Lambda(2k) = 0$ 的例外偶数个数为 $O_\alpha(N (\log N)^{-\alpha})$。

## 4. 核心证明思路与形式化切入点

1. **为何二元哥猜能走通“几乎所有”却攻不下“单个大偶数”**：
   - 在三元哥猜中，$\int_{\mathfrak{m}} |S(\alpha)|^3 d\alpha \le (\sup_{\mathfrak{m}}|S|) \cdot \int_0^1 |S|^2$，仅需 $\sup_{\mathfrak{m}}|S| \ll N/(\log N)^A$ 就足够压过单个 $N$ 的主项 $N^2$；
   - 在二元哥猜中，单个偶数需要控制 $\int_{\mathfrak{m}} |S(\alpha)|^2 d\alpha$，其 $L^2$ 能量天生为 $\asymp N \log N$，反比主项 $N$ 大一个 $\log N$ 因子（对应障碍 [`B09-grh-pointwise-single-log-gap`](../../route_barriers_2026.json)）；
   - Estermann 巧妙地把问题平方并对全部 $n \le N$ 求和：用 Parseval 把 $\sum_{n \le N} |\text{次弧}(n)|^2$ 变成四次积分 $\int_{\mathfrak{m}} |S(\alpha)|^4 d\alpha$，从而重新解放出一个 $(\sup_{\mathfrak{m}} |S|)^2$ 因子，以无条件 Vinogradov 界换取任意对数幂节省！
2. **形式化切入点**：本仓 [`FareySobolevKit`](../../../lean/GoldbachCircleToolkit/FareySobolevKit.lean)、[`VinogradovReciprocalKit`](../../../lean/GoldbachCircleToolkit/VinogradovReciprocalKit.lean) 与 [`PlancherelMellinPrimeKit`](../../../lean/GoldbachCircleToolkit/PlancherelMellinPrimeKit.lean) 提供了 Farey 剖分、Vinogradov 倒数和与 Plancherel/素数幂修剪基础；若需有效幂次节省，则应切换至 [`montgomery-vaughan-1975-exceptional-set`](./montgomery-vaughan-1975-exceptional-set.md) 与 [`pintz-2018-explicit-formula-goldbach`](./pintz-2018-explicit-formula-goldbach.md) 框架。

## 5. 已知勘误、边界局限与排雷警示

- **严格非有效性**：主弧采用 Siegel–Walfisz 定理（依赖 Siegel 关于 $L(1,\chi)$ 的非有效下界），因此对任意 $\alpha > 0$，常数 $C_\alpha$ 均**不可有效计算**。
- **$n = 2$ 平凡边界口径**：`Zbl 64.0126.05` 明确记 $Q(n)$ 为「不超过 $n$ 且不可表为两素数之和的**正偶数**个数」。由于最小素数是 $2$，最小双素数和是 $2 + 2 = 4$，故 $r_2(2) = 0$，于是对一切 $n \ge 2$ 恒有 $Q(n) \ge 1$；形式化定义例外集时必须显式写清区间起点是 $n \ge 4$ 还是 $n \ge 2$。
- **无法突破单点瓶颈**：均方估计只能排除密度趋零的例外集，对应 [`B12-green-tao-and-moments`](../../route_barriers_2026.json)，不能给出单点 $2k$ 的非零下界。

## 纸笔核查记录

- **核查日期 / 审校者**：`2026-12-04` · Wave 4B 纸笔与数值核查（`Zbl 64.0126.05` + Crossref `10.1112/plms/s2-44.4.307` + Python `verify_batch_4b.py` 实测）
- **8 项必检结论**：
  - `quantifiers_uniformity`: `PASS` — 对任意固定 $\alpha > 0$，主弧参数 $B = B(\alpha)$ 与次弧保存度匹配无误；
  - `log_and_boundary_terms`: `PASS` — 明确核查了 $Q(n)$ 中正偶数 $n = 2$ 的边界例外（$r_2(2)=0$）与 $\int_0^1 |S|^2 \asymp N \log N$ 的单对数代价；
  - `sign_and_parity`: `PASS` — 偶数奇异级数 $\mathfrak{S}_2(2k) \ge 2C_2 \approx 1.32032$ 恒正，奇素数对数权与偶数主项奇偶一致；
  - `effectiveness_clarity`: `CAVEAT` — 主弧调用 Siegel–Walfisz，隐含常数 $C_\alpha$ 非有效；
  - `circularity_hidden_assumptions`: `PASS` — 无条件证明，无 GRH 或隐含假设；
  - `scaling_edge_cases`: `PASS` — 清晰界定主弧高度 $q \le (\log N)^B$ 与次弧 $L^2$ 均方尺度的衔接；
  - `citation_and_errata`: `PASS` — 经 Crossref 与 zbMATH/JFM 核对，与 van der Corput (1937)、Chudakov (1937/1938) 优先权关系清楚；
  - `empirical_or_formal_check`: `PASS` — Python（`verify_batch_4b.py`）独立实测验证了 $N \le 100{,}000$ 内的二元哥猜例外集、Parseval 精确等式与 $L^2$ 相对方差收敛：
    - $\pi(100{,}000) = 9{,}592$；$r_2(2) = 0$（故 Estermann 口径 $Q(100{,}000) = 1$），而 $E_{[4, 100000]} = 0$（所有 $4 \le 2k \le 100{,}000$ 均有双素数表法，最大最小素数见证在 $2k = 63{,}274$ 处取 $p_{\min} = 293$）；
    - 精确有序表法数：$r_2(4)=1,\, r_2(6)=1,\, r_2(8)=2,\, r_2(1{,}000)=56,\, r_2(10{,}000)=254,\, r_2(20{,}000)=462$，且 $1{,}000 \le 2k \le 20{,}000$ 内最小值为 $r_2(1{,}112) = 32$；
    - 二进区间 $(X/2, X]$ 上加权卷积相对均方误差 $\mathbb{E}\bigl[(G(2k)/(\mathfrak{S}_2(2k)\cdot 2k) - 1)^2\bigr]$ 随 $X$ 单调衰减：$X=2{,}000$ 时 `0.003122` $\to$ $X=5{,}000$ 时 `0.001916` $\to$ $X=10{,}000$ 时 `0.001290` $\to$ $X=20{,}000$ 时 `0.000854`；
    - 离散 Parseval 精确验证（$X_0 = 1{,}000$，DFT 点数 $4096 > 2X_0$）：$\sum_n G_p(n)^2 = 1{,}300{,}782{,}995.638011$ 与 $\int_0^1 |S(\alpha)|^4 d\alpha = 1{,}300{,}782{,}995.637929$ 相对误差 `6.323e-14`。

## 7. L3 正文与源码获取指引

- 官方出版商页面（LMS / Wiley DOI）：`https://doi.org/10.1112/plms/s2-44.4.307`
- zbMATH / JFM 权威索引：`https://zbmath.org/64.0126.05`
- 延伸对照：独立并列文献 [`van-der-corput-1937-goldbach-presque-tous`](./van-der-corput-1937-goldbach-presque-tous.md)、有效幂次改进 [`montgomery-vaughan-1975-exceptional-set`](./montgomery-vaughan-1975-exceptional-set.md) 与现代教材表述 [`vaughan-1997-hardy-littlewood-method`](./vaughan-1997-hardy-littlewood-method.md) Ch. 3。
