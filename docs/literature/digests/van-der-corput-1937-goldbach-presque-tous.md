# Sur l'hypothèse de Goldbach pour presque tous les nombres pairs (`van-der-corput-1937-goldbach-presque-tous`)

## 1. 元信息与适用定位

- **规范 ID**：`van-der-corput-1937-goldbach-presque-tous`
- **轨道 / 类型**：`classic` / `journal_paper`（法语原著，`language: "fr"`）
- **作者与出处**：J. G. van der Corput，*Acta Arithmetica* 2 (1937), no. 2, 266–290（`DOI: 10.4064/aa-2-2-266-290` · `Zbl 0018.05203` · `EuDML 205454`）
- **核查裁决**：`VERIFIED_WITH_CAVEATS`（独立完成的首篇无条件几乎所有偶数满足二元哥猜的长篇法语论文；注意事项为主弧经 Siegel–Walfisz 导致常数非有效、历史扫描 PDF 存在 OCR 误识风险，且 Crossref 卷起始年记 1936 而实际刊行年为 1937）
- **核心假设**：无条件（`unconditional`），常数**非有效**（`constants_effective: false`）
- **关联本仓障碍与模块**：[`B09-grh-pointwise-single-log-gap`](../../route_barriers_2026.json)、[`B12-green-tao-and-moments`](../../route_barriers_2026.json) · [`FareySobolevKit`](../../../lean/GoldbachCircleToolkit/FareySobolevKit.lean)、[`VinogradovReciprocalKit`](../../../lean/GoldbachCircleToolkit/VinogradovReciprocalKit.lean)、[`CongruenceVarianceCircleKit`](../../../lean/GoldbachCircleToolkit/CongruenceVarianceCircleKit.lean)、[`OscillatoryIntegralSmoothingKit`](../../../lean/GoldbachCircleToolkit/OscillatoryIntegralSmoothingKit.lean)

## 2. 核心问题与一页导读

紧随 Vinogradov 1937 年发表无条件素数指数和估计与三素数定理（[`vinogradov-1937-three-primes`](./vinogradov-1937-three-primes.md)）之后，van der Corput 于 *Acta Arithmetica* 第 2 卷第 2 期（1937，共 25 页，法语撰写）独立给出了**无条件二元哥猜例外集对数幂节省定理**：对任意固定 $A > 0$，不超过 $X$ 且不能表为两素数之和的偶数个数满足 $E(X) \ll_A X / (\log X)^A$。该文与 Chudakov（1937/1938）和 Estermann（[`estermann-1938-goldbach-almost-all`](./estermann-1938-goldbach-almost-all.md)）并称“无条件几乎所有二元哥猜三驾马车”，彻底移除了 Hardy–Littlewood (1923) 的 GRH 条件依赖。

## 3. 可复用定理与引理清单

1. **主定理（几乎所有偶数二元哥猜，无条件对数幂界）**：对任意固定常数 $A > 0$，不超过 $X$ 的二元哥猜例外偶数个数满足
   $$E(X) = O_A\!\left(\frac{X}{(\log X)^A}\right),$$
   等价于例外偶数在全体偶数中的自然密度为 $0$，且具有超越任意对数次幂的衰减速度。
2. **圆法均方例外集估计链**：通过 Farey 剖分、对数高度主弧 $q \le (\log X)^B$ 的 Siegel–Walfisz 逼近、次弧 Vinogradov 素数指数和一致上界以及 $L^2$ Bessel/Parseval 不等式，将逐点二元卷积的偏差平方平均转化为四阶矩 $\int_{\mathfrak{m}} |S(\alpha)|^4 d\alpha$ 估计。

## 4. 核心证明思路与形式化切入点

1. **历史与方法学定位**：van der Corput 的 25 页法语原文完整展开了 Vinogradov 双线性素数指数和与圆法 $L^2$ 均方的对接细节，历史价值极高；但现代 Lean 形式化更宜采用 Vaughan 恒等式（[`vaughan-1977-trigonometric-sums`](./vaughan-1977-trigonometric-sums.md)）简化次弧，并结合本仓 [`VinogradovReciprocalKit`](../../../lean/GoldbachCircleToolkit/VinogradovReciprocalKit.lean)、[`FareySobolevKit`](../../../lean/GoldbachCircleToolkit/FareySobolevKit.lean) 与 [`CongruenceVarianceCircleKit`](../../../lean/GoldbachCircleToolkit/CongruenceVarianceCircleKit.lean) 模块。
2. **向有效幂次节省的演进**：从 van der Corput (1937) / Estermann (1938) 的非有效 $X (\log X)^{-A}$ 跨越到有效幂次节省 $X^{1-\delta}$，关键是 Montgomery–Vaughan (1975)（[`montgomery-vaughan-1975-exceptional-set`](./montgomery-vaughan-1975-exceptional-set.md)）用 Gallagher 零点密度与 Deuring–Heilbronn 排斥取代 Siegel–Walfisz 主弧。

## 5. 已知勘误、边界局限与排雷警示

- **Siegel–Walfisz 非有效性**：与 Estermann (1938) 相同，主弧模范围 $q \le (\log X)^B$ 直接继承了 Siegel 零点的非有效性，所有隐含常数不可有效计算。
- **1937 扫描 PDF OCR 风险**：EuDML (`205454`) 与 Polish DML (`matwbn.icm.edu.pl`) 提供的公开 PDF 为 1937 年老铅字扫描版；按本库规范，严禁未经原页视觉双校验就引用其 OCR 文本中的公式或常数。
- **卷期年份差异与 $n = 2$ 边界**：Crossref 索引中 `Acta Arith. 2` 卷起始年标为 `1936`，但第 2 期（pp. 266–290）实际出版于 `1937`（与 `Zbl 0018.05203` 一致）；同时须显式区分正偶数 $n = 2$（$r_2(2) = 0$）与 $n \ge 4$ 的例外集口径。

## 纸笔核查记录

- **核查日期 / 审校者**：`2026-12-04` · Wave 4B 纸笔与数值核查（`Zbl 0018.05203` + `EuDML 205454` + Crossref `10.4064/aa-2-2-266-290` + Python `verify_batch_4b.py` 实测）
- **8 项必检结论**：
  - `quantifiers_uniformity`: `PASS` — 任意固定 $A > 0$ 下主弧参数选择与次弧节省一致匹配；
  - `log_and_boundary_terms`: `PASS` — $L^2$ 均方损失一个 $\log X$ 因子由 $(\sup_{\mathfrak{m}} |S|)^2$ 的任意对数幂节省吸收，已明确标注 $n = 2$ 边界口径；
  - `sign_and_parity`: `PASS` — 偶数奇异级数下界严格为正（$\ge 2C_2 \approx 1.32032$）；
  - `effectiveness_clarity`: `CAVEAT` — Siegel–Walfisz 导致隐含常数非有效；
  - `circularity_hidden_assumptions`: `PASS` — 无条件圆法证明，不依赖 GRH；
  - `scaling_edge_cases`: `PASS` — 主弧与次弧分界 $q \le (\log X)^B$ 尺度严谨；
  - `citation_and_errata`: `CAVEAT` — 已核清 Crossref `1936` vs zbMATH/Acta Arith. `1937` 的卷期年份差异，并标注法语历史扫描件 OCR 警示；
  - `empirical_or_formal_check`: `PASS` — Python（`verify_batch_4b.py`）独立验证至 $N = 100{,}000$：$E_{[4, 100000]} = 0$（最大最小素数见证 $p_{\min}(63{,}274) = 293$），$r_2(2) = 0$；二进区间 $(X/2, X]$ 上 von Mangoldt 卷积相对 $L^2$ 均方误差从 $X = 2{,}000$ 的 `0.003122` 稳步降至 $X = 20{,}000$ 的 `0.000854`；$X_0 = 1{,}000$ 上离散 Parseval 等式 $\sum G_p(n)^2 = \int_0^1 |S(\alpha)|^4 d\alpha$ 吻合至相对误差 `6.323e-14`。

## 7. L3 正文与源码获取指引

- EuDML 开放获取记录（官方历史扫描档案）：`https://eudml.org/doc/205454`
- Polish DML 官方 PDF：`http://matwbn.icm.edu.pl/ksiazki/aa/aa2/aa2211.pdf`（历史扫描件，不入仓）
- IMPAN 官方 DOI：`https://doi.org/10.4064/aa-2-2-266-290` · zbMATH：`https://zbmath.org/0018.05203`
