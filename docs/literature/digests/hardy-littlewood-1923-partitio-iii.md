# Some problems of 'Partitio numerorum'. III: On the expression of a number as a sum of primes (`hardy-littlewood-1923-partitio-iii`)

## 1. 元信息与适用定位

- **规范 ID**：`hardy-littlewood-1923-partitio-iii`
- **轨道 / 类型**：`classic` / `journal_paper`
- **作者与出处**：G. H. Hardy, J. E. Littlewood，*Acta Mathematica* 44 (1923), 1–70（`DOI: 10.1007/bf02403921` · `Zbl 48.0143.04`）
- **核查裁决**：`VERIFIED_WITH_CAVEATS`（三素数定理在拟 GRH $\Theta < 3/4$ 下严格成立；二元哥猜渐近式为启发式猜想且原始阈值非显式）
- **核心假设**：广义黎曼猜想 `grh` / 拟 GRH $\Theta < 3/4$（`conditional-other`）；原始阈值**非显式有效**（`constants_effective: false`）
- **关联本仓障碍与模块**：[`B09-grh-pointwise-single-log-gap`](../../route_barriers_2026.json)、[`B10-even-odd-character-covariance`](../../route_barriers_2026.json) · [`FareySobolevKit`](../../../lean/GoldbachCircleToolkit/FareySobolevKit.lean)、[`MajorArcGRH`](../../../lean/TwistedPrimeSumGRH/MajorArcGRH.lean)、[`MajorArcSingular`](../../../lean/TwistedPrimeSumGRH/MajorArcSingular.lean)、[`PrescribedResiduePacketsAC`](../../../lean/GoldbachCircleToolkit/PrescribedResiduePacketsAC.lean)、[`ArithmeticDivisorConstantsKit`](../../../lean/GoldbachCircleToolkit/ArithmeticDivisorConstantsKit.lean)

## 2. 核心问题与一页导读

本文是解析数论中 **Hardy–Littlewood 圆法（Circle Method）** 与 **哥德巴赫奇异级数（Singular Series）** 的奠基巨著。作者将素数加性问题转化为单位圆周上幂级数 $f(z) = \sum_{n=1}^{\infty} \Lambda(n) z^n$（$|z| = e^{-1/N}$）的 Cauchy 积分，借助 Farey 剖分与 Dirichlet 特征显式公式，在假定全体 Dirichlet $L$-函数非平凡零点实部上确界 $\Theta < 3/4$（特别是 GRH 即 $\Theta = 1/2$）的条件下首次证明**每个充分大的奇数均可表为三个素数之和**，同时推导出二元哥德巴赫猜想的经典渐近预测公式（Conjecture A）与孪生素数猜想等系列预测。

在 2026 年的 `goldbach-proofs` 形式化语境下，尽管 `lsernau/grh-lean`（`New.Main`）已在 Lean 基座中提供 GRH 的形式化入口，归档本文原始定理时仍必须忠实标注其原始条件假设（`grh` / $\Theta < 3/4$），并严格区分「条件已证的三素数渐近定理」与「仍未证明的二元哥德巴赫 Conjecture A」。

## 3. 可复用定理与引理清单

- **✅ 条件已证 · 三素数渐近定理（拟 GRH $\Theta < 3/4$ 下）**：
  设全体 Dirichlet $L$-函数非平凡零点满足 $\operatorname{Re}(\rho) \le \Theta < 3/4$，记 $R_3(n) = \sum_{a+b+c=n} \Lambda(a)\Lambda(b)\Lambda(c)$，则对充分大奇数 $n$ 有
  $$R_3(n) \sim \frac{1}{2}\,\mathfrak{S}_3(n)\, n^2, \qquad \mathfrak{S}_3(n) = \prod_{p \mid n}\left(1 - \frac{1}{(p-1)^2}\right) \prod_{p \nmid n}\left(1 + \frac{1}{(p-1)^3}\right).$$
  对一切奇数 $n$ 有 $\mathfrak{S}_3(n) > 1$（由 $p=2$ 贡献因子 $2$，而偶 $n$ 在 $p=2$ 处得 $1 - 1/(2-1)^2 = 0$，精确反映奇偶性）。
- **✅ 可复用结构 · 奇异级数与孪生素数常数**：
  二元奇异级数为
  $$\mathfrak{S}_2(n) = 2 C_2 \prod_{\substack{p \mid n \\ p > 2}} \frac{p-1}{p-2} \quad (2 \mid n), \qquad C_2 = \prod_{p > 2}\left(1 - \frac{1}{(p-1)^2}\right) \approx 0.6601618158.$$
  其有限截断与一致下界已在本仓 [`PrescribedResiduePacketsAC`](../../../lean/GoldbachCircleToolkit/PrescribedResiduePacketsAC.lean)（`prescribedSingularSeries_gt_half`）、[`MajorArcSingular`](../../../lean/TwistedPrimeSumGRH/MajorArcSingular.lean)（`singular_series_lower`）与 [`ArithmeticDivisorConstantsKit`](../../../lean/GoldbachCircleToolkit/ArithmeticDivisorConstantsKit.lean)（`twinPrimeConstant_bounds`）中纯 Mathlib 形式化。
- **⚠️ 启发式未证猜想 · Conjecture A（二元哥德巴赫渐近公式）**：
  对充分大偶数 $n$，预测 $r_2(n) = \#\{(p, q) : p + q = n\} \sim \mathfrak{S}_2(n)\,\frac{n}{(\log n)^2}$ 以及 $G(n) = \sum_{a+b=n}\Lambda(a)\Lambda(b) \sim \mathfrak{S}_2(n)\,n$。**本文未证明该猜想，严禁作为已证结论引用。**

## 4. 核心证明思路与形式化切入点

1. **拟 GRH 阈值 $\Theta < 3/4$ 的笔算核验**：
   取阻尼圆周 $|z| = e^{-1/N}$ 与阶数 $Q = N^{1/2}$ 的 Farey 剖分。在弧 $\mathfrak{M}_{a,q}$（$|\beta| \le \frac{1}{q Q}$）上，由 Mellin 逆变换与 $L(s, \chi)$ 显式公式，对 $w = 1/N - 2\pi i \beta$ 有逼近误差
   $$|E_{a,q}(\beta)| \ll q^{1/2} N^{\Theta + 1/2} |\beta|^{1/2} (\log N)^C \le q^{1/2} N^{\Theta + 1/2} (q Q)^{-1/2} (\log N)^C = N^{\Theta + 1/4} (\log N)^C,$$
   其中 $q^{1/2}$ 精确抵消。结合 Parseval 恒等式 $\int_0^1 |f(e^{-1/N + 2\pi i \alpha})|^2\,d\alpha \ll N \log N$，三元余项受控于
   $$\int_0^1 |E|^3\,d\alpha \le (\sup |E|) \int_0^1 |E|^2\,d\alpha \ll N^{\Theta + 5/4} (\log N)^{C+1}.$$
   该误差严格小于主项 $N^2$ 当且仅当 $\Theta + 5/4 < 2 \iff \Theta < 3/4$；在 GRH（$\Theta = 1/2$）下给出 $O(N^{7/4+\varepsilon})$ 余项。
2. **形式化切入点**：
   现代 Lean 形式化通常以有限截断圆周和（替代无穷级数 $z^n$）配合本仓 [`FareySobolevKit`](../../../lean/GoldbachCircleToolkit/FareySobolevKit.lean) 的有限 Farey 剖分及 [`MajorArcGRH`](../../../lean/TwistedPrimeSumGRH/MajorArcGRH.lean) / [`MajorArcSingular`](../../../lean/TwistedPrimeSumGRH/MajorArcSingular.lean) 的 GRH 主弧积分与奇异级数下界完成组装。

## 5. 已知勘误、边界局限与排雷警示

- **二元单对数缺口（`B09`）**：将上述 GRH 圆法直接用于二元哥德巴赫（主项 $\mathfrak{S}_2(n) n$）时，Parseval 给出的次弧 $L^2$ 界为 $O(n \log n)$，恰比主项多出 1 个 $\log n$ 因子，导致 GRH 本身完全无法推出二元哥德巴赫猜想（见 [`B09-grh-pointwise-single-log-gap`](../../route_barriers_2026.json)）。
- **阈值非显式与阻尼核差异**：1923 原文未计算显式 $N_0$；需显式三素数界时应转向无条件完全证明 `helfgott-2013-ternary-goldbach` 或本仓 GRH 主弧工具链。
- **区分条件与无条件假设**：尽管 2026 年 `goldbach-proofs` 社区在 Lean 中提供了 `New.grh`，引用 1923 原文定理时须保持假设字段为 `grh` / `conditional-other`，不得改写历史文献本身的条件性。

## 纸笔核查记录

- **核查日期 / 审校者**：`2026-12-04` · Wave 2 Batch A 纸笔核查（`DOI: 10.1007/bf02403921`、`Zbl 48.0143.04`、拟 GRH 指数 $\Theta < 3/4$ 推导 + `verify_batch_a.py` 独立数值复算）
- **8 项必检结论**：
  - `quantifiers_uniformity`: `PASS` — 奇异级数 $\mathfrak{S}_2(n) \ge 2 C_2 > 1.32$（偶 $n$）、$\mathfrak{S}_3(n) > 1$（奇 $n$）一致有正下界；
  - `log_and_boundary_terms`: `PASS` — $R_3(n) \sim \frac{1}{2}\mathfrak{S}_3(n)n^2$ 与 $G(n) \sim \mathfrak{S}_2(n)n$ 因子 $1/2$ 与对数权量级严格自洽；
  - `sign_and_parity`: `PASS` — 偶 $n$ 时 $p=2$ 因子给出 $\mathfrak{S}_3(n) = 0$，奇 $n$ 时 $\mathfrak{S}_2(n) = 0$，奇偶相容性严格成立；
  - `effectiveness_clarity`: `CAVEAT` — 1923 原文为充分大渐近结论，未给出显式 $N_0$（`constants_effective: false`）；
  - `circularity_hidden_assumptions`: `CAVEAT` — 三素数定理条件依赖于拟 GRH $\Theta < 3/4$；二元 Conjecture A 为未证猜想，已显式隔离警示；
  - `scaling_edge_cases`: `PASS` — $Q = N^{1/2}$ 配平使 $q^{1/2}$ 因子精确消去，指数 $\Theta + 5/4 < 2$ 临界点无误；
  - `citation_and_errata`: `PASS` — 经典原著，后续由 Vinogradov (1937) 去除三素数对 GRH 的依赖；
  - `empirical_or_formal_check`: `PASS` — `verify_batch_a.py` 独立复算实测结果：
    - 孪生素数常数 $C_2$（截断至 $p \le 499{,}979$）：`0.6601619097`（理论值 $\approx 0.6601618158$）；
    - 二元奇异级数与真实 $G(n)$ / $r_2(n)$ 比对：
      - $n = 10{,}000$：$\mathfrak{S}_2(n) = 1.760432$，$G(n) = 16855.21$ vs $\mathfrak{S}_2(n)n = 17604.32$（比值 `0.95745`），$r_2(n) = 254$ vs $\mathfrak{S}_2(n)n/\log^2 n = 207.5$；
      - $n = 100{,}000$：$G(n) = 176573.65$ vs $\mathfrak{S}_2(n)n = 176043.18$（比值 `1.00301`），$r_2(n) = 1620$ vs 预测 `1328.2`；
      - $n = 210{,}000$（含因子 $3,5,7$）：$\mathfrak{S}_2(n) = 4.225036$，$G(n) = 874939.13$ vs $\mathfrak{S}_2(n)n = 887257.61$（比值 `0.98612`）；
    - 三元奇异级数与真实 $R_3(n)$ 比对：
      - $n = 501$：$\mathfrak{S}_3(n) = 1.533918$，$R_3(n) = 186127.5$ vs $\frac{1}{2}\mathfrak{S}_3(n)n^2 = 192507.5$（比值 `0.96686`）；
      - $n = 1001$：$\mathfrak{S}_3(n) = 2.185709$，$R_3(n) = 1034853.6$ vs `1095041.3`（比值 `0.94504`）；
      - $n = 2001$：$\mathfrak{S}_3(n) = 1.528639$，$R_3(n) = 3046769.5$ vs `3060336.5`（比值 `0.99557`）；
      - 奇偶验证：$\mathfrak{S}_3(1000) = 0.0$。

## 7. L3 正文与源码获取指引

- 官方 DOI 落地页：`https://doi.org/10.1007/bf02403921`（*Acta Mathematica* 44, 1923）。
- zbMATH 书目页：`https://zbmath.org/48.0143.04`。
- 查询本仓获取计划：`python scripts/lit_fetch.py --id hardy-littlewood-1923-partitio-iii`（非营利学术摘要遵循 MIT/Apache-2.0 兼容原则，不镜像原始 PDF）。
