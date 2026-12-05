# Representation of an odd number as a sum of three primes (`vinogradov-1937-three-primes`)

## 1. 元信息与适用定位

- **规范 ID**：`vinogradov-1937-three-primes`
- **轨道 / 类型**：`classic` / `journal_paper`
- **作者与出处**：I. M. Vinogradov（И. М. Виноградов），*Dokl. Akad. Nauk SSSR* 15 (1937), 291–294（完整证明载 *Mat. Sb.* (N.S.) 2(44) (1937), 179–195；`Zbl 0016.29101`）
- **核查裁决**：`VERIFIED_WITH_CAVEATS`（无条件三素数定理完全成立，但主弧依赖 Siegel–Walfisz 导致阈值 $N_0$ 严格非有效）
- **核心假设**：无条件（`unconditional`），阈值常数**非有效**（`constants_effective: false`）
- **关联本仓障碍与模块**：[`P01-lemma-M-liouville-prime-multipliers`](../../route_barriers_2026.json) · [`VinogradovReciprocalKit`](../../../lean/GoldbachCircleToolkit/VinogradovReciprocalKit.lean)、[`ArithProgCircleKit`](../../../lean/GoldbachCircleToolkit/ArithProgCircleKit.lean)、[`FareySobolevKit`](../../../lean/GoldbachCircleToolkit/FareySobolevKit.lean)、[`WeylDifferencingHuaKit`](../../../lean/GoldbachCircleToolkit/WeylDifferencingHuaKit.lean)

## 2. 核心问题与一页导读

在 Hardy 与 Littlewood（1923）条件证明弱哥德巴赫猜想十四年后，Vinogradov 实现了 20 世纪解析数论最著名的无条件突破之一：无需假设 GRH，仅凭初等双线性拆分与有理逼近倒数和引理，对素数指数和 $S(\alpha) = \sum_{p \le N} e(\alpha p)$ 在次弧上取得了幂次/任意对数幂节省，从而彻底移除了三素数圆法次弧对 $L$-函数零点假设的依赖，无条件证明了**所有充分大的奇数均可表为三个素数之和**（Vinogradov 三素数定理）。

该工作同时奠定了现代素数双线性型（Type-I / Type-II）估计范式，其核心倒数和引理已在本仓 [`VinogradovReciprocalKit`](../../../lean/GoldbachCircleToolkit/VinogradovReciprocalKit.lean) 中完成纯 Mathlib Lean 4 形式化。

## 3. 可复用定理与引理清单

- **Theorem（Vinogradov 三素数定理）**：
  存在（非有效的）常数 $N_0$，使一切奇数 $N \ge N_0$ 均可表为三个素数之和，且加权表示数满足渐近公式
  $$R_3(N) = \sum_{a+b+c=N} \Lambda(a)\Lambda(b)\Lambda(c) = \frac{1}{2}\,\mathfrak{S}_3(N)\, N^2 + O_A\!\left(\frac{N^2}{(\log N)^A}\right) \qquad (\forall A > 0).$$
- **次弧素数指数和估计（Vinogradov 双线性界）**：
  若 $|\alpha - a/q| \le 1/q^2$（$(a,q)=1$），则
  $$\left|\sum_{p \le N} (\log p)\, e(\alpha p)\right| \ll \left(N q^{-1/2} + N^{4/5} + N^{1/2} q^{1/2}\right) (\log N)^C.$$
  特别地，当 $(\log N)^B \le q \le N (\log N)^{-B}$ 时，次弧上一致取得 $|S(\alpha)| \ll N (\log N)^{C - B/2}$ 的任意对数幂节省。
- **Vinogradov 倒数和引理（本仓已形式化）**：
  对 $|\alpha - a/q| \le 1/q^2$（$(a,q)=1$），有
  $$\sum_{1 \le m \le M} \min\!\left(U,\, \frac{1}{2\|m\alpha\|}\right) \ll \left(\frac{M}{q} + 1\right)(U + q \log q),$$
  对应本仓 [`VinogradovReciprocalKit`](../../../lean/GoldbachCircleToolkit/VinogradovReciprocalKit.lean) 中的 `vinogradov_reciprocal_sum`。

## 4. 核心证明思路与形式化切入点

1. **主次弧切分**：令 $Q = (\log N)^B$，主弧 $\mathfrak{M}$ 为 $q \le Q$、$|\alpha - a/q| \le Q/N$ 的窄邻域，其余 $[0,1]\setminus \mathfrak{M}$ 为次弧 $\mathfrak{m}$。
2. **主弧（非有效性根源）**：对 $q \le (\log N)^B$ 直接调用 Siegel–Walfisz 定理给出 $\psi(N; q, a) = N/\varphi(q) + O_A(N(\log N)^{-A})$，得到主项 $\frac{1}{2}\mathfrak{S}_3(N)N^2$。
3. **次弧（双线性消去）**：通过双线性拆分将素数和归约至 Type-I（线性等比和）与 Type-II（Cauchy–Schwarz 平方展开 + Vinogradov 倒数和）估计，再结合 Parseval $\int_0^1 |S(\alpha)|^2\,d\alpha \ll N\log N$ 得 $\int_{\mathfrak{m}} |S(\alpha)|^3\,d\alpha \le (\sup_{\mathfrak{m}} |S|) \cdot N \log N = O_A(N^2 (\log N)^{-A})$。
4. **形式化切入点**：
   本仓 [`VinogradovReciprocalKit`](../../../lean/GoldbachCircleToolkit/VinogradovReciprocalKit.lean) 已以无排序球堆积法证毕核心倒数和引理；[`ArithProgCircleKit`](../../../lean/GoldbachCircleToolkit/ArithProgCircleKit.lean) 的 `apTypeISum_norm_le_vinogradov` 已将其对接至等差数列 Type-I 和；在 2026 目标 [`P01-lemma-M-liouville-prime-multipliers`](../../route_barriers_2026.json)（引理 M）中，Vinogradov 素数指数和界仍是核心输入之一。

## 5. 已知勘误、边界局限与排雷警示

- **关键局限 · 阈值 $N_0$ 非有效**：由于主弧使用 Siegel–Walfisz 定理（因潜在例外实零点 Siegel 零点的非有效性），1937 原文无法给出显式 $N_0$（`constants_effective: false`）。若需要有效阈值，必须改用扣除可能 Siegel 零点或零点计算验证的后续文献：Borozdkin (1956, $e^{e^{16.038}}$)、Chen–Wang (1989, $e^{e^{11.503}}$)、Liu–Wang (2002, $e^{3100}$)，直至 Helfgott (2013, `helfgott-2013-ternary-goldbach`) 的完全解决。
- **双线性拆分的现代化替代**：Vinogradov 1937 原文的初等筛法双线性拆解较为繁琐，现代文献与本仓工具链普遍改用 `vaughan-1977-trigonometric-sums`（Vaughan 恒等式）或 Heath-Brown 恒等式实现同一目标。
- **无法突破单点二元哥猜**：次弧对数幂节省配合 Parseval 仅在三次方积分中胜过 $N^2$；在二元积分 $\int_{\mathfrak{m}} S(\alpha)^2 e(-N\alpha)\,d\alpha$ 中无法对单个偶数击败主项 $N$，仅能推出例外集密度为零。

## 纸笔核查记录

- **核查日期 / 审校者**：`2026-12-04` · Wave 2 Batch A 纸笔核查（zbMATH `Zbl 0016.29101` + `verify_batch_a.py` 素数指数和与倒数和实测）
- **8 项必检结论**：
  - `quantifiers_uniformity`: `PASS` — 主次弧切分对任意固定 $A > 0$（取 $B$ 充分大）一致有效；
  - `log_and_boundary_terms`: `PASS` — 倒数和引理在小 $q$ 时须将 $\log q$ 记作 $1 + \log q$ 以防 $q = 1$ 退化；
  - `sign_and_parity`: `PASS` — 奇异级数 $\mathfrak{S}_3(N)$ 对奇 $N$ 严格大于 $1$；
  - `effectiveness_clarity`: `CAVEAT` — 主弧调用 Siegel–Walfisz，阈值 $N_0$ 严格非有效（`constants_effective: false`）；
  - `circularity_hidden_assumptions`: `PASS` — 完全无条件证明，不依赖 RH/GRH；
  - `scaling_edge_cases`: `PASS` — Dirichlet 逼近配平 $q \in [Q, N/Q]$ 在次弧两端给出对称上界 $N Q^{-1/2}$；
  - `citation_and_errata`: `PASS` — 简报（*Dokl.* 15, 291–294）与全文（*Mat. Sb.* 2, 179–195）逻辑一致，无实质勘误；
  - `empirical_or_formal_check`: `PASS` — `verify_batch_a.py` 实测次弧素数指数和 $S(\alpha) = \sum_{p \le N} (\log p) e(\alpha p)$ 与倒数和界：
    - $\alpha = \sqrt{2} - 1$：$N = 1000$ 时 $|S(\alpha)|/\theta(N) = 46.60 / 956.25 = 0.04874$；$N = 10{,}000$ 时 $122.98 / 9895.99 = 0.01243$；$N = 50{,}000$ 时 $466.27 / 49732.02 = 0.00938$；
    - $\alpha = 13/101$：$N = 1000$ 时比值 `0.07569`；$N = 10{,}000$ 时 `0.02932`；$N = 50{,}000$ 时 `0.01462`；
    - Vinogradov 倒数和验证：$(M, U, a/q) = (100, 50, 7/29)$ 得 $\text{LHS} = 478.72 \le 656.79 = (M/q+1)(U+q\log q)$；$(250, 120, 19/67)$ 得 `1373.80 <= 1900.65`；$(500, 200, 31/101)$ 得 `3060.67 <= 3963.79`，全部严格通过。

## 7. L3 正文与源码获取指引

- zbMATH 书目页：`https://zbmath.org/0016.29101`。
- 现代标准精读替代本：H. Davenport, *Multiplicative Number Theory* (3rd ed.), Ch. 25–26；R. C. Vaughan, *The Hardy–Littlewood Method* (2nd ed.), Ch. 3；潘承洞、潘承彪《哥德巴赫猜想》。
- 查询获取计划：`python scripts/lit_fetch.py --id vinogradov-1937-three-primes`（非营利 MIT/Apache-2.0 兼容独立摘要，不镜像版权原文）。
