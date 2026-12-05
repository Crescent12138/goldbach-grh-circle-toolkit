# Sommes trigonometriques sur les nombres premiers (`vaughan-1977-trigonometric-sums`)

## 1. 元信息与适用定位

- **规范 ID**：`vaughan-1977-trigonometric-sums`
- **轨道 / 类型**：`classic` / `journal_paper`
- **作者与出处**：R. C. Vaughan，*C. R. Acad. Sci. Paris Sér. A-B* 285 (1977), A981–A983（`Zbl 0374.10025`）
- **核查裁决**：`VERIFIED_SOUND`（精确 Dirichlet 卷积环恒等式，Python 复算误差 `7.1e-15`，且已在本仓纯 Mathlib 模块 `PrescribedResiduePacketsAC` 完成 Lean 4 形式化）
- **核心假设**：无条件（`unconditional`），**全显式有效常数**（`constants_effective: true`）
- **关联本仓靶点与模块**：[`C01-cofactor-prime-shifted-and-goldbach`](../../route_barriers_2026.json) · [`PrescribedResiduePacketsAC`](../../../lean/GoldbachCircleToolkit/PrescribedResiduePacketsAC.lean)、[`ArithProgCircleKit`](../../../lean/GoldbachCircleToolkit/ArithProgCircleKit.lean)、[`VinogradovReciprocalKit`](../../../lean/GoldbachCircleToolkit/VinogradovReciprocalKit.lean)、[`OscillatoryIntegralSmoothingKit`](../../../lean/GoldbachCircleToolkit/OscillatoryIntegralSmoothingKit.lean)

## 2. 核心问题与一页导读

这篇仅三页的法文短报给出了 20 世纪解析数论最优雅的代数恒等式之一——**Vaughan 恒等式（Vaughan's Identity）**。在 Dirichlet 级数恒等式
$$-\frac{\zeta'}{\zeta}(s) = F(s)\,(-\zeta'(s)) - F(s)\,G(s)\,\zeta(s) - \left(\frac{1}{\zeta(s)} - F(s)\right)\left(\frac{\zeta'(s)}{\zeta(s)} + G(s)\right) + G(s)$$
（其中 $F(s) = \sum_{u \le U} \mu(u) u^{-s}$、$G(s) = \sum_{v \le V} \Lambda(v) v^{-s}$）中比较 $k^{-s}$ 系数，即可将任意 $k > V$ 上的 von Mangoldt 函数 $\Lambda(k)$ 精确拆解为两类易控的 **Type-I 和**（外层变量 $\le U$ 或 $\le UV$，内层为平滑等比和）与一类双边皆大（$m > U, n > V$）的 **Type-II 双线性型**。这一恒等式将 Vinogradov 次弧素数指数和定理与 Bombieri–Vinogradov 定理的证明缩短至数页，并成为 Helfgott、Tao 及 2026 年破奇偶预印本双线性拆分的核心代数部件。

## 3. 可复用定理与引理清单

- **核心恒等式 · 点态 Vaughan 恒等式（已在本仓 Lean 4 形式化）**：
  对任意整数 $U \ge 1, V \ge 1$ 及任意 $k > V$，记
  $$c_{U,V}(d) = \sum_{\substack{u \mid d \\ u \le U,\, d/u \le V}} \mu(u)\Lambda\!\left(\frac{d}{u}\right) \quad (d \le UV), \qquad a_U(m) = \sum_{\substack{u \mid m \\ u \le U}} \mu(u),$$
  则精确成立
  $$\Lambda(k) = \underbrace{\sum_{\substack{d m = k \\ d \le U}} \mu(d)\log m}_{\text{Type Ia}} \;-\; \underbrace{\sum_{\substack{d m = k \\ d \le UV}} c_{U,V}(d)}_{\text{Type Ib}} \;-\; \underbrace{\sum_{\substack{m n = k \\ m > U,\, n > V}} a_U(m)\Lambda(n)}_{\text{Type II}}.$$
  对应本仓 [`PrescribedResiduePacketsAC`](../../../lean/GoldbachCircleToolkit/PrescribedResiduePacketsAC.lean) 中的纯 Mathlib 定理 `vaughan_identity_pointwise` 与等差数列指数和分解 `apMangoldtSum_vaughan_decomp`。
- **推论 · 无条件素数指数和估计**：
  对 $|\alpha - a/q| \le 1/q^2$（$(a,q)=1$），取参数 $U = V \approx N^{2/5}$（或随 $q$ 平衡）并结合 Type-I 线性等比和与 Type-II Cauchy–Schwarz + Vinogradov 倒数和，即得
  $$\left|\sum_{k \le N} \Lambda(k) e(\alpha k)\right| \ll \left(N q^{-1/2} + N^{4/5} + N^{1/2} q^{1/2}\right) (\log N)^4.$$

## 4. 核心证明思路与形式化切入点

1. **纯算术函数环证明（零解析前提）**：
   在 `ArithmeticFunction ℝ` 卷积环中将 $\mu = \mu_{\le U} + \mu_{> U}$、$\Lambda = \Lambda_{\le V} + \Lambda_{> V}$ 代入 $\Lambda_{> V} = (\mu_{\le U} + \mu_{> U}) * \zeta * \Lambda_{> V}$，利用 $\zeta * \Lambda = \log$ 与 $(\mu_{> U} * \zeta)(m) = -\mathbf{1}_{m > U}\, a_U(m)$（因为 $\mu * \zeta = \mathbf{1}$），仅需约 30 行纯代数运算即证毕（见本仓 [`PrescribedResiduePacketsAC`](../../../lean/GoldbachCircleToolkit/PrescribedResiduePacketsAC.lean) 第 419–470 行）。
2. **与本仓其他工具链的无缝衔接**：
   - Type-I 线性等比和直接调用 [`ArithProgCircleKit`](../../../lean/GoldbachCircleToolkit/ArithProgCircleKit.lean) 的 `apTypeISum_norm_le_vinogradov` 与 [`VinogradovReciprocalKit`](../../../lean/GoldbachCircleToolkit/VinogradovReciprocalKit.lean) 的 `vinogradov_reciprocal_sum`；
   - Type-II 近对角除数质量与光滑核界可对接 [`OscillatoryIntegralSmoothingKit`](../../../lean/GoldbachCircleToolkit/OscillatoryIntegralSmoothingKit.lean) 的 `bilinear_nearDiag_mass_le`；
   - 2026 候选靶点 [`C01-cofactor-prime-shifted-and-goldbach`](../../route_barriers_2026.json) 对另一素数变量同样依赖 Vaughan 分解以配齐双线性 Type-II 区间。

## 5. 已知勘误、边界局限与排雷警示

- **高危边界陷阱 · 头段 $1 \le k \le V$ 不可遗漏**：恒等式右侧在 $1 \le k \le V$ 上**不等于** $\Lambda(k)$（差出 $\Lambda_{\le V}(k)$）；对完整区间 $1 \le k \le N$ 求指数和时，必须写成
  $$\sum_{1 \le k \le N} \Lambda(k) e(\alpha k) = \sum_{1 \le k \le V} \Lambda(k) e(\alpha k) + S_{\text{Ia}} - S_{\text{Ib}} - S_{\text{II}},$$
  其中 $S_{\text{Ia}}, S_{\text{Ib}}, S_{\text{II}}$ 均求和于 $V < k \le N$。实测 $U = 20, V = 30$ 时若误漏头段，在 $1 \le k \le 30$ 上最大点误差高达 `3.3673`。
- **对称/非对称记法核对**：部分文献将截断取 $U = V$ 并在 $k > U$ 上写对称四项形式；本仓 [`PrescribedResiduePacketsAC`](../../../lean/GoldbachCircleToolkit/PrescribedResiduePacketsAC.lean) 采用更通用的双参数 $(U, V)$ 形式（要求 $U \ge 1$ 且 $k > V$），套用公式时务必统一 $U, V$ 角色。
- **1977 短报篇幅精简**：原文仅 3 页，具体参数配平与显式常数细节建议对照 Vaughan 专著 *The Hardy–Littlewood Method* 与 Davenport Ch. 24–25。

## 纸笔核查记录

- **核查日期 / 审校者**：`2026-12-04` · Wave 2 Batch A 纸笔核查（zbMATH `Zbl 0374.10025` + 本仓 Lean 4 `PrescribedResiduePacketsAC.vaughan_identity_pointwise` 源码核对 + `verify_batch_a.py` 数值精度复算）
- **8 项必检结论**：
  - `quantifiers_uniformity`: `PASS` — 对一切 $U \ge 1, V \ge 1$ 及一切 $k > V$ 精确成立；
  - `log_and_boundary_terms`: `PASS` — 头段 $1 \le k \le V$ 与截断条件 $d \le UV$ 边界明确无歧义；
  - `sign_and_parity`: `PASS` — 三项符号 $(+, -, -)$ 与 $(\mu_{>U}*\zeta)(m) = -a_U(m)$ 逐项核对精确；
  - `effectiveness_clarity`: `PASS` — 纯代数恒等式，无任何非有效常数；
  - `circularity_hidden_assumptions`: `PASS` — 纯初等无条件算术函数卷积恒等式；
  - `scaling_edge_cases`: `PASS` — 边界 $k \le V$ 反例与 $k > V$ 全量区间均经检验；
  - `citation_and_errata`: `PASS` — 经典短报无实质性数学勘误；
  - `empirical_or_formal_check`: `PASS` — `verify_batch_a.py` 在 $N = 5000, U = 20, V = 30$ 独立复算实测：
    - 点态检验（全部 $30 < k \le 5000$）：$\max_k |\Lambda(k) - (\text{Type Ia} - \text{Type Ib} - \text{Type II})| = 7.105 \times 10^{-15}$（机器浮点精度）；
    - 边界对照（若错误忽略 $1 \le k \le 30$ 头段）：最大点误差 `3.367296`；
    - 指数和 $\sum_{30 < k \le 5000} \Lambda(k) e(\alpha k)$ 实测误差：
      - $\alpha = 0.137$：$|S_{\text{tail}}| = 6.5391$，$|S_{\text{Ia}}| = 6.84$，$|S_{\text{Ib}}| = 29.79$，$|S_{\text{II}}| = 19.08$，$|\text{LHS} - \text{RHS}| = 1.004 \times 10^{-13}$；
      - $\alpha = \sqrt{2} - 1$：$|S_{\text{tail}}| = 216.3033$，$|\text{LHS} - \text{RHS}| = 1.711 \times 10^{-13}$；
      - $\alpha = 3/17$：$|S_{\text{tail}}| = 244.0427$，$|\text{LHS} - \text{RHS}| = 1.167 \times 10^{-12}$；
    - 形式化交叉验证：本仓 `PrescribedResiduePacketsAC.vaughan_identity_pointwise` 已通过 Lean 4.36.0 纯 Mathlib 三公理审计。

## 7. L3 正文与源码获取指引

- zbMATH 书目页：`https://zbmath.org/0374.10025`（*C. R. Acad. Sci. Paris* 285, 1977, A981–A983）。
- 推荐配套教材：R. C. Vaughan, *The Hardy–Littlewood Method* (2nd ed., Cambridge Univ. Press, 1997), Ch. 3；H. Davenport, *Multiplicative Number Theory* (3rd ed.), Ch. 24–25。
- 本仓 Lean 4 形式化实现：[`lean/GoldbachCircleToolkit/PrescribedResiduePacketsAC.lean`](../../../lean/GoldbachCircleToolkit/PrescribedResiduePacketsAC.lean)。
- 查询获取计划：`python scripts/lit_fetch.py --id vaughan-1977-trigonometric-sums`（非营利 MIT/Apache-2.0 兼容独立摘要，不镜像原始 PDF）。
