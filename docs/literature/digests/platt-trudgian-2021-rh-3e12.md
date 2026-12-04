# The Riemann hypothesis is true up to $3\cdot 10^{12}$ (`platt-trudgian-2021-rh-3e12`)

## 1. 元信息与适用定位

- **规范 ID**：`platt-trudgian-2021-rh-3e12`
- **轨道 / 类型**：`classic` / `journal_paper`
- **作者与出处**：Dave Platt, Tim Trudgian，*Bulletin of the London Mathematical Society* 53 (2021), no. 3, 792–797（`DOI: 10.1112/blms.12460` · [`arXiv:2004.09765`](https://arxiv.org/abs/2004.09765)）
- **核查裁决**：`VERIFIED_WITH_CAVEATS`（同行评审的严格区间算术有限 RH 标杆，50 位精度 Riemann–von Mangoldt 复算完全吻合；但仅覆盖 $\zeta(s)$ 且属外部 HPC 区间算术证书而非 Lean 内核证明）
- **核心假设**：无条件有限高度验证（`unconditional` + `finite-rh`），**全显式有效常数**（`constants_effective: true`）
- **关联本仓模块与指南**：[`ExplicitChebyshevMertensKit`](../../../lean/GoldbachCircleToolkit/ExplicitChebyshevMertensKit.lean)、[`ChebyshevKernelSieveKit`](../../../lean/GoldbachCircleToolkit/ChebyshevKernelSieveKit.lean)、[`GRH_EXPLICIT_BOUNDS`](../../GRH_EXPLICIT_BOUNDS.md)

## 2. 核心问题与一页导读

本文建立了迄今最具影响力的**严格区间算术有限高度黎曼猜想证书**：Platt 与 Trudgian 结合高效 FFT 风格的 Hardy $Z$-函数求值算法、严格区间算术（消除一切浮点舍入风险）与 Turing 零点完备性检验方法，严格证明了黎曼 $\zeta(s)$ 在临界带 $0 < \operatorname{Im}(\rho) \le H_0 = 3{,}000{,}175{,}332{,}800$（严格超过 $3 \times 10^{12}$）内的全部 **$12{,}363{,}153{,}437{,}138$ 个非平凡零点均严格位于临界线 $\operatorname{Re}(s) = 1/2$ 上且全部为单零点**。

这一无条件有限高度锚点 $H_0 > 3\times 10^{12}$ 直接馈入现代全部高精度无条件显式 $\psi(x), \theta(x), \pi(x)$ 界文献（如 Broadbent–Kadiri–Lumley–Nathan–Wilk 2021、Fiori–Kadiri–Swidinsky 2023）。在 2026 年 `lsernau/grh-lean` 的 Lean GRH 形式化语境下，本文仍是**不依赖 GRH 形式化基座的独立无条件数值基石**，两者形成强力互补。

## 3. 可复用定理与引理清单

- **Theorem 1（有限高度 RH 严格证书）**：
  黎曼 $\zeta(s)$ 的前 $12{,}363{,}153{,}437{,}138$ 个上半平面非平凡零点（完整覆盖 $0 < \gamma \le H_0 = 3{,}000{,}175{,}332{,}800$）均满足 $\operatorname{Re}(\rho) = 1/2$ 且为单零点。
- **对显式素数分布的直接下游输入**：
  在显式公式 $\psi(x) - x = -\sum_\rho x^\rho/\rho + \cdots$ 的光滑截断中，将高度 $H_0 = 3\times 10^{12}$ 内的零点严格固定在 $\operatorname{Re}(\rho) = 1/2$ 上，可将 $H_0$ 以下的零点尾和误差压低至 $O(\sqrt{x} \log^2 H_0)$ 量级，并把需要无条件零点自由区或零点密度接管的高度推高至 $T > 3\times 10^{12}$，从而直接收紧 BKLNW (2021) 与 Fiori–Kadiri–Swidinsky 的显式 $\psi/\theta$ 常数表。

## 4. 核心证明思路与形式化切入点

1. **区间算术 Hardy $Z$-函数变号定位**：利用 $Z(t) = e^{i\vartheta(t)}\zeta(1/2 + it)$ 为实值连续函数，在严格区间算术下验证 $Z(t)$ 的相邻变号，从而以 100% 数值严密性保证临界线上至少存在指定数目的单零点。
2. **Turing 方法封口（排除离线零点）**：通过计算辐角增量 $S(t) = \frac{1}{\pi}\arg\zeta(1/2+it)$ 在局部区间上的积分界 $\int_{t_1}^{t_2} S(t)\,dt$，结合 Backlund / Trudgian 显式常数，严格证明矩形 $0 < \operatorname{Im}(s) \le H_0$ 内总零点数 $N(H_0)$ 恰好等于已定位的临界线变号数，彻底排除了临界线外零点及重零点的可能。
3. **与本仓工具衔接**：
   - 本仓 [`ExplicitChebyshevMertensKit`](../../../lean/GoldbachCircleToolkit/ExplicitChebyshevMertensKit.lean) 与 [`ChebyshevKernelSieveKit`](../../../lean/GoldbachCircleToolkit/ChebyshevKernelSieveKit.lean) 承接基于有限 RH / 显式 $\psi$ 表（如 `buthe-2018-analytic-psi-explicit` 与 BKLNW）的 $\psi \to \theta \to \text{Mertens}$ 转移；
   - 在 2026 年的 `goldbach-proofs` 生态中，涉及一般模 $q$ 或全高度 GRH 时可通过 `New.Main`（见 [`GRH_EXPLICIT_BOUNDS`](../../GRH_EXPLICIT_BOUNDS.md)）直接导出任意高度 `FiniteRH A`，而无条件显式界路线仍以本文 $3\times 10^{12}$ 作为核心参考锚点。

## 5. 已知勘误、边界局限与排雷警示

- **严格限于黎曼 $\zeta(s)$（不含 $q > 1$ 的 Dirichlet $L$-函数）**：切勿将本文 $3\times 10^{12}$ 证书误引用为「有限 GRH 至 $3\times 10^{12}$」。对于 $q > 1$ 的 Dirichlet $L(s, \chi)$ 有限高度验证（如 Helfgott 弱哥猜所用的 $q \le 400{,}000$ 分模高度表），须引用 Platt 的专门 Dirichlet $L$-函数验证论文。
- **HPC 区间算术证书 vs Lean 内核证明**：尽管采用严格区间算术与独立交叉检验消除了浮点误差风险，总计约 85 万核时的计算过程尚未在 Lean 4 内核中重放；在形式化工程中引用无条件 `FiniteRH (3 * 10^12)` 时须清晰标明其计算证书属性（或直接经 `grh-lean` 适配器消除）。

## 纸笔核查记录

- **核查日期 / 审校者**：`2026-12-04` · Wave 2 Batch A 纸笔核查（`DOI: 10.1112/blms.12460`、`arXiv:2004.09765` + `verify_batch_a.py` 50 位精度 `Decimal` Riemann–von Mangoldt 公式独立一致核验）
- **8 项必检结论**：
  - `quantifiers_uniformity`: `PASS` — 明确给出精确高度上界 $H_0 = 3{,}000{,}175{,}332{,}800$ 与单零点断言；
  - `log_and_boundary_terms`: `PASS` — 端点 $H_0$ 处的 Turing 封口与 $N(H_0)$ 精确整数计数严密自洽；
  - `sign_and_parity`: `PASS` — 实值 $Z(t)$ 变号与单零点判定无符号歧义；
  - `effectiveness_clarity`: `PASS` — 高度与零点个数全显式给出；
  - `circularity_hidden_assumptions`: `PASS` — 纯无条件有限区间验证，不循环依赖未证 RH；
  - `scaling_edge_cases`: `PASS` — 在 $H_0 = 3{,}000{,}175{,}332{,}800$ 处主项与余项量级匹配完美；
  - `citation_and_errata`: `PASS` — 正式发表于 *Bull. LMS* 53 (2021)，无已知勘误或撤回；
  - `empirical_or_formal_check`: `CAVEAT` — 全区间计算属严格区间算术 HPC 证书而非 Lean 内核证明；`verify_batch_a.py` 以 50 位十进制精度独立计算 Riemann–von Mangoldt 主项：
    - $H_0 = 3{,}000{,}175{,}332{,}800$；
    - $N_{\mathrm{main}}(H_0) = \frac{H_0}{2\pi}\log\!\left(\frac{H_0}{2\pi e}\right) + \frac{7}{8} = 12{,}363{,}153{,}437{,}137.099328$；
    - 论文报告精确零点数 $N(H_0) = 12{,}363{,}153{,}437{,}138$；
    - 反推 $S(H_0) = N(H_0) - N_{\mathrm{main}}(H_0) = +0.900672$，远小于 Trudgian (2014) 显式无条件界 $|S(H_0)| \le 0.112\log H_0 + 0.278\log\log H_0 + 2.510 = 6.661$（完全自洽）。

## 7. L3 正文与源码获取指引

- 拉取原生 LaTeX 源码（零 OCR 误差）：
  ```bash
  python scripts/lit_fetch.py --id platt-trudgian-2021-rh-3e12 --source-kind latex_src --out .cache/literature --download
  ```
- 官方 arXiv 入口：`https://arxiv.org/abs/2004.09765`（PDF：`https://arxiv.org/pdf/2004.09765.pdf`）。
- 官方出版商 DOI：`https://doi.org/10.1112/blms.12460`（*Bull. LMS* 53 (2021), 792–797；本仓非营利 MIT/Apache-2.0 兼容独立摘要，不镜像原 PDF）。
