# An analytic method for bounding $\psi(x)$ (`buthe-2018-analytic-psi-explicit`)

## 1. 元信息与适用定位

- **规范 ID**：`buthe-2018-analytic-psi-explicit`
- **轨道 / 类型**：`classic` / `journal_paper`
- **作者与出处**：Jan Büthe，*Mathematics of Computation* 87 (2018), 1991–2009（`DOI: 10.1090/mcom/3264` · [`arXiv:1511.02032v2`](https://arxiv.org/abs/1511.02032)）
- **核查裁决**：`VERIFIED_WITH_CAVEATS`（主定理严谨，但 Table 1 符号口径与行切片存在极高抄录出错风险）
- **核心假设**：无条件（依赖有限高度 RH 计算验证 `finite-rh`），**全显式有效常数**（`constants_effective: true`）
- **关联本仓与组织资产**：[`ExplicitChebyshevMertensKit`](../../../lean/GoldbachCircleToolkit/ExplicitChebyshevMertensKit.lean)、[`ChebyshevKernelSieveKit`](../../../lean/GoldbachCircleToolkit/ChebyshevKernelSieveKit.lean)、[`WindowCorrectionKit`](../../../lean/GoldbachCircleToolkit/WindowCorrectionKit.lean)、[`goldbach-proofs-resources/buthe-table1-audit`](https://github.com/goldbach-proofs-resources/buthe-table1-audit)

## 2. 核心问题与一页导读

为了在有限大区间上消除素数计数函数 $\psi(x)$ 与主项 $x$ 之间误差的显式系数，直接逐点筛算到 $10^{19}$ 代价过高。Büthe 利用带 Logan 光滑核的 Weil–Guinand 显式公式设计出复杂度仅 $O(x^{1/2+\varepsilon})$ 的解析界算法，首次在无条件（配合 Platt 有限高度 RH 证书）下证明 $11 < t \le 10^{19}$ 满足 $|\psi(t) - t| \le 0.94\sqrt{t}$，并给出 31 行高精度二进分段表 Table 1，是本仓及 `goldbach-proofs` 显式 $\psi/\theta/\text{Mertens}$ 证明链（如 `COH2357/goldbach-094-cert`、`MertensRHLimit`）最核心的上游输入之一。

## 3. 可复用定理与引理清单

- **Theorem 1（全局 $0.94\sqrt{t}$ 显式界）**：对一切 $11 < t \le 10^{19}$，
  $$|\psi(t) - t| \le 0.94\sqrt{t}.$$
- **Theorem 2（$\pi(x) < \operatorname{li}(x)$ 推论）**：由此无条件推得对所有 $2 \le x \le 10^{19}$ 均有 $\pi(x) < \operatorname{li}(x)$。
- **Table 1（31 行二进分段精确表）**：每一行 $(x, M^-, M^+)$ 断言在闭区间 $t \in [x, 2x]$ 上成立
  $$M^- \le \frac{t - \psi(t)}{\sqrt{t}} \le M^+,$$
  覆盖 $x \in \{10^{10}\cdot 2^i (i \le 6),\; 10^{12}\cdot 2^i (i \le 6),\; 10^{14}\cdot 2^i (i \le 6),\; 10^{16}\cdot 2^i (i \le 9)\}$，共 31 行，最右端点达 $2x = 1.024 \times 10^{19}$。

## 4. 核心证明思路与形式化切入点

1. **Logan 极值带限光滑核**：构造具有最优紧支撑傅里叶衰减的逼近核，将阶跃函数 $\psi(t)$ 夹逼在两个光滑显式公式和之间，从而仅需前若干万个黎曼零点即可压住截断尾项。
2. **与本仓工具衔接**：
   - 利用 [`ExplicitChebyshevMertensKit`](../../../lean/GoldbachCircleToolkit/ExplicitChebyshevMertensKit.lean) 的 `theta_err_le_of_psi_err`、`schoenfeld_theta_transfer` 与 `mertens_absolute_from_rpow_envelope` 可将 Büthe $\psi$ 界直接转为 $\theta$ 与 Mertens 显式界；
   - 形式化 Table 1 时切勿手工从 PDF 抄数，请直接对接组织仓库 [`goldbach-proofs-resources/buthe-table1-audit`](https://github.com/goldbach-proofs-resources/buthe-table1-audit) 经四源比对审计的 `table1.tsv`。

## 5. 已知勘误、边界局限与排雷警示

- **高危陷阱 1（符号取反）**：Table 1 的归一化量是 **$(t - \psi(t)) / \sqrt{t}$**，而非 $(\psi(t) - t) / \sqrt{t}$。若形式化接口写反符号，会导致 $M^-$ 与 $M^+$ 意义互换。
- **高危陷阱 2（尾段行索引错位）**：Table 1 共 31 行；截取 $x \ge 10^{12}$ 的 24 行尾段对应 `drop 7`（跳过 $10^{10}\cdot 2^0 \dots 10^{10}\cdot 2^6 = 6.4\times 10^{11}$ 共 7 行），**绝不是 `drop 6`**。
- **有效域上界**：$0.94\sqrt{t}$ 仅在 $t \le 10^{19}$ 成立；对 $t > 10^{19}$ 需衔接到 RH/GRH 解析尾界（如 Schoenfeld 1976）或更晚近的无条件显式零点自由区界（如 Broadbent–Kadiri–Lumley–Nathan–Wilk / Fiori–Kadiri–Swidinsky）。

## 纸笔核查记录

- **核查日期 / 审校者**：`2026-12-04` · Phase 1 试点核查（arXiv `1511.02032v2` + DOI `10.1090/mcom/3264` + 组织仓 `buthe-table1-audit@e6ca7502` 交叉审计 + Python 独立数值复算）
- **8 项必检结论**：
  - `quantifiers_uniformity`: `PASS` — 闭区间 $[x, 2x]$ 与全区间 $(11, 10^{19}]$ 边界清晰；
  - `log_and_boundary_terms`: `PASS` — $t$ 在素数幂跳点左右极限均纳入检验；
  - `sign_and_parity`: `CAVEAT` — $(t - \psi(t))/\sqrt{t}$ 符号极易误写反，已重点标红警示；
  - `effectiveness_clarity`: `PASS` — 全部数值完全显式有效；
  - `circularity_hidden_assumptions`: `PASS` — 明确区分有限高度 RH 计算输入与全 RH 猜想；
  - `scaling_edge_cases`: `PASS` — 下界 $t > 11$ 排除小素数边界异常（在 $t = 17^-$ 附近达小段峰值）；
  - `citation_and_errata`: `CAVEAT` — 结合 `buthe-table1-audit` 标注 Table 1 的 31 行索引与 `drop 7` 规范；
  - `empirical_or_formal_check`: `PASS` — Python 独立扫描全部跳点左右极限 $11 < t \le 100{,}000$：
    - $\min (t - \psi(t))/\sqrt{t} = -0.7102$（取于 $t = 24{,}137$）；
    - $\max (t - \psi(t))/\sqrt{t} = +0.8518$（取于 $t = 17$ 左极限）；
    - $\max |t - \psi(t)|/\sqrt{t} = 0.8518 \le 0.94$（完全通过）。

## 7. L3 正文与源码获取指引

- 拉取原生 LaTeX 源码（零 OCR 误差）：
  ```bash
  python scripts/lit_fetch.py --id buthe-2018-analytic-psi-explicit --source-kind latex_src --out .cache/literature --download
  ```
- 机器可读 Table 1 审计仓：`https://github.com/goldbach-proofs-resources/buthe-table1-audit`（审查快照 `e6ca75028c2ca713e2e65bd097c1cc29dc3aa11f`）。
