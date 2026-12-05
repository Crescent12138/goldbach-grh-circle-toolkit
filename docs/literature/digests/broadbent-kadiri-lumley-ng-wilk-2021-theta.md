# Sharper Bounds for the Chebyshev function $\theta(x)$ (`broadbent-kadiri-lumley-ng-wilk-2021-theta`)

## 1. 元信息与适用定位

- **规范 ID**：`broadbent-kadiri-lumley-ng-wilk-2021-theta`
- **轨道 / 类型**：`classic` / `journal_paper`
- **作者与出处**：Samuel Broadbent, Habiba Kadiri, Allysa Lumley, Nathan Ng, Kirsten Wilk，*Mathematics of Computation* 90 (2021), no. 331, 2281–2315（`DOI: 10.1090/mcom/3643` · [`arXiv:2002.11068`](https://arxiv.org/abs/2002.11068)）
- **核查裁决**：`VERIFIED_WITH_CAVEATS`（现代无条件显式 $\theta(x)$ 权威标杆，但完整常数分布于 41 页配套附表且极大区间已被 2023 年 $\psi(x)$ 界进一步收紧）
- **核心假设**：无条件（结合 Platt–Trudgian 有限高度 RH 证书 $H_0 = 3\times 10^{12}$，`finite-rh`），**全显式有效常数**（`constants_effective: true`）
- **关联本仓模块与文献**：[`ExplicitChebyshevMertensKit`](../../../lean/GoldbachCircleToolkit/ExplicitChebyshevMertensKit.lean)、[`ChebyshevKernelSieveKit`](../../../lean/GoldbachCircleToolkit/ChebyshevKernelSieveKit.lean)、[`WindowCorrectionKit`](../../../lean/GoldbachCircleToolkit/WindowCorrectionKit.lean)、[`MERTENS_PEER_LEARNING.md`](../../MERTENS_PEER_LEARNING.md)；直接衔接到 [`platt-trudgian-2021-rh-3e12`](./platt-trudgian-2021-rh-3e12.md)、[`buthe-2018-analytic-psi-explicit`](./buthe-2018-analytic-psi-explicit.md)、[`fiori-kadiri-swidinsky-2023-psi`](./fiori-kadiri-swidinsky-2023-psi.md)

## 2. 核心问题与一页导读

在无条件显式素数分布体系中，过去从 Rosser–Schoenfeld (1962)、Schoenfeld (1976) 到 Dusart (2010/2018) 的 $\theta(x)$ 显式界在中等与大 $x$ 区间受限于早期零点验证高度与较粗的零点密度估计。Broadbent–Kadiri–Lumley–Ng–Wilk (2021) 系统整合了 Platt–Trudgian (2021) 的 $H_0 = 3\times 10^{12}$ 有限 RH 证书、Moss–Trudgian / Kadiri 显式零点自由区、以及 Kadiri–Lumley–Ng 显式零点密度估计，首次给出覆盖**全部 $x > 1$ 区间**的高精度分段显式界 $|\theta(x)-x| \le \varepsilon x$ 与 $|\theta(x)-x| \le c_k x/(\log x)^k$（$k=1,\dots,5$），并配套 41 页完整数值表，成为现代显式 $\theta/\pi/\text{Mertens}$ 工程的核心参考标准。

## 3. 可复用定理与引理清单

- **全区间相对误差界（$\varepsilon$-形式）**：对分段门槛 $x \ge e^{b}$（覆盖中段至极大 $b$），给出显式单调递减常数 $\varepsilon(b)$ 使得
  $$|\theta(x) - x| \le \varepsilon(b)\,x \qquad (x \ge e^b).$$
- **对数负幂误差界（$c_k$-形式，$k=1,2,3,4,5$）**：对给定门槛 $x \ge x_0$ 与幂次 $k \in \{1,\dots,5\}$，给出显式常数 $c_k(x_0)$ 使得
  $$|\theta(x) - x| \le \frac{c_k(x_0)\,x}{(\log x)^k} \qquad (x \ge x_0).$$
- **无条件 $\psi(x) - \theta(x)$ 精细差界与 41 页配套附表**：将显式 $\psi(x)$ 界高保真转换为 $\theta(x)$ 界；完整高分辨率参数表由作者联合 Andrew Fiori 与 Joshua Swidinsky 整理为 41 页 arXiv 附表（`Full-Tables-Sharper-Bounds-June-2020.pdf`）。

## 4. 核心证明思路与形式化切入点

1. **三段式零点显式公式拆分**：利用光滑核截断的 Riemann–von Mangoldt 显式公式，将非平凡零点按虚部 $|\gamma| \le H_0 = 3\times 10^{12}$（临界线上）、中等高度 $H_0 < |\gamma| \le T$（显式零点密度 $N(\sigma, T)$）与超高段 $|\gamma| > T$（零点自由区与核衰减）分区控制。
2. **与本仓 `ExplicitChebyshevMertensKit` 对接**：
   - 本仓 [`ExplicitChebyshevMertensKit`](../../../lean/GoldbachCircleToolkit/ExplicitChebyshevMertensKit.lean) 已以零外部公理纯 Mathlib 形式化 `chebyshev_psi_sub_theta_bounds` 与 `theta_err_le_of_psi_err`：
     $$0 \le \psi(x) - \theta(x) \le (\log 4)\sqrt{x} + 2 x^{1/3}\log x \qquad (x \ge 2).$$
   - 如我们在下方核查中数值验证的，一旦 $\log x \ge 40$（即 $x \ge e^{40} \approx 2.35\times 10^{17}$），该纯 Mathlib 桥接项除以 $x$ 已跌至 $3.067\times 10^{-9}$，严格小于 $(\log x)^{-5} = 9.766\times 10^{-9}$；在 $\log x = 100$ 时更骤降至 $2.674\times 10^{-22}$，因而可近乎零损耗地将任意外部 $\psi(x)$ 证书（如 Büthe 2018 或 FKS 2023）转化为 $\theta(x)$ 界，进而喂给 `mertens_absolute_from_div_log_envelope` 完成 Mertens 闭环。

## 5. 已知勘误、边界局限与排雷警示

- **附表抄录与版本一致性风险**：完整 $c_k$、$\varepsilon$ 数值位于 arXiv 配套的 41 页附表文件中；形式化导入表项前必须核对具体表格编号、门槛口径（$x \ge x_0$ 还是 $\log x \ge b$）以及单侧/双侧不等式方向，禁止跨版本混抄。
- **外部计算链依赖**：无条件性建立在 Platt–Trudgian (2021) 区间算术有限 RH 验证及论文配套优化脚本之上，并非纯 Lean 内核闭环。
- **极大 $x$ 区间后续改进**：当 $\log x \ge 3000$ 时，[`fiori-kadiri-swidinsky-2023-psi`](./fiori-kadiri-swidinsky-2023-psi.md) 通过改进零点密度估计将 $|\psi(x)-x|/x$ 进一步压低至 $4.47\times 10^{-15}$，在极大尺度下显著优于 2021 年结果。

## 纸笔核查记录

- **核查日期 / 审校者**：`2026-12-04` · Wave 3A 纸笔与数值核查（DOI `10.1090/mcom/3643` + `arXiv:2002.11068` 元数据核对 + Python 对数标度与 `ExplicitChebyshevMertensKit.theta_err_le_of_psi_err` 桥接项实测）
- **8 项必检结论**：
  - `quantifiers_uniformity`: `PASS` — 按 $\log x \ge b$ 分段覆盖全部 $x > 1$，量词清晰无盲区；
  - `log_and_boundary_terms`: `PASS` — 清晰处理低段计算衔接、$\psi-\theta$ 素数幂余项及高段 $(\log x)^{-k}$ 衰减；
  - `sign_and_parity`: `PASS` — $\theta(x) \le \psi(x)$ 单侧与双侧误差界符号一致；
  - `effectiveness_clarity`: `PASS` — 全常数显式可算；
  - `circularity_hidden_assumptions`: `PASS` — 明确区分有限高度 RH 证书（$H_0 = 3\times 10^{12}$）与无条件零点密度输入；
  - `scaling_edge_cases`: `PASS` — 涵盖小、中、大及渐近全尺度；
  - `citation_and_errata`: `CAVEAT` — 需联动 41 页 arXiv 附表并留意 Fiori–Kadiri–Swidinsky (2023) 在极大 $\log x$ 段的更新；
  - `empirical_or_formal_check`: `CAVEAT` — 完整零点密度表依赖作者外部脚本，以下为 Python (`verify_batch_3a.py`) 对 $(\log x)^{-k}$ ($k=1\dots 5$) 标度及本仓 `ExplicitChebyshevMertensKit.theta_err_le_of_psi_err` 桥接项 $\Delta(x)/x = (\log 4)e^{-L/2} + 2 L e^{-2L/3}$（$L=\log x$）的独立实测对比：
    - $L = 20$（$x \approx 10^{8.69}$）：$(\log x)^{-1\dots -5} = 5.000\times 10^{-2},\; 2.500\times 10^{-3},\; 1.250\times 10^{-4},\; 6.250\times 10^{-6},\; 3.125\times 10^{-7}$；桥接项 $\Delta/x = 1.277\times 10^{-4}$（为 $(\log x)^{-5}$ 的 $408.7$ 倍，小 $x$ 段不可用粗桥替代精细 $\psi-\theta$ 界）；
    - $L = 40$（$x \approx 10^{17.37}$）：$(\log x)^{-1\dots -5} = 2.500\times 10^{-2},\; 6.250\times 10^{-4},\; 1.563\times 10^{-5},\; 3.906\times 10^{-7},\; 9.766\times 10^{-9}$；桥接项 $\Delta/x = 3.067\times 10^{-9}$（已降至 $(\log x)^{-5}$ 的 $0.3141$ 倍）；
    - $L = \log(10^{19}) \approx 43.749$：$(\log x)^{-5} = 6.240\times 10^{-9}$；桥接项 $\Delta/x = 4.572\times 10^{-10}$（仅为 $(\log x)^{-5}$ 的 $0.07328$ 倍）；
    - $L = 100$（$x \approx 10^{43.43}$）：$(\log x)^{-1\dots -5} = 10^{-2},\; 10^{-4},\; 10^{-6},\; 10^{-8},\; 10^{-10}$；桥接项 $\Delta/x = 2.674\times 10^{-22}$（完全可忽略）；
    - $L = 1000$（$x \approx 10^{434.29}$）：$(\log x)^{-1\dots -5} = 10^{-3},\; 10^{-6},\; 10^{-9},\; 10^{-12},\; 10^{-15}$；桥接项 $\Delta/x = 9.877\times 10^{-218}$。

## 7. L3 正文与源码获取指引

- 拉取原生 arXiv LaTeX 源码及配套附表（不镜像入仓）：
  ```bash
  python scripts/lit_fetch.py --id broadbent-kadiri-lumley-ng-wilk-2021-theta --source-kind latex_src --out .cache/literature --download
  ```
- 官方出版商页面：`https://doi.org/10.1090/mcom/3643` · arXiv 页面：`https://arxiv.org/abs/2002.11068`。
