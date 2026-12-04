# Sharper bounds for the Chebyshev function $\psi(x)$ (`fiori-kadiri-swidinsky-2023-psi`)

## 1. 元信息与适用定位

- **规范 ID**：`fiori-kadiri-swidinsky-2023-psi`
- **轨道 / 类型**：`frontier` / `journal_paper`
- **作者与出处**：Andrew Fiori, Habiba Kadiri, Joshua Swidinsky，*Journal of Mathematical Analysis and Applications* 527 (2023), no. 2, 127426（`DOI: 10.1016/j.jmaa.2023.127426` · [`arXiv:2204.02588`](https://arxiv.org/abs/2204.02588)）
- **核查裁决**：`VERIFIED_WITH_CAVEATS`（前沿无条件显式 $\psi(x)$ 界，极大 $x$ 段较 2021 提紧约 100 倍；但全局闭式界在 $x < 10^{54.06}$ 上超过平凡界 $x$，且预印本与期刊版间存在小数位常数微调）
- **核心假设**：无条件（结合 Platt–Trudgian 有限高度 RH 证书 $H_0 = 3\times 10^{12}$，`finite-rh`），**全显式有效常数**（`constants_effective: true`）
- **关联本仓模块与文献**：[`ExplicitChebyshevMertensKit`](../../../lean/GoldbachCircleToolkit/ExplicitChebyshevMertensKit.lean)、[`ChebyshevKernelSieveKit`](../../../lean/GoldbachCircleToolkit/ChebyshevKernelSieveKit.lean)、[`WindowCorrectionKit`](../../../lean/GoldbachCircleToolkit/WindowCorrectionKit.lean)；直接承接 [`platt-trudgian-2021-rh-3e12`](./platt-trudgian-2021-rh-3e12.md)、[`broadbent-kadiri-lumley-ng-wilk-2021-theta`](./broadbent-kadiri-lumley-ng-wilk-2021-theta.md)、[`buthe-2018-analytic-psi-explicit`](./buthe-2018-analytic-psi-explicit.md)

## 2. 核心问题与一页导读

将无条件显式零点密度估计与经典 de la Vallée Poussin 零点自由区、Platt–Trudgian (2021) 有限 RH 验证（$H_0 = 3\times 10^{12}$）重新最优化组合后，Fiori–Kadiri–Swidinsky (2023) 显著改进了 Chebyshev 函数 $\psi(x)$ 的无条件显式误差界。对于大尺度 $\log x \ge 3000$，本文将相对误差上界从 Platt–Trudgian (2021) 的 $4.51\times 10^{-13}$ 压低约 $100$ 倍至 $4.47\times 10^{-15}$，同时给出对全部 $x > 2$ 成立的统一亚指数型闭式包络公式，成为现代无条件显式素数分布（尤其是极大 $x$ 尾段闭环）的前沿基准。

## 3. 可复用定理与引理清单

- **全局闭式无条件显式界（`arXiv:2204.02588` 摘要主定理）**：对一切实数 $x > 2$，
  $$|\psi(x) - x| < 9.22106\,x\,(\log x)^{3/2}\exp\!\left(-0.8476836\sqrt{\log x}\right).$$
- **极大区间分段尖锐界**：对一切满足 $\log x \ge 3000$ 的 $x$，
  $$|\psi(x) - x| < 4.47 \times 10^{-15}\,x,$$
  较 Platt–Trudgian (2021) 的 $4.51\times 10^{-13}\,x$ 精确改善约 **$100.89$ 倍**。
- **$\psi \to \theta$ 衔接**：在 $\log x \ge 100$ 以上，直接调用本仓 [`ExplicitChebyshevMertensKit`](../../../lean/GoldbachCircleToolkit/ExplicitChebyshevMertensKit.lean) 的 `theta_err_le_of_psi_err` 即可将上述 $\psi(x)$ 界以可忽略的 $O(x^{-1/2})$ 附加代价转为 $\theta(x)$ 界。

## 4. 核心证明思路与形式化切入点

1. **优化显式零点密度加权**：在光滑显式公式中对临界带右侧零点按 $\sigma$ 分层积分，使用更新的显式零点密度系数并精细平衡核宽与截断高度 $T$，从而压低指数因子与前置多项式常数。
2. **分段表 vs 全局闭式包络的分工**：
   - 在 $11 < x \le 10^{19}$ 区间应使用 [`buthe-2018-analytic-psi-explicit`](./buthe-2018-analytic-psi-explicit.md)（$0.94\sqrt{x}$）；
   - 在 $10^{19} < x \le e^{3000}$ 中大区间应查阅本文分段数值表或 [`broadbent-kadiri-lumley-ng-wilk-2021-theta`](./broadbent-kadiri-lumley-ng-wilk-2021-theta.md) 分段常数表；
   - 在 $\log x \ge 3000$ 尾段使用本文 $4.47\times 10^{-15}\,x$ 或全局亚指数包络（两者在 $\log x = 3117.50$ 处交汇）完成无穷远端闭环。

## 5. 已知勘误、边界局限与排雷警示

- **高危实用陷阱（全局公式在 $x < 10^{54.06}$ 上弱于平凡界！）**：令 $f(L) = 9.22106\,L^{3/2}\exp(-0.8476836\sqrt{L})$（$L = \log x$）。实测显示 $f(L)$ 在 $L = (3/0.8476836)^2 \approx 12.5249$ 处冲上峰值 **$20.3498$**，直到 **$L_0 = 124.481941$（即 $x_0 \approx 10^{54.06}$）** 才首次跌破 $1$！因此在 $2 < x < 10^{54}$ 区间上，全局闭式界虽然**绝对正确**，但比平凡界 $|\psi(x)-x| < x$ 还松，**严禁在中小尺度形式化中误以为该闭式界很紧**。
- **$\log x = 3000$ 处全局界与分段界差 $2.323$ 倍**：在 $L = 3000$ 处，全局闭式包络给出 $f(3000) = 1.038409\times 10^{-14}$，是分段定理 $4.47\times 10^{-15}$ 的 $2.323$ 倍；全局公式要到 $\log x = 3117.50$ 才跌破 $4.47\times 10^{-15}$。
- **预印本修订与正式版常数漂移核对**：`arXiv:2204.02588` 不同修订版、JMAA 527 (2023) 正式版与后续跟进稿之间存在个别小数位微调（文献检索可见 $9.22106$ 与 $9.22022$、$4.47\times 10^{-15}$ 与 $4.9678\times 10^{-15}$ 等版本差异）；将其编码为 Lean 常数公理/证书前必须下载目标版本原生源码逐字核对。

## 纸笔核查记录

- **核查日期 / 审校者**：`2026-12-04` · Wave 3A 纸笔与数值核查（DOI `10.1016/j.jmaa.2023.127426` + `arXiv:2204.02588` 摘要核对 + Python 全素数幂跳点扫描与穿越点精算）
- **8 项必检结论**：
  - `quantifiers_uniformity`: `PASS` — 明确区分全区间 $x > 2$ 闭式界与 $\log x \ge 3000$ 分段界；
  - `log_and_boundary_terms`: `PASS` — $(\log x)^{3/2}$ 因子与 $\exp(-c\sqrt{\log x})$ 衰减量纲一致，在 $x \to 2^+$ 处亦严格成立；
  - `sign_and_parity`: `PASS` — 双侧绝对值界覆盖全部素数幂跳点左右极限；
  - `effectiveness_clarity`: `PASS` — 全常数显式有效；
  - `circularity_hidden_assumptions`: `PASS` — 无条件（显式标注依赖 Platt–Trudgian $H_0 = 3\times 10^{12}$ 有限 RH 验证）；
  - `scaling_edge_cases`: `CAVEAT` — 全局公式在 $2 < x < 10^{54.06}$ 上大于 $x$（峰值 $20.3498 x$），中小尺度必须切回分段表；
  - `citation_and_errata`: `CAVEAT` — 已标记 `arXiv:2204.02588` 跨版本小数位微调风险，要求锁死单一版本引用；
  - `empirical_or_formal_check`: `PASS` — Python (`verify_batch_3a.py`) 独立实测输出：
    - 全素数幂跳点左右极限扫描 $(2, 200{,}000]$：**0 违例**；
      - $x = 2^+$：$|\psi(2^+)-2| = 1.306853 < E_{\text{FKS}}(2) = 5.254710$（比值 $0.248701$）；
      - $[3, 200{,}000]$ 最大比值 $|\psi(x)-x|/E_{\text{FKS}}(x) = 0.176084$（取于 $x = 3^-$，误差 $2.3069$ vs 上界 $13.1008$）；
    - 全局包络 $f(L) = 9.22106\,L^{3/2}\exp(-0.8476836\sqrt{L})$ 关键标度点：
      - 极大值：$f(12.5249) = 20.3498$；
      - 首次跌破 $1$（开始非平凡）：$L_0 = 124.481941$（$x_0 \approx 10^{54.06}$）；
      - $f(40) = 1.095271\times 10^{1}$，$f(100) = 1.920161$，$f(1000) = 6.653277\times 10^{-7}$，$f(3000) = 1.038409\times 10^{-14}$，$f(5000) = 3.030415\times 10^{-20}$；
      - $\log x = 3000$ 对比：全局包络 / 分段界 $= 1.038409\times 10^{-14} / 4.47\times 10^{-15} = 2.323$；分段界较 Platt–Trudgian (2021) $4.51\times 10^{-13}$ 改善 $100.89$ 倍；全局包络于 $\log x = 3117.50$ 处追平 $4.47\times 10^{-15}$。

## 7. L3 正文与源码获取指引

- 拉取原生 arXiv LaTeX 源码（推荐，零 OCR 误差）：
  ```bash
  python scripts/lit_fetch.py --id fiori-kadiri-swidinsky-2023-psi --source-kind latex_src --out .cache/literature --download
  ```
- 官方出版商页面：`https://doi.org/10.1016/j.jmaa.2023.127426` · arXiv 页面：`https://arxiv.org/abs/2204.02588`。
