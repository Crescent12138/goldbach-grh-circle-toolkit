# Estimates of Some Functions Over Primes without R.H. (`dusart-2010-explicit-primes`)

## 1. 元信息与适用定位

- **规范 ID**：`dusart-2010-explicit-primes`
- **轨道 / 类型**：`classic` / `preprint`
- **作者与出处**：Pierre Dusart，[`arXiv:1002.0442`](https://arxiv.org/abs/1002.0442)（2010-02-02 提交）
- **核查裁决**：`VERIFIED_WITH_CAVEATS`（代表性显式界数值自洽且全有效，但系未评审预印本、含刀尖左极限端点，且大 $x$ 区间已被 2018/2021/2023 更紧界超越）
- **核心假设**：无条件（结合有限高度 RH 数值验证 `finite-rh`），**全显式有效常数**（`constants_effective: true`）
- **关联本仓模块与文献**：[`ExplicitChebyshevMertensKit`](../../../lean/GoldbachCircleToolkit/ExplicitChebyshevMertensKit.lean)、[`ChebyshevKernelSieveKit`](../../../lean/GoldbachCircleToolkit/ChebyshevKernelSieveKit.lean)、[`WindowCorrectionKit`](../../../lean/GoldbachCircleToolkit/WindowCorrectionKit.lean)；衔接到 [`rosser-schoenfeld-1962-prime-formulas`](./rosser-schoenfeld-1962-prime-formulas.md)、[`broadbent-kadiri-lumley-ng-wilk-2021-theta`](./broadbent-kadiri-lumley-ng-wilk-2021-theta.md)、[`fiori-kadiri-swidinsky-2023-psi`](./fiori-kadiri-swidinsky-2023-psi.md)

## 2. 核心问题与一页导读

在无条件显式数论工程中，Rosser–Schoenfeld (1962) 与 Schoenfeld (1976) 的传统显式常数在大 $x$ 区间已显得偏宽。Dusart (2010) 结合当时最新的有限高度黎曼零点验证、零点自由区与数值筛表，系统更新了无 RH 条件下 Chebyshev 函数 $\theta(x)$、$\psi(x)$、素数计数函数 $\pi(x)$ 及第 $k$ 个素数 $p_k$ 的全显式上下界。尽管其在极大 $x$ 上的 $\theta/\psi$ 常数已于 2018–2023 年被进一步收紧，但本文的闭式 $\pi(x)$ 与 $p_k$ 上下界形式简洁，仍是有限区间证书与中等尺度显式估计的常用参考。

## 3. 可复用定理与引理清单

- **Chebyshev $\theta(x)$ 显式误差界**：
  - 对一切 $x \ge 10{,}544{,}111$，成立
    $$|\theta(x) - x| \le 0.006788 \frac{x}{\log x}.$$
  - 对一切 $x > 1$，成立全局上界
    $$\theta(x) < \left(1 + \frac{1}{2\log x}\right) x$$
    （以及在有限检验区间上更强的 $\theta(x) < x$）。
- **素数计数函数 $\pi(x)$ 闭式上下界**：
  - 下界：对一切 $x \ge 599$，
    $$\pi(x) \ge \frac{x}{\log x}\left(1 + \frac{1}{\log x}\right).$$
  - 上界：对一切 $x > 1$，
    $$\pi(x) \le \frac{x}{\log x}\left(1 + \frac{1.2762}{\log x}\right).$$
- **高阶 $1/(\log x)^k$ 展开与第 $k$ 个素数 $p_k$ 界**：论文同步给出 $\pi(x)$ 含 $2/(\log x)^2$ 项的更紧渐近显式界及 $p_k$ 的显式上下界，可直接配合分部求和推导素数倒数和与 Mertens 界。

## 4. 核心证明思路与形式化切入点

1. **大 $x$ 解析尾界 + 中小 $x$ 有限检验**：大 $x$ 段由显式公式配有限高度 RH 检验与经典零点自由区控制 $|\psi(x) - x|$，再经无条件 $\psi(x) - \theta(x)$ 桥转为 $\theta(x)$ 界；小 $x$ 段借直接计算覆盖至跳点阈值。
2. **分部求和转移至 $\pi(x)$**：由 $\pi(x) = \frac{\theta(x)}{\log x} + \int_2^x \frac{\theta(t)}{t(\log t)^2}\,dt$，将 $|\theta(x)-x| \le c x/(\log x)^k$ 直接传递为 $\pi(x)$ 的 $1/(\log x)^j$ 展开。
3. **本仓 Lean 形式化切入点**：
   - 使用 [`ExplicitChebyshevMertensKit`](../../../lean/GoldbachCircleToolkit/ExplicitChebyshevMertensKit.lean) 中的 `strictSupportSum_bounds_iff_endpoints` / `closedSupportSum_bounds_Icc_of_endpoints` 将连续区间上的 $\pi(x)$、$\theta(x)$ 不等式化归为有限素数跳点（含左极限 $p^-$ 与右极限 $p$）检验；
   - 使用 `theta_err_le_of_psi_err` 与 `mertens_absolute_from_div_log_envelope` 将此类 $c x/\log x$ 型界直接衔接到 Mertens 显式常数。

## 5. 已知勘误、边界局限与排雷警示

- **未评审预印本与后续替代**：`arXiv:1002.0442` 本身未以同名发表于期刊；作者在 Dusart (2018) *The Ramanujan Journal* 45 中正式发表了更新常数。在大 $x$ 区间（尤其 $x \ge 10^{19}$ 或 $\log x \ge 40$），应优先选用 [`broadbent-kadiri-lumley-ng-wilk-2021-theta`](./broadbent-kadiri-lumley-ng-wilk-2021-theta.md) 与 [`fiori-kadiri-swidinsky-2023-psi`](./fiori-kadiri-swidinsky-2023-psi.md)。
- **刀尖左极限端点高危陷阱**：
  - $\pi(x) \ge \frac{x}{\log x}(1 + \frac{1}{\log x})$ 在 $x = 599^-$ 处严格失效（实测 $108 < 108.308798$），且在 $x = 1{,}423^-$ 处系数低至 $1.000536$；
  - $|\theta(x) - x| \le 0.006788\,x/\log x$ 在 $x = 10{,}544{,}111^-$ 处严格失效（比值 $0.00679773 > 0.006788$），恰好在素数跳点 $x = 10{,}544{,}111$ 跨入有效区（右极限比值 $0.00677293$）；
  - $\pi(x) \le \frac{x}{\log x}(1 + \frac{1.2762}{\log x})$ 在 $x = 1{,}627$ 处实测系数高达 $1.276103$，距 $1.2762$ 仅剩 $9.7\times 10^{-5}$ 裕度。

## 纸笔核查记录

- **核查日期 / 审校者**：`2026-12-04` · Wave 3A 纸笔与数值核查（`arXiv:1002.0442` 元数据核对 + Python 全跳点左右极限独立扫描）
- **8 项必检结论**：
  - `quantifiers_uniformity`: `PASS` — 各不等式对实数 $x$ 的区间量词清晰明确；
  - `log_and_boundary_terms`: `CAVEAT` — 阈值 $599$ 与 $10{,}544{,}111$ 均为左极限即刻失效的刀尖端点，$1.2762$ 在 $x = 1{,}627$ 处余量不足 $10^{-4}$；
  - `sign_and_parity`: `PASS` — 上下界符号与阶跃函数右连续定义完全自洽；
  - `effectiveness_clarity`: `PASS` — 全部常数与阈值显式有效；
  - `circularity_hidden_assumptions`: `PASS` — 无条件（仅依赖有限高度零点计算检验）；
  - `scaling_edge_cases`: `PASS` — 小 $x$ 端点与跳点行为全部吻合；
  - `citation_and_errata`: `CAVEAT` — 2010 未评审预印本，已明确标注 Dusart (2018) *Ramanujan J.* 45 更新与 BKLNW (2021) / FKS (2023) 的大 $x$ 取代关系；
  - `empirical_or_formal_check`: `PASS` — Python (`verify_batch_3a.py`) 独立执行全跳点左右极限扫描实测结果：
    - 区间 $[2, 200{,}000]$（共 $17{,}984$ 个素数）：
      - $\pi(x) \ge (x/\log x)(1 + 1/\log x)$：在 $x = 599^-$ 处 $\pi(599^-) = 108 < 108.308798$（系数 $0.978915 < 1$，确认左极限失效）；在 $[599, 200{,}000]$ 上 **0 违例**，最紧点位于 $x = 1{,}423^-$（系数 $1.000536$）；
      - $\pi(x) \le (x/\log x)(1 + 1.2762/\log x)$：全区间最大系数 $(\pi(x)\log x / x - 1)\log x = 1.276103 \le 1.2762$（取于 $x = 1{,}627$，通过）；
      - $\theta(x) < (1 + 1/(2\log x))x$：全区间 $\max \theta(x)/x = 0.998549 < 1$（取于 $x = 155{,}893$），$\max (\theta(x)/x - 1)\log x = -0.017348 < 0.5$（通过）；
    - 扩展素数筛至 $11{,}000{,}000$（共 $726{,}517$ 个素数）复算 $|\theta(x)-x| \le 0.006788\,x/\log x$：
      - $x = 10{,}544{,}111^-$ 左极限比值 $|\theta(x)-x|\log x / x = 0.00679773 > 0.006788$（确认最后失效点）；
      - $x = 10{,}544{,}111$ 右极限比值 $= 0.00677293 \le 0.006788$（通过）；
      - $[10{,}544{,}111,\; 11{,}000{,}000]$ 区间最大比值 $= 0.00677599 \le 0.006788$（取于 $x = 10{,}544{,}113^-$，完全通过）。

## 7. L3 正文与源码获取指引

- 拉取原生 arXiv 源码/PDF（不镜像入仓）：
  ```bash
  python scripts/lit_fetch.py --id dusart-2010-explicit-primes --source-kind oa_pdf --out .cache/literature --download
  ```
- 官方页面：`https://arxiv.org/abs/1002.0442`（大 $x$ 显式界优先联动 [`broadbent-kadiri-lumley-ng-wilk-2021-theta`](./broadbent-kadiri-lumley-ng-wilk-2021-theta.md) 与 [`fiori-kadiri-swidinsky-2023-psi`](./fiori-kadiri-swidinsky-2023-psi.md)）。
