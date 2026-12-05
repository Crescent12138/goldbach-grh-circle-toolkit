# Sharper bounds for the Chebyshev functions $\theta(x)$ and $\psi(x)$. II (`schoenfeld-1976-chebyshev-bounds`)

## 1. 元信息与适用定位

- **规范 ID**：`schoenfeld-1976-chebyshev-bounds`
- **轨道 / 类型**：`classic` / `journal_paper`
- **作者与出处**：Lowell Schoenfeld，*Mathematics of Computation* 30 (1976), no. 134, 337–360（**Corrigendum**：*Math. Comp.* 30 (1976), no. 136, p. 900；`DOI: 10.2307/2005976` · `Zbl 0326.10037`）
- **核查裁决**：`VERIFIED_WITH_CAVEATS`（RH 下的 $\frac{1}{8\pi}\sqrt{x}(\log x)^2$ 显式 $\psi/\theta$ 界严谨可靠且直连本仓与上游 Lean 证明链；但论文存在同卷 p. 900 勘误且同时含条件与无条件两类定理）
- **核心假设**：黎曼猜想 `rh`（经典 $\frac{1}{8\pi}$ 显式界）；另有无条件（`unconditional` + `finite-rh`）分支；**全显式有效常数**（`constants_effective: true`）
- **关联本仓模块与指南**：[`ExplicitChebyshevMertensKit`](../../../lean/GoldbachCircleToolkit/ExplicitChebyshevMertensKit.lean)、[`WindowCorrectionKit`](../../../lean/GoldbachCircleToolkit/WindowCorrectionKit.lean)、[`GRH_EXPLICIT_BOUNDS`](../../GRH_EXPLICIT_BOUNDS.md)

## 2. 核心问题与一页导读

作为 Rosser–Schoenfeld（1975）Part I 的续篇，Schoenfeld（1976）在两方面树立了显式素数分布的长期标准：其一，利用优化光滑权与零点密度改进了无条件显式 $\theta(x), \psi(x)$ 界与短区间素数存在性（如 Theorem 11/12）；其二，在假定黎曼猜想（RH）的条件下，首次给出了极其简洁的显式平方根误差界 $|\psi(x) - x| < \frac{1}{8\pi}\sqrt{x}(\log x)^2$（$x \ge 73.2$）与 $|\theta(x) - x| < \frac{1}{8\pi}\sqrt{x}(\log x)^2$（$x \ge 599$）。

在 `goldbach-proofs` 与本仓的 2026 显式界体系中，该定理是最核心的上游解析桥之一：上游已合并 `Conjectures.Goldbach.RhSchoenfeldPsi`，而本仓 [`ExplicitChebyshevMertensKit`](../../../lean/GoldbachCircleToolkit/ExplicitChebyshevMertensKit.lean) 的 `schoenfeld_theta_transfer` 提供了零外部 RH 依赖的 $\psi \to \theta$ 转移与后续 Mertens 极限收口。

## 3. 可复用定理与引理清单

- **RH 条件显式 $\psi(x)$ 界**：假定 RH，则对一切 $x \ge 73.2$ 成立
  $$|\psi(x) - x| < \frac{1}{8\pi}\,\sqrt{x}\,(\log x)^2.$$
  （对应上游已合并 Lean 声明 `Conjectures.Goldbach.RhSchoenfeldPsi`，详见本仓 [`GRH_EXPLICIT_BOUNDS`](../../GRH_EXPLICIT_BOUNDS.md)。）
- **RH 条件显式 $\theta(x)$ 界**：假定 RH，则对一切 $x \ge 599$ 成立
  $$|\theta(x) - x| < \frac{1}{8\pi}\,\sqrt{x}\,(\log x)^2.$$
  （阈值 `599` 紧贴左极限失效点 $599^-$。）
- **本仓无条件 $\psi \to \theta$ 转移替代（`ExplicitChebyshevMertensKit.schoenfeld_theta_transfer`）**：
  对一切 $x \ge 2$，若 $|\psi(x) - x| \le \frac{1}{8\pi}\sqrt{x}(\log x)^2$，则直接无条件推出
  $$|\theta(x) - x| \le \frac{1}{8\pi}\sqrt{x}(\log x)^2 + (\log 4)\sqrt{x} + 2 x^{1/3}\log x.$$
  在 $x = 10^{19}$ 处给出等效系数 $C_{\mathrm{eff}}(10^{19}) = E_\theta(x)\log x / x \approx 1073.58 \times 10^{-9}$，可无缝喂入 Mertens 极限收口（实测窗口 $c \in (1074, 2866)\times 10^{-9}$）。
- **无条件显式界分支**：包含更紧的无条件 $\psi(x), \theta(x)$ 下界与短区间素数定理（如 Theorem 11 的 $\psi(x) \ge \frac{3}{4}x$ 及 Theorem 12 的 $(x, x + x/16597)$ 素数存在性），引用时须对照 p. 900 勘误。

## 4. 核心证明思路与形式化切入点

1. **RH 界证明机制**：将平滑化 von Mangoldt 显式公式中的零点和 $\sum_\rho x^\rho / \rho$ 按实部 $\operatorname{Re}(\rho) = 1/2$ 配以最优光滑参数 $\delta$ 截断，利用零点计数公式 $N(T)$ 的显式余项界压住尾和，再在有限低段用数值校验补齐至 $73.2$ 与 $599$。
2. **形式化切入点**：
   - 在 `goldbach-proofs` 生态中，RH 前提可由 `New.zeta_zeros_on_line New.grh` 供给 `Conjectures.Goldbach.RhSchoenfeldPsi`；
   - 通过本仓 [`ExplicitChebyshevMertensKit`](../../../lean/GoldbachCircleToolkit/ExplicitChebyshevMertensKit.lean) 的 `chebyshev_psi_sub_theta_bounds`、`schoenfeld_theta_transfer` 与 `mertens_absolute_from_rpow_envelope` 即可将 Schoenfeld 界直接转化为 $\theta(x)$ 界、素数幂窗口修正（[`WindowCorrectionKit`](../../../lean/GoldbachCircleToolkit/WindowCorrectionKit.lean)）与 $x \ge 10^{19}$ 的 Mertens 绝对误差界。

## 5. 已知勘误、边界局限与排雷警示

- **强制勘误提示（Corrigendum, p. 900）**：作者在同卷第 136 期（1976 年 10 月）第 900 页发表了 *Corrigendum*，更正了 Part II 正文公式及附表中的若干排版与常数错误。**凡抄录正文无条件附表或 Theorem 11/12 常数前，必须先核对 p. 900 勘误表**。
- **RH 条件性不可混淆**：本文同时包含无条件定理与 RH 条件定理；$\frac{1}{8\pi}\sqrt{x}(\log x)^2$ 界严格依赖 RH，在任何无条件证明上下文中均不得误用。
- **$x = 599$ 左极限刀尖边界**：Python 实测表明在 $x = 598.9999$（即 $599^-$）处 $|\theta(x) - x| = 42.4140 > 39.8281 = \frac{\sqrt{x}\log^2 x}{8\pi}$ 严格不成立，恰好在素数 $599$ 跳变后变为 $36.0189 \le 39.8282$。形式化时切勿误把区间写成 $x > 598$ 或忽略左极限。
- **常数窗口陷阱**：在将 `schoenfeld_theta_transfer` 对接双向 Mertens 命题时，切勿误用 `6605e-9`（详见 [`GRH_EXPLICIT_BOUNDS`](../../GRH_EXPLICIT_BOUNDS.md) 第 3 节）。

## 纸笔核查记录

- **核查日期 / 审校者**：`2026-12-04` · Wave 2 Batch A 纸笔核查（`DOI: 10.2307/2005976`、`Zbl 0326.10037`、p. 900 Corrigendum 记录 + `verify_batch_a.py` 在 $[2, 300{,}000]$ 全跳点左右极限扫描与 `schoenfeld_theta_transfer` 交叉复算）
- **8 项必检结论**：
  - `quantifiers_uniformity`: `PASS` — $x \ge 73.2$（$\psi$）与 $x \ge 599$（$\theta$）对全实半轴一致成立；
  - `log_and_boundary_terms`: `PASS` — 素数幂跳点左右极限均纳入检验，无边界遗漏；
  - `sign_and_parity`: `PASS` — 绝对值双侧误差对称清晰；
  - `effectiveness_clarity`: `PASS` — 全部常数完全显式有效；
  - `circularity_hidden_assumptions`: `CAVEAT` — 核心 $\frac{1}{8\pi}$ 界严格依赖 RH（而正文另含无条件定理），引用时必须显式区分条件性；
  - `scaling_edge_cases`: `PASS` — $599^-$ 左极限精确击穿、$599$ 恢复通过，阈值定位准确；
  - `citation_and_errata`: `CAVEAT` — 存在官方 Corrigendum（*Math. Comp.* 30 (1976), p. 900），已重点标注；
  - `empirical_or_formal_check`: `PASS` — `verify_batch_a.py` 独立复算实测结果：
    - $|\psi(x) - x| \le \frac{1}{8\pi}\sqrt{x}(\log x)^2$（$[2, 300{,}000]$ 全跳点扫描）：最后失败点在 $x = 59^-$（`|53.4557 - 59| = 5.5443 > 5.0814`）；$x = 73.2$ 处 $|\psi(73.2)-73.2| = 1.8951 \le 6.2745$；$x \ge 73.2$ 违例数 `0`，最大比值 `0.918094`（取于 $x = 97^-$）；
    - $|\theta(x) - x| \le \frac{1}{8\pi}\sqrt{x}(\log x)^2$（$[2, 300{,}000]$ 全跳点扫描）：在 $x = 598.9999$（$599^-$）处 $|\theta-x| = 42.4140 > 39.8281$ 严格失败，在 $x = 599.0$ 处 $36.0189 \le 39.8282$ 通过；$x \ge 599$ 违例数 `0`，最大比值 `0.983576`（取于 $x = 809^-$）；
    - 本仓 `ExplicitChebyshevMertensKit.schoenfeld_theta_transfer` 在 $x = 10^{19}$ 处复算：$E_\theta(10^{19}) = 2.453958 \times 10^{11}$，等效系数 $C_{\mathrm{eff}} = 1073.58 \times 10^{-9}$，与 [`GRH_EXPLICIT_BOUNDS`](../../GRH_EXPLICIT_BOUNDS.md) 实测记录 `1073.6e-9` 吻合至 5 位有效数字。

## 7. L3 正文与源码获取指引

- 官方 DOI 落地页：`https://doi.org/10.2307/2005976`（*Math. Comp.* 30 (1976), 337–360；阅读时务必同检同卷 p. 900 Corrigendum）。
- zbMATH 书目页：`https://zbmath.org/0326.10037`。
- 查询获取计划：`python scripts/lit_fetch.py --id schoenfeld-1976-chebyshev-bounds`（非营利 MIT/Apache-2.0 兼容独立摘要，不镜像原始 PDF）。
- 本仓配套实现与指南：[`lean/GoldbachCircleToolkit/ExplicitChebyshevMertensKit.lean`](../../../lean/GoldbachCircleToolkit/ExplicitChebyshevMertensKit.lean)、[`docs/GRH_EXPLICIT_BOUNDS.md`](../../GRH_EXPLICIT_BOUNDS.md)。
