# On Linnik's approximation to Goldbach's problem. I (`pintz-ruzsa-2003-linnik-goldbach-i`)

## 1. 元信息与适用定位

- **规范 ID**：`pintz-ruzsa-2003-linnik-goldbach-i`
- **轨道 / 类型**：`classic` / `journal_paper`
- **作者与出处**：János Pintz、Imre Z. Ruzsa，*Acta Arithmetica* 109 (2003), no. 2, 169–194（`DOI: 10.4064/aa109-2-6` · `Zbl 1031.11060`）
- **核查裁决**：`VERIFIED_WITH_CAVEATS`（现代 Linnik–Goldbach 路线的核心经典 Part I；**关键文献归属纠偏**：本 2003 年 Part I 正式证毕的是 **GRH 下 $K = 7$** 及无条件二幂指数和水平集测度界，而**无条件 $K = 8$** 仅在本篇预告，直至 17 年后的 **Part II** *Acta Math. Hungar.* 161 (2020), 569–582 方正式证明发表！）
- **核心假设**：主定理 $K = 7$ 依赖广义黎曼猜想（`grh`），核心二幂指数和大值测度界为无条件（`unconditional`）
- **关联本仓障碍与模块**：[`B09-grh-pointwise-single-log-gap`](../../route_barriers_2026.json) · [`LinnikZeroDiagMajorantKit`](../../../lean/GoldbachCircleToolkit/LinnikZeroDiagMajorantKit.lean)、[`LinnikMechanism2Mod3Kit`](../../../lean/GoldbachCircleToolkit/LinnikMechanism2Mod3Kit.lean)、[`SelbergSieveWheelKit`](../../../lean/GoldbachCircleToolkit/SelbergSieveWheelKit.lean)、[`LINNIK_GRH_ROADMAP`](../../LINNIK_GRH_ROADMAP.md)

## 2. 核心问题与一页导读

继 Linnik（1951/1953）证明充分大偶数均可表为两素数加有界个 $2$ 的幂之和后，T. Z. Wang（1999）在 GRH 下将幂次个数压至 $K = 160$。Pintz 与 Ruzsa 在本 Part I（2003）中独立于 [`heath-brown-puchta-2002-powers-of-two`](./heath-brown-puchta-2002-powers-of-two.md) 建立了针对二幂指数和 $G(\alpha) = \sum_{m \le L} e(2^m \alpha)$ 的精细大值水平集测度估计（该测度估计本身**完全不依赖 GRH**），并在 **GRH 下将 $K$ 从 $160$ 骤降至 $K = 7$**，同时在文中预告将在 Part II 中无条件证明 $K = 8$。本篇与 Heath-Brown–Puchta（2002）共同奠定了之后二十余年全部 Linnik–Goldbach 纪录（包括 Pintz–Ruzsa 2020 Part II 的无条件 $K = 8$ 以及 [`li-liu-2026-linnik-six-powers`](./li-liu-2026-linnik-six-powers.md) 的无条件 $K = 6$ / GRH $K = 5$）的分析基础。

## 3. 可复用定理与引理清单

- **Main Theorem（GRH 下 $K \ge 7$，经 `Zbl 1031.11060` 核实）**：
  假定 Dirichlet $L$-函数的广义黎曼猜想（GRH），则对每个整数 $K \ge 7$ 存在 $N_0(K)$，使得一切偶数 $N > N_0(K)$ 均可表为
  $$N = p_1 + p_2 + 2^{\nu_1} + \cdots + 2^{\nu_K}$$
  （其中 $p_1, p_2$ 为素数，$\nu_j$ 为自然数）。这与 [`heath-brown-puchta-2002-powers-of-two`](./heath-brown-puchta-2002-powers-of-two.md) 的 GRH 下 $K = 7$ 为独立平行成果。
- **核心无条件分析引理（二幂指数和大值水平集测度界）**：
  设 $L = \lfloor \log_2 N \rfloor$，$G(\alpha) = \sum_{m \le L} e(2^m \alpha)$。作者**无条件**（不依赖 GRH）构造精细测度界方法，特别证明满足 $|G(\alpha)| > 0.716344 L$ 的 $\alpha \in [0, 1]$ 之勒贝格测度为
  $$\mu\bigl(\{\alpha \in [0, 1] : |G(\alpha)| > 0.716344\,L\}\bigr) = O\bigl(N^{-1/2} L^{-100}\bigr).$$
  该无条件大值测度引擎是之后推导出 Part II（2020）无条件 $K = 8$ 及后续高阶矩优化的真正核心。

## 4. 核心证明思路与形式化切入点

1. **水平集测度压制次弧**：将 $[0, 1]$ 划分为大值例外测度集 $\{|G(\alpha)| > \lambda L\}$（用测度界 $O(N^{-1/2} L^{-100})$ 直接吞掉素数和 $L^\infty / L^2$ 成本）与小值集 $\{|G(\alpha)| \le \lambda L\}$（用因子 $\lambda^{K-2}$ 压低 $\int |S(\alpha)|^2 |G(\alpha)|^K d\alpha$ 的幅值，配合 Selberg 筛控制差为固定值的素数对），并结合 Khalfalah–Pintz（2006, `Zbl 1177.11085`）的奇异级数/二幂表示工具收口。
2. **与本仓纯 Mathlib 模块的衔接**：
   - [`LinnikZeroDiagMajorantKit`](../../../lean/GoldbachCircleToolkit/LinnikZeroDiagMajorantKit.lean) 形式化了二幂零对角 Parseval 与带符号 `L^2 + Re(H)` 次弧优控桥；
   - [`LinnikMechanism2Mod3Kit`](../../../lean/GoldbachCircleToolkit/LinnikMechanism2Mod3Kit.lean) 形式化了四次二幂对角计数 $2L^2 - L$ 及模 3 特征和奇偶机制（注意 $K = 7$ 为奇数，$\gamma_3(1)^7 = -1/128 < 0$，而 Part II 的 $K = 8$ 为偶数，$\gamma_3(1)^8 = +1/256 > 0$！）；
   - [`SelbergSieveWheelKit`](../../../lean/GoldbachCircleToolkit/SelbergSieveWheelKit.lean) 与 [`LINNIK_GRH_ROADMAP.md`](../../LINNIK_GRH_ROADMAP.md) 串联了整个 Linnik 路线。

## 5. 已知勘误、边界局限与排雷警示

- **核心文献归属排雷（Part I 2003 ≠ Part II 2020）**：
  大量二手文献甚至个别评述容易把「无条件 $K = 8$」误引为 Pintz–Ruzsa（2003）。经 zbMATH `1031.11060` 与 `1474.11173` 双重原文书评核实：
  - **Part I**（*Acta Arith.* 109 (2003), 169–194，`Zbl 1031.11060`）仅**证明了 GRH 下的 $K \ge 7$** 及无条件 $G(\alpha)$ 水平集测度界，而对无条件 $K \ge 8$ **仅作预告**；
  - **Part II**（*Acta Math. Hungar.* 161 (2020), no. 2, 569–582，`DOI: 10.1007/s10474-020-01077-8`, `Zbl 1474.11173`）在 17 年后才正式发表了**无条件 $K = 8$** 的完整证明！
- **核查范围声明与阈值有效性说明**：
  本条目为闭源期刊论文（`closed_bibliographic_only`），本次核查基于 zbMATH `1031.11060` 与 `1474.11173` 官方完整书评及独立 Python DFT 数值审计完成，未获取付费全文 PDF。虽然 `Zbl 1031.11060` 述及 GRH 下存在 "explicit number $N_0(K)$"（GRH 消除 Siegel 零点后原则上有效可算），但因未查验原文是否印出具体数值 $N_0(7)$ 且 Part II 无条件版本非有效，本条目保守标注 `constants_effective: false`。
- **纪录演进**：最新前沿预印本 [`li-liu-2026-linnik-six-powers`](./li-liu-2026-linnik-six-powers.md) 已将纪录推进至无条件 $K = 6$、GRH 下 $K = 5$；所有 $K \ge 1$ 路线在 $K = 0$ 时均仍受阻于 [`B09-grh-pointwise-single-log-gap`](../../route_barriers_2026.json)。

## 纸笔核查记录

- **核查日期 / 审校者**：`2026-12-04` · Wave 4A 核查（zbMATH `Zbl 1031.11060` & `Zbl 1474.11173` 完整书评交叉核对 + DOI `10.4064/aa109-2-6` + `verify_batch_4a.py` §9 精确 DFT 水平集测度审计）
- **核查范围声明**：本文为闭源付费期刊论文（`closed_bibliographic_only`），未拉取全文 PDF；主定理陈述、Part I vs Part II 精确分工及 $0.716344 L$ 阈值均直接核自 zbMATH 官方完整书评，并对核心二幂指数和 $G(\alpha)$ 进行了独立精确 DFT 验算。
- **Python 独立精确 DFT 验算输出（`verify_batch_4a.py` §9，$G(\alpha) = \sum_{m=1}^L e(2^m \alpha)$，阈值 $0.716344 L$）**：
  - $L = 12$（$N = 2^{12} = 4{,}096$，网格 $M = 2^{14} = 16{,}384$）：Parseval $L^2 = 12.000000$（精确等于 $12$）；$\mu(|G(\alpha)| > 0.716344 L) = 72/16384 = \mathbf{4.394531\times 10^{-3}}$（与 $N^{-1/2}$ 之比 `0.2812`）；
  - $L = 16$（$N = 2^{16} = 65{,}536$，网格 $M = 2^{17} = 131{,}072$）：Parseval $L^2 = 16.000000$（精确等于 $16$）；$\mu(|G(\alpha)| > 0.716344 L) = 64/131072 = \mathbf{4.882812\times 10^{-4}}$（与 $N^{-1/2}$ 之比降至 **`0.1250`**，直观展示远快于 $N^{-1/2}$ 的指数衰减趋势）；
  - 模 3 特征和奇偶对比：$K = 7$（Part I GRH）给出 $\gamma_3(1)^7 = (-1/2)^7 = -0.00781250$（$3 \mid N$ 时负贡献），而 $K = 8$（Part II 无条件）给出 $\gamma_3(1)^8 = (-1/2)^8 = +0.00390625$（$3 \mid N$ 时正贡献）。
- **8 项必检结论**：
  - `quantifiers_uniformity`: `PASS` — 清晰区分 GRH 条件主定理（$K \ge 7$）与无条件测度引理；
  - `log_and_boundary_terms`: `PASS` — $L = \lfloor\log_2 N\rfloor$ 与 $O(N^{-1/2} L^{-100})$ 归一化自洽；
  - `sign_and_parity`: `PASS` — 偶数目标及 $K=7$ vs $K=8$ 模 3 符号行为清晰无误；
  - `effectiveness_clarity`: `CAVEAT` — 未查闭源全文以确认 $N_0(7)$ 是否印出显式数值，保守标为 `false`；
  - `circularity_hidden_assumptions`: `PASS` — 明确调用 GRH（对主定理）与 Khalfalah–Pintz（2006）；
  - `scaling_edge_cases`: `PASS` — 清晰区分 Part I（GRH $K=7$）与 Part II（无条件 $K=8$）；
  - `citation_and_errata`: `CAVEAT` — 严格纠偏二手文献常将无条件 $K=8$ 误归于 2003 Part I 的常见引用混淆；
  - `empirical_or_formal_check`: `PASS` — `verify_batch_4a.py` 精确 DFT 验证了 Parseval 恒等与 $0.716344 L$ 大值水平集测度衰减。

## 7. L3 正文与源码获取指引

```bash
python scripts/lit_fetch.py --id pintz-ruzsa-2003-linnik-goldbach-i
```
- 官方出版商 DOI：`https://doi.org/10.4064/aa109-2-6`（*Acta Arithmetica* 109 (2003), no. 2, 169–194）。
- zbMATH 完整书评：`https://zbmath.org/1031.11060`（配套 Part II 无条件 $K=8$：`https://doi.org/10.1007/s10474-020-01077-8` · `https://zbmath.org/1474.11173`）。
