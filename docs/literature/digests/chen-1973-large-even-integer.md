# On the representation of a larger even integer as the sum of a prime and the product of at most two primes (`chen-1973-large-even-integer`)

## 1. 元信息与适用定位

- **规范 ID**：`chen-1973-large-even-integer`
- **轨道 / 类型**：`classic` / `journal_paper`
- **作者与出处**：Jingrun Chen（陈景润），*Scientia Sinica* 16 (1973), 157–176（`Zbl 0319.10056`；1966 简报，1978 勘误 *Sci. Sin.* 21, 421–430）
- **核查裁决**：`VERIFIED_WITH_CAVEATS`（主体无条件成立，但须使用 1978 修正常数并注意阈值非有效）
- **核心假设**：无条件（`unconditional`），常数**非有效**（`constants_effective: false`）
- **关联本仓障碍与模块**：[`B01-rough-pigeonhole`](../../route_barriers_2026.json)、[`B04-eh-parity-shrink`](../../route_barriers_2026.json) · [`SelbergSieveWheelKit`](../../../lean/GoldbachCircleToolkit/SelbergSieveWheelKit.lean)、[`BuchstabLevelKit`](../../../lean/GoldbachCircleToolkit/BuchstabLevelKit.lean)、[`RamareParityIdentityKit`](../../../lean/GoldbachCircleToolkit/RamareParityIdentityKit.lean)

## 2. 核心问题与一页导读

本文首次无条件证明了著名的**陈氏定理（`1+2`）**：每个充分大的偶数 $N$ 均可表为一个素数与一个至多两个素因子之积（$P_2$，即素数或半素数）的和。在筛法奇偶性屏障（`B01`）封死纯线性筛通向 $1+1$ 的情况下，陈景润通过**加权线性筛 + 转换原则（Chen's switching principle）**把难以估计的三素因子项 $N - p = p_1 p_2 p_3$ 反转为对素数变量 $p$ 施筛的上界问题，从而绕开单次奇偶性损耗，至今仍是二元哥德巴赫猜想最接近的无条件结果。

## 3. 可复用定理与引理清单

- **Theorem 1（陈氏定理，`1+2`，1978 修正版）**：
  对充分大偶数 $N$，记 $P_N(1, 2) = \#\{p < N : N - p \in P_2\}$，则
  $$P_N(1, 2) \ge c \cdot C_N \frac{N}{(\log N)^2}, \qquad C_N = 2 C_2 \prod_{\substack{p \mid N \\ p > 2}} \frac{p - 1}{p - 2}, \qquad C_2 = \prod_{p > 2} \left(1 - \frac{1}{(p-1)^2}\right) \approx 0.6601618.$$
  - 1973 原文给出 $c = 0.67$（**存在计算勘误，请勿直接引用**）；
  - Chen (1978) 勘误修正为 **$c = 0.3354$**（安全可用下界；后续 Wu 2004/2008 进一步优化）。
- **核心可复用机制 · 陈氏转换原则（Switching Principle）**：
  对形如 $N - p = p_1 p_2 p_3$（$N^{1/10} \le p_1 < N^{1/3} \le p_2 \le (N/p_1)^{1/2}$）的三素因子余项，通过交换主变量，将其转化为对集合 $\mathcal{B} = \{N - p_1 p_2 p_3\}$ 做线性筛上界估计，配合双线性型 Bombieri–Vinogradov 均值定理控余项。

## 4. 核心证明思路与形式化切入点

1. **线性筛下界骨架**：对集合 $\mathcal{A} = \{N - p : p < N\}$ 以筛选上界 $z = N^{1/10}$ 施用 Jurkat–Richert 线性筛下界，并用 Buchstab 恒等式扣除含 $2$ 个与 $3$ 个中段素因子的项（可对接本仓 `BuchstabLevelKit`）。
2. **加权扣减**：对中段素因子构造非负权重，把原本只需扣除的 $p_1 p_2 p_3$ 项的权重压至 $1/2$，再对 $p_1 p_2 p_3$ 施用转换原则求上界。
3. **双线性均值输入**：余项控制要求对系数支撑在 $p_1 p_2 p_3$ 上的双线性序列建立水平 $\theta = 1/2 - \varepsilon$ 的 Bombieri–Vinogradov 型均值定理。

## 5. 已知勘误、边界局限与排雷警示

- **常数勘误**：严禁把 1973 原文中的 `0.67` 当作已验证常数；正式引用应采用 1978 勘误值 `0.3354` 或后续 Wu (2004/2008) 改进值。
- **非有效阈值**：因直接调用 Bombieri–Vinogradov（底层经 Siegel–Walfisz），证明不给出显式 $N_0$；需显式大偶数下界时应检索 Yamada (2015) 或 Bordignon–Johnston–Starichkova 等显式版本。
- **奇偶屏障边界**：即使假定 Elliott–Halberstam（$\theta \to 1$），该框架仍因 `B04-eh-parity-shrink` 无法直接压到 `1+1`，仅能改进 $p+P_2$ 的常数。

## 纸笔核查记录

- **核查日期 / 审校者**：`2026-12-04` · Phase 1 试点核查（zbMATH `Zbl 0319.10056` + 勘误文献对照 + Python 数值核验）
- **8 项必检结论**：
  - `quantifiers_uniformity`: `PASS` — 奇异级数 $C_N$ 对偶数 $N$ 一致有下界 $2 C_2 > 1.32$；
  - `log_and_boundary_terms`: `PASS` — $N/(\log N)^2$ 量级与主项严格吻合；
  - `sign_and_parity`: `PASS` — 转换原则严格遵守线性筛奇偶限制，未声称突破 $1+1$；
  - `effectiveness_clarity`: `CAVEAT` — 依赖 Bombieri–Vinogradov，阈值 $N_0$ 非有效，已显式标注；
  - `circularity_hidden_assumptions`: `PASS` — 纯无条件证明；
  - `scaling_edge_cases`: `PASS` — 仅适用充分大偶数 $N$；
  - `citation_and_errata`: `CAVEAT` — 核实 1973 常数 `0.67` 已被 1978 勘误修正为 `0.3354`；
  - `empirical_or_formal_check`: `PASS` — Python 独立复算实测：
    - $N = 1000$：实际 $P_N(1,2) = 122$，`0.3354 * C_N * N / log^2 N = 18.6`（实测/下界比 `6.57`）；
    - $N = 10000$：实际 $P_N(1,2) = 762$，下界 `104.4`（比值 `7.30`）；
    - $N = 20000$：实际 $P_N(1,2) = 1301$，下界 `180.6`（比值 `7.20`），量级与安全裕度完全自洽。

## 7. L3 正文与源码获取指引

- 查询获取计划：`python scripts/lit_fetch.py --id chen-1973-large-even-integer`
- 书目入口：zbMATH `Zbl 0319.10056`（`https://zbmath.org/0319.10056`）。
- 推荐现代精读替代本（避免直接依赖老扫描 PDF 排版细节）：H. Halberstam & H.-E. Richert, *Sieve Methods* (1974), Chapter 11；潘承洞、潘承彪《哥德巴赫猜想》（科学出版社）。
