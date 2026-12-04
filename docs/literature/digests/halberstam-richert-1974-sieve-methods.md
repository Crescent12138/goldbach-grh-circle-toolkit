# Sieve Methods (`halberstam-richert-1974-sieve-methods`)

## 1. 元信息与适用定位

- **规范 ID**：`halberstam-richert-1974-sieve-methods`
- **轨道 / 类型**：`classic` / `monograph`
- **作者与出处**：Heini Halberstam, Hans-Egon Richert，*London Mathematical Society Monographs* No. 4, Academic Press, London, 1974（xiii + 364 pp. + 2 pp. erratum slip；Dover 2011 重印 · `Zbl 0298.10026`）
- **核查裁决**：`VERIFIED_WITH_CAVEATS`（经典自洽筛法教科书及陈氏定理 `1+2` 的推荐清晰现代读本；但 1974 初版附有 `Zbl 0298.10026` 所记 2 页勘误插页、Ch. 11 含 BV 非有效阈值，且成书早于 Iwaniec 双线性余项理论）
- **核心假设**：无条件（`unconditional`），常数**非有效**（`constants_effective: false`，算术应用依赖 Bombieri–Vinogradov）
- **关联本仓障碍与模块**：[`B01-rough-pigeonhole`](../../route_barriers_2026.json)、[`B04-eh-parity-shrink`](../../route_barriers_2026.json) · [`SelbergSieveWheelKit`](../../../lean/GoldbachCircleToolkit/SelbergSieveWheelKit.lean)、[`FiniteSelbergKernelKit`](../../../lean/GoldbachCircleToolkit/FiniteSelbergKernelKit.lean)、[`BuchstabLevelKit`](../../../lean/GoldbachCircleToolkit/BuchstabLevelKit.lean)、[`RamareParityIdentityKit`](../../../lean/GoldbachCircleToolkit/RamareParityIdentityKit.lean)；推荐与 [`chen-1973-large-even-integer`](./chen-1973-large-even-integer.md) 及 [`friedlander-iwaniec-2010-opera-de-cribro`](./friedlander-iwaniec-2010-opera-de-cribro.md) 联读

## 2. 核心问题与一页导读

*Sieve Methods* 是二十世纪下半叶最具影响力的经典筛法专著（364 页），以极其清晰、自洽且详尽的笔法系统展开了 Brun 纯组合筛、Selberg 上界二次型筛（Ch. 3–5）、Jurkat–Richert 线性筛（Ch. 8）、Richert 对数加权筛（Ch. 9–10），并在压轴的 **Chapter 11** 吸收简化进展给出了**陈氏定理（`1+2`：充分大偶数可表为 $p + P_2$）**的经典完整证明。对于研读 [`chen-1973-large-even-integer`](./chen-1973-large-even-integer.md) 原始扫描论文的学者或形式化工程师而言，本书 Ch. 8–11 是公认的首选清晰对照本。

## 3. 可复用定理与引理清单（章节导航）

- **Ch. 3–5（Selberg 上界筛法）**：最简 Selberg 上界筛（Ch. 3: *The Simplest Selberg Upper Bound Method*）与一般维数 $\kappa$ 的显式上界构造，对应本仓 [`FiniteSelbergKernelKit`](../../../lean/GoldbachCircleToolkit/FiniteSelbergKernelKit.lean) 与 [`SelbergSieveWheelKit`](../../../lean/GoldbachCircleToolkit/SelbergSieveWheelKit.lean)。
- **Ch. 8（线性筛，*The Linear Sieve*）**：完整推导 Jurkat–Richert 线性筛上下界与 Buchstab 迭代微分-差分函数 $F(u), f(u)$，直接对应 [`BuchstabLevelKit`](../../../lean/GoldbachCircleToolkit/BuchstabLevelKit.lean) 中的 Buchstab 恒等式骨架。
- **Ch. 9–10（Richert 对数加权筛）**：线性情形（Ch. 9: *A Weighted Sieve: The Linear Case*）与一般情形（Ch. 10: *Weighted Sieves: The General Case*），建立几乎素数 $P_r$ 存在性的统一加权框架。
- **Ch. 11（陈氏定理，*Chen's Theorem*）**：以线性筛 + Richert 权重 + 陈氏转换原则（switching principle）+ 双线性 Bombieri–Vinogradov 均值定理清晰完整证明 $N = p + P_2$（与 $p + 2 = P_2$），避开了 1973 原始论文中冗长繁琐的旧排版细节。

## 4. 核心证明思路与形式化切入点

1. **清晰的模块分层**：本书严格把「抽象筛公理（$\Omega_1, \Omega_2, R$）→ 组合/Selberg 主定理 → 具体算术集合（如 $\{N - p\}$）的均值输入」三层解耦，极其便于按模块拆解为 Lean 4 定理族。
2. **与现代筛法专著的互补分工**：
   - 学习 Selberg 上界筛、Jurkat–Richert 线性筛与陈氏定理入门级完整证明链：首选本书 Ch. 3, 8, 9, 11；
   - 涉及 Iwaniec (1980) 双线性良因子化余项、奇偶性反例或渐近破奇偶筛：衔接 [`friedlander-iwaniec-2010-opera-de-cribro`](./friedlander-iwaniec-2010-opera-de-cribro.md)（Ch. 12, 16, 18, 25）与 [`DWellFactorizationKit`](../../../lean/GoldbachCircleToolkit/DWellFactorizationKit.lean)。

## 5. 已知勘误、边界局限与排雷警示

- **历史 2 页勘误插页警示（`Zbl 0298.10026` 明确记载）**：1974 年 Academic Press 初版随书附带一份 **2 页勘误插页（erratum slip）**，更正了正文推导及不等式中的若干排版与细节笔误；在形式化抄录 Ch. 8–11 中的具体常数与辅助引理前，**务必同步核对原始 2 页勘误插页及 2011 年 Dover 重印本的修订**。
- **时代边界（早于双线性良因子化余项）**：成书于 1974 年，因而尚未包含 Iwaniec (1980) 的线性筛双线性/良因子化余项结构、BFI (1986) 的 $\theta = 4/7$ 突破及 Maynard (2015) 的多维 Selberg 筛。
- **非有效阈值与奇偶壁垒**：Ch. 11 陈氏定理底层调用 Bombieri–Vinogradov 定理，所产阈值 $N_0$ 非有效；且框架本身严格受限于线性筛奇偶障碍（[`B01-rough-pigeonhole`](../../route_barriers_2026.json)、[`B04-eh-parity-shrink`](../../route_barriers_2026.json)），仅达 $1+2$ 而无法越过 $1+1$。

## 纸笔核查记录

- **核查日期 / 审校者**：`2026-12-04` · Wave 3A 纸笔与书目核查（`Zbl 0298.10026` 勘误插页核实 + 目录章节核对 + 与 `chen-1973-large-even-integer` / `friedlander-iwaniec-2010-opera-de-cribro` 交叉审计）
- **8 项必检结论**：
  - `quantifiers_uniformity`: `PASS` — 抽象筛公理与算术集合的局部密度条件 $\Omega_1/\Omega_2$ 清晰严谨；
  - `log_and_boundary_terms`: `PASS` — Buchstab 函数边界值与 Richert 对数权重界线分明；
  - `sign_and_parity`: `PASS` — 严格遵守线性筛奇偶性限制，Ch. 11 转换原则正确导向 $p + P_2$；
  - `effectiveness_clarity`: `CAVEAT` — Ch. 11 陈氏定理因调用 Bombieri–Vinogradov 而不具显式有效阈值 $N_0$；
  - `circularity_hidden_assumptions`: `PASS` — 纯无条件体系，层次分明；
  - `scaling_edge_cases`: `PASS` — 线性与高维筛的 $u = \log D / \log z$ 分段域处理完备；
  - `citation_and_errata`: `CAVEAT` — **已重点标出 `Zbl 0298.10026` 记载的 1974 年 2 页勘误插页及 2011 Dover 重印本**，并标注 1974 年后双线性余项理论的新进展；
  - `empirical_or_formal_check`: `N/A` — 经典参考专著；其核心算术落点陈氏定理 $P_N(1,2)$ 已在 [`chen-1973-large-even-integer`](./chen-1973-large-even-integer.md) 中完成 $N = 1000, 10000, 20000$ 数值复算，且 Selberg/Buchstab 组合骨架已在本仓 `SelbergSieveWheelKit` / `FiniteSelbergKernelKit` / `BuchstabLevelKit` 中形式化。

## 7. L3 正文与源码获取指引

- 官方书目索引（zbMATH，含 2 页 erratum slip 著录）：`https://zbmath.org/0298.10026`
- 出版版本参考：Academic Press, London (1974, LMS Monographs No. 4) / Dover Publications 重印版 (2011)。
- 版权提示：请通过机构图书馆或官方正版途径查阅原文，本仓严格遵守非营利学术合规红线，不提供任何第三方扫描镜像。
