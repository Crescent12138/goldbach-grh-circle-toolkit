# Opera de Cribro (`friedlander-iwaniec-2010-opera-de-cribro`)

## 1. 元信息与适用定位

- **规范 ID**：`friedlander-iwaniec-2010-opera-de-cribro`
- **轨道 / 类型**：`classic` / `monograph`
- **作者与出处**：John Friedlander, Henryk Iwaniec，*AMS Colloquium Publications* Vol. 57, American Mathematical Society, Providence, RI, 2010（xx + 527 pp. · `Zbl 1226.11099` · `ISBN: 978-0-8218-4970-5`）
- **核查裁决**：`VERIFIED_WITH_CAVEATS`（现代筛法理论的权威总纲，已独立数值复算 Ch. 16 的 Selberg 奇偶反例 $1 \pm \lambda(n)$；注意事项在于算术应用含 BV 非有效阈值、Ch. 18 双线性破奇偶不可盲目套用于二元哥猜，且属版权专著仅做章节导航）
- **核心假设**：无条件（`unconditional`），常数**非有效**（`constants_effective: false`，筛函数 $F, f$ 显式但算术应用阈值经 BV 非有效）
- **关联本仓障碍与模块**：[`B01-rough-pigeonhole`](../../route_barriers_2026.json)、[`B02-chebyshev-product-log`](../../route_barriers_2026.json)、[`B04-eh-parity-shrink`](../../route_barriers_2026.json)、[`B05-pan-double-moebius-region-Q`](../../route_barriers_2026.json)、[`B13-kloosterman-fractions-and-level-gt-half`](../../route_barriers_2026.json) · [`DWellFactorizationKit`](../../../lean/GoldbachCircleToolkit/DWellFactorizationKit.lean)、[`BuchstabLevelKit`](../../../lean/GoldbachCircleToolkit/BuchstabLevelKit.lean)、[`FiniteSelbergKernelKit`](../../../lean/GoldbachCircleToolkit/FiniteSelbergKernelKit.lean)、[`SelbergSieveWheelKit`](../../../lean/GoldbachCircleToolkit/SelbergSieveWheelKit.lean)、[`RamareParityIdentityKit`](../../../lean/GoldbachCircleToolkit/RamareParityIdentityKit.lean)、[`PARITY_BARRIERS_AND_2026_ROUTES.md`](../../PARITY_BARRIERS_AND_2026_ROUTES.md)

## 2. 核心问题与一页导读

*Opera de Cribro*（527 页）是现代筛法理论的集大成专著，完整梳理了从古典 Eratosthenes–Legendre、Brun、Selberg 上界筛到现代 $\beta$-筛、Rosser–Iwaniec 线性筛、良因子化双线性余项、**Selberg 奇偶性问题（Ch. 16）**、借助 Type-II 双线性信息打破奇偶屏障的**渐近素数筛（Ch. 17–19）**以及加权几乎素数筛与陈氏定理 $p + P_2$（Ch. 25）。对二元哥德巴赫猜想研究而言，本书既是理解所有筛法屏障（`B01`–`B08`）的「诊断教科书」，也是现代良因子化权重与奇偶分析的核心技术词典。

## 3. 可复用定理与引理清单（章节—障碍—工具箱精确导航表）

| 专著章节（经目录核对） | 核心数学内容 | 对应的本仓障碍与 Lean 模块 |
| :--- | :--- | :--- |
| **Ch. 6–7**: Combinatorial / Selberg Sieve | 基本引理与 Selberg 二次型上界筛 | [`FiniteSelbergKernelKit`](../../../lean/GoldbachCircleToolkit/FiniteSelbergKernelKit.lean)、[`SelbergSieveWheelKit`](../../../lean/GoldbachCircleToolkit/SelbergSieveWheelKit.lean) |
| **Ch. 11**: The $\beta$-sieve | 任意筛维数 $\kappa$ 的一般组合 $\beta$-筛与 Buchstab 迭代 | [`BuchstabLevelKit`](../../../lean/GoldbachCircleToolkit/BuchstabLevelKit.lean) |
| **Ch. 12**: The Linear Sieve | $\kappa = 1$ 的 Rosser–Iwaniec 线性筛、最优函数 $F(s), f(s)$ 及**良因子化双线性余项形式** | [`DWellFactorizationKit`](../../../lean/GoldbachCircleToolkit/DWellFactorizationKit.lean)、[`B01-rough-pigeonhole`](../../route_barriers_2026.json)、[`B13-kloosterman-fractions-and-level-gt-half`](../../route_barriers_2026.json) |
| **Ch. 16**: The Asymptotic Sieve and the Parity Principle | **奇偶性屏障**严格表述与 Selberg 反例 $a^\pm(n) = 1 \pm \lambda(n)$ | [`B01-rough-pigeonhole`](../../route_barriers_2026.json)、[`B02-chebyshev-product-log`](../../route_barriers_2026.json)、[`B04-eh-parity-shrink`](../../route_barriers_2026.json)、[`PARITY_BARRIERS_AND_2026_ROUTES.md`](../../PARITY_BARRIERS_AND_2026_ROUTES.md) |
| **Ch. 17–19**: Combinatorial Identities; Asymptotic Sieve for Primes; Equidistribution | Vaughan/Heath-Brown/Harman 组合拆分、双线性 Type-II 破奇偶渐近筛及等分布条件 | [`RamareParityIdentityKit`](../../../lean/GoldbachCircleToolkit/RamareParityIdentityKit.lean)、[`B05-pan-double-moebius-region-Q`](../../route_barriers_2026.json) |
| **Ch. 25**: Almost-Prime Sieve (§25.6) | 加权几乎素数筛与**陈氏定理 $p + P_2$** 的现代精炼证明（含转换原则） | [`chen-1973-large-even-integer`](./chen-1973-large-even-integer.md)、[`halberstam-richert-1974-sieve-methods`](./halberstam-richert-1974-sieve-methods.md) |

## 4. 核心证明思路与形式化切入点

1. **奇偶性屏障的本质（Ch. 16 Selberg 反例）**：定义两个非负算术序列 $a^+(n) = 1 + \lambda(n)$ 与 $a^-(n) = 1 - \lambda(n)$，其中 $\lambda(n) = (-1)^{\Omega(n)}$ 为 Liouville 函数。对任意固定无平方因子模 $d$，由素数定理的等价形式 $\sum_{m \le X/d} \lambda(m) = o(X/d)$，有
   $$A^\pm(X; d) = \sum_{\substack{n \le X \\ d \mid n}} (1 \pm \lambda(n)) = \frac{X}{d} \pm \lambda(d)\sum_{m \le X/d} \lambda(m) = \frac{X}{d} + o\!\left(\frac{X}{d}\right).$$
   两序列对**一切模 $d$ 的整除密度完全相同**，但 $a^+(n)$ 在全体素数上恒为 $0$（集中于偶素因子数含半素数 $p_1 p_2$），而 $a^-(n)$ 在全体素数上恒为 $2$、在半素数上恒为 $0$！因此任何只读取同余整除密度 $A(X; d) = \frac{g(d)}{d}X + r_d$ 的纯筛法绝无可能将素数与半素数区分开来（线性筛在分布水平 $\theta = 1$ 处上下界之比恒锁定 $2$ 倍误差，恰为 `B01`/`B02` 的定量死墙）。
2. **良因子化与本仓形式化**：Ch. 12 的 Rosser–Iwaniec 良因子化余项是突破 $\theta = 1/2$（如 BFI 1986）的组合基石，本仓 [`DWellFactorizationKit`](../../../lean/GoldbachCircleToolkit/DWellFactorizationKit.lean) 已将核心的二桶/三桶贪心良因子化引理纯 Mathlib 形式化。

## 5. 已知勘误、边界局限与排雷警示

- **严禁误把 Ch. 18 渐近破奇偶平移至二元哥猜**：Friedlander–Iwaniec 渐近筛之所以能证明 $x^2 + y^4$ 或 $x^3 + 2y^3$ 含无穷多素数，全靠输入序列存在独立的双线性 Type-II 估计；而在固定大偶数 $N$ 的二元哥猜中，双线性自由度被单点方程锁死，强行套用会立即撞上 [`B05-pan-double-moebius-region-Q`](../../route_barriers_2026.json) 与 `B07-third-variable-double-type2`。
- **非有效算术阈值**：虽然线性筛函数 $F(s), f(s)$ 与组合拆分显式，但 Ch. 12/25 与 Bombieri–Vinogradov 结合得到的存在性阈值非有效。
- **版权与非营利红线**：AMS Colloquium Publications Vol. 57 属版权专著；本仓仅收录独立撰写的章节导航、数值验证记录与官方书目指针，严禁托管扫描 PDF。

## 纸笔核查记录

- **核查日期 / 审校者**：`2026-12-04` · Wave 3A 纸笔与数值核查（`Zbl 1226.11099` / `ISBN 978-0-8218-4970-5` + 目录逐章核实 + Python 独立实测 Ch. 16 Selberg 奇偶反例 $1 \pm \lambda(n)$）
- **8 项必检结论**：
  - `quantifiers_uniformity`: `PASS` — 筛维数 $\kappa$、筛水平 $D$ 与余项水平定义清晰统一；
  - `log_and_boundary_terms`: `PASS` — Buchstab 积分方程与边界初值严谨无误；
  - `sign_and_parity`: `PASS` — Ch. 16 奇偶原理反例逻辑严密，为本仓排雷体系的基石；
  - `effectiveness_clarity`: `CAVEAT` — 算术应用经 Bombieri–Vinogradov 含非有效阈值；
  - `circularity_hidden_assumptions`: `PASS` — 无条件筛法理论，无隐含假设；
  - `scaling_edge_cases`: `PASS` — 清晰界定 $\theta = 1$ 奇偶极限与 Type-II 破奇偶边界；
  - `citation_and_errata`: `CAVEAT` — 核对确认精确章号（Ch. 11 $\beta$-筛、Ch. 12 线性筛、Ch. 16 奇偶原理、Ch. 17–19 渐近筛、Ch. 25 几乎素数筛与 §25.6 陈氏定理），避开次级书目检索中的误标；
  - `empirical_or_formal_check`: `PASS` — Python (`verify_batch_3a.py`) 在 $1 \le n \le 50{,}000$ 上对 Ch. 16 Selberg 奇偶反例 $1 \pm \lambda(n)$ 独立实测结果：
    - 区间内共有 $5{,}133$ 个素数与 $12{,}110$ 个半素数（$\Omega(n) = 2$）：
      - 素数权重和：$\sum_p (1+\lambda(p)) = 0$，$\sum_p (1-\lambda(p)) = 10{,}266$（$= 2 \times 5{,}133$）；
      - 半素数权重和：$\sum_{p_1 p_2} (1+\lambda(n)) = 24{,}220$（$= 2 \times 12{,}110$），$\sum_{p_1 p_2} (1-\lambda(n)) = 0$；
    - 跨全部 $61$ 个无平方因子模 $d \le 100$ 的同余密度 $A^\pm(X; d)/(X/d)$ 对比：
      - $d = 1$：$A^+ = 49{,}912$（$0.99824\,X$）vs $A^- = 50{,}088$（$1.00176\,X$），相对差 $0.00352$；
      - $d = 2$：$A^+ = 25{,}146$（$1.00584\,X/2$）vs $A^- = 24{,}854$（$0.99416\,X/2$），相对差 $0.01168$；
      - $d = 3$：相对差 $0.01560$；$d = 6$：相对差 $0.00648$；$d = 30$：相对差 $0.04080$；$d = 77$：相对差 $0.05236$；$d = 97$：相对差 $0.06596$；
      - 全部 $61$ 个无平方因子模 $d \le 100$ 的最大相对密度差仅 $0.08176$（取于 $d = 73$），直观验证了同余密度趋同而奇偶支撑完全互斥的奇偶性壁垒。

## 7. L3 正文与源码获取指引

- 官方出版商页面（AMS Bookstore）：`https://bookstore.ams.org/coll-57`
- 官方书目索引（zbMATH）：`https://zbmath.org/1226.11099`（`ISBN: 978-0-8218-4970-5`）
- 版权提示：请通过机构图书馆或官方正版途径查阅原文，本仓严格遵守非营利学术合规红线，不提供任何第三方扫描镜像。
