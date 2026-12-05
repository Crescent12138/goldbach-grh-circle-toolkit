# Small gaps between primes (`maynard-2015-small-gaps-primes`)

## 1. 元信息与适用定位

- **规范 ID**：`maynard-2015-small-gaps-primes`
- **轨道 / 类型**：`classic` / `journal_paper`
- **作者与出处**：James Maynard，*Annals of Mathematics* 181 (2015), no. 1, 383–413（`DOI: 10.4007/annals.2015.181.1.7` · [`arXiv:1311.4600`](https://arxiv.org/abs/1311.4600) · `Zbl 1306.11073`）
- **核查裁决**：`VERIFIED_WITH_CAVEATS`（多维 Selberg 筛突破 GPY 一维天花板的里程碑论文，我们已用精确有理数单纯形积分独立复算验证 $M_5 > 2$；但面向二元哥猜须警惕 `B03` 非负性失效、精确因子 $2$ 判据 $M_k > 2m/\theta$ 及 BV 非有效阈值）
- **核心假设**：无条件（`unconditional`，仅用 Bombieri–Vinogradov $\theta = 1/2$）及 Elliott–Halberstam 条件分支（`elliott-halberstam`，$\theta = 1$），常数**非有效**（`constants_effective: false`，间距常数 $600/12$ 显式但起始位置 $N_0$ 非有效）
- **关联本仓障碍与模块**：[`B03-gpy-symmetric-truncation`](../../route_barriers_2026.json)、[`B01-rough-pigeonhole`](../../route_barriers_2026.json) · [`FiniteSelbergKernelKit`](../../../lean/GoldbachCircleToolkit/FiniteSelbergKernelKit.lean)、[`SelbergSieveWheelKit`](../../../lean/GoldbachCircleToolkit/SelbergSieveWheelKit.lean)、[`ChebyshevPositiveApproximationKit`](../../../lean/GoldbachCircleToolkit/ChebyshevPositiveApproximationKit.lean)

## 2. 核心问题与一页导读

在 Goldston–Pintz–Yıldırım (GPY, 2009) 的一维 Selberg 筛法中，权重仅依赖于乘积 $\prod_{i=1}^k (n + h_i)$ 的单个约数 $d$，对应的变分泛函存在不可逾越的常数天花板 $\sup M_k^{\text{GPY}} = 4$，导致在 Bombieri–Vinogradov 分布水平 $\theta = 1/2$ 下功亏一篑（必须像张益唐 2013 那样先艰难突破 $\theta > 1/2$ 才能获得有界素数间隙）。Maynard (2015)（以及同时独立发现此结构的 Terence Tao）引入了**多维 Selberg 筛权重** $\lambda_{d_1,\dots,d_k}$，为元组中每个线性型 $n + h_i$ 独立分配约数变量 $d_i$。这一精妙改动使优化泛函 $M_k$ 随 $k$ 对数发散（$M_k > \log k - 2\log\log k - 2$），从而**仅凭任意 $\theta > 0$**（无条件用 Bombieri–Vinogradov $\theta = 1/2$ 即可）一次性证得 $\liminf (p_{n+1} - p_n) \le 600$ 与任意 $m$ 元有界素数簇 $\liminf (p_{n+m} - p_n) \ll m^3 e^{4m}$。

## 3. 可复用定理与引理清单

- **核心变分判据（Proposition 4.2）**：设 $\mathcal{H} = \{h_1,\dots,h_k\}$ 为可容许 $k$-元组，素数具有分布水平 $\theta > 0$。令 $M_k = \sup_F \frac{\sum_{i=1}^k J_k^{(i)}(F)}{I_k(F)}$，其中 $F$ 跑遍 $k$-单纯形 $\Delta_k = \{t_i \ge 0,\; \sum_{i=1}^k t_i \le 1\}$ 上的光滑非零函数，
  $$I_k(F) = \int_{\Delta_k} F(t_1,\dots,t_k)^2\,dt, \qquad J_k^{(i)}(F) = \int_{\Delta_{k-1}} \left(\int_0^{1-\sum_{j\neq i} t_j} F(t_1,\dots,t_k)\,dt_i\right)^2 dt'.$$
  若满足精确阈值条件
  $$\frac{\theta}{2}\,M_k > m \quad\Longleftrightarrow\quad M_k > \frac{2m}{\theta},$$
  则存在无穷多个正整数 $n$ 使得 $\{n+h_1,\dots,n+h_k\}$ 中至少包含 $m+1$ 个素数。
- **泛函 $M_k$ 显式与渐近下界（Proposition 4.3）**：
  - 小 $k$ 显式界：$M_5 > 2$、$M_{105} > 4$；
  - 大 $k$ 渐近界：对充分大 $k$，$M_k > \log k - 2\log\log k - 2$（彻底打破 GPY 的一维上限 $4$）。
- **主定理推论（Theorem 1.1–1.3）**：
  - 无条件（Bombieri–Vinogradov $\theta = 1/2$）：取 $k=105$（$M_{105} > 4 = 2\cdot 1/(1/2)$）配合 Engelsma 直径 $600$ 的可容许 $105$-元组，得 $\liminf_{n\to\infty}(p_{n+1} - p_n) \le 600$；对任意 $m \ge 1$，$\liminf_{n\to\infty}(p_{n+m} - p_n) \ll m^3 e^{4m}$；
  - 假定 Elliott–Halberstam 猜想（$\theta = 1$）：取 $k=5$（$M_5 > 2 = 2\cdot 1/1$，最小可容许直径 $H(5)=12$）得 $\liminf (p_{n+1} - p_n) \le 12$；取 $k=105$（$M_{105} > 4 = 2\cdot 2/1$）得 $\liminf (p_{n+2} - p_n) \le 600$。

## 4. 核心证明思路与形式化切入点

1. **多维 Selberg 对角化与正性权重**：令加权和为
   $$S = \sum_{N \le n < 2N} \left(\sum_{i=1}^k \mathbf{1}_{\mathbb{P}}(n+h_i) - m\right)\left(\sum_{d_i \mid n+h_i} \lambda_{d_1,\dots,d_k}\right)^2,$$
   通过多维 Möbius 变量替换 $y_{r_1,\dots,r_k} = \mu(r_1\cdots r_k)\cdots$ 对角化二次型（结构类比本仓 [`FiniteSelbergKernelKit`](../../../lean/GoldbachCircleToolkit/FiniteSelbergKernelKit.lean) 的有限正交核优化 `minimum_energy` / `optimal_kernel`），把离散筛和精确转化为单纯形积分比 $\frac{\theta}{2} M_k - m$。
2. **因子 $\theta/2$ 的由来**：由于平方展开后同余模长为 $\operatorname{lcm}(d_1\cdots d_k,\, e_1\cdots e_k) \le R^2$，为落入分布水平 $x^{\theta-\varepsilon}$ 必须取支撑上界 $R = x^{\theta/2-\varepsilon}$，因此每个素数项相对主项带来因子 $\frac{\log R}{\log N} = \frac{\theta}{2}$。
3. **本仓复用接口**：[`FiniteSelbergKernelKit`](../../../lean/GoldbachCircleToolkit/FiniteSelbergKernelKit.lean) 与 [`SelbergSieveWheelKit`](../../../lean/GoldbachCircleToolkit/SelbergSieveWheelKit.lean)（`selberg_lambda_abs_sum_identity`, `wheelAdmissible`）已为 W-trick 轮筛选与 Selberg 二次型优化搭建起纯 Mathlib 骨架。

## 5. 已知勘误、边界局限与排雷警示

- **核心哥德巴赫排雷警示（[`B03-gpy-symmetric-truncation`](../../route_barriers_2026.json)）**：
  - Maynard 与 GPY 之所以能在不打破孪生素数奇偶障碍的前提下检测「$k$-元组中至少 $2$ 个素数」，全靠两项前提：（1）目标是在滑动区间 $N \le n < 2N$ 上存在某个 $n$，而非固定单点 $N$；（2）外层权重 $(\sum \lambda)^2 \ge 0$ 严格非负！
  - 一旦尝试将其用于**固定单点偶数 $N$ 的二元哥猜 $G(N)$**，展开 $\Lambda = \Lambda_R + \rho$ 得到的反射余项 $\sum_{n < N} \rho(n)\rho(N-n)$ **绝不是平方和**（符号任意振荡），正性论证彻底崩塌（见 `B03-gpy-symmetric-truncation`）。因此 Maynard 筛法无法直接导出单个大偶数的二元哥猜。
- **谨防 $\theta/2$ 因子遗漏错误**：在笔记和形式化规约中切勿把无条件 $\theta = 1/2$ 的阈值误写为 $M_k > 2$！精确判据为 $M_k > 2m/\theta$：无条件 $m=1$（$\theta = 1/2$）须证 **$M_k > 4$**（$k=105$），而 **$M_k > 2$** 对应 Elliott–Halberstam $\theta = 1, m = 1$（$k=5$）。
- **非有效起点与后续纪录**：间距数值 $600$、$12$ 完全显式，但底层调用 Bombieri–Vinogradov 致使保证素数对出现的起始点 $N_0$ 非有效；后续 Polymath8b 合作项目已将无条件上界进一步优化至 $246$（广义 EH 下优化至 $6$）。

## 纸笔核查记录

- **核查日期 / 审校者**：`2026-12-04` · Wave 3A 纸笔与数值核查（DOI `10.4007/annals.2015.181.1.7` / `arXiv:1311.4600` / `Zbl 1306.11073` + Python 精确有理数 Dirichlet 单纯形积分复算）
- **8 项必检结论**：
  - `quantifiers_uniformity`: `PASS` — 可容许元组、W-trick 模长与支撑截断 $R = x^{\theta/2-\varepsilon}$ 全部严谨匹配；
  - `log_and_boundary_terms`: `PASS` — 积分变量缩放 $(\log R)^{-k}$ 与素数项 $(\log N)^{-1}(\log R)^{-(k-1)}$ 之比精确给出 $\theta/2$；
  - `sign_and_parity`: `CAVEAT` — 对滑动窗口 $k$-元组通过平方权重合法绕开单个 $2$-元组的奇偶壁垒，但严禁误移至固定单点二元哥猜（`B03`）；
  - `effectiveness_clarity`: `CAVEAT` — 间隙上界 $600$/$12$ 显式，但底层 BV 导致阈值 $N_0$ 非有效；
  - `circularity_hidden_assumptions`: `PASS` — 无条件与 EH 条件结果严格分离；
  - `scaling_edge_cases`: `PASS` — 已核实精确判据 $M_k > 2m/\theta$ 及 $k \to \infty$ 渐近发散律；
  - `citation_and_errata`: `PASS` — *Annals of Mathematics* 181 正式版无重大勘误，后续常数由 Polymath8b 更新；
  - `empirical_or_formal_check`: `PASS` — Python (`verify_batch_3a.py`) 两项独立核心复算全部通过：
    1. **精确有理数 $\mathbb{Q}$ 下的 $5$-单纯形 $\Delta_5$ 变分瑞利商验证**：以 $6$ 维对称多项式基 $\{(1-P_1)^a P_2^b : a + 2b \le 3\}$（$P_1 = \sum t_i$, $P_2 = \sum t_i^2$）用精确 Dirichlet 积分 $\int_{\Delta_k}\prod t_i^{e_i}\,dt = \frac{\prod e_i!}{(k+\sum e_i)!}$ 组装广义特征值矩阵，独立证得：
       - 多维 Maynard 基：**$M_5(F) \ge 2.00274719 > 2$**（精确分数验证 `J_exact > 2 * I_exact: True`！直接复现 EH 下 $H_1 \le 12$ 的核心不等式）；
       - 限制到一维 GPY 子空间（仅含 $P_1$，次数 $\le 3$）：**$M_5^{(1D)} = 1.96528796 < 2$**（无法突破 $2$！）；
    2. **渐近下界 $g(k) = \log k - 2\log\log k - 2$ vs GPY 单幂上界 $\frac{2k(2r+1)}{(r+1)(k+2r+1)} < 4$**：
       - $g(k)$ 首次大于 $2$ 于 $k = 3{,}681$（$g = 2.000005$），首次大于 $4$ 于 $k = 46{,}620$（$g = 4.000013$）；
       - 对比 GPY 最佳 $(1 - \sum t_i)^r$：$k=105 \mapsto 3.318966$，$k=5{,}000 \mapsto 3.889218$，$k=500{,}000 \mapsto 3.988710$，$k=5{,}000{,}000 \mapsto 3.996425$（恒严格 $< 4$），而 $g(5{,}000{,}000) = +7.9530$，直观展现多维权重如何击穿一维天花板 $4$。

## 7. L3 正文与源码获取指引

- 拉取原生 arXiv LaTeX 源码（推荐，零 OCR 误差）：
  ```bash
  python scripts/lit_fetch.py --id maynard-2015-small-gaps-primes --source-kind latex_src --out .cache/literature --download
  ```
- 官方出版商页面：`https://doi.org/10.4007/annals.2015.181.1.7` · arXiv 页面：`https://arxiv.org/abs/1311.4600` · zbMATH：`https://zbmath.org/1306.11073`。
