# New large value estimates for Dirichlet polynomials (`guth-maynard-2024-large-values`)

## 1. 元信息与适用定位

- **规范 ID**：`guth-maynard-2024-large-values`
- **轨道 / 类型**：`frontier` / `preprint`
- **作者与出处**：Larry Guth & James Maynard，[`arXiv:2405.20552v2`](https://arxiv.org/abs/2405.20552)（v1: 2024-05-31，v2: 2026-04-07，48 页）
- **核查裁决**：`VERIFIED_WITH_CAVEATS`（预印本未终审，含 $T^{o(1)}$ 非显式因子，且严格改进区间为 $7/10 < \sigma < 23/30$）
- **核心假设**：无条件（`unconditional`）
- **关联本仓模块**：[`LargeValuesRankinSieveKit`](../../../lean/GoldbachCircleToolkit/LargeValuesRankinSieveKit.lean)、[`DirichletLRightHalfPlaneKit`](../../../lean/GoldbachCircleToolkit/DirichletLRightHalfPlaneKit.lean)

## 2. 核心问题与一页导读

对长度为 $N$、系数 $|b_n| \le 1$ 的 Dirichlet 多项式 $D(s) = \sum_{n \sim N} b_n n^{-s}$，经典 Halász–Montgomery 大值法与 Huxley 反射在临界阈值 $V \approx N^{3/4}$ 处自 Ingham (1940) 以来停滞超过 80 年，导致 $\zeta(s)$ 的零点密度估计被锁死在 $N(\sigma, T) \le T^{\frac{12}{5}(1-\sigma)+o(1)}$。Guth 与 Maynard 通过融合调和分析能量增量、矩阵算子范数（$S_6$ 迹与能量拆分）与高次矩组合论证，首次在 $V \approx N^{3/4}$ 处取得实质突破，将零点密度指数推进至 $30/13 \approx 2.3077 < 12/5 = 2.4$，进而无条件缩小了短区间素数定理的指数门槛（从 $7/12$ 降至 $17/30$），对无条件短区间哥德巴赫与 Linnik 移位问题具有长期基础价值。

## 3. 可复用定理与引理清单

- **Theorem 1.1（Dirichlet 多项式大值新界）**：对 $1$-分离频率集合 $\mathcal{W} \subset [0, T]$ 中满足 $|\sum_{n \sim N} b_n n^{it}| \ge V$（$|b_n| \le 1$）的点集大小给出在 $V \approx N^{3/4}$ 处严格优于经典 Halász–Montgomery 与 Huxley 的新上界。
- **Theorem 1.2（新无条件零点密度估计）**：对 $1/2 \le \sigma \le 1$ 与大 $T$，
  $$N(\sigma, T) \le T^{\frac{30(1-\sigma)}{13} + o(1)}.$$
  - 在临界点 $\sigma = 3/4$ 处：指数由经典的 $3/5 = 0.60000$ 降至 **$15/26 \approx 0.57692$**；
  - 严格优于 Ingham–Huxley 经典包络 $\min\left(\frac{3(1-\sigma)}{2-\sigma}, \frac{3(1-\sigma)}{3\sigma-1}\right)$ 的精确窗口为 **$\frac{7}{10} < \sigma < \frac{23}{30}$**。
- **Corollary（短区间素数分布改进）**：无条件改进短区间 $[x, x + x^\theta]$ 中素数渐近公式的允许指数至 $\theta > 17/30$（经典 Huxley 为 $7/12 = 17.5/30$）。

## 4. 核心证明思路与形式化切入点

1. **Gram 矩阵与高阶迹分解**：将 Halász 对偶（参见本仓 `LargeValuesRankinSieveKit` 中的 `halasz_montgomery_duality_sq`）提升为对有限维核矩阵 $M$ 的六阶迹 $\operatorname{Tr}((M^*M)^3)$ 估计，避免直接对单次交叉项暴力取绝对值。
2. **奇异值与能量结构二分**：把频率集 $t_r - t_s$ 的加性能量与乘性相位解耦，对“无结构”情形取幂次节省，对“高加性能量”情形回退到离散傅里叶/小间隔集估计。
3. **本仓落地路径**：本仓已具备 `LargeValuesRankinSieveKit` 与在审 PR `#210` 的零点密度地基；面向无条件短区间哥猜/Linnik 问题时，应优先抽离本论文中纯有限维矩阵迹不等式与频率加性能量归约模块（L1 通用纯 Mathlib）。

## 5. 已知勘误、边界局限与排雷警示

- **非显式常数**：当前为 $T^{o(1)}$ 渐近界，尚未直接给出可用于 `10^19` 级显式数值拼接的显式常数；若需显式常数须追踪后续显式化工作。
- **区间边界**：仅在 $\sigma \in (7/10, 23/30)$ 严格优于经典界，切勿在 $\sigma \ge 23/30$ 处用 $30(1-\sigma)/13$ 替代更紧的 Huxley 界 $\frac{3(1-\sigma)}{3\sigma-1}$。

## 纸笔核查记录

- **核查日期 / 审校者**：`2026-12-04` · Phase 1 试点核查（arXiv API `2405.20552v2` 核实 + 解析交叉点纸笔推导 + Python 数值复验）
- **8 项必检结论**：
  - `quantifiers_uniformity`: `PASS` — $1$-分离频率条件与 $T^{o(1)}$ 依赖清晰；
  - `log_and_boundary_terms`: `PASS` — 对数因子吸收进 $T^{o(1)}$；
  - `sign_and_parity`: `PASS` — 复数矩阵迹 $\operatorname{Tr}((M^*M)^3) \ge 0$ 严格正定；
  - `effectiveness_clarity`: `CAVEAT` — 含非显式 $o(1)$ 指数项，不适用于有限范围显式常数拼接；
  - `circularity_hidden_assumptions`: `PASS` — 纯无条件；
  - `scaling_edge_cases`: `PASS` — $\sigma \to 1$ 时指数趋于 $0$，与预期一致；
  - `citation_and_errata`: `CAVEAT` — 保持 `watch_for_updates: true` 追踪 v2（2026-04-07）之后的正式发表定稿；
  - `empirical_or_formal_check`: `PASS` — 纸笔求解并经 Python 实测交叉区间：
    - $30(1-\sigma)/13 < 3(1-\sigma)/(2-\sigma) \iff \sigma > 7/10 = 0.70$；
    - $30(1-\sigma)/13 < 3(1-\sigma)/(3\sigma-1) \iff \sigma < 23/30 \approx 0.76667$；
    - 实测值：$\sigma=0.72$ 时 `0.64615 < 0.65625`；$\sigma=0.75$ 时 `0.57692 < 0.60000`；$\sigma=0.77$ 时 Huxley `0.52672 < 0.53077` 占优。

## 7. L3 正文与源码获取指引

```bash
python scripts/lit_fetch.py --id guth-maynard-2024-large-values --source-kind latex_src --out .cache/literature --download
```
- 原生源码：`https://arxiv.org/e-print/2405.20552`（v2, 2026-04-07）。
