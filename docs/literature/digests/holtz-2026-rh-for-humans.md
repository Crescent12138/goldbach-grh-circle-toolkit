# The Riemann Hypothesis for humans (`holtz-2026-rh-for-humans`)

## 1. 元信息与适用定位

- **规范 ID**：`holtz-2026-rh-for-humans`
- **轨道 / 类型**：`frontier` / `preprint`（**未经同行评审的 2026-12-02 短篇导读预印本，周更追踪**）
- **作者与出处**：Olga Holtz（UC Berkeley），[`arXiv:2612.03144v1`](https://arxiv.org/abs/2612.03144)（2026-12-02，6 页）
- **核查裁决**：`VERIFIED_WITH_CAVEATS`（极精炼的 6 页人类可读顶层蕴含推导；作者明示迭代 theta 提升的核心算术不等式未在本文证毕，须依托 [`sernau-alpoge-2026-grh-lean`](./sernau-alpoge-2026-grh-lean.md)）
- **核心假设**：其他条件输入（`conditional-other`——本文证明「由特定素数单侧平均不等式推出 RH」，算术不等式本身由 `lsernau/grh-lean` 形式化证毕）
- **关联本仓障碍与模块**：[`B09-grh-pointwise-single-log-gap`](../../route_barriers_2026.json)、[`B11-beyond-grh-zero-conjectures`](../../route_barriers_2026.json) · [`GRH_EXPLICIT_BOUNDS.md`](../../GRH_EXPLICIT_BOUNDS.md)、[`PlancherelMellinPrimeKit.lean`](../../../lean/GoldbachCircleToolkit/PlancherelMellinPrimeKit.lean)、[`DirichletLRightHalfPlaneKit.lean`](../../../lean/GoldbachCircleToolkit/DirichletLRightHalfPlaneKit.lean)

## 2. 核心问题与一页导读

继 Alpöge–Claude 的 175,187 文件 Lean 证明、Sernau 的精简仓库 `lsernau/grh-lean` 以及 Rubinstein 的 265 页/45 页导读之后，Olga Holtz 在 6 页短文 `arXiv:2612.03144` 中提炼出**人类数学家一眼可读懂的 RH 顶层证明骨架**。

文章清晰展示了证明如何把一个假想的偏离临界线零点 $\rho$（$\operatorname{Re}(\rho) > 1/2$）转化为矛盾：
1. 考察一类带权惰性素数和在**四次幂 $j^4$** 处的单侧采样平均；
2. 利用四次幂采样在 Mellin 侧引入的因子 $\zeta(4s)$ 在半平面 $\operatorname{Re}(s) > 1/2$ 上绝对收敛且严格非零（因 $\operatorname{Re}(4s) > 2$），从而**不会抵消**假想零点 $\rho$ 在 $\operatorname{Re}(s) > 1/2$ 处产生的 Mellin 变换极点；
3. 借助**二次大筛法（quadratic large sieve）**构造恰当的扭转以保留该假想零点；
4. 将剩余的深层算术上界归结为**迭代 theta 提升（iterated theta lifts）**框架下的一个显式不等式。

## 3. 可复用定理与引理清单

- **顶层蕴含链（本文 6 页内自洽呈现）**：若给定的一类四次幂采样惰性素数加权单侧平均满足对应的迭代 theta 提升算术界，则不存在 $\operatorname{Re}(\rho) > 1/2$ 的 $\zeta(s)$ 零点（即推出 RH）。
- **四次幂采样保极点原理**：由 Mellin 反演公式，离散四次幂采样 $\sum_{j=1}^\infty f(j^4) = \frac{1}{2\pi i}\int_{(c)} \widehat{f}(s)\zeta(4s)\,ds$ 中的 $\zeta(4s)$ 仅在 $s = 1/4 < 1/2$ 处有极点，且在 $\operatorname{Re}(s) > 1/2$ 上一致有正下界 $|\zeta(4s)| \ge \zeta(4)/\zeta(2) = \pi^2/15 > 0.6579$，因此任何位于 $\operatorname{Re}(s) > 1/2$ 的 $\widehat{f}(s)$ 极点均完整保留。
- **未在本文证毕的核心输入**：迭代 theta 提升算术不等式本身（作者在文首明确声明 *"The argument below proves the implication from a specific inequality for primes to RH. The highly technical arithmetic problem to establish that inequality is not addressed here."*）。

## 4. 核心证明思路与形式化切入点

- **与本仓的衔接**：四次幂采样 Mellin 反演与竖直围道极点分析与本仓 [`PlancherelMellinPrimeKit.lean`](../../../lean/GoldbachCircleToolkit/PlancherelMellinPrimeKit.lean) 的复 Mellin 变换框架风格一致，可作为研究者快速理解 2026 RH 突破核心机理的首选 6 页入口。
- **切勿混淆范围**：本文仅作人类可读的 RH 蕴含推导；若要在 Lean 中真正无条件使用 RH 或 GRH，必须直接接入 [`sernau-alpoge-2026-grh-lean`](./sernau-alpoge-2026-grh-lean.md)（上游 `New.Main`）。

## 5. 已知勘误、边界局限与排雷警示

- **明确的条件边界**：6 页短文并未独立证明迭代 theta 提升所需的全部算术估计，故本库将其 `hypotheses` 诚实标为 `conditional-other`，避免下游 Agent 误以为「6 页纸就独立证完了 RH」。
- **仅针对黎曼 $\zeta$ 函数**：文章聚焦 RH，未展开一般模 $N$ 的 Dirichlet $L$-函数（GRH）版本；同时属 2026-12-02 新发未审预印本，须按周监控后续修订。

## 纸笔核查记录

- **核查日期 / 审校者**：`2026-12-04` · Wave 2 Batch B 核查（`arXiv:2612.03144v1` 元数据核对 + 独立 Python `verify_batch_b.py` 数值验证 $\zeta(4s)$ 一致下界）
- **Python 独立数值验证实测输出（`verify_batch_b.py` §5）**：
  - 对任意 $\operatorname{Re}(s) = \sigma > 1/2$，因 $\operatorname{Re}(4s) = 4\sigma > 2$，由 Euler 乘积有严格一致下界
    $$|\zeta(4s)| = \left|\prod_p (1 - p^{-4s})^{-1}\right| \ge \prod_p (1 + p^{-4\sigma})^{-1} = \frac{\zeta(8\sigma)}{\zeta(4\sigma)} > \frac{\zeta(4)}{\zeta(2)} = \frac{\pi^2}{15} \approx 0.65797363 > 0;$$
  - 数值截断抽验（前 $5{,}000$ 项 Dirichlet 级数）实测：
    - $\sigma = 0.501$：$|\zeta(4\sigma)| = 1.641007$，$|\zeta(4(\sigma + 14.1347i))| = 1.005285 \ge 0.657974$；
    - $\sigma = 0.600$：$|\zeta(4\sigma)| = 1.383338$，$|\zeta(4(\sigma + 14.1347i))| = 1.018637 \ge 0.657974$；
    - $\sigma = 0.750$：$|\zeta(4\sigma)| = 1.202057$，$|\zeta(4(\sigma + 14.1347i))| = 1.018920 \ge 0.657974$；
    - $\sigma = 1.000$：$|\zeta(4\sigma)| = 1.082323$，$|\zeta(4(\sigma + 14.1347i))| = 1.010370 \ge 0.657974$；
  - 由此从第一性原理确认：四次幂采样 $j^4$ 绝不会在 $\operatorname{Re}(s) > 1/2$ 处引入零点去抵消假想偏离临界线零点的 Mellin 极点。
- **8 项必检结论**：
  - `quantifiers_uniformity`: `PASS` — 针对固定假想零点 $\rho$（$\operatorname{Re}(\rho) > 1/2$）的蕴含链逻辑量化清晰；
  - `log_and_boundary_terms`: `CAVEAT` — 6 页极度压缩，核心算术估计留待 Lean 归档；
  - `sign_and_parity`: `N/A` — 复分析 Mellin/大筛法蕴含推导；
  - `effectiveness_clarity`: `PASS` — 定性反证推导，无未经核验的显式常数宣称；
  - `circularity_hidden_assumptions`: `CAVEAT` — 迭代 theta 提升算术不等式作为外部输入未在本文内证毕（文中已坦诚明示）；
  - `scaling_edge_cases`: `PASS` — 四次幂采样使 $\operatorname{Re}(4s) > 2$ 远离极点 $s = 1/4$ 与临界带；
  - `citation_and_errata`: `CAVEAT` — 2026-12-02 首版未审预印本；
  - `empirical_or_formal_check`: `PASS` — Python 实测验证了 $|\zeta(4s)| \ge \pi^2/15 \approx 0.657974 > 0$ 的一致非零下界。

## 7. L3 正文与源码获取指引

```bash
python scripts/lit_fetch.py --id holtz-2026-rh-for-humans --source-kind latex_src --out .cache/literature --download
```
- 官方源码 / PDF：`https://arxiv.org/e-print/2612.03144` · `https://arxiv.org/pdf/2612.03144.pdf`
