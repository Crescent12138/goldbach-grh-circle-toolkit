# Integers represented as a sum of primes and powers of two (`heath-brown-puchta-2002-powers-of-two`)

## 1. 元信息与适用定位

- **规范 ID**：`heath-brown-puchta-2002-powers-of-two`
- **轨道 / 类型**：`classic` / `journal_paper`
- **作者与出处**：D. R. Heath-Brown、J.-C. Puchta，*Asian Journal of Mathematics* 6 (2002), no. 3, 535–565（DOI [`10.4310/ajm.2002.v6.n3.a7`](https://doi.org/10.4310/ajm.2002.v6.n3.a7)，Zbl `1097.11050`，[`arXiv:math/0201299v2`](https://arxiv.org/abs/math/0201299)，32 页）
- **核查裁决**：`VERIFIED_SOUND`（现代 Linnik–Goldbach 路线奠基经典，二幂指数和大值测度方法严谨无误且经 DFT 独立复算验证；须注意阈值 $N_0$ 非有效，且幂次个数纪录后续已被 Pintz–Ruzsa 与 [`li-liu-2026-linnik-six-powers`](./li-liu-2026-linnik-six-powers.md) 刷新）
- **核心假设**：无条件（`unconditional`，得 $K = 13$）与广义黎曼猜想（`grh`，得 $K = 7$）
- **关联本仓障碍与模块**：[`B09-grh-pointwise-single-log-gap`](../../route_barriers_2026.json) · [`SelbergSieveWheelKit`](../../../lean/GoldbachCircleToolkit/SelbergSieveWheelKit.lean)、[`LinnikZeroDiagMajorantKit`](../../../lean/GoldbachCircleToolkit/LinnikZeroDiagMajorantKit.lean)、[`LinnikMechanism2Mod3Kit`](../../../lean/GoldbachCircleToolkit/LinnikMechanism2Mod3Kit.lean)、[`LINNIK_GRH_ROADMAP`](../../LINNIK_GRH_ROADMAP.md)

## 2. 核心问题与一页导读

Linnik（1951/1953）证明每个充分大的偶数均可表示为两个素数与有界个 $2$ 的幂之和，早期显式化工作（Gallagher、Liu–Liu–Wang、Wang 等）高度依赖关于 Dirichlet $L$-函数显式零点自由区的繁重数值计算，所得 $2$ 的幂个数停留在数千至数百量级。

Heath-Brown 与 Puchta 在本文中彻底革新了分析机制：**完全绕开显式零点自由区数值计算**，引入针对二进制指数和
$$G(\alpha) = \sum_{1 \le v \le L} e(2^v \alpha)$$
的大值水平集测度上界技术 $\mu(\{\alpha \in [0, 1] : |G(\alpha)| \ge \lambda L\})$，在圆法次弧上利用测度指数衰减压制 $|G(\alpha)|^K$ 的贡献，将所需 $2$ 的幂个数一举骤降至**无条件精确 13 个、GRH 下精确 7 个**。该测度框架直接孕育了 Pintz–Ruzsa、[`li-liu-2026-linnik-six-powers`](./li-liu-2026-linnik-six-powers.md) 及本仓 [`LINNIK_GRH_ROADMAP.md`](../../LINNIK_GRH_ROADMAP.md) 中的整个次弧优控与模 3 机制体系。

## 3. 可复用定理与引理清单

- **Theorem 1（无条件 $K = 13$）**：每个充分大的偶数均可表示为两个素数与**精确 13 个** $2$ 的幂之和。
- **Theorem 2（GRH 下 $K = 7$）**：在 GRH 假定下，每个充分大的偶数均可表示为两个素数与**精确 7 个** $2$ 的幂之和（结合 [`sernau-alpoge-2026-grh-lean`](./sernau-alpoge-2026-grh-lean.md) 在 Lean 4 中证毕 GRH 的最新进展，此类 GRH 条件定理在形式化体系下已可直接衔接无条件 GRH 底座）。
- **核心分析组件（二幂指数和大值水平集测度界）**：通过构造非负三角多项式/递推特征函数控制 $\mu(\{\alpha : |G(\alpha)| \ge \lambda L\})$，并利用二幂序列模奇数的循环结构与四阶/高阶对角计数（$\int_0^1 |G(\alpha)|^4 d\alpha = 2L^2 - L$）在圆法中平衡主弧奇异级数与次弧误差。

## 4. 核心证明思路与形式化切入点

1. **大值水平集测度切分**：将 $[0, 1]$ 按 $|G(\alpha)|/L$ 的幅度分层；对大值层用水平集测度上界配以素数指数和 $L^2$/筛法上界（Selberg 筛控制差为固定值的素数对），对小值层用幅度衰减 $\lambda^{K-2} \int |S(\alpha)|^2 |G(\alpha)|^2 d\alpha$ 或高阶矩收口。
2. **与本仓纯 Mathlib 模块的精确衔接**：
   - [`SelbergSieveWheelKit`](../../../lean/GoldbachCircleToolkit/SelbergSieveWheelKit.lean) 已形式化有序幂和表示重数统一界（6 幂锐压至 `77,760`）、精确 $K$ 项二幂拆分及短区间/有限 Goldbach 到 Linnik $K$-移位的全段桥接；
   - [`LinnikZeroDiagMajorantKit`](../../../lean/GoldbachCircleToolkit/LinnikZeroDiagMajorantKit.lean) 提供偶/奇二幂单一项零对角 Parseval 与带符号 `L^2 + Re(H)` 次弧优控桥；
   - [`LinnikMechanism2Mod3Kit`](../../../lean/GoldbachCircleToolkit/LinnikMechanism2Mod3Kit.lean) 形式化了四次二幂对角计数 `2L^2 - L`、立方单位根模 3 加权 4/6 阶矩恒等式与下界。

## 5. 已知勘误、边界局限与排雷警示

- **阈值非有效**：本文避免显式零区域计算的同时，代价是充分大偶数阈值 $N_0$ 为非有效常数（`constants_effective: false`），无法直接提供小偶数有限验证的显式截断点。
- **纪录演进定位**：本文给出的幂次个数纪录（无条件 $13$、GRH $7$）后来分别被 Pintz–Ruzsa（无条件 $8$）与前沿预印本 [`li-liu-2026-linnik-six-powers`](./li-liu-2026-linnik-six-powers.md)（无条件 $6$、GRH $5$）改进；但本文开创的 $G(\alpha)$ 水平集测度界与免显式零区域架构仍是后续全部工作的共同基石。
- **奇偶与版本**：目标必须为偶数（两奇素数加正幂 $2^v$ 均为偶数）；`arXiv:math/0201299v2`（2002-04-02）已修正 v1 排印笔误并与 AJM 2002 正式版一致。

## 纸笔核查记录

- **核查日期 / 审校者**：`2026-12-04` · Wave 3B 核查（AJM 2002 DOI `10.4310/ajm.2002.v6.n3.a7` / Zbl `1097.11050` / `arXiv:math/0201299v2` 核对 + `verify_batch_3b.py` 二幂指数和精确 DFT 复算）
- **Python 实测复算结果（`verify_batch_3b.py`，$G(\alpha) = \sum_{v=1}^L e(2^v \alpha)$）**：
  - **特殊有理点精确值（$L = 16$）**：
    - $G(0) = +16.000000$（$|G|/L = 1.0000$）；
    - $G(1/2) = +16.000000$（因 $2^v \cdot \frac{1}{2} \in \mathbb{Z}$，全相位相长）；
    - $G(1/3) = -8.000000 + 0i$（$|G(1/3)| = L/2 = 8$，因 $2^v \equiv (-1)^v \pmod 3$ 且 $e(1/3) + e(2/3) = -1$，对偶数 $L$ 精确等于 $-L/2$ 而非 $0$！）；
    - $G(1/5) = -4.000000 + 0i$（$|G(1/5)| = L/4 = 4$）；$|G(1/7)| = 8.062859$（$0.5039 L$）。
  - **精确 DFT Parseval $L^2$ 与 $L^4$ 矩校验**：
    - $L = 12$ 在 $M = 2^{14} = 16{,}384$ 网格上（$M > 2 \cdot 2^{12}$ 保证 $L^2$ 与 $L^4$ 均精确无混叠）：实测 $L^2 = 12.0000000000$（理论 `12`），$L^4 = 276.0000000000$（理论精确对角计数 $2L^2 - L = 276$，与 `LinnikMechanism2Mod3Kit` 严格吻合）；
    - $L = 16$ 在 $M = 2^{17} = 131{,}072$ 网格上：实测 $L^2 = 16.0000000000$（理论 `16`）。
  - **大值水平集测度急剧衰减实测（$L = 16, M = 2^{17}$）**：
    - $\mu(|G(\alpha)| \ge 0.5 L) = 1932/131072 = 0.014740$；
    - $\mu(|G(\alpha)| \ge 0.7 L) = 68/131072 = 0.000519$；
    - $\mu(|G(\alpha)| \ge 0.8 L) = 64/131072 = 0.000488$；
    - $\mu(|G(\alpha)| \ge 0.9 L) = 2/131072 = 0.000015$。
- **8 项必检结论**：
  - `quantifiers_uniformity`: `PASS` — 明确陈述充分大偶数与精确 13（无条件）/ 精确 7（GRH）个 $2$ 的幂；
  - `log_and_boundary_terms`: `PASS` — $L = \lfloor \log_2(N/\cdots) \rfloor$ 尺度与主次弧对数归一化自洽；
  - `sign_and_parity`: `PASS` — 偶目标奇偶条件及模 3 处 $G(1/3) = -L/2$ 符号行为完全清晰；
  - `effectiveness_clarity`: `CAVEAT` — 阈值 $N_0$ 非有效；
  - `circularity_hidden_assumptions`: `PASS` — 无条件 $K=13$ 与 GRH $K=7$ 分离清晰；
  - `scaling_edge_cases`: `PASS` — 精确 $K$ 幂与允许重复幂语义清晰；
  - `citation_and_errata`: `PASS` — AJM 2002 正式版（DOI `10.4310/ajm.2002.v6.n3.a7`、Zbl `1097.11050`）与 `math/0201299v2` 勘误后定稿一致；
  - `empirical_or_formal_check`: `PASS` — `verify_batch_3b.py` 精确 DFT $L^2/L^4$、模 3 实值及大值测度衰减全部验证通过。

## 7. L3 正文与源码获取指引

```bash
python scripts/lit_fetch.py --id heath-brown-puchta-2002-powers-of-two --source-kind latex_src --out .cache/literature --download
```
- 官方源码：`https://arxiv.org/e-print/math/0201299`（v2, 2002-04-02, 32 页）
- 出版方 DOI：`https://doi.org/10.4310/ajm.2002.v6.n3.a7`（Zbl `1097.11050`）
