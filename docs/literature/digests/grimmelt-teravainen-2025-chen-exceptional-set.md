# The Exceptional Set in Goldbach's Problem with two Chen Primes (`grimmelt-teravainen-2025-chen-exceptional-set`)

## 1. 元信息与适用定位

- **规范 ID**：`grimmelt-teravainen-2025-chen-exceptional-set`
- **轨道 / 类型**：`frontier` / `preprint`（**未经同行评审，须追踪版本更新**）
- **作者与出处**：Lasse Grimmelt、Joni Teräväinen，[`arXiv:2508.16400v2`](https://arxiv.org/abs/2508.16400)（v1 2025-08-22，v2 2026-07-29）
- **核查裁决**：`VERIFIED_WITH_CAVEATS`（双陈素数哥德巴赫例外集幂次节省突破；**纸笔核查重大排雷：主定理严格限定于 $n \equiv 4 \pmod 6$ 而非全体偶数**；未审预印本且常数非有效）
- **核心假设**：无条件（`unconditional`）
- **关联本仓障碍与模块**：[`B01-rough-pigeonhole`](../../route_barriers_2026.json)、[`B04-eh-parity-shrink`](../../route_barriers_2026.json)、[`B12-green-tao-and-moments`](../../route_barriers_2026.json) · [`SelbergSieveWheelKit`](../../../lean/GoldbachCircleToolkit/SelbergSieveWheelKit.lean)、[`ApBlockSieveTrimKit`](../../../lean/GoldbachCircleToolkit/ApBlockSieveTrimKit.lean)、[`ArithProgCircleKit`](../../../lean/GoldbachCircleToolkit/ArithProgCircleKit.lean)、[`COMMUNITY_TOOLS_CATALOG`](../../tooling/COMMUNITY_TOOLS_CATALOG.md)

## 2. 核心问题与一页导读

称素数 $p$ 为 **Chen 素数**，若 $p + 2 \in P_2$（即 $p + 2$ 恰为素数或两素数之积）。将二元哥德巴赫问题的两个素数加项同时加强为 Chen 素数，在经典筛法下往往只能获得对数幂次级别的例外集节省。

本文提出一套高效筛法策略并结合**幂次节省版 Bombieri–Vinogradov 定理**，为 Chen 素数构造出一个**非负近似模型**（同时证明素数本身在加性问题中可由幂次筛参数粗糙数的 Cramér 模型良逼近），从而无条件证明：**除一个幂次节省的例外集 $E(X) \ll X^{1-\delta}$ 外，所有满足 $n \equiv 4 \pmod 6$ 的自然数均可表为两个 Chen 素数之和**。在不突破孪生素数猜想或二元强哥德巴赫猜想的前提下，该幂次节省量级与同余限定均属最优。上游 `goldbach-proofs` 的 `ChenCubicResidueSummands`（`10219ff944`）与 `ChenForcedThree`（`767cfbc156`）均直接源自本文（见 [`COMMUNITY_TOOLS_CATALOG.md`](../../tooling/COMMUNITY_TOOLS_CATALOG.md)）。

## 3. 可复用定理与引理清单

- **Main Theorem（预印本宣称，待同行评审）**：所有自然数 $n \equiv 4 \pmod 6$ 均可表为两 Chen 素数之和 $n = p_1 + p_2$（$p_1 + 2, p_2 + 2 \in P_2$），仅有至多幂次节省 $O(X^{1-\delta})$ 个例外。
- **Chen 素数非负近似模型**：通过高效线性/加权筛策略配合幂次节省版 Bombieri–Vinogradov 定理，构造在傅里叶空间与 Chen 素数高度逼近的非负模型函数，使圆法二阶矩可与标准二元哥猜例外集框架对接。
- **素数的幂次粗糙数 Cramér 模型逼近**：证明在加性问题中，素数可由带幂次筛参数 $z = X^{\eta}$ 的粗糙数 Cramér 模型良好逼近。

## 4. 核心证明思路与形式化切入点

1. **为何必须限定 $n \equiv 4 \pmod 6$（纸笔核心机制）**：
   - 任意大于 $3$ 的素数 $p$ 必满足 $p \equiv 1 \pmod 6$ 或 $p \equiv 5 \pmod 6$；
   - 若 $p \equiv 1 \pmod 6$，则 $3 \mid (p + 2)$，故 $p + 2 \in P_2 \iff (p + 2)/3 \in \mathbb{P}$——这要求线性型 $(p, (p+2)/3)$ 同时为素数，与孪生素数猜想面临同一奇偶性屏障，现有无条件筛法**无法证明 $p \equiv 1 \pmod 6$ 中存在无穷多 Chen 素数**；
   - 因此，无条件筛法构造的下界 Chen 素数全部落在 $p \equiv 5 \pmod 6$（此时 $\gcd(p+2, 6) = 1$，$p+2$ 可分解为两枚大素数之积 $q_1 q_2$），而两个 $5 \pmod 6$ 素数相加恒满足 $p_1 + p_2 \equiv 5 + 5 \equiv 4 \pmod 6$！
2. **形式化切入点**：本仓 [`SelbergSieveWheelKit`](../../../lean/GoldbachCircleToolkit/SelbergSieveWheelKit.lean) 的奇无平方二维筛权恒等式与 [`ApBlockSieveTrimKit`](../../../lean/GoldbachCircleToolkit/ApBlockSieveTrimKit.lean) 的等差数列分块筛裁剪，可用于拆解本文外围的粗糙数模型与剩余类筛权结构；核心幂次节省 BV 与切换筛模型仍待后续分块形式化。

## 5. 已知勘误、边界局限与排雷警示

- **最高优先级排雷（禁止误引为全体偶数）**：不少二手转述会笼统称本文证明了「几乎所有偶数都是两陈素数之和」，但**原文 `arXiv:2508.16400v2` 摘要明确且严格限定为 $n \equiv 4 \pmod 6$**！原因正是上述模 $6$ 奇偶屏障（连数值实验也印证了这一点：在 $N \le 10{,}000$ 中，即使用上全部真实 Chen 素数，全部 18 个例外竟 100% 落在 $N \equiv 2 \pmod 6$！）。
- **未评审预印本与版本追踪**：`2508.16400` 已于 `2026-07-29` 更新至 `v2`，目前仍未正式发表，须开启 `watch_for_updates: true` 跟踪后续勘误与期刊录用。
- **奇偶屏障边界**：即便在 $n \equiv 4 \pmod 6$ 内，本方法也无法消除例外集到达单点存在性，也不突破 [`B01-rough-pigeonhole`](../../route_barriers_2026.json) / [`B04-eh-parity-shrink`](../../route_barriers_2026.json)。

## 纸笔核查记录

- **核查日期 / 审校者**：`2026-12-04` · Wave 3B 核查（`arXiv:2508.16400v2` 官方摘要逐字核对 + `verify_batch_3b.py` 全量 Chen 素数模 6 实测）
- **Python 实测复算结果（`verify_batch_3b.py`，$N \le 10{,}000$）**：
  - **严格等价校验**：对全部 $p \le 10{,}000$ 且 $p \equiv 1 \pmod 6$ 的素数逐一检验，100% 满足 $(p + 2 \in P_2) \iff ((p + 2)/3 \in \mathbb{P})$（`PASS`），证实 $p \equiv 1 \pmod 6$ 类 Chen 素数等价于孪生素数难度。
  - **模 6 分布悬殊**：$p \le 10{,}000$ 共 `633` 个 Chen 素数，其中 $p \le 3$ 为 `[2, 3]`，$p \equiv 1 \pmod 6$ 仅 `156` 个（稀疏孪生类），$p \equiv 5 \pmod 6$ 达 `475` 个（超 3 倍）。
  - **全体 Chen 素数实测**：在 $[4, 10000]$ 共 `4999` 个偶数中，可表为两 Chen 素数之和者为 `4981/4999 (99.640%)`，全部 `18` 个例外为 `[302, 332, 458, 542, 632, 692, 872, 902, 1544, 1964, 2522, 2642, 2834, 4544, 4952, 6932, 7442, 9170]`——**逐一模 6 检验全部为 $2 \pmod 6$（因 $2 \equiv 1 + 1 \pmod 6$ 强迫两加项均取稀疏孪生类）**！
  - **仅用无条件可筛 Chen 素数（$p \equiv 5 \pmod 6$）实测**：
    - $N \equiv 0 \pmod 6$：`0/1666 (0.000%)`；
    - $N \equiv 2 \pmod 6$：`0/1666 (0.000%)`；
    - $N \equiv 4 \pmod 6$：**`1666/1667 (99.940%)`**，唯一例外仅为 $N = 4$（小于 $5 + 5 = 10$）！
- **8 项必检结论**：
  - `quantifiers_uniformity`: `PASS` — 主定理明确针对 $n \equiv 4 \pmod 6$ 的幂次节省例外集；
  - `log_and_boundary_terms`: `PASS` — 幂次筛参数与非负模型误差量级自洽；
  - `sign_and_parity`: `CAVEAT` — 因模 3 奇偶屏障严格局限于 $n \equiv 4 \pmod 6$，下游引用须严防误扩至全体偶数；
  - `effectiveness_clarity`: `CAVEAT` — 幂次节省指数 $\delta$ 与隐含常数非显式有效；
  - `circularity_hidden_assumptions`: `PASS` — 无条件证明；
  - `scaling_edge_cases`: `PASS` — 小偶数边界（$n = 4 < 5 + 5$）在渐近例外集界中自然吸收；
  - `citation_and_errata`: `CAVEAT` — `v2`（2026-07-29）仍为未经同行评审预印本；
  - `empirical_or_formal_check`: `PASS` — `verify_batch_3b.py` 数值与模 6 机制完全吻合；上游 `goldbach-proofs` 亦在 `ChenCubicResidueSummands` 与 `ChenForcedThree` 中引用了本文相关结果（见 `COMMUNITY_TOOLS_CATALOG.md`，本条目未单独复核上游模块代码）。

## 7. L3 正文与源码获取指引

```bash
python scripts/lit_fetch.py --id grimmelt-teravainen-2025-chen-exceptional-set --source-kind latex_src --out .cache/literature --download
```
- 官方源码：`https://arxiv.org/e-print/2508.16400`（v2, 2026-07-29）
- 官方摘要：`https://arxiv.org/abs/2508.16400`
