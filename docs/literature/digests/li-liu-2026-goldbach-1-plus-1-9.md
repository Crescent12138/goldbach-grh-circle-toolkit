# Theorem (1+1.9) on the Goldbach Conjecture (`li-liu-2026-goldbach-1-plus-1-9`)

## 1. 元信息与适用定位

- **规范 ID**：`li-liu-2026-goldbach-1-plus-1-9`
- **轨道 / 类型**：`frontier` / `preprint`（**未经同行评审的 66 页 2026 前沿预印本，周更追踪**）
- **作者与出处**：Jiamin Li（李嘉敏）、Jianya Liu（刘建亚），[`arXiv:2606.05224`](https://arxiv.org/abs/2606.05224)（2026-06-01 首版，2026-08-08 修订，66 页）
- **核查裁决**：`VERIFIED_WITH_CAVEATS`（命题 $(1+a)$ 插值定义与指数代数经 Python 精确有理校验完全准确；未审预印本、阈值非有效，且仍位于奇偶屏障内无法令 $a \to 1$）
- **核心假设**：无条件（`unconditional`，证 $(1+1.9)$ 与孪生版 $(1-1.75)$）及 Elliott–Halberstam 猜想（`elliott-halberstam`，证 $(1+1.4)$ 与孪生版 $(1-1.4)$）；**非有效常数**（`constants_effective: false`）
- **关联本仓障碍与模块**：[`B01-rough-pigeonhole`](../../route_barriers_2026.json)、[`B02-chebyshev-product-log`](../../route_barriers_2026.json)、[`B04-eh-parity-shrink`](../../route_barriers_2026.json) · [`BuchstabLevelKit.lean`](../../../lean/GoldbachCircleToolkit/BuchstabLevelKit.lean)、[`SelbergSieveWheelKit.lean`](../../../lean/GoldbachCircleToolkit/SelbergSieveWheelKit.lean)、[`LargeValuesRankinSieveKit.lean`](../../../lean/GoldbachCircleToolkit/LargeValuesRankinSieveKit.lean)

## 2. 核心问题与一页导读

自 1973 年陈景润证明定理 $(1+2)$（每一充分大偶数 $N = p + P_2$）以来，传统筛法在素因子个数层面长期被奇偶性屏障钉死在 $\Omega(N-p) \le 2$。Jiamin Li 与 Jianya Liu 在本文提出一个在陈氏定理 $(1+2)$ 与二元哥德巴赫猜想 $(1+1)$ 之间**连续定量插值**的新命题族 **Proposition $(1+a)$**（$1 \le a \le 2$）：

> 每一充分大偶数 $N$ 均可表为 $N = p + rq$，其中 $p, q$ 为素数，$r = 1$ 或 $r$ 为素数，且满足相对因子上界
> $$r \le q^{a-1}.$$

- 当 $a = 1$ 时，$r \le q^0 = 1$ 迫使 $r = 1$，恰好还原为**二元哥德巴赫猜想 $(1+1)$**；
- 当 $a = 2$ 时，$r \le q$（令 $r$ 为半素数的较小素因子，或 $r=1$）恰好等价于**陈氏定理 $(1+2)$**；
- 对 $1 < a < 2$，由 $r^a \le (rq)^{a-1} = (N-p)^{a-1} < N^{a-1}$ 可精确导出
  $$r < N^{(a-1)/a}, \qquad q \ge (N - p)^{1/a},$$
  从而将最难区分的**均衡半素数带 $N^{(a-1)/a} < r \le N^{1/2}$** 从允许解集中彻底剔除。

本文构造新型加权筛法并配合切换与双线性估计，**无条件证明 $(1+1.9)$**，在 **Elliott–Halberstam 猜想下推进至 $(1+1.4)$**；同时给出孪生素数对应命题的**无条件 $(1-1.75)$** 与 **EH 下 $(1-1.4)$**。

## 3. 可复用定理与引理清单

- **Theorem 1（无条件哥猜 $(1+1.9)$，预印本宣称待审）**：对每一充分大偶数 $N$，存在素数 $p, q$ 及 $r \in \{1\}\cup\mathbb{P}$ 满足 $N = p + rq$ 且 $r \le q^{0.9}$（即 $r < N^{9/19} \approx N^{0.473684}$，$q \ge (N-p)^{10/19} \approx (N-p)^{0.526316}$）。
- **Theorem 2（EH 下哥猜 $(1+1.4)$，预印本宣称待审）**：在 Elliott–Halberstam 猜想下，上述命题对 $a = 1.4$ 成立，即 $r \le q^{0.4}$（强制 $r < N^{2/7} \approx N^{0.285714}$，$q \ge (N-p)^{5/7} \approx (N-p)^{0.714286}$）。
- **孪生素数对偶定理（预印本宣称待审）**：无条件证明 $(1-1.75)$（$p + 2 = rq,\ r \le q^{0.75} \implies r < (p+2)^{3/7} \approx (p+2)^{0.428571}$），EH 下证明 $(1-1.4)$。

## 4. 核心证明思路与形式化切入点

1. **加权筛法抑制均衡半素数带**：与陈景润 1973 年通过下界筛剔除小素因子（$r > N^{1/10}$）以排除 $P_3$ 不同，本文同时需控制大素因子带 $r \in (N^{(a-1)/a}, N^{1/2}]$ 的权重贡献，在新型连续加权筛中给均衡半素数赋予负权惩罚，并结合陈氏切换与 Bombieri–Vinogradov / 双线性 Type-II 估计压低扣除项。
2. **与本仓工具的衔接**：本仓 [`BuchstabLevelKit.lean`](../../../lean/GoldbachCircleToolkit/BuchstabLevelKit.lean) 的 Buchstab 步进恒等式与箱权重望远镜、[`SelbergSieveWheelKit.lean`](../../../lean/GoldbachCircleToolkit/SelbergSieveWheelKit.lean) 的无平方乘性卷积恒等式，以及上游弱陈氏拆分（`PR #6932` 中的 `1+1.7693` 弱界接口）均为相关筛法组件的形式化切入点。

## 5. 已知勘误、边界局限与排雷警示

- **未评审预印本警戒**：本文为 2026 年 6 月首版、8 月修订的 66 页未审预印本，内部所有加权积分数值常数的严密性仍须等待同行评审或逐项源码校验。
- **非有效常数**：因依赖 Bombieri–Vinogradov 定理（其底层经 Siegel–Walfisz 引入 Siegel 零点非有效常数），充分大偶数下限 $N_0$ 不可有效计算（`constants_effective: false`）。
- **奇偶屏障仍在（`B01` / `B04`）**：即便假设最强的全分布水平 Elliott–Halberstam（$\theta = 1$），本方法也仅将 $a$ 压低至 $1.4$（$r < N^{2/7}$），仍离 $a = 1$ 存在本质奇偶鸿沟；切勿误判「把 $a$ 一路优化就能抵达 $(1+1)$」。

## 纸笔核查记录

- **核查日期 / 审校者**：`2026-12-04` · Wave 2 Batch B 核查（`arXiv:2606.05224` 元数据核对 + 独立 Python `fractions.Fraction` 精确有理指数核验 `verify_batch_b.py` §1）
- **Python 精确有理代数核验实测输出（`verify_batch_b.py` §1）**：
  - 对 $1 < a \le 2$，由 $r \le q^{a-1}$ 与 $rq = N - p < N$ 两边同乘 $r^{a-1}$ 并利用正指数 $a - 1 > 0$，得 $r^a \le (N-p)^{a-1} < N^{a-1}$，即 $r < N^{(a-1)/a}$ 且 $q \ge (N-p)^{1/a}$，严格满足 $\frac{a-1}{a} + \frac{1}{a} = 1$；
  - 精确有理指数表（含相对陈氏定理 $r \le N^{1/2}$ 剔除的均衡半素数指数带宽度 $\frac{1}{2} - \frac{a-1}{a}$）：
    - **陈氏定理 $(1+2)$**：$a = 2 \implies r < N^{1/2}$ ($0.500000$)，$q \ge (N-p)^{1/2}$ ($0.500000$)，节省带度 $0$；
    - **无条件哥猜 $(1+1.9)$**：$a = 19/10 \implies r < N^{9/19}$ ($0.473684$)，$q \ge (N-p)^{10/19}$ ($0.526316$)，节省带度 **$1/38 \approx 0.026316$**；
    - **无条件孪生 $(1-1.75)$**：$a = 7/4 \implies r < (p+2)^{3/7}$ ($0.428571$)，$q \ge (p+2)^{4/7}$ ($0.571429$)，节省带度 **$1/14 \approx 0.071429$**；
    - **EH 下哥猜 $(1+1.4)$**：$a = 7/5 \implies r < N^{2/7}$ ($0.285714$)，$q \ge (N-p)^{5/7}$ ($0.714286$)，节省带度 **$3/14 \approx 0.214286$**；
    - **二元哥猜 $(1+1)$**：$a = 1$ 时（因 $a - 1 = 0$，不适用上述严格幂次不等式），直接由 $r \le q^0 = 1$ 与 $r \ge 1$ 得等式 $r = 1$，继而 $q = N - p$；
  - 边界数值抽验（$M = N - p = 10^{12}$）：$a = 1.9$ 时 $r_{\max} = 4.8329\times 10^5$、$q_{\min} = 2.0691\times 10^6$，精确验证 $q_{\min}^{0.9} = 4.8329\times 10^5$；$a = 1.4$ 时 $r_{\max} = 2.6827\times 10^3$、$q_{\min} = 3.7276\times 10^8$，精确验证 $q_{\min}^{0.4} = 2.6827\times 10^3$。
- **8 项必检结论**：
  - `quantifiers_uniformity`: `CAVEAT` — 渐近充分大阈值，且 $(1+1.4)$ 依赖未证 Elliott–Halberstam 猜想；
  - `log_and_boundary_terms`: `PASS` — 边界 $r = 1$ 恒满足 $1 \le q^{a-1}$（对一切 $q \ge 2, a \ge 1$），插值定义边界闭合；
  - `sign_and_parity`: `PASS` — 严格处于筛选奇偶屏障允许范围内（$a > 1$），无违规跨越；
  - `effectiveness_clarity`: `CAVEAT` — 非有效阈值 $N_0$；
  - `circularity_hidden_assumptions`: `PASS` — 明确区分无条件定理与 EH 条件定理；
  - `scaling_edge_cases`: `PASS` — $a \in [1, 2]$ 两端精确退化为二元哥猜与陈氏定理，Python 有理代数检验通过；
  - `citation_and_errata`: `CAVEAT` — 2026-08-08 修订版未评审预印本，须追踪同行评审与后续勘误；
  - `empirical_or_formal_check`: `PASS` — Python 精确有理代数与 $M = 10^{12}$ 边界抽验全部通过。

## 7. L3 正文与源码获取指引

```bash
python scripts/lit_fetch.py --id li-liu-2026-goldbach-1-plus-1-9 --source-kind latex_src --out .cache/literature --download
```
- 官方源码 / PDF：`https://arxiv.org/e-print/2606.05224` · `https://arxiv.org/pdf/2606.05224.pdf`
