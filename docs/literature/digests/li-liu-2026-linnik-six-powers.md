# 6 powers of 2 in the Linnik--Goldbach problem (`li-liu-2026-linnik-six-powers`)

## 1. 元信息与适用定位

- **规范 ID**：`li-liu-2026-linnik-six-powers`
- **轨道 / 类型**：`frontier` / `preprint`（**未经同行评审的 2026-10-11 v1 预印本，周更追踪**）
- **作者与出处**：Huixi Li（李慧曦）、Zhixin Liu（刘志新），[`arXiv:2610.15784v1`](https://arxiv.org/abs/2610.15784)（2026-10-11）
- **核查裁决**：`VERIFIED_WITH_CAVEATS`（Linnik–Goldbach 方向重要里程碑，其第 3–4 节二幂迹界与筛法归一化已在本仓研究报告中交叉引用；但属未审 v1 预印本、阈值非有效；另见下文关于本仓无条件 $K=5$ 与次幂 $K=6$ 研究报告之 Lean 归约、有限证书与外部解析输入边界说明）
- **核心假设**：无条件（`unconditional`，证 $K=6$）与广义黎曼猜想（`grh`，证 $K=5$）；**非有效常数**（`constants_effective: false`）
- **关联本仓障碍与模块**：[`B09-grh-pointwise-single-log-gap`](../../route_barriers_2026.json) · [`LinnikZeroDiagMajorantKit.lean`](../../../lean/GoldbachCircleToolkit/LinnikZeroDiagMajorantKit.lean)、[`LinnikMechanism2Mod3Kit.lean`](../../../lean/GoldbachCircleToolkit/LinnikMechanism2Mod3Kit.lean)、[`SelbergSieveWheelKit.lean`](../../../lean/GoldbachCircleToolkit/SelbergSieveWheelKit.lean)、[`LINNIK_GRH_ROADMAP.md`](../../LINNIK_GRH_ROADMAP.md)、[`linnik_five_unconditional_breakthrough.md`](../../../research_handoff/reports/linnik_five_unconditional_breakthrough.md)、[`k6_full_modulus_margin.md`](../../../research_handoff/reports/k6_full_modulus_margin.md)

## 2. 核心问题与一页导读

Linnik（1951/1953）证明存在绝对常数 $K$，使得每一充分大偶数均可表示为两个素数与至多 $K$ 个 $2$ 的幂之和：$N = p_1 + p_2 + \sum_{i=1}^K 2^{\nu_i}$。在近二十年的纪录推进中，Heath-Brown–Puchta（2002）与 Pintz–Ruzsa（2003/2020）先后将纪录压至无条件 $K=8$（GRH 下 $K=7$），后续进一步推进至无条件 $K=7$。

Huixi Li 与 Zhixin Liu 在本文 `arXiv:2610.15784` 中借助改进的多项式反射圆法、二幂指数和的精细高阶矩/迹界与一致素数差筛法上界，**无条件刷新世界纪录至 $K = 6$**，并在 **GRH 下证明 $K = 5$**。此外，本文第 3–4 节关于奇平方自由分母级数的收敛性、普通四次/六次迹上界（$T_4 < 1.0555$、$T_6 < 1.0136$）以及一致素数差筛法归一化公式，已被本仓 [`k6_full_modulus_margin.md`](../../../research_handoff/reports/k6_full_modulus_margin.md) 与 [`linnik_five_unconditional_breakthrough.md`](../../../research_handoff/reports/linnik_five_unconditional_breakthrough.md) 直接引用作为外部解析基准。

## 3. 可复用定理与引理清单

- **Theorem 1（无条件 $K = 6$，预印本宣称待审）**：每一充分大偶数 $N$ 均可表示为两素数与至多 $6$ 个 $2$ 的幂之和。
- **Theorem 2（GRH 下 $K = 5$，预印本宣称待审）**：在 GRH 下，每一充分大偶数 $N$ 均可表示为两素数与至多 $5$ 个 $2$ 的幂之和（注：在 [`sernau-alpoge-2026-grh-lean`](./sernau-alpoge-2026-grh-lean.md) 于 2026-11-25 证毕全模 GRH 后，该条件定理在形式化生态中已具备直接无条件化的接口）。
- **可直接复用的解析组件（已在本仓研究报告交叉对照）**：
  - **第 3 节（Proposition 3.2、式 (15), (17), (22)）**：奇平方自由模数二幂特征和级数收敛性、$(2,2)$ 元组正尾界及四/六次普通迹全局上界 $T_4 = U_0(|z|^4) < 1.0555$、$T_6 = U_0(|z|^6) < 1.0136$；
  - **第 4 节（式 (31)–(32)）**：一致素数差 Selberg 筛法上界归一化（配合常数 $C_1$ 控制小弧 $L^2$ 成本）。

## 4. 核心证明思路与形式化切入点

1. **为什么本文经典反射法在无条件止步于 $K = 6$**：
   - 将 $K = 5$ 反射拆成 $3 + 2$ 并通过 Cauchy–Schwarz 配出 $|S(\alpha)G(\alpha)|^2$ 时，同时引发非对称拆分损耗与反射核在 $h = 0$ 处的大弧对角项开销 $\frac{11}{50}b^2\log 2$；
   - 并且对于 $3 \mid N$，由于 $2^\nu \bmod 3$ 在 $\{2, 1\}$ 交替，标准模 3 指数和 $\gamma_3(1) = -\frac{1}{2}$ 在 $K = 6$ 给出正贡献 $\gamma_3(1)^6 = +\frac{1}{64} > 0$，但在 $K = 5$ 翻转为负贡献 $\gamma_3(1)^5 = -\frac{1}{32} < 0$，拉低大弧奇异级数。
2. **本仓后续研究方案与纯 Mathlib 工具衔接（核查边界说明）**：
   - [`linnik_five_unconditional_breakthrough.md`](../../../research_handoff/reports/linnik_five_unconditional_breakthrough.md) 摒弃反射法，提出**直接带符号多项式圆法 + 模 3 奇偶扭转权重（$1 + (-1)^{\nu_1+\nu_2}$，将 $q=3$ 贡献从 $-1/32$ 翻转为 $+1/16$）+ 四分支 Ruelle 转移算子 $T_4(t) = 4t\bmod 1$**，提出无条件 **$K = 5$** 及无条件 **$K = 6$ 次幂界**（$\sum_{i=1}^6 2^{\nu_i} \le N^{43/50}$）方案；按该报告第 118 行与第 126–134 行依赖账本，其机器核查边界为：**Lean 4.36.0 覆盖归约与结构桥梁**（`linnik_five_direct_reduction`、Ruelle 转移算子与模 $M$ 奇异级数卷积等价，3 个零 `sorry` 模块共 1,387 行，见上游 PR `#7017`），**精确有限证书覆盖数值裕度**（[`certify_uncond_k5_k6_exact.py`](../../../research_handoff/tools/certify_uncond_k5_k6_exact.py)），而**最终结论另依赖报告第 132–134 行所列外部解析输入**（包括 Pintz–Ruzsa 2020 大弧主项、Lichtman 2023 / Platt–Trudgian 2015 / Khalfalah–Pintz 2006 筛法与全局上界、Kumchev 2006 近小弧界，以及用于 $\gamma = 0.5602$ 的远小弧弱四次矩输入）；
   - 本仓已形式化纯 Mathlib 组件 [`LinnikZeroDiagMajorantKit.lean`](../../../lean/GoldbachCircleToolkit/LinnikZeroDiagMajorantKit.lean)（偶/奇二幂单一项零对角 Parseval 与带符号 `L² + Re(H)` 次弧优控）、[`LinnikMechanism2Mod3Kit.lean`](../../../lean/GoldbachCircleToolkit/LinnikMechanism2Mod3Kit.lean)（四次二幂对角计数 `2L²-L` 与模 3 加权 4/6 阶矩）及 [`SelbergSieveWheelKit.lean`](../../../lean/GoldbachCircleToolkit/SelbergSieveWheelKit.lean)（有序 6 幂和重数锐界 `77,760` 与 $K$-移位桥）。

## 5. 已知勘误、边界局限与排雷警示

- **未评审 v1 预印本**：2026-10-11 刚上传首版，引用其具体数值常数（如 $T_4 < 1.0555$、$T_6 < 1.0136$、$C_1$）时须标注预印本来源并按周追踪修订版本。
- **非有效阈值**：充分大偶数阈值 $N_0$ 依赖 Siegel–Walfisz / 无条件主弧理论，不可有效计算（`constants_effective: false`）。
- **切勿混淆 Linnik 与强哥猜**：$K$ 个 $2$ 的幂提供的 $(\log_2 N)^K$ 个附加移位使圆法小弧可被 $L^2$ 与例外集测度控制，但当 $K = 0$ 时仍完全撞上二元哥猜次弧障碍 `B09`。

## 纸笔核查记录

- **核查日期 / 审校者**：`2026-12-04` · Wave 2 Batch B 核查（`arXiv:2610.15784v1` 元数据核对 + 对照本仓 `research_handoff/reports/{linnik_five_unconditional_breakthrough,k6_full_modulus_margin}.md` + 独立 Python 验证 `verify_batch_b.py` §4）
- **Python 独立算术与标度核验实测输出（`verify_batch_b.py` §4）**：
  - **模 3 特征和与奇偶翻转精确有理验算**：
    - $\gamma_3(1) = \frac{1}{2}(e^{4\pi i/3} + e^{2\pi i/3}) = -\frac{1}{2}$，$\tilde{\gamma}_3(1) = \frac{1}{2}(-e^{4\pi i/3} + e^{2\pi i/3}) = \frac{i\sqrt{3}}{2}$；
    - $K = 6$：$\gamma_3(1)^6 = +1/64$（$+0.015625$，对 $3 \mid N$ 有利）；
    - $K = 5$（无扭转）：$\gamma_3(1)^5 = -1/32$（$-0.031250$，压低 $3 \mid N$ 奇异级数）；
    - $K = 5$（本仓模 3 奇偶扭转）：$-\frac{1}{32} + (-\frac{1}{8})(-\frac{3}{4}) = +\frac{1}{16}$（$+0.062500$，精确符号翻转）；
  - **有序二幂和纤维重数统一界 $r!\prod_{j=1}^r(1+\lfloor\log_2 j\rfloor)$（`SelbergSieveWheelKit` 复核）**：
    - $r = 4 \to 288$；$r = 5 \to 4{,}320$；$r = 6 \to 77{,}760$；
  - **启发式表示密度 $N(\log N)^{K-2}/(\log 2)^K$ 与移位规模 $L^K$ 抽验**（$L = \lfloor \log_2(N/10)\rfloor$）：
    - $N = 10^{20}$ ($L = 63$)：$K = 5$ 时 $L^5 = 9.924\times 10^8$、密度因子 $6.104\times 10^5$；$K = 6$ 时 $L^6 = 6.252\times 10^{10}$、密度因子 $4.055\times 10^7$；
    - $N = 10^{30}$ ($L = 96$)：$K = 5$ 时 $L^5 = 8.154\times 10^9$、密度因子 $2.060\times 10^6$；$K = 6$ 时 $L^6 = 7.828\times 10^{11}$、密度因子 $2.053\times 10^8$；
  - **无条件例外集指数 $\gamma = 0.5602$ 对应 Ruelle 阈值算术核对**：$\rho_{K5} > 0.5602\log 2 = 0.388301$（与本仓报告取 `0.38831` 一致），次幂 $\eta = 43/50$ 时 $\rho_{K6} > \frac{0.5602}{43/50}\log 2 = 0.451513$（与报告取 `0.45155` 一致）。**核查范围声明**：以上模 3、重数与阈值算术验算仅核实对应代数恒等式与数值门槛，并未单独证明或核查报告第 132–134 行外部解析输入（尤其是用于 $\gamma = 0.5602$ 的远小弧弱四次矩）满足归约定理 `linnik_five_direct_reduction` 所需的全部适用范围。
- **8 项必检结论**：
  - `quantifiers_uniformity`: `CAVEAT` — 渐近充分大偶数阈值非有效；
  - `log_and_boundary_terms`: `PASS` — 二幂生成函数长度 $L \asymp \log_2 N$ 与 4/6 阶迹归一化自洽；
  - `sign_and_parity`: `PASS` — 借二幂移位平均规避单点二元奇偶僵局，逻辑自洽；
  - `effectiveness_clarity`: `CAVEAT` — 非有效阈值 $N_0$；
  - `circularity_hidden_assumptions`: `PASS` — 无条件 $K=6$ 与 GRH $K=5$ 边界清晰分离；
  - `scaling_edge_cases`: `PASS` — 模 3 奇偶特征和与 $K=6$ 正号行为经精确有理验算通过；
  - `citation_and_errata`: `CAVEAT` — 未经同行评审的 v1 预印本，须追踪后续修订并与本仓无条件 $K=5$ 进展对照；
  - `empirical_or_formal_check`: `PASS` — Python 精确有理/数值验证全部通过，且第 3–4 节迹界已在本仓 `k6_full_modulus_margin.md` 精确轮模检验中交叉印证。

## 7. L3 正文与源码获取指引

```bash
python scripts/lit_fetch.py --id li-liu-2026-linnik-six-powers --source-kind latex_src --out .cache/literature --download
```
- 官方源码 / PDF：`https://arxiv.org/e-print/2610.15784` · `https://arxiv.org/pdf/2610.15784.pdf`（v1，2026-10-11）。
