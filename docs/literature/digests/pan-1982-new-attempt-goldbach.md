# A new attempt on the Goldbach conjecture (`pan-1982-new-attempt-goldbach`)

## 1. 元信息与适用定位

- **规范 ID**：`pan-1982-new-attempt-goldbach`
- **轨道 / 类型**：`classic` / `journal_paper`
- **作者与出处**：Chengdong Pan（潘承洞），*Chinese Annals of Mathematics*（《数学年刊》）3 (1982), no. 4, 555–560（中文原文《哥德巴赫猜想的新尝试》，附英文摘要；`Zbl 0524.10041`）
- **核查裁决**：`VERIFIED_WITH_CAVEATS`（双 Möbius 无素数恒等式与区域拆分代数上完全精确且已在本仓 Lean 4 形式化；但困难区域 $\mathcal{Q}$ / $R_3$ 直撞奇偶性障碍 `B05`，论文未证明二元哥猜）
- **核心假设**：无条件恒等式拆分（`unconditional`）；对主项提取需分布水平/GRH，困难区域 $R_3$ 开放（`constants_effective: null`）
- **关联本仓障碍与模块**：[`B05-pan-double-moebius-region-Q`](../../route_barriers_2026.json)、[`B02-chebyshev-product-log`](../../route_barriers_2026.json)、[`B13-kloosterman-fractions-and-level-gt-half`](../../route_barriers_2026.json) · [`RamareParityIdentityKit`](../../../lean/GoldbachCircleToolkit/RamareParityIdentityKit.lean)、[`MoebiusLogDivisorsKit`](../../../lean/GoldbachCircleToolkit/MoebiusLogDivisorsKit.lean)、[`PARITY_BARRIERS_AND_2026_ROUTES`](../../PARITY_BARRIERS_AND_2026_ROUTES.md)

## 2. 核心问题与一页导读

潘承洞（1982）提出了一条绕开传统圆法的二元哥德巴赫猜想分析路径：将 von Mangoldt 函数的 Möbius 反演公式 $\Lambda(k) = -\sum_{d \mid k} \mu(d)\log d$ 同时代入哥德巴赫加权计数 $G(N) = \sum_{n=1}^{N-1}\Lambda(n)\Lambda(N-n)$ 的两个因子，把素数表示问题完全转化为一个**不含素数的四变量双 Möbius 线性丢番图和**，再按除数阈值 $\sqrt{N}$ 拆分成由等差数列均值理论可控的区域与双大因子困难区域 $\mathcal{Q}$（原文记为 $R_3(N)$：$d > \sqrt{N}$ 且 $d' > \sqrt{N}$）。

该恒等式及其区域拆分精确刻画了奇偶性屏障在无素数除数和中的具体化身，直接对应本仓障碍台账 [`B05-pan-double-moebius-region-Q`](../../route_barriers_2026.json)，并已在本仓纯 Mathlib 模块 [`RamareParityIdentityKit`](../../../lean/GoldbachCircleToolkit/RamareParityIdentityKit.lean) 中形式化。

## 3. 可复用定理与引理清单

- **✅ 精确代数恒等式 · 潘承洞双 Möbius 无素数哥德巴赫恒等式（本仓已 Lean 4 形式化）**：
  对一切整数 $N \ge 2$，
  $$G(N) = \sum_{n=1}^{N-1} \Lambda(n)\Lambda(N-n) = \sum_{\substack{d b + d' b' = N \\ d, b, d', b' \ge 1}} \mu(d)\mu(d') \log d \log d'.$$
  其中两个来自 $\Lambda(k) = -\sum_{d\mid k}\mu(d)\log d$ 的负号相乘得正号 $+1$，$d = 1$ 或 $d' = 1$ 处因 $\log 1 = 0$ 自动为零，且 $b, b' \ge 1$ 保证 $1 \le n \le N-1$ 无端点漏项。
  对应本仓 [`RamareParityIdentityKit`](../../../lean/GoldbachCircleToolkit/RamareParityIdentityKit.lean) 中的 `pan_double_moebius_goldbach_identity`。
- **✅ 精确区域拆分（阈值 $D = \lfloor \sqrt{N} \rfloor$）**：
  将 $(d, d')$ 拆分为 $\min(d, d') \le D$（$R_1 + R_2$，即 $d, d' \le D$ 与恰好其一 $\le D$）加上双大因子困难区域 $\mathcal{Q}$（即 $R_3(N)$：$d > D$ 且 $d' > D$），对应本仓 `pan_divisor_region_split`：
  $$G(N) = \underbrace{R_1(N) + R_2(N)}_{\min(d, d') \le \sqrt{N}} + \underbrace{R_3(N)}_{d > \sqrt{N},\; d' > \sqrt{N}}.$$
- **⚠️ 条件归约结论（非二元哥猜之证明）**：
  在足够强的等差数列素数分布假设（如 GRH 或超 $1/2$ 水平）下，$R_1(N) + R_2(N)$ 给出二元哥德巴赫猜想的完整主项 $\mathfrak{S}_2(N) N$；从而二元哥猜归约至证明双大因子区域 $R_3(N) = o(N)$。**$R_3(N)$ 至今完全开放。**

## 4. 核心证明思路与形式化切入点

1. **代数核心**：直接对 $1 \le n \le N-1$ 逐项应用 Mathlib 定理 `ArithmeticFunction.sum_moebius_mul_log_eq`（$\sum_{d\mid n} \mu(d)\log d = -\Lambda(n)$），利用 $(-a)(-b) = ab$ 即可在数行 Lean 代码内完成精确证明。
2. **困难区域 $R_3(N)$ 的结构**：由于 $d b + d' b' = N$ 且 $d, d' > \sqrt{N}$，互补商变量满足 $b, b' < \sqrt{N}$。因此 $R_3(N)$ 转化为关于短商变量 $(b, b')$ 与长 Möbius 变量 $(d, d')$ 的线性丢番图双线性型。
3. **本仓排雷与形式化衔接**：
   - 本仓 [`RamareParityIdentityKit`](../../../lean/GoldbachCircleToolkit/RamareParityIdentityKit.lean) 的 `pan_double_moebius_goldbach_identity` 与 `pan_divisor_region_split` 完整形式化了该恒等式与区域划分；
   - [`MoebiusLogDivisorsKit`](../../../lean/GoldbachCircleToolkit/MoebiusLogDivisorsKit.lean) 提供配套的 Möbius-对数除数工具；
   - [`PARITY_BARRIERS_AND_2026_ROUTES`](../../PARITY_BARRIERS_AND_2026_ROUTES.md) 汇总了为何仅用 Kloosterman 分数界（`B13`）或直接打块素数标记（`B06`）仍无法击穿区域 $\mathcal{Q}$。

## 5. 已知勘误、边界局限与排雷警示

- **核心障碍 · 区域 $\mathcal{Q}$（$R_3$）直撞奇偶性屏障（`B05`）**：
  - 区域 $\mathcal{Q}$ 的绝对值平凡和量级约为 $\frac{1}{16} N (\log N)^4$（因为每对 $(b, b')$ 满足 $b, b' < \sqrt{N}$ 时 $d, d'$ 约有 $N/(b b')$ 量级组合，再乘 $\log d \log d'$），而目标主项仅 $\mathfrak{S}_2(N) N \asymp N$；
  - 因此证明 $R_3(N) = o(N)$ 要求在每个二进分块内对达 $N^c$ 的商变量 $b, b'$ **一致取得超过 $(\log N)^{-4}$ 的正负相消**，至今没有任何无条件或 GRH 方法接近此门槛。
- **Kloosterman 屏障（`B13`）**：即便在 $d b + d' b' = N$ 的 Kloosterman 分数估计中假设处处平方根相消，也仅能覆盖 $\beta + 2\beta' > 1$（当 $b, b' \le N^{1/3}$ 时变量对数多于方程解数），仍留有核心盲区。
- **主项边界的解析细节**：严格在阈值 $D = \sqrt{N}$ 处，无条件 Bombieri–Vinogradov 因损失 $(\log N)^{-B(A)}$ 尚不能覆盖完整 $\min(d, d') \le \sqrt{N}$，需引入平滑截断或 GRH 处理 $N^{1/2}(\log N)^{-B} < d \le N^{1/2}$ 窄带。

## 纸笔核查记录

- **核查日期 / 审校者**：`2026-12-04` · Wave 2 Batch A 纸笔核查（zbMATH `Zbl 0524.10041` + 本仓 Lean 4 `RamareParityIdentityKit` 源码核对 + `verify_batch_a.py` 在 $N \le 2000$ 精确复算与区域 $\mathcal{Q}$ 量级验证）
- **8 项必检结论**：
  - `quantifiers_uniformity`: `PASS` — 恒等式对一切 $N \ge 2$ 精确成立；
  - `log_and_boundary_terms`: `PASS` — $d=1$ 因 $\log 1 = 0$ 自动消失，$b, b' \ge 1$ 准确对应 $1 \le n \le N-1$；
  - `sign_and_parity`: `CAVEAT` — 代数符号 $(-1)(-1) = +1$ 精确无误，但困难区域 $R_3$（区域 $\mathcal{Q}$）实质受困于筛法奇偶性屏障（`B05`）；
  - `effectiveness_clarity`: `CAVEAT` — 恒等式本身无常数，但将 $R_1+R_2$ 提取为主项需分布水平/GRH，且 $R_3$ 尚未解决；
  - `circularity_hidden_assumptions`: `PASS` — 原文诚实表述为「新尝试/归约」，未虚报证明哥德巴赫猜想；
  - `scaling_edge_cases`: `PASS` — 区域 $\mathcal{Q}$ 绝对值平凡界量级 $N(\log N)^4 / 16$ 与实测严格一致；
  - `citation_and_errata`: `PASS` — 经典中文原刊论文（*Chinese Ann. Math.* 3 (1982), 555–560），核心恒等式无勘误；
  - `empirical_or_formal_check`: `PASS` — `verify_batch_a.py` 独立复算实测（$D = \lfloor\sqrt{N}\rfloor$）：
    - $N = 100$ ($D = 10$)：$G(100) = 162.078$，$R_1+R_2+Q = 162.078$（误差 `2.84e-14`）；$R_1+R_2 = 88.34$，$Q(R_3) = +73.73$，$Q_{\text{abs}} = 1444.3$ vs $N(\log N)^4/16 = 2811.0$；
    - $N = 500$ ($D = 22$)：$G(500) = 865.263$（误差 `0.00e+00`）；$R_1+R_2 = 1083.36$，$Q(R_3) = -218.10$，$Q_{\text{abs}} = 27{,}061.8$ vs `46,612.8`；
    - $N = 1000$ ($D = 31$)：$G(1000) = 1880.070$（误差 `0.00e+00`）；$R_1+R_2 = 1861.29$，$Q(R_3) = +18.78$，$Q_{\text{abs}} = 90{,}753.8$ vs `142,307.5`；
    - $N = 2000$ ($D = 44$)：$G(2000) = 3422.993$（误差 `0.00e+00`）；$R_1+R_2 = 4377.73$，$Q(R_3) = -954.74$，$Q_{\text{abs}} = 271{,}979.3$ vs `417,225.3`（直观显示剧烈正负相消与 $Q_{\text{abs}} / G(N) \approx 79.5\times$ 的巨大障碍）；
    - 形式化交叉验证：本仓 `RamareParityIdentityKit.pan_double_moebius_goldbach_identity` 与 `pan_divisor_region_split` 已通过纯 Mathlib Lean 4.36.0 审核。

## 7. L3 正文与源码获取指引

- zbMATH 书目页：`https://zbmath.org/0524.10041`（*Chinese Annals of Mathematics* 3 (1982), no. 4, 555–560）。
- 本仓关联形式化与排雷图谱：[`lean/GoldbachCircleToolkit/RamareParityIdentityKit.lean`](../../../lean/GoldbachCircleToolkit/RamareParityIdentityKit.lean)、[`docs/PARITY_BARRIERS_AND_2026_ROUTES.md`](../../PARITY_BARRIERS_AND_2026_ROUTES.md)。
- 查询获取计划：`python scripts/lit_fetch.py --id pan-1982-new-attempt-goldbach`（非营利 MIT/Apache-2.0 兼容独立摘要，不镜像原始 PDF）。
