# Primes in arithmetic progressions to large moduli (`bfi-1986-primes-large-moduli`)

## 1. 元信息与适用定位

- **规范 ID**：`bfi-1986-primes-large-moduli`
- **轨道 / 类型**：`classic` / `journal_paper`
- **作者与出处**：Enrico Bombieri, John B. Friedlander, Henryk Iwaniec，*Acta Mathematica* 156 (1986), 203–251（`DOI: 10.1007/bf02399204` · `Zbl 0588.10042` · [`EuDML 164255`](https://eudml.org/doc/164255)）
- **核查裁决**：`VERIFIED_WITH_CAVEATS`（首次突破 Bombieri–Vinogradov $\theta = 1/2$ 平方根屏障的里程碑论文；但面向二元哥猜须严守三大排雷边界：固定剩余类 $a \neq 0$ 限制 `B13`、良因子化权要求、以及非有效 Siegel–Walfisz 常数）
- **核心假设**：无条件（`unconditional`），常数**非有效**（`constants_effective: false`）
- **关联本仓障碍与模块**：[`B13-kloosterman-fractions-and-level-gt-half`](../../route_barriers_2026.json)、[`B05-pan-double-moebius-region-Q`](../../route_barriers_2026.json) · [`DWellFactorizationKit`](../../../lean/GoldbachCircleToolkit/DWellFactorizationKit.lean)、[`KloostermanDispersionKit`](../../../lean/GoldbachCircleToolkit/KloostermanDispersionKit.lean)、[`KuznetsovHeckeAbstractKit`](../../../lean/GoldbachCircleToolkit/KuznetsovHeckeAbstractKit.lean)、[`WeilDispersionKit`](../../../lean/GoldbachCircleToolkit/WeilDispersionKit.lean)、[`CongruenceVarianceCircleKit`](../../../lean/GoldbachCircleToolkit/CongruenceVarianceCircleKit.lean)

## 2. 核心问题与一页导读

经典 Bombieri–Vinogradov 定理确立了素数在等差数列中的平均分布水平 $\theta = 1/2$（即模长 $q \le x^{1/2}/(\log x)^B$），而超越 $1/2$ 曾被视为解析数论的「平方根壁垒」。Bombieri–Friedlander–Iwaniec (1986) 首次无条件击穿这一壁垒：对**固定非零剩余类 $a \neq 0$**，将 Linnik 色散法、素数的双线性 Type-II 分解与 Deshouillers–Iwaniec 的 Kloosterman 和谱理论（基于 Kuznetsov 迹公式与自守形式谱估计）深度融合，证明对良因子化筛权（well-factorable weights），平均分布水平可一路推进至 $\theta = 4/7 - \varepsilon$（较 $1/2$ 净增 $1/14$），从而重塑了现代筛法与大模素数分布的理论版图。

## 3. 可复用定理与引理清单

- **良因子化权重下的 $\theta = 4/7 - \varepsilon$ 分布定理（BFI 主定理骨架）**：固定非零整数 $a \neq 0$，对任意 $A > 0$ 与 $\varepsilon > 0$，设 $Q \le x^{4/7 - \varepsilon}$，且 $\lambda(q)$ 为水平 $Q$ 的**良因子化函数**（well-factorable of level $Q$，即对任意 $Q_1 Q_2 = Q$ 均可拆为两个因子支持在 $q_1 \le Q_1, q_2 \le Q_2$ 的 Dirichlet 卷积），则
  $$\sum_{\substack{q \le Q \\ (q, a) = 1}} \lambda(q)\left(\psi(x; q, a) - \frac{x}{\varphi(q)}\right) \ll_{a, A, \varepsilon} \frac{x}{(\log x)^A}.$$
- **一般三元/双线性卷积色散估计**：对形如 $\alpha * \beta$ 或三元卷积的算术序列，通过 Cauchy–Schwarz 展开色散平方并调用 Deshouillers–Iwaniec 关于不完全/加权 Kloosterman 和的多线性谱相消界，在 $Q > x^{1/2}$ 处实现幂次节省。
- **与本仓 Lean 模块直接对应的可复用抽象**：
  - [`DWellFactorizationKit`](../../../lean/GoldbachCircleToolkit/DWellFactorizationKit.lean)（`greedy_two_bucket_factorization`, `greedy_three_bucket_factorization`, `IsDWell`）：形式化了良因子化（含三重良因子化）的贪心分桶组合引理；
  - [`KloostermanDispersionKit`](../../../lean/GoldbachCircleToolkit/KloostermanDispersionKit.lean)（`kloostermanSum_mul_of_coprime`, `kloostermanSum_sq_sum_eq`, `polya_vinogradov_primitive`）、[`KuznetsovHeckeAbstractKit`](../../../lean/GoldbachCircleToolkit/KuznetsovHeckeAbstractKit.lean) 与 [`WeilDispersionKit`](../../../lean/GoldbachCircleToolkit/WeilDispersionKit.lean)（`kloosterman1926_two_sevenths_margin`, `weil_one_third_and_two_fifths_margin`）：提供 Kloosterman 和与色散法的纯 Mathlib 抽象层。

## 4. 核心证明思路与形式化切入点

1. **组合恒等式拆分为 Type I / II / III**：利用 Heath-Brown / Vaughan 型恒等式将 $\Lambda(n)$ 拆解为大变量平滑段（Type I）与多段双线性卷积（Type II/III）。
2. **Linnik 色散法 + 良因子化劈模**：把模 $q$ 依良因子化拆成 $q = r s$，在色散展开中保留因子 $s$ 于外层求和，对内层做 Poisson 求和，从而浮现含模逆相位的 Kloosterman 分数和 $\sum e(a \bar{r}/s)$。
3. **谱理论（Deshouillers–Iwaniec / Kuznetsov）输入**：对多变量 Kloosterman 和借助 Maass 形式与全纯尖点形式的 Kuznetsov 迹公式获超 Weil 平方根平均相消，推动总模长突破 $x^{1/2}$ 至 $x^{4/7-\varepsilon}$。

## 5. 已知勘误、边界局限与排雷警示

- **核心哥德巴赫排雷警示（[`B13-kloosterman-fractions-and-level-gt-half`](../../route_barriers_2026.json)）**：
  - BFI 全部超 $1/2$ 结果（及后续 Maynard 2020/2025、Lichtman、Pascadi 的改进）**严格要求剩余类 $a \neq 0$ 固定**（隐含常数随 $a$ 增长，或至多允许极小 $|a| \le x^\varepsilon$）；
  - 在二元哥德巴赫问题 $N = p + p'$ 或潘承洞区域 $Q$（[`B05-pan-double-moebius-region-Q`](../../route_barriers_2026.json)）中，等差数列同余条件为 $p \equiv N \pmod q$，即**剩余类 $a = N$ 与模尺度同级增长**！此时色散展开中出现的 Kloosterman 分数和相位含大因子 $N$，Deshouillers–Iwaniec 谱界所依赖的移位规模与约化完全破坏，超 $1/2$ 水平指数瞬间塌缩回经典屏障内。**严禁在任何二元哥猜路线中无条件套用 BFI 的 $\theta = 4/7$！**
- **良因子化权重限制**：$\theta = 4/7 - \varepsilon$ 必须搭配良因子化筛权（如 Rosser–Iwaniec 线性筛权），对绝对值求和 $\sum_{q \le Q} |\psi(x;q,a) - x/\varphi(q)|$ 或任意有界符号序列并不自动成立。
- **非有效常数**：对小模段的控制依赖 Siegel–Walfisz 定理，因而隐含常数与起始阈值均非有效。

## 纸笔核查记录

- **核查日期 / 审校者**：`2026-12-04` · Wave 3A 纸笔核查（DOI `10.1007/bf02399204` / `Zbl 0588.10042` / `EuDML 164255` + `B13`/`B05` 适用边界审计 + Python 指数边界复算）
- **8 项必检结论**：
  - `quantifiers_uniformity`: `CAVEAT` — 对固定非零 $a \neq 0$ 严谨成立，但**不对大剩余类 $a = N$ 一致**，这是二元哥猜 `B13` 障碍的根源；
  - `log_and_boundary_terms`: `PASS` — 任意幂次对数节省 $O_{a,A,\varepsilon}(x/(\log x)^A)$ 精确无误；
  - `sign_and_parity`: `PASS` — 良因子化权重求和允许符号相消以突破 $1/2$，不违背筛法奇偶性原理；
  - `effectiveness_clarity`: `CAVEAT` — 底层调用 Siegel–Walfisz，常数非有效；
  - `circularity_hidden_assumptions`: `PASS` — 纯无条件证明（调用 Deshouillers–Iwaniec 1982 无条件谱界，不依赖 Ramanujan–Petersson 猜想）；
  - `scaling_edge_cases`: `CAVEAT` — $4/7 - \varepsilon$ 严格要求良因子化权且固定 $a$；任意权或大 $a$ 下界退化；
  - `citation_and_errata`: `PASS` — 经典 *Acta Math.* 156 发表稿，与后续 BFI II (*Math. Ann.* 1987)、BFI III (*JAMS* 1989) 体系清晰衔接；
  - `empirical_or_formal_check`: `PASS` — Python (`verify_batch_3a.py`) 指数与边界核对：
    - BFI 良因子化分布水平 $\theta = 4/7 = 0.571429$，较 Bombieri–Vinogradov $\theta = 1/2 = 0.500000$ 净增益 $+1/14 = +0.071429$；
    - 对比二元哥猜 `B13` 区域 $Q$ 的 Kloosterman 覆盖条件 $\beta + 2\beta' > 1$：在对称角 $\beta = \beta' = 1/3$ 处恰得 $\beta + 2\beta' = 1.000000$（卡在等号死线，无法严格大于 $1$）；
    - 本仓已以纯 Mathlib 形式化支撑 BFI 方法论的四个基础抽象模块：`DWellFactorizationKit`、`KloostermanDispersionKit`、`KuznetsovHeckeAbstractKit`、`WeilDispersionKit`。

## 7. L3 正文与源码获取指引

- 官方历史数字图书馆 EuDML 开放访问：`https://eudml.org/doc/164255`
- 官方 DOI 与书目索引：`https://doi.org/10.1007/bf02399204` · `https://zbmath.org/0588.10042`（查询下载计划：`python scripts/lit_fetch.py --id bfi-1986-primes-large-moduli`）。
