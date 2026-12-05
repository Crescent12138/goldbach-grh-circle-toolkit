# An Improved Estimate for Discrete L⁸ Restriction on the Cubic Curve (`lai-wu-2026-cubic-l8-restriction`)

## 1. 元信息与适用定位

- **规范 ID**：`lai-wu-2026-cubic-l8-restriction`
- **轨道 / 类型**：`frontier` / `preprint`
- **作者与出处**：Xudong Lai（哈工大数学研究院 / 郑州高等研究院）、Hongxu Wu（哈工大）。arXiv:**2611.32210**v1 [math.CA]，2026-11-24，46 页 1 图，MSC 42B25 / 42B20（按 arXiv 元数据）。截至 2026-12-05 无期刊版、无 DOI。
- **核查裁决**：`VERIFIED_WITH_CAVEATS`（arXiv v1 HTML 全文逐字核对；预印本，未经同行评审）。
- **适用假设**（本节即「适用假设」栏）：
  1. $N$ 任意正整数，$b_1,\dots,b_N$ 为**任意复数**；积分域是**二维环面** $[0,1]^2$（变量 $x,y$ 各一个）。
  2. 曲线固定为 $(n,n^3)$（一般单项式曲线是文末的推广方向）；无条件。
  3. 常数 $C_\varepsilon$ 非显式，允许 $N^\varepsilon$；`constants_effective: false`。
- **证明输出（精确指数，本节即「证明输出」栏）**：

  | 陈述 | 指数 |
  | :--- | :--- |
  | Theorem 1.1：$I_8(b)\le C_\varepsilon N^{\frac12-\frac{1}{47500}+\varepsilon}\big(\sum_{n\le N}|b_n|^2\big)^4$ | $\mathbf{0.499978947\ldots}$ |
  | 取八次根（$L^8$ 范数形式）：$\lesssim_\varepsilon N^{\frac1{16}-\frac1{380000}+\varepsilon}\big(\sum|b_n|^2\big)^{1/2}$ | $0.0624973\ldots$ |
  | 此前最好（插值 $I_6^{1/2}I_{10}^{1/2}$）：$N^{\frac12+\varepsilon}$ | $0.5$ |
  | 猜想值：$N^{r/2-4+\varepsilon}$；$r=8$ 时指数 $0$ | $0$ |

  其中 $I_r(b)=\int_{[0,1]^2}\big|\sum_{n=1}^N b_n e(nx+n^3y)\big|^r\,dx\,dy$。
- **关联本仓模块**：[`WeylDifferencingHuaKit`](../../../lean/GoldbachCircleToolkit/WeylDifferencingHuaKit.lean)、[`PolynomialEnergyKit`](../../../lean/GoldbachCircleToolkit/PolynomialEnergyKit.lean)、[`CubicCurveFourfoldEnergyKit`](../../../lean/GoldbachCircleToolkit/CubicCurveFourfoldEnergyKit.lean)。

## 2. 核心问题与一页导读

对曲线 $(n,n^3)\subset\mathbb{Z}^2$，离散限制猜想（KdV 周期 Strichartz）断言 $I_r(b)\ll_{r,\varepsilon}N^{r/2-4+\varepsilon}(\sum|b_n|^2)^{r/2}$。$r=8$ 是**临界点**：猜想指数为 $0$，而此前只知道

$$I_8(b)\le I_6(b)^{1/2}I_{10}(b)^{1/2}\ll_\varepsilon N^{1/2+\varepsilon}\Big(\sum|b_n|^2\Big)^4,$$

因为 Hu–Li 给了 $r\ge14$（即 $I_6\ll N^{\varepsilon}(\sum|b|^2)^3$）、Hughes–Wooley 给了 $r=10$（$I_{10}\ll N^{1+\varepsilon}(\sum|b|^2)^5$）。本文把 $1/2$ 改进了**一个固定幂** $N^{-1/47500}$——改进极小，但它是 2026 年之前这条临界线上唯一的无条件前进。

**关键结构差异（必须先看清楚）**：这里的 $I_8$ 是**二维**量：积分域 $[0,1]^2$、正交性给出**两个**方程

$$I_8(\mathbf{1}_A)=\#\Big\{(a_1,\dots,a_4,c_1,\dots,c_4)\in A^8:\ \sum_j a_j=\sum_j c_j,\ \ \sum_j a_j^3=\sum_j c_j^3\Big\}.$$

我们的 $E_4$ 是**一维**量（只保留第二个方程）。因此这不是同一个对象，且方向上只有

$$I_8(\mathbf{1}_A)\ \le\ E_4(A),$$

即**他们的解集是我们解集的子集**。所以本文的上界**不约束** $E_4$，反过来我们的 A1 只能给出 $I_8$ 的弱界。这一条是本文 digest 的「引用边界」核心（见第 5 节）。

## 3. 可复用定理与引理清单

- **Theorem 1.1（主定理，逐字）**：对每个 $\varepsilon>0$ 存在 $C_\varepsilon>0$，使对每个正整数 $N$ 与一切复数 $b_1,\dots,b_N$，
  $$I_8(b)\le C_\varepsilon N^{\frac12-\frac{1}{47500}+\varepsilon}\Big(\sum_{n=1}^N|b_n|^2\Big)^4 .$$
- **Proposition 2.1（指示函数归约）**：若 $D>0$ 使**一切** $A\subseteq\{1,\dots,N\}$ 满足 $I_8(\mathbf{1}_A)\le D|A|^4$，则一切复系数满足
  $$I_8(b)\le D(1+\log N)^4\Big(\sum|b_n|^2\Big)^4 .$$
  于是只需证 (2.2)：对每个 $1/2-1/47500<\theta<1/2$，$I_8(\mathbf{1}_A)\le C_\theta N^{\theta}|A|^4$。
- **Proposition 2.2（大矩 ⟹ 支撑大小的二分）**：设 $13/27<\theta<1/2$、$A\subseteq\{1,\dots,N\}$ 非空。若 $I_8(\mathbf{1}_A)\ge N^{\theta}|A|^4$，则
  $$N^{\theta-o(1)}\le |A|\le N^{1-\theta+o(1)} .$$
  （Remark 2.3 说明：指数差 $1-2\theta>0$，所以这条二分本身不产生矛盾，必须再找更强的上下界。）
- **Proposition 2.5 / 2.6 / 2.8（整数弦点集与差集）**：大八阶矩强迫存在素数 $p$、尺度 $X$ 与一个「整数弦点集」$E\subseteq\{((a-b)/p,(a^3-b^3)/p)\}$，在短水平窗口内的子集 $B$ 满足 $|B-B|/|B|\le N^{153(1/2-\theta)+o(1)}$（上界）与 $|B-B|/|B|\ge C_\eta N^{-\eta}|B|^{1/31}$（下界）；Proposition 2.6 给出 $X,B$ 的尺度。
- **Proposition 5.1（差集小 ⟹ 结构）**：把 $|B|$ 用极大纤维、$(H/X)^r$ 与 $|B-B|/|B|$ 控制，指数 $2^r-1$——即 Petridis–Plünnecke 型的「小差集强迫结构」。
- **可复用步骤**（本节即「可复用步骤」栏）：
  1. **指示函数归约**（Prop 2.1）：任意复系数 $\to$ 指示函数，代价 $(1+\log N)^4$。这是本领域通用动作（与 H–W 的 Lemma 2.2 同型）。
  2. **「大矩 ⟹ 支撑被夹住」的二分**（Prop 2.2）：把一个纯矩估计问题转成「$|A|$ 只能落在 $N^{\theta}$ 与 $N^{1-\theta}$ 之间」的结构信息。这一招**不依赖二维性**，对我们的一维 $E_4$ 同样可用（只是要重算指数）。
  3. **整数弦 + 差集**：把和值相等翻译成弦点集，再用 $|B-B|$ 度量结构。
  4. **整数斜率的有限差分 + 整除估计 + additive cubes 计数**：给差集**下界**；对三次曲线取**五次差分**即与上界矛盾。
  5. **一般单项式曲线**：同一套论证可搬（作者明确说 "This argument applies to general monomial curves"）。

## 4. 核心证明思路与形式化切入点

**五命题结构**（§2 由五个命题推出主定理）：先归约到指示函数 → 假设 $I_8\ge N^\theta|A|^4$ → 用 Prop 2.2 夹住 $|A|$ → 找短窗口内差集小的整数弦点集 $B$ → 用五次有限差分 + 整除 + additive cubes 给 $|B-B|$ 下界 → 与 Prop 2.8 的上界矛盾 → 得 $\theta<1/2$ 可取，主定理成立。

**形式化难度（本节即「形式化难度」栏）**

- **我们已形式化的**：
  - [`WeylDifferencingHuaKit.hua_cubic_eighth_moment`](../../../lean/GoldbachCircleToolkit/WeylDifferencingHuaKit.lean)：整系数三次、全区间、**一个方程**的八阶矩 $\le(432+144T+24T^2)L^5$（显式常数）。
  - [`CubicCurveFourfoldEnergyKit.two_dim_quad_energy_le`](../../../lean/GoldbachCircleToolkit/CubicCurveFourfoldEnergyKit.lean)：**双条件 4-vs-4**（即本文的 $I_8$ 在三次曲线、指示函数情形）$\le CM^{\varepsilon}|A|^5$，$A\subseteq[1,M]$，初等证明，已过三公理审计。
    **这是同一对象的另一条界**：对 $|A|\le N^{1/2-1/47500}$ 我们的 $|A|^5$ 界强于他们的 $N^{0.49998}|A|^4$，对 $|A|\gg N^{1/2}$ 则他们更强——两者互补，不矛盾。
  - [`CubicCurveThreefoldEnergyKit.cubic_curve_threefold_energy_le`](../../../lean/GoldbachCircleToolkit/CubicCurveThreefoldEnergyKit.lean)：双条件 3-vs-3 $\le CM^\varepsilon|A|^3$，以及 $J_4\le|A|^2J_3$ 的精确纤维恒等式。
- **差什么**：
  1. **本文的 $1/47500$ 型节省没有 Lean 化**：它来自「大矩 ⟹ 弦点集差集小 ⟹ 五次差分矛盾」这条组合–整除链条，涉及素数选取、模 $p$ 提升、以及 $\tau$ 型计数；本仓没有对应的「整数弦点集 / 差集下界」模块。
  2. **无理性**：$I_8$ 的二维积分/正交性本身可形式化（Hua 引擎已有单变量版本，双变量是同一套 `integral_norm_polySum_pow_eq_polyEnergy` 的推广），但真正的难点是 1 中的组合层。
  3. **一般复系数版**（Prop 2.1）需要 $(1+\log N)^4$ 的归约，可形式化但尚未做。

## 5. 已知勘误、边界局限与排雷警示

**引用边界（本节即「引用边界」栏，不能用它声称什么）**

1. **维度与方程数不可混用**：本文是 $\int_{[0,1]^2}$、**两条**方程（$\sum a=\sum c$ 且 $\sum a^3=\sum c^3$）。我们的 $E_4$ 是 $\int_{[0,1]}$、**一条**方程。解集包含关系只有 $I_8(\mathbf{1}_A)\le E_4(A)$ 一个方向，**不可直接互推**：他们的界不约束 $E_4$；我们的 A1/H–W 只能给 $I_8$ 的弱界。
2. **全区间对照**：$A=[1,N]$ 时，我们的一维 $E_4=N^{5+o(1)}$（H–W 引 Vaughan 的 $a\equiv1$ 尖锐界，见 [`hughes-wooley-2022-*`](./hughes-wooley-2022-discrete-restriction-cubic.md)），而他们的二维 $I_8\le N^{4.49998+o(1)}$。两者**不矛盾**，因为 $I_8\le E_4$ 且 $4.49998<5$；但也不能用 $E_4=N^{5+o(1)}$ 去反驳他们的界——那是不同对象。
3. **不能用本文声称**「把一维 $E_4$ 改进到 $N^{1/2}$」、更不能用它声称「任意子集 $E_4\le M^{\varepsilon}|A|^4$」或「A1」。本文的 $N^{1/2-\varepsilon_0}$ 是**二维** $I_8$ 的指数。五篇文献都不覆盖任意子集上的 $E_4$，这正是缺口。
4. **改进极小**：相对节省是 $N^{-1/47500}$；对 $N=10^{47500}$ 才等于 10 倍。引用时不要写成「大幅改进」。
5. **预印本**：v1（2026-11-24）未经同行评审；文中 MSC 42B25/42B20 与本主题（指数和/离散限制，通常 11L07 / 42B25）不完全吻合，属 arXiv 元数据原样记录。若后续版本修改指数，本条目 `watch_for_updates: true`。
6. **指示函数的界不是任意系数的界**：(2.2) 只对 $\mathbf{1}_A$；到任意 $b$ 要付 $(1+\log N)^4$。

## 纸笔核查记录

- **核查日期 / 审校者**：`2026-12-05` · `lit-digests`（DeepSeek Harness 子代理）+ 人工纸笔复核（arXiv v1 HTML 全文逐字 + arXiv API 元数据 + Python 精确计数）。
- **核对对象**：arXiv:2611.32210v1 Abstract、§1 Theorem 1.1 与 (1.1)(1.2)(1.3)、§2 Prop 2.1 / (2.2) / (2.3) / Prop 2.2 / Remark 2.3 / Prop 2.5–2.8、§5 Prop 5.1。
- **8 项必检结论**：
  - `quantifiers_uniformity`：`PASS` — Theorem 1.1 对一切 $N$、一切复系数成立，$C_\varepsilon$ 只依赖 $\varepsilon$。
  - `log_and_boundary_terms`：`PASS` — $(1+\log N)^4$ 来自指示函数归约；$o(1)$ 在上下界里的方向（上界 $N^{o(1)}$、下界 $N^{-o(1)}$）文中明确。
  - `sign_and_parity`：`PASS` — 绝对值和计数，无符号问题。
  - `effectiveness_clarity`：`CAVEAT` — $C_\varepsilon$ 非显式，$1/47500$ 的「固定幂」不提供任何数值阈值。
  - `circularity_hidden_assumptions`：`PASS` — 无条件；不调用 GRH、不调用二维猜想；只调用全区间已知 $I_{10}$ 与 $I_6$（H–W / Hu–Li）。
  - `scaling_edge_cases`：`PASS` — $N$ 小时定理平凡（$N^{1/2-\delta}$ 与 $\lvert A\rvert^4$ 的平凡界相容）；Prop 2.2 要求 $13/27<\theta<1/2$ 与 $A$ 非空，边界写明。
  - `citation_and_errata`：`CAVEAT` — 预印本 v1，无期刊 DOI；MSC 记录异常（见第 5 节第 5 条）。
  - `empirical_or_formal_check`：`PASS`（有限规模）— 见下。
- **纸笔/数值复算**：
  1. 指数换算：$\frac12-\frac{1}{47500}=0.499978947368\ldots$；取八次根 $\frac1{16}-\frac1{380000}=0.062497368\ldots$，且 $8\times\frac1{380000}=\frac1{47500}$ ✓ 与「八次根」一致。
  2. 插值链条：$I_6$ 指数 $0$、$I_{10}$ 指数 $1$，$I_8\le I_6^{1/2}I_{10}^{1/2}$ 给 $\frac12\cdot0+\frac12\cdot1=\frac12$ ✓ 与 (1.3) 一致。
  3. 解集包含：两方程系统的解必满足 $\sum a^3=\sum c^3$，故 $I_8(\mathbf{1}_A)\le E_4(A)$ ✓。Python 精确计数（$A=[1,N]$）：$N=8$ 时 $I_8=70360\le E_4=70728$；$N=12$ 时 $I_8=432180\le E_4=535132$；比值 $I_8/E_4$ 从 $1.00$（$N\le5$）降到 $0.81$（$N=12$），单调下降，与「$I_8$ 比 $E_4$ 少一整个数量级」相容（小 $N$ 属预渐近阶段，不能从这组数读出渐近指数）。
  4. 与我们的形式化界对照：`two_dim_quad_energy_le` 给 $I_8\le CM^{\varepsilon}\lvert A\rvert^5$；与本文 $N^{0.49998}\lvert A\rvert^4$ 相较，在 $\lvert A\rvert\le N^{1/2-1/47500}$ 时前者更强、在 $\lvert A\rvert\gg N^{1/2}$ 时后者更强 ✓（代入即可，无隐藏常数问题之外的分歧）。
  5. 未重证定理，未跑 Lean。

## 7. L3 正文与源码获取指引

- arXiv 记录：`https://arxiv.org/abs/2611.32210`；PDF：`https://arxiv.org/pdf/2611.32210`；HTML（实验版）：`https://arxiv.org/html/2611.32210v1`。
- 本仓按需拉取：`python scripts/lit_fetch.py --id lai-wu-2026-cubic-l8-restriction`。
- 对照阅读：[`hughes-wooley-2022-discrete-restriction-cubic`](./hughes-wooley-2022-discrete-restriction-cubic.md)（$I_{10}$ 与一维 (4.2) 的出处）、[`cushman-demeter-wu-2026-threefold-energy`](./cushman-demeter-wu-2026-threefold-energy.md)（同为「任意子集 + 双条件」但走 interlacing 路线）。
