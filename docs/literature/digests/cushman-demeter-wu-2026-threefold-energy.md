# Near Optimal Three-fold Additive Energy Bound for Points on Convex Curves (`cushman-demeter-wu-2026-threefold-energy`)

## 1. 元信息与适用定位

- **规范 ID**：`cushman-demeter-wu-2026-threefold-energy`
- **轨道 / 类型**：`frontier` / `preprint`
- **作者与出处**：Adam Cushman、Ciprian Demeter、Shukun Wu（Indiana University Bloomington）。arXiv:**2608.12316**v3 [math.CA]（v1 2026-08-12，v2 2026-08-14，v3 2026-08-24），18–22 KB 量级、无期刊版、无 DOI。截至 2026-12-05 未发表。
- **核查裁决**：`VERIFIED_WITH_CAVEATS`（v3 全文逐字核对；预印本，未经同行评审）。
- **适用假设**（本节即「适用假设」栏）：
  1. $X\subset\mathbb{R}$ **任意有限集**（不要求良间隔、不要求格点、不要求算术结构）。
  2. $\gamma(t)=(t,f(t))$，$f$ **严格凸**（只作定性使用；结论中的常数**与 $\gamma$ 无关**）。
  3. 无条件；无 decoupling、无 Szemerédi–Trotter、无算术输入。
  4. 对象是**双条件**（向量等式 $\sum\gamma(x_i)=\sum\gamma(y_i)$ 即两条标量方程）的 3-vs-3 能量。
- **证明输出（精确指数，本节即「证明输出」栏）**：

  | 陈述 | 指数/常数 |
  | :--- | :--- |
  | Theorem 1.1：$J_3(\gamma(X))\le C_\varepsilon\lvert X\rvert^{3+\varepsilon}$ | $3+\varepsilon$，$C_\varepsilon$ 与 $\gamma$ 无关 |
  | 对角下界：$J_3\ge\lvert X\rvert^3$ | 故「$3+\varepsilon$」是 near-optimal |
  | 此前最好：$\lvert X\rvert^{7/2}$（BB15 圆 / BD15 抛物线 / Mud23 更广曲线类） | $3.5$ |
  | 插值推论 (1.4)：$J_k(\gamma(X))\ll_\varepsilon\lvert X\rvert^{2k-3+\varepsilon}$，$k\ge4$ | $2k-3+\varepsilon$ |
  | Corollary 1.3：圆上格点 $J_3(P_m)\ll_\varepsilon\lvert P_m\rvert^{3+\varepsilon}$ | $3+\varepsilon$ |
  | Theorem 1.6：凸序列 $\lvert A-A\rvert\ge c_\varepsilon\lvert A\rvert^{5/3-\varepsilon}$、$\lvert A+A\rvert\ge c_\varepsilon\lvert A\rvert^{8/5-\varepsilon}$ | $5/3$、$8/5$ |

  其中 $J_k(Y)=\#\{(y_1,\dots,y_{2k})\in Y^{2k}:\sum_{i\le k}y_i=\sum_{i>k}y_i\}$（(1.1)）。
- **关联本仓模块**：[`CubicCurveThreefoldEnergyKit`](../../../lean/GoldbachCircleToolkit/CubicCurveThreefoldEnergyKit.lean)（三次曲线情形的独立初等 Lean 证明）、[`CubicCurveFourfoldEnergyKit`](../../../lean/GoldbachCircleToolkit/CubicCurveFourfoldEnergyKit.lean)（$J_4\le\lvert A\rvert^2J_3$ 与双条件 4-vs-4 的 $\lvert A\rvert^5$ 界）。

## 2. 核心问题与一页导读

对曲线 $\gamma(t)=(t,f(t))$（$f$ 严格凸）上的点集 $\gamma(X)$，$J_3$ 数的是「三点和相等」的六元组。对角解给出 $\lvert X\rvert^3$，故**立方**就是自然目标；本文证明 $J_3\ll_\varepsilon\lvert X\rvert^{3+\varepsilon}$，把 30 年来的 $7/2$ 一次拉到 near-optimal。

三个要点：

1. **去掉了「良间隔」假设**。decoupling（BD15）只能在 $\delta$-分离、$\operatorname{diam}(X)=\lvert X\rvert^{O(1)}$ 时把 $\delta^{-\varepsilon}$ 损失吸收掉；本文对**任意**有限 $X$ 成立，因此能处理圆上格点 $\sqrt{m}\mathbb{S}^1$（$\operatorname{diam}\sim\sqrt{m}$ 而 $\lvert P_m\rvert\ll m^{\varepsilon}$，decoupling 给不出 $J_3(P_m)\ll\lvert P_m\rvert^{3+\varepsilon}$）。
2. **方法换了维度**：不再用尺度/关联几何，而用**顺序**（interlacing / Karamata）+ 递推 + $L^2$ 正交，迭代到 $3+\varepsilon$。作者原话：「Order, rather than scale or incidence geometry, is the key input」。
3. **对我们的意义**：它是「任意子集 + 凸曲线 + 双条件」的最好模板，也是我们 `CubicCurveThreefoldEnergyKit` 的文献对锚点；但它**不是**一个方程的能量，不能直接搬到 $E_4$。

## 3. 可复用定理与引理清单

- **Lemma 2.4（Karamata 不等式）**：$a,b$ 为两个不同的单调递减序列，$f$ 严格凸；若 $a$ 受控于 $b$（majorize），则 $\sum_i f(a_i)>\sum_i f(b_i)$。
- **Lemma 2.5（Interlacing，核心几何引理）**：设 $(x,y,z)$、$(x',y',z')$ 严格递增，且 $\gamma(x)+\gamma(y)+\gamma(z)=\gamma(x')+\gamma(y')+\gamma(z')$。若 $x<x'$，则
  $$x<x'<y'<y<z<z' .$$
  证明只用了两坐标相等 + Karamata（把 $(z,y,x)$ 与 $(z',y',x')$ 比较）。**这是全文的引擎**：它把「等和三元组」集合压成一个交错结构。
- **Theorem 1.1**：对每个 $\varepsilon>0$ 存在 $C_\varepsilon$，使对每个有限 $X\subset\mathbb{R}$ 与每个严格凸 $\gamma$，$J_3(\gamma(X))\le C_\varepsilon\lvert X\rvert^{3+\varepsilon}$；$C_\varepsilon$ 与 $\gamma$ 无关。
- **Corollary 1.3**：对每个有限 $P\subset\mathbb{S}^1$，$J_3(P)\ll_\varepsilon\lvert P\rvert^{3+\varepsilon}$；特别地 $J_3(P_m)\ll_\varepsilon\lvert P_m\rvert^{3+\varepsilon}$（$P_m$ 为 $\sqrt{m}\mathbb{S}^1$ 上的格点），这解决了 Krishnapur–Kurlberg–Wigman / Bombieri–Bourgain 的相关猜想。
- **(1.4)**：$J_k(\gamma(X))\ll_\varepsilon\lvert X\rvert^{2k-3+\varepsilon}$（$k\ge4$，由 Theorem 1.1 插值）。$k=3$ 时 $2\cdot3-3=3$，与 Theorem 1.1 自洽；它确认了 Bourgain–Demeter Question 2.13 / Conjecture 1.2 在 $n=2$（抛物线）的情形，并给出两类格点例子说明 $2k-3$ 尖锐。
- **Theorem 1.6**：凸序列 $A$（$a_{k+1}-a_k>a_k-a_{k-1}$）满足 $\lvert A-A\rvert\ge c_\varepsilon\lvert A\rvert^{5/3-\varepsilon}$、$\lvert A+A\rvert\ge c_\varepsilon\lvert A\rvert^{8/5-\varepsilon}$，改进了 Cus25 的 $8/5+1/3440$ 与 $46/29$，向 Erdős–Hegyvári 猜想 $\min\{\lvert A+A\rvert,\lvert A-A\rvert\}\gg_\varepsilon\lvert A\rvert^{2-\varepsilon}$ 靠近。
- **可复用步骤**（本节即「可复用步骤」栏）：
  1. **把相等和翻译成交错**（Lemma 2.5）：这是整套论证的唯一几何输入，且只依赖 $f$ 的严格凸性（定性），因此**可搬到任何严格凸曲线**，包括 $(\phi(x),\phi'(x))$ 型参数化。
  2. **秩–间隙坐标**：用 $\operatorname{rk}_X$、$\operatorname{gap}_X(u,v)$ 把「平移量」离散化，把 $J_3$ 的界转成翻译计数 $T_X(D)$ 的递推。
  3. **$L^2$ 正交 + 有序弦锥**：在等和纤维内用 Fourier 正交分离「有序弦」，得到递推的乘性增益。
  4. **递推迭代**：反复代入直到 $3+\varepsilon$（不是一次 decoupling 的多尺度分析）。
  5. **能量 $\to$ 和集下界**：用 $J_3$ 的上界反推凸序列 $\lvert A\pm A\rvert$ 的下界（Theorem 1.6 的套路），这一步与我们的「$E_4$ 与 $\lvert A+A\rvert$」方向**相反**，值得单独记：它说明「能量上界 ⟹ 和集下界」是这套工具的常见用法。

## 4. 核心证明思路与形式化切入点

**主线**：$X=\{t_1<\dots<t_N\}$ 排序 → 用秩/间隙把三和相等化归为「有序弦」的交错 → 把 $J_3$ 写成 $\sum_D T_X(D)^2$ 型（$D$ 为平移/间隙参数）→ 用 $L^2$ 正交给 $T_X(D)$ 的递推上界 → 迭代递推得 $J_3\ll\lvert X\rvert^{3+\varepsilon}$。作者明确指出：若只用 Szemerédi–Trotter 型「一条严格凸曲线的平移」定理，只能到 $\lvert X\rvert^{10/3}$；交错 + 递推才是把指数压到 $3$ 的关键。

**形式化难度（本节即「形式化难度」栏）**

- **我们已形式化的**：
  - [`CubicCurveThreefoldEnergyKit.cubic_curve_threefold_energy_le`](../../../lean/GoldbachCircleToolkit/CubicCurveThreefoldEnergyKit.lean)：对任意整系数三次 $P$（$\deg P=3$）、任意 $M\ge2$、任意 $A\subseteq[1,M]$，
    $$\#\{(x,y)\in(A^3)^2:\ \textstyle\sum x_i=\sum y_i\ \wedge\ \sum P(x_i)=\sum P(y_i)\}\le C M^{\varepsilon}\lvert A\rvert^3,$$
    即本文 Theorem 1.1 在**三次曲线**情形的独立初等证明（分层 + 层除子引擎，不依赖 interlacing，也未抄原文）。已过纯 Mathlib 三公理审计。
  - [`CubicCurveFourfoldEnergyKit.J4_le_sq_mul_J3`](../../../lean/GoldbachCircleToolkit/CubicCurveFourfoldEnergyKit.lean)：精确纤维恒等式 $J_4\le\lvert A\rvert^2J_3$，及双条件 4-vs-4 的 $CM^{\varepsilon}\lvert A\rvert^5$ 界（这是本文 (1.4) 在 $k=4$、三次曲线情形的对应物，但并非由本文插值得到）。
- **差什么**：
  1. **一般严格凸 $f$（非常数多项式）**：我们的证明只对三次 $P$ 成立，且常数依赖 $P$ 的系数（经 $C_G(P)$）；本文的常数**与 $\gamma$ 无关**，这一点我们的初等分层法给不出。
  2. **interlacing / Karamata 引擎本身没有 Lean 化**：Lemma 2.5 是一个纯序关系 + 严格凸性的命题，形式化难度中等（需要有序三元组的重排与 Karamata 的有限版本），但本仓没有对应模块；它是把结论从「三次」推到「任意凸」的唯一通道。
  3. **递推+迭代**（秩–间隙坐标、$T_X(D)$ 的乘性递推）完全没有形式化；这是本文真正的技术核心，也是最多页的部分。
  4. **Corollary 1.3（圆上格点）与 Theorem 1.6（凸序列和集下界）**未形式化。

## 5. 已知勘误、边界局限与排雷警示

**引用边界（本节即「引用边界」栏，不能用它声称什么）**

1. **对象是 3-vs-3 双条件，不是我们的 $E_4$**：$J_3$ 是 $\sum\gamma(x_i)=\sum\gamma(y_i)$，即**两条**标量方程；$E_4$ 是**一条**方程（只 $\sum\phi$ 相等）。两者不可互推：本文的上界不约束 $E_4$；反过来 $E_4$ 的界也只能给 $J_3$ 的弱界（$J_3\le E_4$ 型的包含只对**同阶**对象成立，3-vs-3 与 4-vs-4 之间没有这种包含）。
2. **不能声称本文给出了任意子集上的 $E_4$**：它确实是「任意有限 $X$」（无良间隔要求），但对象是凸曲线上的双条件 3 重能量。**这 5 篇文献都不覆盖任意子集上的 $E_4$**，本文是其中「最接近任意子集」的一篇，也是最容易被误读的一篇。
3. **不能声称 $\varepsilon$ 可去掉**：作者明说抛物线的格点情形「至少需要 $\log\lvert X\rvert$ 损失」，尖锐形式可能依赖 $\gamma$。所以不能写「$J_3\ll\lvert X\rvert^3$」。
4. **不能声称常数显式**：$C_\varepsilon$ 只保证存在，且只保证与 $\gamma$ 无关；没有任何数值。
5. **$J_4\le\lvert A\rvert^2J_3$ 是我们自己的引理，不是本文的**：本仓 `CubicCurveFourfoldEnergyKit` 头部已声明这一点；引用时必须分开写。
6. **预印本**：v3（2026-08-24）仍在更新；若后续版本改动指数或常数依赖，本条目 `watch_for_updates: true`。

## 纸笔核查记录

- **核查日期 / 审校者**：`2026-12-05` · `lit-digests`（DeepSeek Harness 子代理）+ 人工纸笔复核（arXiv v3 全文逐字 + arXiv API 元数据 + 本仓 Lean 陈述对照）。
- **核对对象**：arXiv:2608.12316v3 摘要、§1.1 Theorem 1.1 / (1.2) / 注（常数与 $\gamma$ 无关）/ (1.4)、§1.1.2 Corollary 1.3、§1.1.3 Definition 1.4 / Conjecture 1.5 / Theorem 1.6、§1.2 关键思路、§2 Lemma 2.4 / Lemma 2.5。
- **8 项必检结论**：
  - `quantifiers_uniformity`：`PASS` — Theorem 1.1 的 $C_\varepsilon$ 与 $X$、$\gamma$ 均无关；对一切有限 $X$ 成立。
  - `log_and_boundary_terms`：`PASS` — 只有 $\lvert X\rvert^{\varepsilon}$；作者还指出抛物线上 $\log$ 损失不可避免（边界明确）。
  - `sign_and_parity`：`PASS` — 全是计数与 $\sum\gamma$ 的向量等式，无符号问题。
  - `effectiveness_clarity`：`CAVEAT` — 常数非显式；递推中的隐含常数未追踪。
  - `circularity_hidden_assumptions`：`PASS` — 不调用 decoupling、不调用单位距离猜想；只用 Karamata（初等）。
  - `scaling_edge_cases`：`PASS` — $\lvert X\rvert=1,2$ 平凡；$\lvert X\rvert\to\infty$ 时 $3+\varepsilon$ 与 $7/2$ 的改进明确。
  - `citation_and_errata`：`CAVEAT` — 预印本 v3；无期刊 DOI；作者对「之前最好 $7/2$」的三条出处（BB15/BD15/Mud23）已在原文注明，未逐篇复核。
  - `empirical_or_formal_check`：`PASS`（形式化交叉）— 本仓三次情形的独立 Lean 证明与 Theorem 1.1 的陈述一致（$C M^{\varepsilon}\lvert A\rvert^3$，$A\subseteq[1,M]$），可作为「三次子情形已机器验证」的证据；一般凸情形未形式化。
- **纸笔/数值复算**：
  1. 对角下界：每个 $x$ 给出 $(x,x,x)=(x,x,x)$，故 $J_3\ge\lvert X\rvert^3$ ✓，所以 $3+\varepsilon$ 是最优阶（差 $\varepsilon$）。
  2. (1.4) 的自洽性：$k=3$ 时 $2k-3=3$ ✓ 与 Theorem 1.1 一致；$k=4$ 时 $2k-3=5$，而平凡上界是 $\lvert X\rvert^{2k-2}=\lvert X\rvert^6$，确有改进。
  3. 指数比较：$7/2=3.5>3$ ✓；Theorem 1.6 的 $5/3=1.6667$、$8/5=1.6$，分别优于 Cus25 的 $8/5+1/3440\approx1.60029$ 与 $46/29\approx1.5862$，且都低于猜想值 $2$ ✓。
  4. 与 Lai–Wu 的对照（见 [`lai-wu-2026-*`](./lai-wu-2026-cubic-l8-restriction.md)）：两者都处理「任意子集 + 双条件」，但本文是 3-vs-3 的**最优阶**，La–Wu 是 4-vs-4 的**临界指数** $1/2$；本文的 interlacing 不适用于 4-vs-4（等四元和没有 Lemma 2.5 那样的强制交错），这正是两个问题的分水岭。
  5. 未重证定理；本仓 Lean 只覆盖三次子情形。

## 7. L3 正文与源码获取指引

- arXiv 记录：`https://arxiv.org/abs/2608.12316`；PDF：`https://arxiv.org/pdf/2608.12316v3`；HTML（实验版）：`https://arxiv.org/html/2608.12316v3`。
- 本仓按需拉取：`python scripts/lit_fetch.py --id cushman-demeter-wu-2026-threefold-energy`。
- 本仓形式化对照：[`CubicCurveThreefoldEnergyKit`](../../../lean/GoldbachCircleToolkit/CubicCurveThreefoldEnergyKit.lean) 与 [`CubicCurveFourfoldEnergyKit`](../../../lean/GoldbachCircleToolkit/CubicCurveFourfoldEnergyKit.lean)。
- 对照阅读：[`lai-wu-2026-cubic-l8-restriction`](./lai-wu-2026-cubic-l8-restriction.md)、[`hughes-wooley-2022-discrete-restriction-cubic`](./hughes-wooley-2022-discrete-restriction-cubic.md)。
