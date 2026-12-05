# Efficient Congruencing in Ellipsephic Sets: The Quadratic Case (`biggs-2021-ellipsephic-quadratic-congruencing`)

## 1. 元信息与适用定位

- **规范 ID**：`biggs-2021-ellipsephic-quadratic-congruencing`
- **轨道 / 类型**：`classic` / `journal_paper`
- **作者与出处**：Kirsti D. Biggs（Mathematical Sciences, University of Gothenburg / Chalmers）。*Acta Arithmetica* **200** (2021), no. 4, 331–348；DOI `10.4064/aa191216-8-2`（Crossref 记录：Institute of Mathematics, Polish Academy of Sciences，卷 200、期 4、页 331–348）。预印本 arXiv:**1912.04338**v2 [math.NT]（v1 2019-12-09，v2 2023-09-02）。MSC 11A63 / 11D45 / 11L07 / 11P55。
- **核查裁决**：`VERIFIED_WITH_CAVEATS`（Acta Arith 的 DOI/卷期页经 Crossref 核对；正文陈述按 arXiv v2 HTML 全文逐字核对；**不是** general case 那篇）。
- **适用假设**（本节即「适用假设」栏）：
  1. $p>2$ 为素数，$t\ge2$ 为整数，$\delta>0$ 为实数；数字集 $A_p\subset[0,p-1]$ 满足 $2\le\lvert A_p\rvert\le p-1$。
  2. **$E_t(\delta)$ 性质**（核心假设）：对某个 $t\ge2$、$\delta>0$，一致地有
     $$\#\{(a_1,\dots,a_t)\in A_p^t:\ a_1+\cdots+a_t=n\}\ \ll\ p^{\delta}\qquad(\forall n,\ \forall p).$$
     $E_t^*$-集指上式对**一切** $\delta>0$ 成立。
  3. $\mathcal{E}=\mathcal{E}_p^A$ 为「基 $p$ 数字全部取自 $A_p$」的 ellipsephic 集；$\mathcal{E}(X)=\mathcal{E}\cap[1,X]$，$Y=\lvert\mathcal{E}(X)\rvert$。
  4. 对象是**二次 Vinogradov 系统**（$k=2$，两条方程 $\sum x_i=\sum y_i$、$\sum x_i^2=\sum y_i^2$），$s\ge3t$；系数 $\mathfrak{a}_x$ 任意复。
  5. 无条件；常数非显式（$X^{3\delta+\varepsilon}$ 型）；`constants_effective: false`。
- **证明输出（精确指数，本节即「证明输出」栏）**：

  | 陈述 | 指数 |
  | :--- | :--- |
  | Theorem 1.2（$(p,t,\delta)$-集，$s\ge3t$）：$J_s(X)\ll Y^{s-3t}X^{3\delta+\varepsilon}\big(\sum_{x\in\mathcal{E}(X)}\lvert\mathfrak{a}_x\rvert^2\big)^s$ | $Y^{s-3t}$ |
  | Theorem 1.2（$(p,t)^*$-集）：$J_s(X)\ll Y^{s-3t}X^{\varepsilon}\big(\sum\lvert\mathfrak{a}_x\rvert^2\big)^s$ | 同上，$X^{3\delta}\to X^{\varepsilon}$ |
  | $s\le3t$（Hölder）：$J_s(X)\ll X^{\delta s/t+\varepsilon}\big(\sum\lvert\mathfrak{a}_x\rvert^2\big)^s$ | $X^{\delta s/t}$ |
  | Corollary 1.3（Theorem 1.1）：$I_s(X)\ll X^{3\delta+\varepsilon}(Y^s+Y^{2s-3t})$ | 同上 |
  | 此前最好（Bourgain）：$J_s\ll Y^{s-3}X^{\varepsilon}\big(\sum\lvert\mathfrak{a}_x\rvert^2\big)^s$，$s\ge3$ | $Y^{s-3}$ |

  其中 $J_s(X)=\oint\lvert\sum_{x\in\mathcal{E}(X)}\mathfrak{a}_xe(\alpha_1x+\alpha_2x^2)\rvert^{2s}d\boldsymbol{\alpha}$。**净收益**：把 Bourgain 的 $Y^{s-3}$ 改进为 $Y^{s-3t}$（$t\ge2$），即在 $Y$ 上省 $Y^{3t-3}\ge Y^3$。
- **关联本仓模块**：[`WeylDifferencingHuaKit`](../../../lean/GoldbachCircleToolkit/WeylDifferencingHuaKit.lean)（同族的「差分/同余提升」机器）、[`CubicLayerDivisorKit`](../../../lean/GoldbachCircleToolkit/CubicLayerDivisorKit.lean)（同余分层下的纤维计数）。

## 2. 核心问题与一页导读

经典 Vinogradov 均值定理给 $\lvert\mathcal{E}(X)\rvert$ 大小的界；但对**数字受限**的稀疏集，只按密度估计会浪费信息。Biggs 问：**若数字集 $A_p$ 的 $t$ 元和表示数极少（$E_t(\delta)$），二次系统的解数能降多少？**

答案是：把 **efficient congruencing（高效同余）** 的全套机制搬到 ellipsephic 集上，得到

$$J_s(X)\ll Y^{s-3t}X^{3\delta+\varepsilon}\Big(\sum\lvert\mathfrak{a}_x\rvert^2\Big)^s,\qquad s\ge3t,$$

即相对 Bourgain 的 $Y^{s-3}$ 在 $Y$ 上省 $Y^{3t-3}$。当 $s=3t$ 时界为 $X^{3\delta+\varepsilon}Y^s$，与对角解给出的 $\gg Y^s$ 只差 $X^{3\delta}$，**在该 $s$ 上是最优阶**。

**关键机制**（可一句话概括）：把变量按模 $p$ 的幂分到同余类里 → Hölder 限制到共同同余类 → 二项式定理把两条方程降成「部分变量」的同余 → 用 $E_t(\delta)$ 把同余解「提升」为对角解（代价 $X^{\delta}$）→ 迭代（$p$-进集中）→ 假设 $J_s$ 过大导出矛盾。

**对我们的意义**：这是「数字/和集结构 $\Rightarrow$ 线性方程解数少」的 $p$-进版本，与 AHLT 的「数字和集 $\Rightarrow$ 2A−2A 小」是一对姊妹技术。但它做的是**二次、双条件、$s\ge3t$**，与 $E_4$（一个方程、八阶）不同问题。

## 3. 可复用定理与引理清单

- **Theorem 1.2（主定理）**：设 $t\ge2$、$\delta>0$、$p>2$ 素数，$\mathcal{E}$ 为 $(p,t,\delta)$-ellipsephic 集，$Y=\lvert\mathcal{E}(X)\rvert$。则对 $s\ge3t$，
  $$J_s(X)\ \ll\ Y^{s-3t}X^{3\delta+\varepsilon}\Big(\sum_{x\in\mathcal{E}(X)}\lvert\mathfrak{a}_x\rvert^2\Big)^s ;$$
  当 $\mathcal{E}$ 为 $(p,t)^*$-ellipsephic 时 $X^{3\delta+\varepsilon}$ 可换成 $X^{\varepsilon}$。
- **Theorem 1.2 的 $s\le3t$ 分支（Hölder）**：$J_s(X)\ll X^{\delta s/t+\varepsilon}\big(\sum\lvert\mathfrak{a}_x\rvert^2\big)^s$。**注意**：$t=2$、$s=5$、$E_2^*$-集时它给出 $J_5\ll X^{\varepsilon}\big(\sum\lvert\mathfrak{a}_x\rvert^2\big)^5$，对角解给出 $\gg Y^5$，故此时**本质上最优**——AHLT 引用的正是这类「$X^{\varepsilon}E^5$」结论（与 general case 的 Theorem 1.2 同型）。
- **Corollary 1.3 / Theorem 1.1**：取 $\mathfrak{a}_x\equiv1$（即 $\sum\lvert\mathfrak{a}_x\rvert^2=Y$），得 $I_s(X)\ll X^{3\delta+\varepsilon}(Y^s+Y^{2s-3t})$。这是无权重、纯计数版本。
- **对照（Bourgain，原文第 1.1 节）**：对一般集 $S$（不看数字结构）$J_s\ll Y^{s-3}X^{\varepsilon}\big(\sum\lvert\mathfrak{a}_x\rvert^2\big)^s$，$s\ge3$。Biggs 的改进全部来自 $E_t(\delta)$。
- **可复用步骤**（本节即「可复用步骤」栏）：
  1. **同余类分划 + Hölder 限制**：按模 $p^m$ 把变量分到同余类，用 Hölder 强迫大部分变量落在共同类里（这一步在 $p$-进情形扮演 decoupling 中「频率分片」的角色）。
  2. **二项式定理降方程**：$x_i^j=(y_i+hp^m)^j$ 展开，把 $j$ 阶方程降成低阶部分变量的同余条件——只留下「底变量」的方程。
  3. **$E_t(\delta)$ 提升**：数字受限使同余解在**小代价 $X^{\delta}$** 下提升为对角解（每对变量模 $p^m$ 同余）。这是全文的「结构换数量」核心。
  4. **迭代 / $p$-进集中**：反复提升直到矛盾；迭代次数由 $s/(kt)$ 决定，最终指数 $s-3t$ 就是迭代的记账结果。
  5. **$s=3t$ 的临界闭合**：此时迭代恰好用尽，得到对角阶 $Y^s$（差 $X^{3\delta}$）——可用来快速判断「这个 $s$ 已最优」。

## 4. 核心证明思路与形式化切入点

**主线（原文 §1 的自述）**：假设 $J_s(X)$ 显著大于定理断言 → 按模 $p$ 的幂分划变量、用 Hölder 限制到共同同余类 → 二项式定理把方程转成「部分变量」的同余 → 用 ellipsephic 的 $E_t(\delta)$ 性质把小代价把同余解提升为对角解 → 迭代（$p$-进集中）→ 初始假设不可持续 → 矛盾。

**形式化难度（本节即「形式化难度」栏）**

- **我们已形式化的**：
  - [`WeylDifferencingHuaKit`](../../../lean/GoldbachCircleToolkit/WeylDifferencingHuaKit.lean)：差分恒等式、区间盒限制、Hua 型矩估计（显式常数）、`integral_norm_polySum_pow_eq_polyEnergy`（把积分矩转成精确能量计数）。这些是同余/差分机器的「实变量」对应物。
  - [`CubicLayerDivisorKit`](../../../lean/GoldbachCircleToolkit/CubicLayerDivisorKit.lean)：按层（模结构）分划后的纤维计数与除子界——与「同余类分层」在计数层面同型。
- **差什么**（差距很大，不建议短期形式化）：
  1. **$p$-进同余提升**：需要 $p$-adic 赋值、模 $p^m$ 同余类、提升引理——本仓没有任何 $p$-进形式化。
  2. **$E_t(\delta)$ 作为抽象计数假设**：要先形式化「数字受限集」的定义（基 $p$ 展开、数字集、$\mathcal{E}(X)$ 的基数），再把它作为假设接入；这是定义层的大工程。
  3. **迭代记账**：$s-3t$ 的指数来自对迭代次数的精确控制（每次提升损失 $X^{\delta}$、增益 $Y^{t}$ 型），需要一套「指数账本」的形式化，本仓的 Hua 引擎只覆盖定长差分，不含可变次数的迭代。
  4. **无权重 → 任意复系数**：$\mathfrak{a}_x$ 的版本要靠 Hölder/对偶，属标准但未做。

## 5. 已知勘误、边界局限与排雷警示

**引用边界（本节即「引用边界」栏，不能用它声称什么）**

1. **只做 $k=2$（二次系统）**：对象是 $\sum x_i=\sum y_i$ 与 $\sum x_i^2=\sum y_i^2$ 两条方程；不是三次、不是八阶矩、更不是单方程 $E_4$。**这 5 篇文献都不覆盖任意子集上的 $E_4$**，本文是其中与 $E_4$ 距离最远的一篇（次数、方程数、集合族全不同）。
2. **只对 ellipsephic $E_t(\delta)$ 集成立**：$A_p$ 必须满足「$t$ 元和表示数 $\ll p^{\delta}$」；这是本质假设，不能换成「$\lvert A\rvert$ 小」。
3. **只对 $s\ge3t$ 有 $Y^{s-3t}$ 型节省**：$s<3t$ 时只有 Hölder 分支 $X^{\delta s/t+\varepsilon}$，没有 $Y$ 的节省。引用时必须带 $s\ge3t$。
4. **$\delta$-损失不可去掉**：$X^{3\delta}$（或 $X^{\varepsilon}$ 对 $E_t^*$）是「提升」的代价；不能引用成「$J_s\ll Y^{s-3t}(\sum\lvert\mathfrak{a}\rvert^2)^s$ 无条件成立」。
5. **不要与 general case 混淆**：本文是 **quadratic case**（arXiv:1912.04338，Acta Arith. 200）。general case 是 arXiv:**1912.04351**（*Int. J. Number Theory* **19** (2023), no. 1, 169–197，DOI `10.1142/S1793042123500070`），两者 DOI、卷期、arXiv 号都不同；把 AHLT 引的「general case, Theorem 1.2」张冠李戴到本文是常见错误。
6. **不能声称「对一切 $s$ 达到对角阶」**：只在 $s=3t$ 处（或 $s\le3t$ 的 Hölder 端点应用）与对角阶同阶（差 $X^{3\delta}$）。

## 纸笔核查记录

- **核查日期 / 审校者**：`2026-12-05` · `lit-digests`（DeepSeek Harness 子代理）+ 人工纸笔复核（arXiv v2 HTML 全文逐字 + Crossref `10.4064/aa191216-8-2` + arXiv API 元数据 + 代数复算）。
- **核对对象**：arXiv:1912.04338v2 Abstract、§1 定义 (1.2)(1.3)(1.4)、Theorem 1.1、Theorem 1.2、$s\le3t$ 的 Hölder 备注、Corollary 1.3、与 Bourgain 界的比较、§1 末的 general case 说明。
- **8 项必检结论**：
  - `quantifiers_uniformity`：`PASS` — $E_t(\delta)$ 对一切 $n$、$p$ 一致；Theorem 1.2 对一切 $s\ge3t$、一切复系数成立。
  - `log_and_boundary_terms`：`PASS` — $X^{3\delta}$、$X^{\delta s/t}$ 的来历清楚；$s=3t$ 是分支临界点，文中明确。
  - `sign_and_parity`：`PASS` — 计数与绝对值的平方，无符号问题。
  - `effectiveness_clarity`：`CAVEAT` — $\delta$ 是输入参数但非显式数值；隐含常数依赖 $\varepsilon,t,p,\delta$。
  - `circularity_hidden_assumptions`：`PASS` — 不调用 GRH；只调用 Wooley 的高效同余框架与 Plünnecke/初等计数。
  - `scaling_edge_cases`：`PASS` — $s=3t$（如 $t=2,s=6$）时界为 $X^{3\delta}Y^s$，与对角 $Y^s$ 相容；$s<3t$ 走 Hölder 分支。
  - `citation_and_errata`：`CAVEAT` — 与 general case（arXiv:1912.04351 / IJNT 19 (2023)）易混，已在第 5 节第 5 条写明。
  - `empirical_or_formal_check`：`PASS`（代数复算）— 见下；未跑 Lean。
- **纸笔/数值复算**：
  1. 取 $\mathfrak{a}_x\equiv1$：$\sum_{x\in\mathcal{E}(X)}\lvert\mathfrak{a}_x\rvert^2=Y$，故 Theorem 1.2（$s\ge3t$）给出 $J_s\ll Y^{s-3t}X^{3\delta+\varepsilon}Y^s=Y^{2s-3t}X^{3\delta+\varepsilon}$；$s\le3t$ 分支给出 $X^{\delta s/t+\varepsilon}Y^s$。两式合并即 Corollary 1.3 的 $X^{3\delta+\varepsilon}(Y^s+Y^{2s-3t})$（因 $s\le3t\Rightarrow\delta s/t\le3\delta$）✓。
  2. 净收益：Bourgain 的 $Y^{s-3}$ 对 Biggs 的 $Y^{s-3t}$，比值 $Y^{3t-3}$；$t=2$ 时为 $Y^3$ ✓，与摘要「power saving in $Y$」一致。
  3. 临界最优性：$s=3t$ 时 $Y^{s-3t}=Y^0$，界为 $X^{3\delta+\varepsilon}Y^s$；对角解 $\ge Y^s$，故只差 $X^{3\delta+\varepsilon}$ ✓。
  4. 与 AHLT 的分工核对：$E_2^*$、$t=2$、$s=5$ 时 Hölder 分支给 $J_5\ll X^{\varepsilon}Y^5$（对角阶），与 AHLT 所述「Biggs 对 $E_t^*$ 集给出 $J_{5,\phi}\ll N^{\varepsilon}E^5$、本质上最优」相容；两种技术适用面不同（大 $K$ vs 小 $K$）✓。
  5. 未重证定理，未跑 Lean。

## 7. L3 正文与源码获取指引

- arXiv 记录：`https://arxiv.org/abs/1912.04338`；PDF：`https://arxiv.org/pdf/1912.04338`；HTML（实验版）：`https://arxiv.org/html/1912.04338v2`。
- 期刊版：`https://doi.org/10.4064/aa191216-8-2`（*Acta Arithmetica* 200 (2021), 331–348）。
- general case（勿混淆）：`https://arxiv.org/abs/1912.04351`；*Int. J. Number Theory* 19 (2023), 169–197；DOI `10.1142/S1793042123500070`。
- 本仓按需拉取：`python scripts/lit_fetch.py --id biggs-2021-ellipsephic-quadratic-congruencing`。
- 对照阅读：[`anderson-hu-liu-talmage-2023-ellipsephic-tenth-moment`](./anderson-hu-liu-talmage-2023-ellipsephic-tenth-moment.md)（互补的「和集」路线）、[`hughes-wooley-2022-discrete-restriction-cubic`](./hughes-wooley-2022-discrete-restriction-cubic.md)（被改进的一般集基线）。
