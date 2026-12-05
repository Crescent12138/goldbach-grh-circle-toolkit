# Bounds on 10th Moments of (x, x³) for Ellipsephic Sets (`anderson-hu-liu-talmage-2023-ellipsephic-tenth-moment`)

## 1. 元信息与适用定位

- **规范 ID**：`anderson-hu-liu-talmage-2023-ellipsephic-tenth-moment`
- **轨道 / 类型**：`classic` / `book_chapter`
- **作者与出处**：Theresa C. Anderson、Bingyang Hu、Yu-Ru Liu、Alan Talmage。2023 年 University of Waterloo 预印本（UWSpace，handle `10012/20011`，`dc.type: Preprint`）；同行评审版见 *Contemporary Mathematics* **792**（AMS，2024），125–132（AMS 会议录 "Recent Developments in Harmonic Analysis and its Applications"，2022-03-26/27 虚拟会议）。**DOI 未核实**（zbMATH 记录 `Zbl 1531.11073` 提到 DOI 但本轮未取得）。开放获取接受稿经 NSF-PAR `10498446` 取得（PAR 元数据：AMS、`citation_date 2024/03`、11 页）。
- **核查裁决**：`VERIFIED_WITH_CAVEATS`（接受稿 PDF 全文逐字核对；期刊卷页与 Zbl 经二手（zbMATH / AMS 目录页）核对；DOI 未核实）。
- **适用假设**（本节即「适用假设」栏）：
  1. $A$ 是 **ellipsephic 集**：固定整数基 $\ell\ge2$ 与数字集 $A_\ell\subset\{0,1,\dots,\ell-1\}$（$2\le\lvert A_\ell\rvert\le\ell-1$），$A$ 的每个元素在基 $\ell$ 下的各位数字都落在 $A_\ell$ 中。
  2. **小数字和集**：存在 $K>0$ 使 $\lvert A_\ell+A_\ell\rvert\le K\lvert A_\ell\rvert$（这是比「$\lvert A\rvert$ 的大小」更强的结构输入）。
  3. 对象是**十阶矩**（每边 5 个变量）与**两条**方程 $\sum x_i^3=\sum y_i^3$、$\sum x_i=\sum y_i$；Theorem 1.3 推广到 $\deg\phi\ge3$。
  4. 无条件；$\kappa>0$ 为普适常数，Theorem 1.3 的隐含常数依赖 $\phi$ 与 $\varepsilon$；`constants_effective: false`。
- **证明输出（精确指数，本节即「证明输出」栏）**：

  | 陈述 | 指数/常数 |
  | :--- | :--- |
  | Lemma 2.1：$\lvert 2A-2A\rvert\ll K^4N^{4\log_\ell K}A$ | 关键和集引理 |
  | Remark（Lemma 2.1 后）：$\lvert mA-nA\rvert\ll K^{m+n}N^{(m+n)\log_\ell K}A$ | 一般化 |
  | **Theorem 1.2**：$J_5(A(N))\ll K^4N^{4\log_\ell K}\exp\!\big(\kappa\frac{\log N}{\log\log N}\big)A^6$ | $\ell$-进数字结构 $\Rightarrow$ $A^6$ 而非 $A^5$ |
  | **Theorem 1.3**：$J_{5,\phi}(A(N))\ll K^4N^{4\log_\ell K+\varepsilon}A^6$ | 任意 $\deg\phi\ge3$ |
  | 对照（H–W, Theorem 2.1）：$J_5(S(N))\ll N\exp(\kappa\frac{\log N}{\log\log N})S^5$ | 一般集合 |
  | 改进条件：$K^4r<\ell$（$r=\lvert A_\ell\rvert$） | 否则新界反而更差 |

  其中 $J_s(S(N))$ 数 $(x,y)\in S(N)^{2s}$ 满足上述两方程，$S=\lvert S(N)\rvert$。
- **关联本仓模块**：[`WeylDifferencingHuaKit`](../../../lean/GoldbachCircleToolkit/WeylDifferencingHuaKit.lean)（十阶矩归约到二阶/三阶纤维的同一套引擎）、[`CubicCurveFourfoldEnergyKit`](../../../lean/GoldbachCircleToolkit/CubicCurveFourfoldEnergyKit.lean)（同型「按一个坐标分层的精确纤维恒等式」）。

## 2. 核心问题与一页导读

H–W 的 Theorem 2.1 给一般集合 $S$ 的十阶矩 $J_5(S(N))\ll N^{1+o(1)}S^5$。本文问：**若 $S$ 有数字结构，能不能更好？** 答案是能，而且改进来自一个非常具体的机制：

把十阶矩按 $h=\sum_{i\le2}(x_i-y_i)=\sum_{i\ge3}(x_i-y_i)$ 分层，$h$ 只取 $2A-2A$ 中的值，于是

$$\lVert E\mathbf{1}_A\rVert_{10}^{10}\ \le\ \lvert 2A-2A\rvert\cdot\int\!\!\int\!\!\int|Ea(\alpha_1,\alpha_2)|^4|Ea(\alpha_1,\alpha_3)|^6 .$$

只要 $\lvert 2A-2A\rvert$ 比环境尺度 $N$ 小一个幂，$A^5$ 就能换成 $A^6$。ellipsephic 集正好能做到：数字串表示给出

$$\lvert 2A-2A\rvert\ \le\ \lvert 2A_\ell-2A_\ell\rvert^{\log_\ell N+1}\ \le\ (K^4\lvert A_\ell\rvert)^{\log_\ell N+1}\ =\ K^4N^{4\log_\ell K}A ,$$

其中 $\lvert 2A_\ell-2A_\ell\rvert\le K^4\lvert A_\ell\rvert$ 是 Plünnecke–Ruzsa。这就是**「小和集 $\Rightarrow$ 线性方程解数少 $\Rightarrow$ 矩估计更好」**的第一个完整落地（A1 思路的最近先例）。

**一页结论**：本文与 Biggs 一起，是「把和集/数字结构塞进矩估计」的两块基石；但它**只对 ellipsephic 集、只做十阶矩（5 变量）、只做双条件**，且改进有明确门槛 $K^4r<\ell$。它**不是**任意子集上的 $E_4$ 结果。

## 3. 可复用定理与引理清单

- **Lemma 2.1（核心，逐字）**：设 $A$ 为 ellipsephic 集，$A_\ell=A\cap[0,\ell-1]$，$\lvert A_\ell+A_\ell\rvert\le K\lvert A_\ell\rvert$，则
  $$\lvert 2A-2A\rvert\ \ll\ K^4N^{4\log_\ell K}A .$$
  证明：把 $A_\ell$ 看作 $\mathbb{Z}_{4\ell-3}=\{2-2\ell,\dots,2\ell-2\}$ 的子集，用 Plünnecke–Ruzsa 得 $\lvert 2A_\ell-2A_\ell\rvert\le K^4\lvert A_\ell\rvert$；每个 $A$ 的元素由 $\le\log_\ell N+1$ 个数字拼成，故 $2A-2A$ 的每个元素至少对应 $(2A_\ell-2A_\ell)^{\log_\ell N+1}$ 中的一个元素。
- **Lemma 2.1 的 Remark**：对 $m,n\in\mathbb{N}$，$\lvert mA-nA\rvert\ll K^{m+n}N^{(m+n)\log_\ell K}A$（同一数字串论证）。
- **Theorem 1.2**：在 Lemma 2.1 的假设下，
  $$J_5(A(N))\ \ll\ K^4N^{4\log_\ell K}\exp\!\Big(\kappa\frac{\log N}{\log\log N}\Big)A^6 .$$
- **Theorem 1.3**：对任意整系数 $\phi$、$\deg\phi\ge3$，
  $$J_{5,\phi}(A(N))\ \ll\ K^4N^{4\log_\ell K+\varepsilon}A^6\qquad(\forall\varepsilon>0).$$
- **比较判据（原文 §1）**：记 $r=\lvert A_\ell\rvert$，$A\le r^{\log_\ell N+1}=rN^{\log_\ell r}$。若 $4\log_\ell K+\log_\ell r<1$（等价 $K^4r<\ell$），则 $K^4N^{4\log_\ell K}A=o(N)$，新界严格优于 H–W 的 $NA^5$。例：$\ell\ge3$、$A_\ell=\{0,1\}$ 时 $r=2$、$K=3/2$，条件化为 $\ell>2\cdot(3/2)^4=10.125$，即 $\ell\ge11$。
- **与高效同余（efficient congruencing）的比较**：Wooley 的 $J_3(S(N))\ll N^{\varepsilon}S^3$ 平凡放大给 $J_5\ll N^{\varepsilon}S^7$；新界在 $K^4<r$ 时更好。
- **与 Biggs 的分工（原文 §1 末，重要）**：Biggs 对 $E_t^*$-集（数字集上 $t$ 元和表示数极少）给出 $J_{5,\phi}(E(N))\ll N^{\varepsilon}E^5$，**本质上最优**（对角解给出 $\gg E^5$），适用于「$K$ 大」的集合（如平方数字集，$A_\ell+A_\ell$ 可达 $r^2$）；本文适用于「$K$ 小、$K^4<r$」的集合。两者是互补而非包含关系。
- **可复用步骤**（本节即「可复用步骤」栏）：
  1. **按共同平移量分层**，把「环境尺度 $N$」换成「结构量 $\lvert 2A-2A\rvert$」。这是全套的骨架，也是我们的 A1 想做的事（A1 用的是 $\lvert A+A\rvert$）。
  2. **数字串计数**：$\lvert mA-nA\rvert$ 可被「数字集上的差集」的 $\log_\ell N+1$ 次幂控制——把集合级的加法结构降到**常数大小**（$A_\ell$ 只有 $\ell$ 个候选）的加法结构。
  3. **Plünnecke–Ruzsa（有限群版本）** 把 $\lvert A_\ell+A_\ell\rvert\le K\lvert A_\ell\rvert$ 转成 $\lvert 2A_\ell-2A_\ell\rvert\le K^4\lvert A_\ell\rvert$。
  4. **H–W 纤维机器**：$\int\int\int\lvert Ea\rvert^4\lvert Ea\rvert^6=\sum_k c_2(k)c_3(k)\ll\exp(\kappa\log N/\log\log N)A^5$（直接引 H–W Theorem 2.1 的证明）。

## 4. 核心证明思路与形式化切入点

**Theorem 1.2 三步**：(i) 第二方程定出 $h=x_1-y_1+x_2-y_2=x_3-y_3+x_4-y_4+x_5-y_5\in2A-2A$；(ii) 正交 + 三角不等式把十阶矩压到 $\lvert 2A-2A\rvert\cdot\int\int\int\lvert Ea\rvert^4\lvert Ea\rvert^6$；(iii) 用 H–W 的 $c_2(k)c_3(k)$ 估计收尾，得 $A^6$。Theorem 1.3 把 $x^3$ 换成 $\phi$，其余照搬。

**形式化难度（本节即「形式化难度」栏）**

- **我们已形式化的**：
  - [`CubicCurveFourfoldEnergyKit.J4_le_sq_mul_J3`](../../../lean/GoldbachCircleToolkit/CubicCurveFourfoldEnergyKit.lean)：形如「固定一个坐标 → 能量降一阶」的**精确纤维恒等式**（$J_4\le\lvert A\rvert^2J_3$）。这与本文「固定 $h$ → 十阶矩降为 $\lvert 2A-2A\rvert$ × 四/六阶混合」是同一类分层技巧。
  - [`WeylDifferencingHuaKit.hua_cubic_eighth_moment`](../../../lean/GoldbachCircleToolkit/WeylDifferencingHuaKit.lean)：三次全区间八阶矩的显式 $L^5$ 界（H–W 型矩机器的单变量、全区间特例）。
- **差什么**（从「可复用」到「可形式化」的差距很大）：
  1. **ellipsephic 集的定义层**：数字串编码、$\lvert A(N)\rvert\asymp r^{\log_\ell N}$ 的精确计数、$\lvert mA-nA\rvert$ 的降维不等式——本仓没有任何 digit/base 形式化。
  2. **Plünnecke–Ruzsa**：Mathlib 是否有有限交换群版本未核（本轮不假设有）；即使有，还要把它接到「$A_\ell\subseteq\mathbb{Z}_{4\ell-3}$」的具体嵌入上。
  3. **十阶矩 / 双方程的 $c_2c_3$ 纤维机器**：我们只有八阶（一个方程）的全区间版本与双条件 3-vs-3/4-vs-4 版本，没有十阶矩。
  4. **$\exp(\kappa\log N/\log\log N)$** 这类非显式因子在 Lean 里只能作为抽象函数处理，需先决定形式化口径。

## 5. 已知勘误、边界局限与排雷警示

**引用边界（本节即「引用边界」栏，不能用它声称什么）**

1. **只对 ellipsephic 集成立**：$A$ 必须是某基下的数字受限集，且**必须**满足小数字和集 $\lvert A_\ell+A_\ell\rvert\le K\lvert A_\ell\rvert$。对任意 $A\subseteq[1,M]$ 没有任何结论。
2. **只做十阶矩、两条方程**：$J_5$ 是 5 变量/边的双条件计数，**不是**我们的 $E_4$（4 变量/边、一个方程）。既不能推出 $E_4$ 的界，也不能被 $E_4$ 的界推出。
3. **改进不是无条件的**：只有 $K^4r<\ell$ 时新界才优于 H–W 的 $NA^5$；若 $K$ 大（如平方数字集，$\lvert A_\ell+A_\ell\rvert$ 可达 $r^2$），Biggs 的 $E_t^*$-集结果 $N^{\varepsilon}E^5$ 反而更好且本质上最优。引用时不能写成「对一切 ellipsephic 集改进了 H–W」。
4. **$A^6$ 与 $A^5$ 不可直接比较**：$K^4N^{4\log_\ell K}\cdot A^6$ 与 $N A^5$ 的高低取决于 $A$ 与 $N$ 的关系；脱离 $K^4r<\ell$ 谈「更好」是错的。
5. **不能声称任意子集上的 $E_4$**：**这 5 篇文献都不覆盖任意子集上的 $E_4$**；本文是最接近「用和集改进矩」的一篇，但门槛（数字结构）与对象（十阶、双条件）都不对。
6. **版本与页码**：本条目按 2023 UWSpace 预印本编年（`year: 2023`，与任务书一致），正文引的是 NSF-PAR 接受稿（AMS 2024 卷）；Contemp. Math. 792 的 125–132 页来自 AMS 目录页/zbMATH 二手，**DOI 未核实**。引用页码前请自行复核。

## 纸笔核查记录

- **核查日期 / 审校者**：`2026-12-05` · `lit-digests`（DeepSeek Harness 子代理）+ 人工纸笔复核（NSF-PAR 接受稿 PDF 全文逐字 + arXiv/Crossref 邻近核对 + 代数复算）。
- **核对对象**：接受稿 Abstract、§1（定义、H–W Theorem 2.1 引述、比较判据）、Theorem 1.2、Lemma 2.1 及其 Remark、§2 证明 (2.1)、Theorem 1.3、§3 证明。
- **8 项必检结论**：
  - `quantifiers_uniformity`：`PASS` — Theorem 1.2/1.3 的 $A$ 与 $N$ 量化清楚，$K$ 只出现在 $\lvert A_\ell+A_\ell\rvert\le K\lvert A_\ell\rvert$ 中。
  - `log_and_boundary_terms`：`PASS` — $N^{4\log_\ell K}$ 的对数底数、$\log_\ell N+1$ 的数字串长度、$\exp(\kappa\log N/\log\log N)$ 均明确。
  - `sign_and_parity`：`PASS` — 计数与绝对值，无符号问题。
  - `effectiveness_clarity`：`CAVEAT` — $\kappa$ 与 $C$ 非显式；$\varepsilon$ 只保证存在。
  - `circularity_hidden_assumptions`：`PASS` — 不调用 GRH、不调用 H–W 主定理以外的输入；Lemma 2.1 的 Plünnecke–Ruzsa 是初等加法组合。
  - `scaling_edge_cases`：`PASS` — $\lvert A_\ell\rvert=2$、$\ell\ge11$ 的例子自洽（$K=3/2$、$r=2$、$K^4r=10.125$）。
  - `citation_and_errata`：`CAVEAT` — DOI 未核实；卷页为二手；2023 预印本 vs 2024 卷的编年已注明。
  - `empirical_or_formal_check`：`PASS`（代数复算）— 见下；未做数值能量实验（ellipsephic 集规模太小，实验意义有限）。
- **纸笔/数值复算**：
  1. Lemma 2.1 的指数代数：$(K^4\lvert A_\ell\rvert)^{\log_\ell N+1}=K^{4(\log_\ell N+1)}\lvert A_\ell\rvert^{\log_\ell N+1}=K^4\cdot K^{4\log_\ell N}\cdot A=K^4N^{4\log_\ell K}A$ ✓（用 $K^{\log_\ell N}=N^{\log_\ell K}$ 与 $\lvert A_\ell\rvert^{\log_\ell N+1}=A$）。
  2. 比较判据：$K^4N^{4\log_\ell K}A\le N$ 需要 $K^4N^{4\log_\ell K}A/N\to0$；用 $A\le rN^{\log_\ell r}$ 得 $K^4rN^{4\log_\ell K+\log_\ell r}$，若 $4\log_\ell K+\log_\ell r=1-\delta<1$ 则 $\le K^4rN^{1-\delta}=o(N)$ ✓，与 $K^4r<\ell$ 等价。
  3. 例子：$A_\ell=\{0,1\}$、$\ell\ge3$：$A_\ell+A_\ell=\{0,1,2\}$，$K=3/2$、$r=2$，$K^4r=(81/16)\cdot2=10.125$，故 $K^4r<\ell$ 等价 $\ell\ge11$ ✓ 与原文一致（原文写 $\ell>2\cdot(3/2)^4$）。
  4. 十阶矩的变量计数：$J_5$ 是 $2\times5=10$ 个变量、2 条方程；对角解给出 $A^5$，故 $A^6$ 相对 $A^5$ 是 $A$ 倍的损失、$N$ 的幂的节省；与 H–W 的 $NA^5$ 相比，只有当 $K^4N^{4\log_\ell K}A\ll N$（即 $K^4r<\ell$）才占优 ✓。
  5. 未重证定理，未跑 Lean。

## 7. L3 正文与源码获取指引

- 开放获取接受稿（NSF-PAR）：`https://par.nsf.gov/biblio/10498446`（PDF：`https://par.nsf.gov/servlets/purl/10498446`）。
- UWSpace 2023 存档：`https://uwspace.uwaterloo.ca/items/e4c65e7b-43c9-42ad-9ca3-dd1ff841c037`（handle `10012/20011`）。
- 期刊卷：*Contemp. Math.* **792**（AMS，2024），125–132；zbMATH `Zbl 1531.11073`。
- 本仓按需拉取：`python scripts/lit_fetch.py --id anderson-hu-liu-talmage-2023-ellipsephic-tenth-moment`。
- 对照阅读：H–W 的 Theorem 2.1（[`hughes-wooley-2022-*`](./hughes-wooley-2022-discrete-restriction-cubic.md)）、同批 [`biggs-2021-ellipsephic-quadratic-congruencing`](./biggs-2021-ellipsephic-quadratic-congruencing.md)（互补的 $E_t^*$ 路线）。
