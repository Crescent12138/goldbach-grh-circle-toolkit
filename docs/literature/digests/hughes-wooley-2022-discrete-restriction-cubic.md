# Discrete Restriction for (x, x³) and Related Topics (`hughes-wooley-2022-discrete-restriction-cubic`)

## 1. 元信息与适用定位

- **规范 ID**：`hughes-wooley-2022-discrete-restriction-cubic`
- **轨道 / 类型**：`classic` / `journal_paper`
- **作者与出处**：Kevin Hughes、Trevor D. Wooley，*International Mathematics Research Notices* (IMRN) **2022**, no. 20, 15612–15631；DOI `10.1093/imrn/rnab113`（Crossref 记录：Oxford University Press，2021-07-02 在线；卷 2022、期 20、页 15612–15631）。预印本 arXiv:1911.12262v1 [math.CA]，2019-11-27，13 页。
- **核查裁决**：`VERIFIED_WITH_CAVEATS`（定理陈述逐字核对 arXiv v1 全文；期刊页码与 DOI 经 Crossref 核对；印刷页码未独立核对，见第 5 节）。
- **适用假设**（本节即「适用假设」栏）：
  1. 定理 4.1：$\phi \in \mathbb{Z}[x]$，$\deg \phi = k \ge 3$；系数 $a(n)$ 为**任意复序列**，支撑在 $[-N,N]$（不只指示函数——反例见第 5 节「引用边界」第 1 条与 Lemma 2.2）。
  2. 无条件（`unconditional`）：不用 GRH、不用素数分布输入，纯指数和/除数计数。
  3. 常数**非显式**：形如 $C_\varepsilon$，且允许 $N^{\varepsilon}$ 与 $\exp(\kappa \log N/\log\log N)$ 型损失；`constants_effective: false`。
- **证明输出（精确指数，本节即「证明输出」栏）**：

  | 编号 | 陈述 | 指数/常数 |
  | :--- | :--- | :--- |
  | (4.1) | $\lVert Ea\rVert_{L^4(\mathbb{T})}^4 \le C_\varepsilon N^{\varepsilon}\lVert a\rVert_{\ell^2}^4$ | 指数 $0+\varepsilon$ |
  | **(4.2)** | $\lVert Ea\rVert_{L^8(\mathbb{T})}^8 \le C_\varepsilon N^{1+\varepsilon}\lVert a\rVert_{\ell^2}^8$ | **指数 $1+\varepsilon$** |
  | (4.3) | $k=3,\ p>8$：$\lVert Ea\rVert_{L^p}\lesssim_p N^{1/2-3/p}\lVert a\rVert_{\ell^2}$ | 尖锐 |
  | 无权三次 | $k=3,\ a\equiv 1$：$\lVert Ea\rVert_8^8 \le C N\lVert a\rVert_{\ell^2}^8$ | $\varepsilon$-free，尖锐 |
  | $k\ge 27$ | $\lVert Ea\rVert_8^8\lesssim_\varepsilon N^{1-\delta+\varepsilon}\lVert a\rVert^8_{\ell^2}$，$1-\delta=\frac{16}{3\sqrt{3k}}+\max\{\frac{2}{\sqrt{k}},\frac{1}{\sqrt{k}}+\frac{6}{k+3}\}$ | 指数 $<1$ |
  | Theorem 2.1 | 二维十阶矩 $\int_{\mathbb{T}^2}\lvert E\mathbf{1}_{\mathcal{A}}\rvert^{10}\lesssim N\exp(\kappa\frac{\log N}{\log\log N})A^5$ | 指数 $1+o(1)$ |

- **关联本仓模块**：[`WeylDifferencingHuaKit`](../../../lean/GoldbachCircleToolkit/WeylDifferencingHuaKit.lean)、[`PolynomialEnergyKit`](../../../lean/GoldbachCircleToolkit/PolynomialEnergyKit.lean)、[`CubicCurveFourfoldEnergyKit`](../../../lean/GoldbachCircleToolkit/CubicCurveFourfoldEnergyKit.lean)。

## 2. 核心问题与一页导读

曲线 $(x,x^3)$ 的**离散限制猜想**断言：对一切 $p\in[1,\infty]$、$\varepsilon>0$，

$$\Big\|\sum_{n=1}^{N} b_n\,e(\alpha n+\beta n^3)\Big\|_{L^p(\mathbb{T}^2)}\le C_{p,\varepsilon}N^{\varepsilon}\Big(1+N^{\frac12-\frac4p}\Big)\Big(\sum_{n\le N}|b_n|^2\Big)^{1/2},$$

它等价于 KdV 型方程的周期 Strichartz 估计。$p=6,10,14$ 是几个里程碑：Bourgain 证 $p=6$，Hu–Li 证 $p=14$，Lai–Ding 推到 $p\ge 12$，本文把 $p=10$ 拿下因而覆盖 $p\ge 10$。

但本文对我们的价值不在二维十阶矩，而在 **§4「一元多项式的离散限制」**：对一个变量、**一个方程**的情形，作者给出

$$\lVert Ea\rVert_8^8\le C_\varepsilon N^{1+\varepsilon}\lVert a\rVert_{\ell^2}^8,\qquad Ea(\alpha)=\sum_{|n|\le N}a(n)e(\alpha\phi(n)),$$

这就是「一个方程、八个变量」的计数上界——**与我们的 $E_4$ 同一对象**（见第 3 节第 1 条）。取 $a=\mathbf{1}_A$，它读作 $E_4(A)\le C_\varepsilon N^{1+\varepsilon}|A|^4$，即环境尺度 $M^{1}$ 的版本。

**一页结论**：H–W 给出了 $E_4$ 的**无条件、任意子集、$M^{1}$ 指数**上界，且指数 1 在三次全区间上（$a\equiv1$）已被 Vaughan 的 $N^{5}$ 估计钉死、不能改小；我们 A1 想做的正是把 $M^{1}$ 换成 $|A+A|$。所以本文既是 A1 的**出发点**，也是 A1 **不能**被它替代的证明。

## 3. 可复用定理与引理清单

- **Theorem 4.1 + (4.1)(4.2)（核心，逐字）**：设 $\phi\in\mathbb{Z}[x]$，$\deg\phi=k\ge3$。对每个 $\varepsilon>0$ 存在 $C_\varepsilon>0$，使对一切 $N$ 与一切 $a(n)$，
  $$\lVert Ea\rVert_{L^4(\mathbb{T})}^4\le C_\varepsilon N^{\varepsilon}\lVert a\rVert_{\ell^2(\mathbb{Z})}^4,\qquad \lVert Ea\rVert_{L^8(\mathbb{T})}^8\le C_\varepsilon N^{1+\varepsilon}\lVert a\rVert_{\ell^2(\mathbb{Z})}^8.$$
  **集合形式（我们的用法）**：取 $a=\mathbf{1}_A$，$A\subseteq[1,M]$、$|A|=n$，则 $\lVert a\rVert_{\ell^2}^8=n^4$，且由正交性
  $$E_4(A)\;=\;\#\{(a_1,\dots,a_4,c_1,\dots,c_4)\in A^8:\ \textstyle\sum_i\phi(a_i)=\sum_i\phi(c_i)\}\;=\;\lVert E\mathbf{1}_A\rVert_{L^8}^8\le C_\varepsilon M^{1+\varepsilon}n^4 .$$
- **(4.2) 之后的无权三次估计（印刷页 15627，页码未独立核实）**：$k=3$ 时 (4.2) 本质上尖锐；并且当 $a\equiv1$ 时由 Vaughan [13, Theorem 2] 有 $\lVert Ea\rVert_8^8\le CN\lVert a\rVert^8_{\ell^2}$。取 $A=[-N,N]$ 即 $E_4\le CN\cdot(2N+1)^4\asymp N^{5}$，与 $N^{5+o(1)}$ 的已知阶一致。
- **Lemma 2.2（$\varepsilon$-removal / 指示函数归约）**：若某个 $D$ 使**所有**子集 $A\subseteq[-N,N]$ 满足 $I_8(\mathbf{1}_A)\le D|A|^4$，则一切复系数满足 $I_8(b)\le D(1+\log N)^4(\sum|b_n|^2)^4$。故 (4.2) 的实质内容全部落在指示函数上，代价为 $(\log N)^4$ 的对数损失。
- **Lemma 3.5（通用纤维计数）**：若 $\psi(x_1,\dots,x_s)\in\mathbb{Z}[x_1,\dots,x_s]$ 非零、总次数 $k$，$A\subset\mathbb{Z}$ 有限，则 $\psi(\mathbf{x})=0$ 在 $A^s$ 中的解数 $\le kA^{s-1}$。这是「纤维里多项式方程解数 $O(1)$/$O(A)$」的统一出处，可直接复用于任何分层计数。
- **Theorem 2.1（十阶矩，二维）**：对任意 $A\subseteq\mathbb{Z}\cap[-N,N]$，$\int_{\mathbb{T}^2}\lvert E\mathbf{1}_A\rvert^{10}\lesssim N\exp(\kappa\frac{\log N}{\log\log N})A^5$。这是 AHLT 逐字引用的「H–W Theorem 2.1」。
- **Theorem 3.4 / Lemma 3.5 组合**：把 $(x,x^3)$ 换到 $(\phi_1,\phi_2)$ 的一般多项式曲线，十阶矩仍为 $N^{1/10+\varepsilon}\lVert a\rVert_{\ell^2}$（当 $\phi_1$ 线性时）。
- **可复用步骤**（本节即「可复用步骤」栏，按可搬运性排序）：
  1. **分层（foliation）**：把 $2k$ 元组的共同和按 $h=\sum_{i\le k}(x_i-y_i)$ 分层，$h$ 只落在 $[-2kN,2kN]$，于是 $\lVert Ea\rVert_{2k}^{2k}\le(4N+1)\int\!\!\int|Fa|^k|Ea|^k$。把「一个方程」的问题变成「两个方程 + 多一个因子 $N$」。
  2. **纤维归约**：定义 $c_2(l)$、$c_3(l)$ 等双条件纤维计数，把矩估计压成 $\sum_l c_2(l)c_3(l)$ 型卷积和。
  3. **$\tau$ 界收尾**：用 $c_2(l)\lesssim N^{\varepsilon}$（最大纤维 $\lesssim\max_{n\le CN^k}\tau_3(n)\lesssim N^\varepsilon$）与 $\sum_l c_3(l)=O(A^5)$（三变量 $=$ 计数）把和式压到 $N^{\varepsilon}A^5$。
  4. **$\varepsilon$-removal**（Lemma 2.2）：先做指示函数，再无损（至多 $(\log N)^4$）升到任意复系数。
  5. **Henriot–Hughes $\varepsilon$-removal**（本文用于从 (4.2) 经 $k=3,\ p>8$ 得到 (4.3)）：取 $C=0,\ p=8,\ q>8,\ \zeta=2^{-3},\ \tau=1/4$。

## 4. 核心证明思路与形式化切入点

**(4.2) 的四步（可逐行跟踪）**

1. Lemma 2.2 归约到 $a=\mathbf{1}_A$。
2. 八阶矩 $=$ 方程 $\sum_{i=1}^4(\phi(x_i)-\phi(y_i))=0$ 的 $A^8$ 解数；按 $h=x_1-y_1+x_2-y_2$ 分层，得
   $$\lVert Ea\rVert_8^8\le(8N+1)\int_{\mathbb{T}}\!\!\int_{\mathbb{T}}|Fa(\alpha,\beta)|^4|Ea(\alpha)|^4\,d\beta\,d\alpha,$$
   右端数的是「两个方程」系统 (4.4)：$\sum_{i\le2}(\phi(x_i)-\phi(y_i))=\sum_{i=3}^4(\phi(x_i)-\phi(y_i))$ 且 $x_1-y_1+x_2-y_2=0$。
3. 再按 $\phi$ 的共同值 $l$ 分层：$\lVert Ea\rVert_8^8\le(8N+1)\sum_{|l|\le CN^k}c_2(l)c_2'(l)$，并拆成 $c_2(0)c_2'(0)+A^4\max_{l\ne0}c_2(l)$。
4. 用 (4.1) 给 $c_2'(0)=\lVert Ea\rVert_4^4\lesssim N^\varepsilon A^2$、用 (3.7) 给 $c_2(0)=O(A^2)$、用 (3.10) 给 $\max_{l\ne0}c_2(l)\lesssim N^\varepsilon$，收尾得 $N^{1+\varepsilon}A^4$。

其中 (4.1) 本身由同一个「$x=y+e$、提取差商 $\psi(x,y)$」的分层完成：非零 $l$ 时的纤维 $\le 4\tau_2(l)\cdot O(1)$，故 $O(N^\varepsilon A^2)$。

**形式化难度（本节即「形式化难度」栏）**

- **我们已形式化的**：
  - [`WeylDifferencingHuaKit.hua_cubic_eighth_moment`](../../../lean/GoldbachCircleToolkit/WeylDifferencingHuaKit.lean)：整系数三次 $\phi$、**全区间** $[a,b]$（$\mathrm{card}\le L$）、**一个方程**的八阶矩
    $$\int_0^1\Big\|\sum_{n=a}^{b}e(\alpha\phi(n))\Big\|^8d\alpha\le\big(432+144T+24T^2\big)L^5,$$
    显式常数、精确 $L^5$ 指数。这就是 (4.2) 的「全区间 $a\equiv1$」半边（对应 $N^{5+o(1)}$）。
  - [`PolynomialEnergyKit.polyEnergy_three_le`](../../../lean/GoldbachCircleToolkit/PolynomialEnergyKit.lean)：一个方程的 3-vs-3 能量 $E_3\le\deg(P)\lvert A\rvert E_2+2(\deg P-1)T\lvert A\rvert^4$。
  - [`CubicCurveFourfoldEnergyKit.two_dim_quad_energy_le`](../../../lean/GoldbachCircleToolkit/CubicCurveFourfoldEnergyKit.lean)：**双条件** 4-vs-4 的 $C M^{\varepsilon}|A|^5$（注意这是**两个**方程的对象，不是 $E_4$）。
- **差什么**：
  1. **任意子集、一个方程、4-vs-4 的 $M^{1}$ 版 (4.2) 本身没有 Lean 化**。我们的 Hua 只覆盖全区间（$A$ 是整段区间），而 (4.2) 的关键恰在「任意 $A$」；差的是「$c_2(l)$ 最大纤维 $\lesssim N^\varepsilon$」这一步（需要 $\tau_3$ 界 + Lemma 3.5 的多项式方程计数），本仓 [`CubicLayerDivisorKit`](../../../lean/GoldbachCircleToolkit/CubicLayerDivisorKit.lean) 的层除子引擎可作地基，但「差商 $\psi(x,y)$ 非退化 $\Rightarrow$ 纤维 $O(1)$」的一般多项式版本还需补。
  2. **A1 比 (4.2) 多出的 $|A+A|$ 因子**完全不在 H–W 框架内：H–W 的分层只用环境尺度 $N$，从不触及和集。要形式化 A1，需要把 $E_4\le n^4\max_v r(v)$ 与 $\max_v r(v)\lesssim M^\varepsilon|A+A|$ 接起来，这一步仓库里没有任何对应模块。
  3. **非显式 $C_\varepsilon$ 与 $\exp(\kappa\log N/\log\log N)$** 在 Lean 里不能直接陈述；必须先把定理改写成显式常数形式（Hua 引擎的做法）或只形式化「指数记账」骨架。

## 5. 已知勘误、边界局限与排雷警示

**引用边界（本节即「引用边界」栏，不能用它声称什么）**

1. **(4.2) 是「所有 $a$」上的上界，不是「所有 $a$ 都取等」**：它断言对**任意**复序列成立；取 $a=\mathbf{1}_A$ 得到 $E_4(A)\le C_\varepsilon M^{1+\varepsilon}n^4$。**不能**把「对任意 $A$ 成立」误读为「对每个 $A$ 都尖锐」——尖锐性是存在性的：全区间（$a\equiv1$）由 Vaughan 的 $N^5$ 达到 $M^1$ 阶；而第 2 条的 B∪C 族（$d=7$）达到 $M^{7/8}$，说明 (4.2) 在任意子集上不可一致改进到 $M^{1/8}$ 以下。
2. **A1 严格强于 (4.2)，反向不成立**：因 $A\subseteq[1,M]$ 时 $|A+A|\le 2M-1$，A1（$E_4\le CM^\varepsilon n^4|A+A|$）直接推出 (4.2)（至多常数 2 与 $M^\varepsilon$ 记账）。**反向不成立**：(4.2) 是环境尺度一致的陈述，右端不含任何 $|A+A|$；把 (4.2) 的证明改写成 A1 的尝试在此失效。
   **精确的 B∪C 族（我们的构造，非 H–W 原文）**：取 $M=L^8$、$H=L^d$（$d\le8$）、$Q=M/H$、$B=[1,H]$、$C=\{H,2H,\dots,QH\}$、$A=B\cup C$。则
   $$n=|A|=H+Q-1,\qquad |A+A|\asymp M=L^8,\qquad E_4\ge E_4(B)\ge H^5/4\ge n^5/128 .$$
   代入 A1：右端 $\asymp M^\varepsilon n^4|A+A|\asymp L^{4d+8}$，左端 $\asymp L^{5d}$，比值 $\asymp L^{d-8}\le1$（$d\le8$）——**A1 在该族上完全成立**（渐近比值 $10^{-3},10^{-2},10^{-1}$ 对应 $d=5,6,7$；有限规模实测 $E_4/(n^4|A+A|)\in[0.57,1.09]$，同向）。
   **B∪C 真正否掉的是两件事**：(i)「(4.2) $\Rightarrow$ A1」这条反向，即 (4.2) 的证明方式不能改写成 A1；(ii)「倍增换节省」形式 $E_4\ll M^\varepsilon n^5(n/S)^\theta$（$S=|A+A|$、$\theta>0$）——因 $n/S\asymp L^{d-8}\to0$ 而 $E_4\ge n^5/128$，两式矛盾。
   **临界性**：$d=7$ 时 $H=M^{7/8}$，得 $E_4\gg M^{7/8}n^4$，故 (4.2) 的 $M^1$ 指数在任意子集上已尖锐到 $M^{1/8}$（不存在一致优于 $M^{1/8}$ 的改进）。**A1 在该族上成立，不能写成「A1 被违反」**。
3. **不能**用本文声称「任意子集上 $E_4\le M^{\varepsilon}n^4$」或「$E_4\le M^{\varepsilon}n^4|A+A|$」。H–W 给的是 $M^{1+\varepsilon}$；$M^0$ 是缺口。这五篇文献都不覆盖任意子集上的 $E_4$（见同批 `lai-wu-2026-*`、`cushman-demeter-wu-2026-*`、`anderson-hu-liu-talmage-2023-*`、`biggs-2021-*` 的引用边界）。
4. **无权三次估计是引用，不是本文证明**：$a\equiv1$ 的 $\lVert Ea\rVert_8^8\le CN\lVert a\rVert^8$ 出自 Vaughan（*On Waring's problem for cubes*, J. reine angew. Math. 365 (1986), Theorem 2），H–W 只是引用它来说明 (4.2) 尖锐。引用时应写「H–W 引 Vaughan」。
5. **页码/版本差异**：arXiv v1 共 13 页、无印刷页码；期刊版 15612–15631。「第 15627 页紧随定理的无权三次估计」这一页码来自任务书，本地只核对了 arXiv v1 全文（该段位于 Theorem 4.1 陈述之后、证明之前），**印刷页码未独立核实**。
6. **记号换算**：H–W 的环境是 $[-N,N]$、$a$ 的 $\ell^2$ 范数；我们的 $A\subseteq[1,M]$、$n=|A|$。取 $N=M$ 即可嵌入，但 $A$ 的**基数**与其**支撑半径**是两个量，抄写公式时不能把 $N$ 直接换成 $n$。

## 纸笔核查记录

- **核查日期 / 审校者**：`2026-12-05` · `lit-digests`（DeepSeek Harness 子代理）+ 人工纸笔复核（arXiv v1 全文逐字 + Crossref 记录 + Python 精确计数）。
- **核对对象**：arXiv:1911.12262v1 §4 Theorem 4.1、(4.1)、(4.2)、(4.3)、定理后紧随的无权三次段落；§2 Theorem 2.1、Lemma 2.2；§3 Lemma 3.5、Theorem 3.4。期刊卷期页与 DOI 经 Crossref `10.1093/imrn/rnab113` 核对（卷 2022、期 20、页 15612–15631、OUP）。
- **8 项必检结论**：
  - `quantifiers_uniformity`：`PASS` — (4.1)(4.2) 对一切 $N$、一切 $\phi$（$\deg k\ge3$）、一切复系数 $a$ 成立，$C_\varepsilon$ 只依赖 $\varepsilon$。
  - `log_and_boundary_terms`：`PASS` — $N^\varepsilon$ 与 $(\log N)^4$ 的来源清楚（Lemma 2.2 的归约代价）；$h\in[-4N,4N]$、$|l|\le CN^k$ 的截断均为有限区间。
  - `sign_and_parity`：`PASS` — 全部为绝对/平方计数，无符号问题；差值分解 $\phi(x)-\phi(y)=(x-y)\psi(x,y)$ 无歧义。
  - `effectiveness_clarity`：`CAVEAT` — $C_\varepsilon$、$\kappa$ 均非显式，$\varepsilon$-removal 只给「存在」；不能当数值常数用。
  - `circularity_hidden_assumptions`：`PASS` — 无素数输入、无 GRH、无循环引用；Theorem 3.4 里对 $\phi_1$ 线性的归约明确写出。
  - `scaling_edge_cases`：`PASS` — $N=1$、$A$ 单点 $n=1$（$E_4=1$）与 $A=[-N,N]$ 两端均自洽。
  - `citation_and_errata`：`CAVEAT` — 印刷页码（15627）与「紧随定理」的位置只按 arXiv v1 核对，**页码未独立核实**；无权估计归属 Vaughan 1986。
  - `empirical_or_formal_check`：`PASS`（有限规模）— 见下。
- **纸笔/数值复算**：
  1. 取 $a=\mathbf{1}_A$ 时 $\lVert a\rVert_{\ell^2}^8=(|A|^2)^4=|A|^4$，故 (4.2) 等价于 $E_4(A)\le C_\varepsilon N^{1+\varepsilon}|A|^4$。
  2. $A\subseteq[1,M]$ 时 $|A+A|\le 2M-1$，代入 A1 得 $E_4\le 2CM^\varepsilon n^4M$，与 (4.2) 只差常数 2 与 $\varepsilon$ 记账；方向只有 A1 $\Rightarrow$ (4.2)。
  3. $k\ge27$ 的指数：$k=27$ 时 $\frac{16}{3\sqrt{81}}=0.59259\ldots$、$\max\{\frac{2}{\sqrt{27}},\frac{1}{\sqrt{27}}+\frac{6}{30}\}=\max\{0.38490,0.39254\}=0.39254$，和 $=0.98513<1$，与「$k\ge27$ 时指数 $<1$」一致；$k\to\infty$ 时趋于 0，与「$1-\delta\to0$」一致。
  4. Python 精确计数（$n\le12$，$P(a)=a^3$）：全区间 $A=[1,N]$ 有 $E_4/n^4=17.27,19.68,25.81$（$N=8,10,12$），即 $E_4\asymp N^{5}$、$E_4/n^4\asymp 2N$（与 $N^{1+o(1)}$ 相容）；$E_4/(n^4|A+A|)=1.15,1.04,1.12$。等差列 $A=\{1,1+d,\dots\}$ 与两分块 $A=B\cup C$（$L=4..6$、间距 $D=20..100$）上，$E_4/(n^4|A+A|)\in[0.57,1.09]$。结论：A1 的 $|A+A|$ 因子是**真实内容**且被这些族满足，而 (4.2) 完全不携带它。
  5. **B∪C 精确族的代数核对**（$M=L^8$、$H=L^d$、$Q=M/H$、$B=[1,H]$、$C=\{H,\dots,QH\}$）：$|A|=H+Q-1$；$B+C$ 覆盖 $[H+1,QH+H]$（因 $B$ 是长度 $H$ 的整块，每个模 $H$ 的剩余类都被填满），故 $|A+A|\asymp M$；$B\subseteq A$ 给 $E_4\ge E_4(B)\ge H^5/4$。A1 右端 $\asymp M^\varepsilon n^4|A+A|\asymp L^{4d+8}$、左端 $\asymp L^{5d}$，**比值 $\asymp L^{d-8}\le1$（$d\le8$）⟹ A1 成立**；同时 $n^5(n/|A+A|)^\theta\asymp L^{5d-(8-d)\theta}<E_4$ 对一切 $\theta>0$，故「倍增换节省」形式被否证。$d=7$ 时 $E_4\gg M^{7/8}n^4$，即 (4.2) 的 $M^1$ 在任意子集上已尖锐到 $M^{1/8}$。
  6. 未重证任何定理，未跑 Lean（本轮交付是文献 digest，不是形式化）。

## 7. L3 正文与源码获取指引

- arXiv 记录：`https://arxiv.org/abs/1911.12262`；PDF：`https://arxiv.org/pdf/1911.12262`；HTML（实验版）：`https://arxiv.org/html/1911.12262v1`。
- 期刊版：`https://doi.org/10.1093/imrn/rnab113`（IMRN 2022 (20), 15612–15631，订阅制；本仓不镜像）。
- 本仓按需拉取：`python scripts/lit_fetch.py --id hughes-wooley-2022-discrete-restriction-cubic`（只写 `.cache/literature/`，遵守版权红线）。
- 对照阅读：同批 [`lai-wu-2026-cubic-l8-restriction`](./lai-wu-2026-cubic-l8-restriction.md)（把 $I_8$ 的指数从 $1/2$ 推到 $1/2-1/47500$）、[`anderson-hu-liu-talmage-2023-ellipsephic-tenth-moment`](./anderson-hu-liu-talmage-2023-ellipsephic-tenth-moment.md)（把 Theorem 2.1 的 $A^5$ 用到 ellipsephic 集上）。
