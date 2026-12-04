# 哥德巴赫路线障碍图谱、围绕 2026 破奇偶方法的初等恒等式与候选命题指南

本文档与配套纯 Mathlib 模块 [`lean/GoldbachCircleToolkit/RamareParityIdentityKit.lean`](../lean/GoldbachCircleToolkit/RamareParityIdentityKit.lean)（命名空间 `GoldbachCircleToolkit.RamareParity`）、结构化数据表 [`docs/route_barriers_2026.json`](./route_barriers_2026.json) 及离线检索脚本 [`scripts/route_barriers.py`](../scripts/route_barriers.py) 共同构成面向 Agent 与研究者的**选题排雷与围绕加权伸缩图/Ramaré 框架的初等代数基础设施**。

> **能力范围与非过度声明说明（Scope & Accuracy Notice）**
> - `RamareParityIdentityKit.lean` 形式化的全部定理均为**围绕 Ramaré 分解、潘承洞双 Möbius 拆分、Dirichlet 特征正交化、Mathlib `ArithmeticFunction.liouville` 及共享余因子行列式的初等代数恒等式与有限和 Cauchy–Schwarz 不等式**。
> - 本模块**并未形式化** Lichtman（`arXiv:2611.28392`）或 Lü–Wang–Wu（`arXiv:2610.20242`）中的**解析 Type II 双线性色散估计、主次弧积分界，亦未形式化移位素数或 $N = p + a \cdot q$ 候选渐近定理本身**。Agent 在调用本模块时，切勿误认为破奇偶所需的 Type II 核心估计已在 Lean 中证毕。
> - **综述来源说明**：五类受阻路线分类、余因子 Cauchy–Schwarz 观察与衍生候选靶点提炼自 2026 年 12 月 3 日在 AI4S 哥德巴赫维护协作群内流转的未署名综述手稿《Goldbach investigation: what was checked and what came out of it》（由仓库维护者 `@Crescent12138` 转发供工具库消化整理，原稿未内嵌作者署名及公开链接；欢迎原作者随时通过 Issue/PR 认领具名致谢），并对照了潘承洞（1982）、Ramaré（1995）、`arXiv:2610.20242` 与 `arXiv:2611.28392` 原始文献。

- **快速检索某条路线是否已知受阻**：
  ```bash
  python scripts/route_barriers.py --query "GPY"
  python scripts/route_barriers.py --category analytic-zeros
  python scripts/route_barriers.py --status candidate-new
  ```
- **同时检索外部失败路线台账**（[`docs/route_barriers.d/`](./route_barriers.d/README.md)，目前收录 goldbach-frontier 台账 394 条；未经审稿，只作指引，命中后请读原条目）：
  ```bash
  python scripts/route_barriers.py --query "Kloosterman" --brief
  python scripts/route_barriers.py --source goldbach-frontier --category lean --status FALSE --brief
  ```
- **在偶数 $4 \le N \le 5000$ 上数值复核全部初等精确恒等式**（复杂度 $\mathcal{O}(N \cdot d(N)^2)$，超限需显式传 `--allow-large`）：
  ```bash
  python scripts/route_barriers.py --verify-identities 400
  ```

---

## 一、五类结构性受阻路线排雷总表（防无效切题与算力空转）

在对二元哥德巴赫问题（$N = p + p'$）的 52 条尝试路线排查中，所有不引入「双振荡双线性符号」或「小素因子乘法伸缩自由度」的方案均定量止步于以下五道屏障：

| 屏障类别 | 典型受阻方案 | 定量死点与数学根因 | 本仓已形式化的初等恒等式（`GoldbachCircleToolkit.RamareParity`） |
| :--- | :--- | :--- | :--- |
| **1. 筛法奇偶性与区域对消** | 粗糙对抽屉原理、Chebyshev 对数拆分、GPY 对称截断、潘承洞双 Möbius 区域 $\mathcal{Q}$（$R_3$）、直接对 Möbius 变量打块素数标记 | 线性筛在分布水平 $\theta = 1$ 时仍 1:1 打平；GPY 反射余项在单点 $N$ 非平方故无正性；潘承洞区域 $\mathcal{Q}$（$d, d' > \sqrt{N}$）平凡界约 $N(\log N)^4/16$，要求全分块一致节省超 $(\log N)^{-4}$；**大于块上界的素数恒无块素因子，按标记/未标记拆分时主目标在两侧同系数精确抵消**。 | `prime_unmarked_of_gt_block`<br>`marked_unmarked_binary_cancellation`<br>`pan_double_moebius_goldbach_identity`<br>`pan_divisor_region_split` |
| **2. GRH 逐点圆法与零点统计假设** | GRH 逐点次弧估计、模 $N$ 偶/奇 Dirichlet 特征差、Montgomery 猜想、零点对关联、低位零点奇偶分布 | GRH 逐点 Cauchy–Schwarz 余项为 $O(N\log N)$，距主项 $\mathfrak{S}(N)N$ **恰好缺失 1 个 $\log N$ 因子**（Tao 删减素数反例表明任何次弧丢 $\log$ 的 $L^2$ 论证均不可行）；偶/奇特征差等价于既约类 $a$ 与 $-a$ 协方差，Cauchy–Schwarz 仅给相关系数 $\ge -1$（哥猜需 $> -1/\log N$）；对关联仅在关于 $N$ 平均时省去 1 个 $\log$。 | `dirichletChar_neg_one_eq_one_or_neg_one`<br>`even_sub_odd_dirichletChar_normSq_eq`<br>`opposite_unit_correlation_ge_neg_sq_sum` |
| **3. 平均化与无穷复杂度退化** | Green–Tao 素数线性方程组、$G(N)$ 混合高阶矩、稠密模型转移、大筛法例外集、高阶 Fourier 分析 | 二元型 $(n, N-n)$ 线性部成比例，属无穷复杂度退化情形；相对误差 $o(1)$ 的矩估计对密度零例外集失明；GRH 下大筛法例外集停留在 Parseval 地板 $X^{1/2+\varepsilon}$。 | — |
| **4. 超 $1/2$ 分布水平与 Kloosterman 分数** | DFI / Bettin–Chandee / Fouvry–Michel 型 Kloosterman 分块界；BFI / Maynard / Lichtman / Pascadi 超 $1/2$ 分布定理 | 处处平方根相消仅覆盖 $\beta + 2\beta' > 1$（当 $b, b' \le N^{1/3}$ 时 $(d,d')$ 对数多于方程解数）；**现有超 $1/2$ 分布水平全部依赖固定非零剩余类**，而哥猜剩余类为随模增长的 $N$，指数退化失效。 | — |
| **5. 代数符号抵消与轨道分辨率失配** | Frey 曲线 $y^2=x(x-a)(x+b)$ 根数、Rédei 符号、$\theta^3$ 模形式与 Serre 定理、Walsh–Hadamard 二次域正性、Hecke 球面点 | 二次互反律使 $a$ 与 $N-a$ 的交叉局部符号完全抵消；$\theta^3$ 仅给出 $p f^2$ 表法奇偶性（几乎所有 $N$ 为偶数，不保非零存在性）；唯一与 $\lambda$ 卷积恒非负的是平方数示性函数 $1*\lambda = \mathbf{1}_{\square}$，密度过稀。 | `liouville_sq_eq_one`<br>`reflected_liouville_dilation_eq`<br>`sum_divisors_liouville_eq_sq_indicator`<br>`liouville_conv_shifted_eq_squares` |

---

## 二、围绕 2026 加权伸缩图框架的初等归约步骤与未证候选推论

### 1. 初等过滤有限和 Cauchy–Schwarz 与外部 Type II 输入的边界
在 2026 年破奇偶预印本（Lü–Wang–Wu `arXiv:2610.20242` 与 Lichtman `arXiv:2611.28392`，均为未经同行评审预印本）的归约框架中，对含块素因子的整数 $v = a \cdot q$ 施用逐点 Ramaré 拆分（`ramare_marked_pointwise`）后，对余因子 $q$ 施用初等有限和 Cauchy–Schwarz 不等式：

$$\left\|\sum_{q \in Q} c(q) S(q)\right\|^2 \le B^2 \cdot |Q \cap \mathrm{supp}(c)| \cdot \sum_{q \in Q} \|S(q)\|^2.$$

本仓 `GoldbachCircleToolkit.RamareParity` 中的 `cofactor_cauchy_schwarz_support` 与 `cofactor_cauchy_schwarz_prime_indicator` **仅形式化了上述初等有限和 Cauchy–Schwarz 不等式本身**：它说明上界右侧不依赖 $c(q)$ 的符号相消，但**真正困难的解析核心是对二阶矩 $\sum_{q \in Q} \|S(q)\|^2$ 的加权伸缩图 Type II 色散界（尚未在本仓形式化）**。只有当外部额外供给该 Type II 二阶矩估计时，方可将 $c$ 取为 $\mathbf{1}_{\mathrm{Prime}}$。

### 2. 文献综述提出的未形式化候选推论与严格前置条件
1. **移位素数精确因子数渐近公式（未形式化候选推论）**：若 Lichtman `arXiv:2611.28392` 中的双线性主次弧二阶矩估计经核验成立，并对另一素数变量配齐 Vaughan 分解与 $\mathbf{1}_{\mathcal{A}} * \mathbf{1}_{\mathrm{Prime}}$ 的 Bombieri–Vinogradov 输入，则计数
   $$\#\{p \le x : p + 2 = p_1\cdots p_k \cdot q,\ p_i \in I_i,\ q \text{ 为素数}\}$$
   在 $k$ 充分大（粗估 $k \ge 9$）时有望取得渐近公式。
2. **亚幂次余因子哥德巴赫表示（未形式化候选推论，额外依赖 GRH 与大移位转移）**：若进一步完成从固定移位到大移位 $h = N$ 的转移，则对充分大偶数 $N$ 有望研究 $N = p + a \cdot q$（$p, q$ 为素数，$a = p_1\cdots p_k = N^{o(1)}$，$\Omega(N - p) = k + 1$）。当 $k = 0$ 时 $\mathcal{A} = \{1\}$ 无伸缩图自由度，不能退化为二元哥德巴赫猜想。

### 3. 固定偶数目标 $h = N$ 时的初等线性行列式同余恒等式
对于共享余因子对 $m n + N = a q$、$r s + N = b q$，`dilation_determinant_identity` 与 `dilation_determinant_modEq_target` 形式化了初等整数环恒等式：

$$b m n - a r s = N(a - b) \implies b m n \equiv a r s \pmod{N}.$$

该恒等式仅完成从共享余因子方程到模 $N$ 同余式的初等代数消元；后续模 $N$ Kloosterman 和相消与大移位方差估计仍属开放解析课题。

---

## 三、衍生研究靶点索引

`docs/route_barriers_2026.json` 另收录了三项与本仓 GRH / 圆法基础设施衔接的独立研究靶点供立项参考：
1. **引理 M（`P01-lemma-M-liouville-prime-multipliers`）**：GRH 下素数倍目标平均的反射 Liouville 相关性幂次节省 $\left|\sum_{P < p \le 2P} C(pN)\right| \ll \pi(P) P N P^{-1/5}(PN)^\varepsilon$（$P \ge N^\eta$），证明路线仅用圆法、Vinogradov 界（`VinogradovReciprocalKit`）、Gallagher 引理与 GRH 特征和界。
2. **小倍数哥德巴赫存在性（`P02-small-multiple-jN-goldbach`）**：GRH 下利用模 $N$ 素数分布方差证明存在 $j \le (\log N)^c$（$c \approx 2$）使得 $jN = p + p'$。
3. **模 $N$ 素数商覆盖（`P03-prime-quotient-classes-mod-N`）**：GRH 四阶矩证明模 $N$ 既约剩余类中除至多 $O((\log N)^5)$ 个例外类外均可表为 $p_1 p_2^{-1} \pmod N$（$p_1, p_2 < N$）。
