# 哥德巴赫路线障碍图谱、2026 破奇偶机制与候选命题指南

本文档与配套纯 Mathlib 模块 [`lean/GoldbachCircleToolkit/RamareParityIdentityKit.lean`](../lean/GoldbachCircleToolkit/RamareParityIdentityKit.lean)、结构化数据表 [`docs/route_barriers_2026.json`](./route_barriers_2026.json) 及离线检索脚本 [`scripts/route_barriers.py`](../scripts/route_barriers.py) 共同构成面向 Agent 与研究者的**选题排雷与破奇偶工具包**。

- **快速检索某条路线是否已知受阻**：
  ```bash
  python scripts/route_barriers.py --query "GPY"
  python scripts/route_barriers.py --category analytic-zeros
  python scripts/route_barriers.py --status candidate-new
  ```
- **在任意偶数 $N \ge 4$ 上数值复核全部精确恒等式**：
  ```bash
  python scripts/route_barriers.py --verify-identities 400
  ```

---

## 一、五类结构性受阻路线排雷总表（防无效切题与算力空转）

在对二元哥德巴赫问题（$N = p + p'$）的 52 条尝试路线排查中，所有不引入「双振荡双线性符号」或「小素因子乘法伸缩自由度」的方案均定量止步于以下五道屏障：

| 屏障类别 | 典型受阻方案 | 定量死点与数学根因 | 本仓已形式化定理（`RamareParityIdentityKit`） |
| :--- | :--- | :--- | :--- |
| **1. 筛法奇偶性与区域对消** | 粗糙对抽屉原理、Chebyshev 对数拆分、GPY 对称截断、潘承洞双 Möbius 区域 $\mathcal{Q}$（$R_3$）、直接对 Möbius 变量打块素数标记 | 线性筛在分布水平 $\theta = 1$ 时仍 1:1 打平；GPY 反射余项在单点 $N$ 非平方故无正性；潘承洞区域 $\mathcal{Q}$（$d, d' > \sqrt{N}$）平凡界约 $N(\log N)^4/16$，要求全分块一致节省超 $(\log N)^{-4}$；**大于块上界的素数恒无块素因子，按标记/未标记拆分时主目标在两侧同系数精确抵消**。 | `prime_unmarked_of_gt_block`<br>`marked_unmarked_binary_cancellation`<br>`pan_double_moebius_goldbach_identity`<br>`pan_divisor_region_split` |
| **2. GRH 逐点圆法与零点统计假设** | GRH 逐点次弧估计、模 $N$ 偶/奇 Dirichlet 特征差、Montgomery 猜想、零点对关联、低位零点奇偶分布 | GRH 逐点 Cauchy–Schwarz 余项为 $O(N\log N)$，距主项 $\mathfrak{S}(N)N$ **恰好缺失 1 个 $\log N$ 因子**（Tao 删减素数反例表明任何次弧丢 $\log$ 的 $L^2$ 论证均不可行）；偶/奇特征差等价于既约类 $a$ 与 $-a$ 协方差，Cauchy–Schwarz 仅给相关系数 $\ge -1$（哥猜需 $> -1/\log N$）；对关联仅在关于 $N$ 平均时省去 1 个 $\log$。 | `dirichletChar_neg_one_eq_one_or_neg_one`<br>`even_sub_odd_dirichletChar_normSq_eq`<br>`opposite_unit_correlation_ge_neg_sq_sum` |
| **3. 平均化与无穷复杂度退化** | Green–Tao 素数线性方程组、$G(N)$ 混合高阶矩、稠密模型转移、大筛法例外集、高阶 Fourier 分析 | 二元型 $(n, N-n)$ 线性部成比例，属无穷复杂度退化情形；相对误差 $o(1)$ 的矩估计对密度零例外集失明；GRH 下大筛法例外集停留在 Parseval 地板 $X^{1/2+\varepsilon}$。 | — |
| **4. 超 $1/2$ 分布水平与 Kloosterman 分数** | DFI / Bettin–Chandee / Fouvry–Michel 型 Kloosterman 分块界；BFI / Maynard / Lichtman / Pascadi 超 $1/2$ 分布定理 | 处处平方根相消仅覆盖 $\beta + 2\beta' > 1$（当 $b, b' \le N^{1/3}$ 时 $(d,d')$ 对数多于方程解数）；**现有超 $1/2$ 分布水平全部依赖固定非零剩余类**，而哥猜剩余类为随模增长的 $N$，指数退化失效。 | — |
| **5. 代数符号抵消与轨道分辨率失配** | Frey 曲线 $y^2=x(x-a)(x+b)$ 根数、Rédei 符号、$\theta^3$ 模形式与 Serre 定理、Walsh–Hadamard 二次域正性、Hecke 球面点 | 二次互反律使 $a$ 与 $N-a$ 的交叉局部符号完全抵消；$\theta^3$ 仅给出 $p f^2$ 表法奇偶性（几乎所有 $N$ 为偶数，不保非零存在性）；唯一与 $\lambda$ 卷积恒非负的是平方数示性函数 $1*\lambda = \mathbf{1}_{\square}$，密度过稀。 | `reflected_liouville_dilation_eq`<br>`sum_divisors_liouvilleInt_eq_sq_indicator`<br>`liouville_conv_shifted_eq_squares` |

---

## 二、2026 加权伸缩图机制与「余因子符号盲性」新候选结果

### 1. 共同机制与形式化余因子脱耦引理
2026 年破奇偶预印本（包括加权伸缩图 Type-II 估计、Lü–Wang–Wu `arXiv:2610.20242` 与 Lichtman `arXiv:2611.28392`，注意均为未经同行评审预印本）的核心机制是：在 $[\exp(L^\alpha), \exp(L^\beta)]$（$\beta < 1/2$）内选定 $k$ 个素数区间，令 $\mathcal{A}$ 为各区间取一素数之积（$a = x^{o(1)}$）。对含块素因子的典型整数 $v = a \cdot q$ 施用 Ramaré 恒等式后，对余因子 $q$ 取 Cauchy–Schwarz：

$$\left\|\sum_{q \in Q} c(q) S(q)\right\|^2 \le B^2 \cdot |Q \cap \mathrm{supp}(c)| \cdot \sum_{q \in Q} \|S(q)\|^2.$$

本仓 `RamareParityIdentityKit` 中的 `cofactor_cauchy_schwarz_support` 与 `cofactor_cauchy_schwarz_prime_indicator` 形式化了这一关键结构性质：**上界右侧完全不含余因子权重 $c(q)$ 的符号**。因此只要主次弧对 $\sum_q \|S(q)\|^2$ 的双线性对数幂次节省成立，将 $c$ 直接替换为素数示性函数 $\mathbf{1}_{\mathrm{Prime}}$ 依然保持全部节省（且支撑集基数 $|Q \cap \mathrm{Prime}|$ 额外多省一个对数因子）。

### 2. 候选命题与严格前置边界
1. **移位素数精确因子数渐近公式（无需大移位转移）**：在假定上述双线性主次弧命题成立并对另一素数变量作 Vaughan 分解（配合 $a = x^{o(1)}$ 时经典的 $\mathbf{1}_{\mathcal{A}} * \mathbf{1}_{\mathrm{Prime}}$ Bombieri–Vinogradov 定理）后，计数
   $$\#\{p \le x : p + 2 = p_1\cdots p_k \cdot q,\ p_i \in I_i,\ q \text{ 为素数}\}$$
   在 $k$ 充分大（粗估 $k \ge 9$）时具备渐近公式。
2. **亚幂次余因子哥德巴赫表示（需额外假定 GRH 与大移位转移）**：对充分大偶数 $N$，可将 $N$ 表为 $N = p + a \cdot q$（$p, q$ 为素数，$a = p_1\cdots p_k = N^{o(1)}$），精确指定 $\Omega(N - p) = k + 1$。
   - **重要边界警示**：上述命题目前属于**未完成完整证明核验的结构性候选推论**（依赖未审稿预印本中的双线性主次弧估计及大移位转移）；且当 $k = 0$ 时 $\mathcal{A} = \{1\}$ 失去伸缩图结构，不能退化为二元哥德巴赫猜想。

### 3. 固定偶数目标 $h = N$ 时的行列式同余归约
当把移位参数从固定常数 $h = 2$ 替换为大偶数目标 $h = N$（如研究 $\sum_{p < N} \mu(N - p) = o(\pi(N))$ 或反射二点 Chowla $C(N) \ll N(\log N)^{-c}$）时，共享余因子对 $m n + N = a q$、$r s + N = b q$ 满足 `RamareParityIdentityKit` 中的 `dilation_determinant_identity` 与 `dilation_determinant_modEq_target`：

$$b m n - a r s = N(a - b) \implies b m n \equiv a r s \pmod{N},$$

从而将几何位置条件精确转化为模 $N$ 乘法逆与 Kloosterman 和相消问题。

---

## 三、高可行性衍生研究靶点索引

除上述破奇偶主线外，`docs/route_barriers_2026.json` 收录了三项与本仓 GRH / 圆法基础设施直接衔接的独立命题供后续立项参考：
1. **引理 M（`P01-lemma-M-liouville-prime-multipliers`）**：GRH 下素数倍目标平均的反射 Liouville 相关性幂次节省 $\left|\sum_{P < p \le 2P} C(pN)\right| \ll \pi(P) P N P^{-1/5}(PN)^\varepsilon$（$P \ge N^\eta$），证明仅依赖圆法、Vinogradov 界（`VinogradovReciprocalKit`）、Gallagher 引理与 GRH 特征和界。
2. **小倍数哥德巴赫存在性（`P02-small-multiple-jN-goldbach`）**：GRH 下利用模 $N$ 素数分布方差证明存在 $j \le (\log N)^c$（$c \approx 2$）使得 $jN = p + p'$。
3. **模 $N$ 素数商覆盖（`P03-prime-quotient-classes-mod-N`）**：GRH 四阶矩证明模 $N$ 既约剩余类中除至多 $O((\log N)^5)$ 个例外类外均可表为 $p_1 p_2^{-1} \pmod N$（$p_1, p_2 < N$）。
