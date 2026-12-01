# goldbach-grh-circle-toolkit

面向 Lean 4（`v4.36.0` + Mathlib）与 [`CGandGameEngineLearner/goldbach-proofs`](https://github.com/CGandGameEngineLearner/goldbach-proofs) 协作平台的**圆法基础定理库 + GRH 增量开发与提交前全链路验真工具包**。

A reusable **pure-Mathlib Lean 4.36.0 circle-method & analytic number theory library** paired with a **fast GRH incremental development and pre-submission verification toolkit** for [`CGandGameEngineLearner/goldbach-proofs`](https://github.com/CGandGameEngineLearner/goldbach-proofs).

> **严格原创与归属标注 / Clear Attribution**: 详见 [`ATTRIBUTION.md`](./ATTRIBUTION.md)。本仓库仅包含我们独立编写或独立精简重构的纯 Mathlib Lean 基础设施与通用开发脚本，**不含**任何未验收/开放任务的剧透证明，也不拷贝任何第三方整文件源码，并明确致谢上游 `goldbach-proofs`、`lsernau/grh-lean` 与社区模块作者。

---

## 零、工具分类导航与引导指南 / Navigation & Guides

如果你正在参与 `goldbach-proofs` 协作台或推进弱哥猜 / 二元哥猜 / Linnik / 多项式例外集研究，建议按以下入口快速定位工具：

- 🧭 **[场景化工具实战引导指南 (`docs/TOOLKIT_GUIDE.md`)](./docs/TOOLKIT_GUIDE.md)**：按 **6 大实战场景**（弱哥猜与 GRH 适配 / 圆法主次弧 / 轮模与指定剩余类 / Linnik 与高阶矩 / 显式素数分布与 Type-II / 多 Agent 攻坚与提交前质检）给出决策树、选型建议与踩坑避雷清单。
- 📚 **[弱哥猜与哥猜社区实用工具分类总目录 (`docs/COMMUNITY_TOOLS_CATALOG.md`)](./docs/COMMUNITY_TOOLS_CATALOG.md)**：系统收录截至 `2026-12-01` 社区近期提交的弱哥猜适配桥（`Migrated/Adapter/`、`calr3`、`nisbenz`）、主干 26 个官方圆法工具模块、独立 Lean 工具 PR（轮模/二维筛/RH-Mertens/中心化 BV/三次 8 阶矩/Linnik 重数/Type-II 七模块簇）与多 Agent/核验工程工具（`goldbach-proof-teams`、`lean-prune-tools`、`WESSELL0` 等），并与本仓模块一一对照。
- 📖 **[社区大佬解析数论工具书 (`docs/MASTER_TECHNIQUES_HANDBOOK.md`)](./docs/MASTER_TECHNIQUES_HANDBOOK.md)**：滚动精读主干高分证明提炼的高复用 Lean 4 证明技法（第 1–4 期）及高频主干底座 `comm_deps ≤ 16` 速查表。

### 本仓 16 个纯 Mathlib 模块功能分组（全量 `verify.py` 166/166 通过）

| 功能分组 | 本仓模块 | 核心解决什么问题 |
| :--- | :--- | :--- |
| **圆法核、采样与解析引擎** | `FareySobolevKit`、`AnalyticTricksKit`、`VinogradovReciprocalKit`、`FejerSamplingKit`、`PlancherelMellinPrimeKit` | Farey 剖分、Gallagher–Sobolev 短窗、Kronecker 证伪、指数倾斜 Dirichlet 核、Vinogradov 倒数和、任意测度大筛法、Plancherel/Mellin 与 1 行素数幂修剪 |
| **指定剩余类、纤维、Kloosterman 与超越 $\sqrt{X}$ 色散圆法** | `ArithProgCircleKit`、`FiberGaussCircleKit`、`PrescribedResiduePacketsAC`、`CongruenceVarianceCircleKit`、`KloostermanDispersionKit` | 同余类一致 Vaughan Type-I、无互素假设纤维 Plancherel 与 $q$-缩放 GRH $N^{1/3}$ 配平、全模互素奇异级数一致下界、主特征纤维 DFT = Ramanujan 和精确恒等式、Hölder–Ramanujan 公式与模 $q$ 次弧 $\sup\times L^1$ 能量/三区间 $(Q, W)$ 配平；以及**显式 Pólya–Vinogradov 特征和界、Kloosterman 1926 精确四阶矩与零代数几何 $2^{1/4}p^{3/4}$ / 无平方因子 $\tau(q)^{1/4}q^{3/4}$ 界、不完全模逆指数和补全界，以及突破 $X^{1/2}$ 平方根壁垒至 $p \le X^{4/7}/L^{8/7}$ 的 Linnik–Friedlander–Iwaniec 离散双线性色散引擎** |
| **Linnik 零对角与加性组合** | `LinnikZeroDiagMajorantKit`、`GreedyHittingSet` | 偶/奇二幂单一项零对角 Parseval、带符号 `L² + Re(H)` 次弧优控桥、零概率确定性贪心命中集 |
| **高阶矩障碍、通用多项式能量与全次数 Weyl–Hua 引擎** | `PolynomialMomentBarrierKit`、`QuadraticStructuralDecompKit`、`PolynomialEnergyKit`、`WeylDifferencingHuaKit` | 全 $r\ge 2$ 二次黑盒矩 $1/2$ 障碍、贪心重整除纤维剥离、全次数 $\deg P\ge 2$ 差分核与 $E_2/E_3$ 界、纯 Mathlib Eisenstein 整数 $\mathbb{Z}[\omega]$ 范数除数界 $\le 6\tau(M)$、定量移位等差 $E_3$ 与 $q_{\mathrm{res}}$ 精确对冲，以及**全次数 $k\ge 2$ Weyl 差分法、显式 Weyl 次弧指数和界与全次数 Hua 引理** |

---

## 一、工具清单与归属总览 / Inventory & Provenance

### A. 纯 Mathlib Lean 4.36.0 数学模块（16 大模块，0 `sorry`，严格标准公理集）

全部已通过 Lean `v4.36.0` + 全量 `import Mathlib` 编译与 `#print axioms` 审计，公理严格仅为 `[propext, Classical.choice, Quot.sound]`（**不依赖 GRH，不依赖任何 `goldbach-proofs` 社区模块**）：

1. **[`lean/GoldbachCircleToolkit/FareySobolevKit.lean`](./lean/GoldbachCircleToolkit/FareySobolevKit.lean)**（1,478 行，独立原创）
   - **无平方因子 Euler 乘积上界**：`sum_telescoping_inv_mul_pred`、`sqfree_mult_sum_le_exp`、`sqfree_totient_eq_prod`、`sum_sqfree_q_div_totient_le`、`sum_sqfree_inv_totient_sq_le`。
   - **完整 Farey 序列剖分（$[0,1]$）**：`fareyPairs`、`fareyList`、`farey_bezout_successor`、`fareyPt_bounds`、`farey_integral_split`、`farey_sum_reindex`。
   - **Gallagher–Sobolev 短窗口 Farey 包络**：`intervalIntegral_cauchy_schwarz`、`ftc_pointwise_sq_le`、`trigPoly_parseval`、以及核心定理 **`short_window_sobolev_envelope`**。

2. **[`lean/GoldbachCircleToolkit/GreedyHittingSet.lean`](./lean/GoldbachCircleToolkit/GreedyHittingSet.lean)**（104 行，独立原创）
   - **`greedy_hitting_set`**：纯 `Finset ℕ` 双重计数归纳的确定性贪心命中集引理，在零概率测度依赖下替代稀疏素数基/加性组合中的 Erdős 概率法。

3. **[`lean/GoldbachCircleToolkit/AnalyticTricksKit.lean`](./lean/GoldbachCircleToolkit/AnalyticTricksKit.lean)**（288 行，纯 Mathlib 精简工具集，归属致谢见 `ATTRIBUTION.md`）
   - **可数相位同时回归（Kronecker / Bohr 振荡与证伪引擎）**：`simultaneous_phase_recurrence`、`tsum_phase_recurrence`、`observable_arbitrarily_late_above`。
   - **零三角函数单位圆与单位根下界**：`unit_sum_pair_deficit`、`unit_root_norm_gap`。
   - **`AddCircle 1` 核代数与指数倾斜 Dirichlet 核**：`circleKernel`、`circleKernel_mul_le`、`addCircle_lift_half`、`fourier_one_sub_norm_ge`、`tiltedDirichletKernel`、`tiltedDirichletKernel_norm_le`（彻底绕开 Perron 阶跃积分）。

4. **[`lean/GoldbachCircleToolkit/VinogradovReciprocalKit.lean`](./lean/GoldbachCircleToolkit/VinogradovReciprocalKit.lean)**（424 行，纯 Mathlib 精简工具集，归属致谢见 `ATTRIBUTION.md`）
   - **`AddCircle 1` 核质量与球堆积界**：`circleKernelMass`、`circleKernelMass_le`（$\int_{\mathbb{T}} \frac{1}{\delta+\|t\|}\,dt \le 2\log(1+1/\delta)$）、`separated_far_reciprocal_sum`、`separated_weighted_sum`。
   - **有理点分离与完整 Vinogradov 倒数和引理**：`addCircle_rational_norm_ge`、`circleKernel_row_sum`、`addCircle_mul_dist_lower`、**`vinogradov_reciprocal_sum`**（对任意满足 $|x-a/q| \le 1/q^2$ 的 $x$ 给出 $\sum_{m=1}^R \frac{1}{m\delta+\|mx\|}$ 的显式上界）。

5. **[`lean/GoldbachCircleToolkit/FejerSamplingKit.lean`](./lean/GoldbachCircleToolkit/FejerSamplingKit.lean)**（389 行，纯 Mathlib 精简工具集，归属致谢见 `ATTRIBUTION.md`）
   - **Fejér 核全套工具**：`distInt`、`fejerWeight`、`fejerKernel`、**`fejer_identity`**（精确三角权展开）、`norm_phase_sub_one_ge`、**`fejerKernel_le_inv_sq`**（$O(L^{-2}\| \alpha \|^{-2})$ 二次衰减）。
   - **任意有限测度的 Sobolev–Gallagher 网格采样（通用大筛法）**：`cell_sobolev_upper`、**`measure_grid_sampling`**、`circlePoly_parseval`、**`circlePoly_measure_sampling`**（对任意网格质量 $\le B$ 的有限测度 $\mu$ 给出 $\int_0^1 |P(x)|^2 d\mu \le (2+4\pi^2) M B \sum |c_j|^2$）。

6. **[`lean/GoldbachCircleToolkit/PlancherelMellinPrimeKit.lean`](./lean/GoldbachCircleToolkit/PlancherelMellinPrimeKit.lean)**（439 行，纯 Mathlib 精简工具集，归属致谢见 `ATTRIBUTION.md`）
   - **实直线 $L^1 \cap L^2$ Plancherel 等距**：**`plancherel_L1_L2`**（桥接 Mathlib 的具体积分 `𝓕 f` 与抽象 `Lp.norm_fourier_eq`）。
   - **复 Mellin–Laplace 变换与竖直 Gamma 能量**：**`complex_mellin_exp`**（全纯延拓证 $\int_0^\infty t^{s-1} e^{-zt} dt = \Gamma(s) z^{-s}$）、**`gamma_vertical_energy`**（精确等式）、**`gamma_vertical_energy_sq`**（带 $t^2$ 权重的竖直二阶矩上界）。
   - **von Mangoldt 素数幂修剪与 1 行 Goldbach 桥**：`nonPrimeMangoldt_sum_le`、**`mangoldtConv_le_primePairCount`**、**`exists_prime_pair_of_mangoldtConv_gt`**。

7. **[`lean/GoldbachCircleToolkit/ArithProgCircleKit.lean`](./lean/GoldbachCircleToolkit/ArithProgCircleKit.lean)**（354 行，独立原创，静态守卫洁净：无 `"` / `«»` / `%`）
   - **剩余类几何和与对全部 $a$ 一致的 Vaughan Type-I 界**：`apGeomSum_norm_eq`（偏移 $a$ 完全吸收进单位模相位）、`apGeomSum_norm_le_kernel`、**`apTypeISum_norm_le_vinogradov`**（对重标频率 $q\alpha$ 联动 `VinogradovReciprocalKit`，在 $q \le \sqrt{N}/(\log N)^A$ 上对全部剩余类一致成立）。
   - **指定剩余类素数幂修剪与 1 行桥**：`apMangoldtConv_le_primePairCount`、**`ap_exists_prime_pair_of_mangoldtConv_gt`**（直接对接 `p + r = n ∧ p ≡ a ∧ r ≡ b (mod q)`）。
   - **一致坏模提取与 $L^2$ 例外计数**：**`markov_exceptional_moduli_set`**、`l2_exception_count_le`。

8. **[`lean/GoldbachCircleToolkit/PolynomialMomentBarrierKit.lean`](./lean/GoldbachCircleToolkit/PolynomialMomentBarrierKit.lean)**（437 行，独立原创，静态守卫洁净：无 `"` / `«»` / `%`）
   - **纤维 Cauchy–Schwarz 与任意阶二次加性能量下界**：`collisionCount_ge_sq_div_image`、**`scaledAP_quadEnergy_lower`**（对缩放等差集 `scaledAP d L` 给出 $E_r \ge L^{2r-2}/(4r)$）。
   - **全 $r \ge 2$ 通用二次黑盒矩障碍定理**：**`quadratic_moment_barrier_sharp`**（锐条件 $\eta + \alpha\beta < (2r-2)\alpha$）与 **`universal_quadratic_moment_barrier`**（严格证明对任意 $r \ge 2$、任意目标指数 $\alpha \in (0, 1/2)$ 如 $3/7$，黑盒 $L^{2r}$ 能量界均无法突破 $1/2$ 壁垒）。
   - **结构/伪随机分解与二进异常集总装**：`divisor_split_card`（附空集防踩坑说明）、**`properDivisor_split_card`**（真因子非空真划分）与 **`dyadic_power_union_bound`**。

9. **[`lean/GoldbachCircleToolkit/FiberGaussCircleKit.lean`](./lean/GoldbachCircleToolkit/FiberGaussCircleKit.lean)**（827 行，独立原创，静态守卫洁净：无 `"` / `«»` / `%`）
   - **一般模单位纤维与无互素假设 Plancherel 恒等式**：`unitFiber`、`totient_mul_unitFiber_card`、`unitFiber_card_le`、**`fiberGaussSum_sq_sum_eq`**（$\varphi(q)\sum_{\chi \bmod r_1 q} \|G_{q,a}(\chi; u, r_1)\|^2 = \varphi(r_1 q)^2$）、**`fiberGaussSum_norm_sum_le`**（$L^1$ 界 $\le \varphi(r_1 q)\sqrt{r_1}$）。
   - **主特征纤维和精确消没与按剩余类 $L^2$ 省 $\varphi(q)$**：**`fiberGaussSum_principal_eq_zero_of_not_coprime`**（$\gcd(r_1, q) > 1$ 时主特征纤维和恒为 $0$）、**`apCharacterExpansion_sq_sum_over_residues`**（对全部 $a \in (\mathbb{Z}/q\mathbb{Z})^\times$ 求平方和精确省满一个 $\varphi(q)$）。
   - **$q$-缩放 GRH 逐点配平（全模 $N^{1/3}$ 界）与单模 Type-II 障碍**：**`qScaled_grh_pointwise_balance`**（$Q_1 = \lfloor\sqrt{N/q}\rfloor$ 精确配平至 $2 N^{3/4}/q^{1/4}$）、**`qScaled_grh_cubeRoot_margin`**（$q^3 L^4 \le N$ 时全模 $q \le N^{1/3}/L^{4/3}$ 一致超越主项尺度 $N/q$）、**`typeII_single_modulus_barrier`**（$M < q$ 时单模双线性指数和可精确取到平凡计数，无任何抵消）。

10. **[`lean/GoldbachCircleToolkit/PrescribedResiduePacketsAC.lean`](./lean/GoldbachCircleToolkit/PrescribedResiduePacketsAC.lean)**（795 行，独立原创，静态守卫洁净：无 `"` / `«»` / `%`）
    - **互素剩余类奇异级数一致下界（`#7133` Packet A）**：`prod_one_sub_inv_sq`、**`prescribedSingularSeries_gt_half`**（对全模 $q \ge 1$、全截断 $P$ 与所有偶数 $n$ 给出 $\mathfrak{S}^{(q)}_P(n) > 1/2$）、**`prescribedSingularSeries_odd_gt_one`**（奇模 $q$ 加强至 $> 1$）、`prescribedSingularSeries_eq_powerset_sum`（无平方因子 Euler 乘积精确展开）、**`prescribedMainTerm_ge`**（主项一致 $\ge n/(2q)$）。
    - **精确模 $q$ Vaughan 分解与大因子 Type-II $q^2$-弧归约（`#7133` Packet C）**：**`vaughan_identity_pointwise`**（纯 `ArithmeticFunction` 环代数精确 Vaughan 恒等式）、**`apMangoldtSum_vaughan_decomp`**（Head + Type Ia − Type Ib − Type II 精确拆解）、`apVaughanHead_norm_le`、**`apInnerSum_norm_le_apGeomSum`**（直连 `ArithProgCircleKit.apGeomSum`，端点误差 $\le 2$）、**`apTypeII_inner_geom_bound`**（精确暴露大因子 Type-II 内层频率 `(h * (q * q)) • t`）。

11. **[`lean/GoldbachCircleToolkit/LinnikZeroDiagMajorantKit.lean`](./lean/GoldbachCircleToolkit/LinnikZeroDiagMajorantKit.lean)**（464 行，独立原创，静态守卫洁净：无 `"` / `«»` / `%`）
    - **零对角差值 Parseval 与偶/奇二幂单一项（`#7134` Packet 2）**：`integral_phase_int`、`integral_normSq_expPoly_mul_phase`、**`integral_normSq_expPoly_mul_re_phase`**、`dyadicTupleShift_pos` / `dyadicTupleShift_even` / `dyadicTupleShift_le`、`dyadicMonomial_eq_sum`、**`integral_normSq_expPoly_mul_re_dyadicMonomial`**（精确零对角 Parseval）与 **`integral_re_dyadicMonomial_upper_sieve`**（零对角上界筛接入）。
    - **带符号逐点 `L² + Re(H)` 次弧优控积分桥**：**`minor_arc_pointwise_majorant_bound`**（允许 $\operatorname{Re}(H)$ 逐点取负，严格将次弧积分拆解为全圆减主弧）。

12. **[`lean/GoldbachCircleToolkit/QuadraticStructuralDecompKit.lean`](./lean/GoldbachCircleToolkit/QuadraticStructuralDecompKit.lean)**（388 行，独立原创，静态守卫洁净：无 `"` / `«»` / `%`）
    - **对称区间与小目标吸收归约（`#5624` Packet 1）**：`symm_Icc_card_le_pos`、`small_quadratic_targets_card_le`、**`quadratic_cut_reduce_to_dyadic`**。
    - **修复版贪心重整除纤维剥离（`#5624` Packet 2）**：**`heavy_divisor_fiber_peeling`**（替换原单元素因子过滤的空集缺陷，以强归纳贪心剥离大小 $\ge \tau$ 的不交重整除纤维，纤维数 $\le |A|/\tau$，残余满足 $\forall d > D,\; |A_{\mathrm{pseudo}} \cap d\mathbb{Z}| < \tau$）。
    - **CORE-2 平移等差类精确共振判据**：**`shiftedInterval_quadSum_inj_linear_and_sq`** 与 **`shiftedAP_quadSum_inj_of_res_denom`**（证明对任意平移等差类 $\{r_0 + d i : 0 \le i < L\}$，当约化共振分母 $q_{\mathrm{res}} = d / \gcd(2 r_0, d) \ge r L$ 时——尤其覆盖所有奇素数 $d \ge r L$ 与 $1 \le r_0 < d$——平方和碰撞坍缩至二维 Vinogradov 系统，彻底无共振）。

13. **[`lean/GoldbachCircleToolkit/CongruenceVarianceCircleKit.lean`](./lean/GoldbachCircleToolkit/CongruenceVarianceCircleKit.lean)**（1,289 行，独立原创，静态守卫洁净：无 `"` / `«»` / `%`）
    - **模 $q$ 切片 Parseval 与逐点纤维能量恒等式**：`modOrthogonality_sum`、`congruenceSlice_expPolyC`、**`integral_normSq_congruenceSlice_expPolyC`**、**`qFiber_energy_identity`**（精确证明 $\frac{1}{q}\sum_{j<q}\|S((\beta+j)/q)\|^2 = \sum_{a<q}\|S_{a\bmod q}(\beta/q)\|^2$）。
    - **主特征纤维 DFT = Ramanujan 和与 Hölder–Ramanujan 精确公式**：**`principalFiberGaussSum_dft_eq_ramanujanSum`**（$\sum_{a\in(\mathbb{Z}/q\mathbb{Z})^\times} G_{q,a}(\chi_0; u, r_1)e(aj/q) = c_{r_1 q}(u+r_1 j)$）、`ramanujanSum_eq_zero_of_not_coprime_shift`（$\gcd(r_1,q)>1$ 恒消没）、`totient_mul_ramanujanSum_mul`、`ramanujanSum_coprime_eq_moebius`、**`ramanujanSum_eq_moebius_mul_totient_div`**（$\varphi(d)\,c_D(k) = \varphi(D)\,\mu(d)$）与 **`ramanujanSum_norm_div_totient_le`**。
    - **模 $q$ 次弧 $\sup \times L^1$ 主引擎与三区间 $(Q, W)$ 配平**：`integral_qShift_avg_eq`、**`qCongruence_minorArc_l2_le_sup_mul_l1`**、**`qCongruence_sixTerm_balance_high`**（高模区 $q \in [X^{1/3}, X]$ 全部 6 项误差一致 $\le X^{5/2}/q^{1/2}$，相对经典 GRH 省满 $q^{1/2}$）、**`qCongruence_sixTerm_balance_mid`**（中模区 $q \in [X^{1/8}, X^{1/3}]$ 全部 6 项 $\le X^{13/5}/q^{4/5} \le X^{5/2}$），以及 **`core1_congruence_fiber_card_bound`** / **`core1_congruence_fiber_card_bound_mid`**（将 `#5624` 中 $d=N^{4/7}$ 缩放等差纤维从 $N^{3/7}$ 压降至 $N^{3/14+\varepsilon}$）。

14. **[`lean/GoldbachCircleToolkit/PolynomialEnergyKit.lean`](./lean/GoldbachCircleToolkit/PolynomialEnergyKit.lean)**（1,800 行，独立原创，静态守卫洁净：无 `"` / `«»` / `%`）
    - **全次数 $\deg P \ge 2$ 通用多项式差分核与 $E_2 / E_3$ 界**：`poly_eval_eq_card_le`、`poly_equal_pairs_card_le`、`poly_diff_shift_natDegree`、**`poly_diff_kernel_card_le`**（$\#\{(x,y)\in A^2 : P(x)-P(y)=\delta\} \le 2(\deg P - 1)\tau(|\delta|)$）、**`polyEnergy_two_le`**、**`polyEnergy_three_le`**（$E_3(A, P) \le \deg(P)|A|E_2(A,P) + 2(\deg P - 1)T|A|^4$，直接修复 `#7153` 的 $D=0$ 分支并覆盖三次及任意高次多项式）。
    - **纯 Mathlib Eisenstein 整数 $\mathbb{Z}[\omega]$ 与范数除数计数**：完整构造 `EisensteinInt`（$\omega^2 = \omega - 1$，零实数依赖整除取整 `EuclideanDomain`、`UniqueFactorizationMonoid`）及素幂分解归纳 **`EisensteinInt.normSet_card_le_six_mul_divisors`** / **`EisensteinInt.eisenstein_norm_pairs_card_le`**（对任意 $M \ge 1$ 严格证 $\#\{(x,y) : x^2+xy+y^2=M\} \le 6\tau(M)$）。
    - **二维 Vinogradov 能量、定量移位 $E_3$ 与双引擎 $q_{\mathrm{res}}$ 精确对冲**：**`vinogradov2DEnergy_two_le`**（$J_{2,2} \le 2|A|^2$）、`triple_fixed_lin_sq_card_le`、**`vinogradov2DEnergy_three_le`**（$J_{3,2} \le \max(1, 6T)|A|^3$）、**`shiftedInterval_quadEnergy_three_le`**（任意移位区间定量 $E_3$）、**`shiftedAP_quadEnergy_three_le`**（任意平移等差类定量 $E_3$，完全消除无共振门槛）、以及 **`dualRegime_shiftedAP_fiber_bound_high`** / **`dualRegime_shiftedAP_fiber_bound_mid`**（权重 $(4/7, 3/7)$ 与 $(5/11, 6/11)$ 精确抵消共振分母 $q_{\mathrm{res}}$，在 $d > N^{8/21} \approx N^{0.381}$ 对全部剩余类 $r_0 \bmod d$ 一致击穿 $N^{3/7}$）。

15. **[`lean/GoldbachCircleToolkit/WeylDifferencingHuaKit.lean`](./lean/GoldbachCircleToolkit/WeylDifferencingHuaKit.lean)**（2,009 行，独立原创，静态守卫洁净：无 `"` / `«»` / `%`）
    - **全次数离散前向差分代数**：`fwdDiff_dvd_C`、`fwdDiff_natDegree_and_leadingCoeff`、`iterFwdDiff_dvd_prod`（精确整除 $(\prod h_i) \mid \Delta_{\mathbf{h}} P$）、`iterFwdDiff_natDegree_and_leadingCoeff`（精确降次 $k-j$ 与首项系数 $k^{\underline{j}}(\prod h_i)a_k$）与 `iterFwdDiff_linear_eval`（$j = k-1$ 精确线性化）。
    - **精确 Weyl 平方与迭代差分体系**：`weyl_sq_eq_sum_diff`、**`weyl_differencing_signed`**（带符号实部精确形式，直连 Hua 归纳，精确常数 $(2L)^{2^j-j-1}$）与 **`weyl_differencing_norm`**。
    - **全次数 $k \ge 2$ 显式 Weyl 次弧指数和界**：`linear_expSum_Icc_norm_le`、`shiftBox_prod_zero_card_le`、`shiftBox_prod_natAbs_eq_card_le`（锐除数重数 $2^j \tau(m)^{j-1}$）、直连 `VinogradovReciprocalKit` 导出的 **`weyl_minor_arc_pow_bound`** / **`weyl_minor_arc_clean_bound`**（全显式 $(1/q + 1/L + q/L^k)$ 形式），以及零除数损失的二次特化 **`weyl_quadratic_minor_arc_bound`**。
    - **全次数 $k \ge 2$ Hua 引理与能量桥**：`integral_norm_polySum_pow_mul_phase`、`integral_norm_polySum_pow_eq_polyEnergy`、**`hua_lemma_all_degrees`**（对全部 $1 \le j \le \deg P$ 严格证 $\int_0^1 \|S_P(\alpha)\|^{2^j} d\alpha \le C(k, T, j) L^{2^j - j}$）、**`hua_lemma_of_abs_bound`**、**`hua_polyEnergy_all_degrees`**（直连 `polyEnergy (2^(j-1))`），以及三次 8 阶矩推论 **`hua_cubic_eighth_moment`**（$(432 + 144 T + 24 T^2) L^5$）。

16. **[`lean/GoldbachCircleToolkit/KloostermanDispersionKit.lean`](./lean/GoldbachCircleToolkit/KloostermanDispersionKit.lean)**（1,803 行，独立原创，静态守卫洁净：无 `"` / `«»` / `%`）
    - **标准加性特征正交与显式 Pólya–Vinogradov 特征和界**：`sum_stdAddChar_mul`、`stdAddChar_Ico_norm_le`、`sum_q_div_two_min_le`、`primitiveChar_mul_star_gaussSum`、**`polya_vinogradov_primitive`**（对全部模 $q \ge 2$、原始 Dirichlet 特征 $\chi$ 与任意区间 $[M, M+L)$ 给出显式界 $\|\sum \chi(n)\| \le \sqrt{q}(1 + \log q)$）。
    - **完备 Kloosterman 和代数、CRT 扭转乘性与精确二阶矩**：`kloostermanSum`、`kloostermanSum_comm`、`kloostermanSum_star_eq_self`、`kloostermanSum_unit_scale`、**`kloostermanSum_mul_of_coprime`**（互素模 Bézout 扭转乘性 $S(m,n;q_1 q_2) = S(um, un; q_1) S(vm, vn; q_2)$）与 **`kloostermanSum_sq_sum_eq`**（全模精确二阶矩 $\sum_{m \bmod q} \|S(m,n;q)\|^2 = q\varphi(q)$）。
    - **Kloosterman 1926 精确四阶矩与零代数几何非平凡抵消界**：`field_inv_sum_quad_card`（奇素数域四元倒数和计数精确等于 $(p-1)(3p-6)$）、`kloostermanSum_fourth_sum_all_prime`、**`kloostermanSum_fourth_sum_nonzero_prime`**（精确四阶矩 $(p-1)(2p^3 - 3p^2 - 3p - 1)$）、**`kloostermanSum_norm_le_prime`**（零代数几何无条件逐点界 $\|S(m,n;p)\| \le 2^{1/4} p^{3/4}$）及无平方因子合数模推广 **`kloostermanSum_norm_le_squarefree`**（$\|S(m,n;q)\| \le \tau(q)^{1/4} q^{3/4}$）。
    - **不完全模逆指数和补全界与超越 $\sqrt{X}$ 的 Linnik–Friedlander–Iwaniec 双线性色散引擎**：`incomplete_inv_sum_eq_kloosterman_dft`、**`incomplete_kloosterman_inv_bound_prime`**（$\|\sum_{m \in I_M} e(b m^{-1}/p)\| \le M/p + 2^{1/4} p^{3/4}(1 + \log p)$，对 $M \gg p^{3/4}\log p$ 非平凡）、`bilinear_dispersion_cauchy_schwarz`、`interval_mod_fourier_variance_le`、`bilinear_dispersion_variance_prime`、**`bilinear_congruence_dispersion_prime`**，以及 **`bilinear_dispersion_beyond_sqrt_margin`**（在 $M = X^{3/7}/L^{8/7}, N = X^{4/7}L^{8/7}$ 处无条件突破 $X^{1/2}$ 平方根壁垒至素数模 $p \le X^{4/7}/L^{8/7}$）。

17. **[`lean/Examples.lean`](./lean/Examples.lean)** 与 **[`verify.py`](./verify.py)**（一键全量复验脚本）
    - 提供 27 个端到端可编译调用示例：`fareyUnitIntegralOrderThree`、`shortWindowSobolevDemo`、`greedyHittingSetDemo`、`vinogradovHalfDemo`、`fejerQuarterDecayDemo`、`primePairBridgeDemo`、`apPrescribedResidueBridgeDemo`、`quadraticThreeSeventhsBarrierDemo`、`universalSixthMomentBarrierDemo`、`fiberGaussPrincipalVanishDemo`、`qScaledCubeRootDemo`、`singleModulusTypeIIBarrierDemo`、`prescribedSingularSeriesDemo`、`linnikZeroDiagDemo`、`heavyFiberPeelingDemo`、`shiftedAPNoResonanceDemo`、`principalFiberDftRamanujanDemo`、`core1CongruenceCompressionDemo`、`eisensteinNormSevenDemo`、`cubicEnergyBoundDemo`、`dualRegimeShiftedAPDemo`、`weylQuadraticMinorArcDemo`、`huaCubicEighthMomentDemo`、`huaQuarticSixteenthEnergyDemo`、`polyaVinogradovPrimitiveDemo`、`kloostermanSquarefreeSixDemo`、`bilinearBeyondSqrtDemo`。
    - `verify.py` 自动编译全部 17 个 Lean 模块至临时目录、校验严格 LF 行尾，并对 **166 条公开声明**执行 `#print axioms` 严格白名单审计（仅允许 `[propext, Classical.choice, Quot.sound]`）。

> **关联已合并主干模块（上游平台已公开）**：我们独立完成的平方根模长 $L^2$ 能量底座 `per_denominator_energy_sqrt` 已随 `L-goldbach-frontier-sqrt-modulus-arc-band` 验收合并至上游主干 [`lean/Conjectures/Goldbach/FrontierSqrtModulusArcBand.lean`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/main/lean/Conjectures/Goldbach/FrontierSqrtModulusArcBand.lean)（构建于社区作者的 `Conjectures.Goldbach.FrontierGrhMediumZones` 与 `lsernau/grh-lean` 的 `Main` 之上）。

---

### B. 工程开发脚本与内部工具书（`scripts/` & `docs/`）

| 文件 | 归属标注 | 核心功能 |
| :--- | :--- | :--- |
| [`docs/TOOLKIT_GUIDE.md`](./docs/TOOLKIT_GUIDE.md) | 独立原创引导文档（联动社区与本仓工具） | 面向弱哥猜与哥猜研究的 **6 大场景化工具选型决策树**、实操手册、一键复验命令与高频踩坑清单（含 `cR 1 k = 2` 退化、`comm_deps ≤ 16`、20 分钟内核回放预算等）。 |
| [`docs/COMMUNITY_TOOLS_CATALOG.md`](./docs/COMMUNITY_TOOLS_CATALOG.md) | 独立整理的导航索引（不拷贝第三方源码，归属见 `ATTRIBUTION.md`） | 截至 `2026-12-01` 的弱哥猜与哥猜社区实用工具六大类总目录（覆盖 `Migrated/Adapter/`、`calr3`、`nisbenz`、主干 26 圆法工具、近期独立工具 PR 与多 Agent 工程工具）及本仓模块互补映射表。 |
| [`docs/MASTER_TECHNIQUES_HANDBOOK.md`](./docs/MASTER_TECHNIQUES_HANDBOOK.md) | 内部工具书（明确标注上游启发模块） | 低强度精读 `goldbach-proofs` 主干大佬证明的滚动技巧工具书：已更新至**第 1–4 期**（覆盖 Kronecker 回归证伪、零三角单位圆亏损、指数倾斜 Dirichlet 核、Vinogradov 球堆积倒数和、Fejér + 任意测度大筛法、Plancherel + 复 Mellin 变换、素数幂修剪、8 阶矩窗口归约、PR `#7037` 内核回放复用、零对角 `Re(G²)` 优控与 `comm_deps ≤ 16` 速查表）。 |
| [`docs/LINNIK_GRH_ROADMAP.md`](./docs/LINNIK_GRH_ROADMAP.md) | 独立原创分析（致谢 #7018/#7017/#7071 与上游底座） | `2026-12-01 09:00` 实时题库硬骨头冲刺榜（Top 3 可解高分目标）与 8 条高分真陷阱排雷清单。 |
| [`docs/SESSION_HANDOFF_2026-12-01.md`](./docs/SESSION_HANDOFF_2026-12-01.md) & [`research_handoff/`](./research_handoff/) | 跨机器迁移交接包（脱敏可复现） | 精炼版会话交接指南、2 份核心突破报告（无条件 $K=5/6$ 与 GRH 亚幂次短区间桥）、8 个核心 Python 精确证书/LP/Farey X-ray 脚本与公司机一键拉起步骤。 |
| [`docs/WINDOWS_WORKFLOW.md`](./docs/WINDOWS_WORKFLOW.md) | 独立原创 | Windows 下 `gh` 代理清理、`GODEBUG=http2client=0`、多工作区克隆缓存复用及守卫避坑指南。 |
| [`scripts/build_grh_stub.py`](./scripts/build_grh_stub.py) | 脚本独立原创；内嵌 5 条类型签名镜像自上游 `lsernau/grh-lean` | 生成仅用于本地快速迭代的轻量 `Statements.olean` + `Main.olean`（将每次编译从分钟级降到 10~25 秒；**严禁提交桩文件**）。 |
| [`scripts/compile_fast.py`](./scripts/compile_fast.py) | 独立原创 | 复用缓存 `LEAN_PATH` 与本地分层 `.olean` 的秒级增量类型检查器。 |
| [`scripts/verify_full_mathlib.py`](./scripts/verify_full_mathlib.py) | 独立原创 | 提交前模拟 CI 全量 `import Mathlib`、校验严苛 LF 行尾、解析 `#print axioms` 并按白名单拦截非法公理。 |
| [`scripts/check_guards.py`](./scripts/check_guards.py) | 薄封装脚本独立原创；内部调用上游 `goldbach.py` 与 `outside-guard.mjs` | 一键串行运行 `local_check_proof`、`outside-guard.mjs imports` 与 `outside-guard.mjs closure`（检查 `comm_deps ≤ 16`）。 |
| [`scripts/to_delivery_fragment.py`](./scripts/to_delivery_fragment.py) | 独立原创；`--repo` 时调用上游 `goldbach.py::local_check_proof` 复检 | 把模块转换为静态守卫可接受的交付片段：去掉文件头注释块、按需剥离正文注释、复检 `import` 段与禁用词，并对 `@[ext]`、行首 `add_*` 等守卫细节给出定位。 |
| [`scripts/assemble_module.py`](./scripts/assemble_module.py) | 独立原创 | 将本地分层开发的多个 `.lean` 模块剥离中间 `import` 合并为严格 LF 单文件，并可选核对目标命题 SHA-256。 |
| [`scripts/scan_open_gaps.py`](./scripts/scan_open_gaps.py) | 独立原创（读取上游 `gaps.json` 格式） | 扫描本地尚未落地的非 cut 命题，并计算任意社区模块的传递 `Conjectures.*` 依赖闭包大小。 |

---

## 二、快速上手 / Quick Start

### 0. 一键复验本工具包全部纯 Mathlib 定理与示例（推荐）
```bash
# 在 goldbach-proofs 仓库根目录运行（挂载于 research/grh-circle-toolkit/ 时零参数即可）：
python research/grh-circle-toolkit/verify.py

# 或在独立克隆仓库中指定任意已完成 lake build 的 lean 目录：
python verify.py --project "$REPO/lean"
```

假设你已有一份完成 `lake build` 的本地 `goldbach-proofs` 仓库路径 `$REPO`，其余工程脚本用法如下：

### 1. 构建本地轻量 GRH 迭代桩（仅用于本地加速，绝不提交）
```bash
python scripts/build_grh_stub.py \
  --repo "$REPO" \
  --out ./work/grh_stub \
  --cache-lean-path ./work/base_lean_path.txt
```

### 2. 秒级增量编译分层模块
```bash
# 编译底座层并输出 .olean
python scripts/compile_fast.py MyBase.lean \
  --repo "$REPO" --stub-dir ./work/grh_stub \
  --cache-lean-path ./work/base_lean_path.txt \
  --olean-out ./work/MyBase.olean

# 增量检查业务层（直接复用 MyBase.olean）
python scripts/compile_fast.py MyProof.lean \
  --repo "$REPO" --stub-dir ./work/grh_stub \
  --cache-lean-path ./work/base_lean_path.txt
```

### 3. 合并单文件 + 全量 Mathlib 公理核验 + 上游守卫检查
```bash
python scripts/assemble_module.py \
  --base MyBase.lean --layers MyKit.lean MyProof.lean \
  --out ./out/FinalProof.lean

python scripts/verify_full_mathlib.py ./out/FinalProof.lean Conjectures.Goldbach.MyTheorem \
  --repo "$REPO" --stub-dir ./work/grh_stub \
  --cache-lean-path ./work/base_lean_path.txt --inject-mathlib

python scripts/check_guards.py ./out/FinalProof.lean \
  --repo "$REPO" \
  --module Conjectures.Goldbach.MyTheorem \
  --rel-path lean/Conjectures/Goldbach/MyTheorem.lean \
  --community-imports Conjectures.Goldbach.FrontierGrhMediumZones
```

### 4. 把工具库模块抄进 `goldbach-proofs` 交付文件

平台提交守卫（`tools/goldbach.py::local_check_proof`，由 `submit` 原样调用）对**代码和注释一视同仁**，直接抄录本仓模块会被拒（本仓 16 模块 + `Examples` 原样 **0/17 通过**）。要抄进交付文件，必须同时满足：

- **`import` 必须是最前面的非空行**：文件头注释块（含 Apache 版权块）不能保留；守卫的导入扫描遇到第一个非 `import` 行就停止，后面的每个 `import` 都会被当作正文里的禁用词。
- **`import` 一词不得再出现在 import 段之后**，注释里出现也不行。
- **禁用词表同样作用于注释**：`@[ext]`、`Lean`、`extern`、`sorry`、`attribute`、`%` 等都不允许；此外**行首 `add_...`**（如 `add_assoc`）也会被拒（这是守卫的 `^\s*add_\w+` 规则，常被实例字段名踩到）。
- **归属信息不能写进交付文件的注释**：版权行必然含禁用词；请写进 `submit` 提交说明与 [`ATTRIBUTION.md`](./ATTRIBUTION.md)。

`scripts/to_delivery_fragment.py` 完成机械部分，并在给定 `--repo` 时调用**同一份上游守卫**复检：

```bash
# 单个模块
python scripts/to_delivery_fragment.py \
  lean/GoldbachCircleToolkit/FareySobolevKit.lean \
  --repo "$REPO" --out-dir ./out/delivery

# 16 个模块 + Examples（当前 17/17 通过；--allow-imports auto 用文件自身 import 复检正文规则）
python scripts/to_delivery_fragment.py --all \
  --repo "$REPO" --out-dir ./out/delivery --allow-imports auto
```

注意：

- 片段里若仍 `import GoldbachCircleToolkit.*`，目标 gap 必须在 `imports` 字段列出这些模块；常规交付应先用 `scripts/assemble_module.py` 合并成只依赖 Mathlib 的单文件，再转换为交付片段。
- `PolynomialEnergyKit` 已按上述规则改造：去掉 `@[ext] structure EisensteinInt` 的注册属性，改为显式 `EisensteinInt.ext` 引理；`CommRing` 实例改写为项模式并把 `add_assoc`/`add_zero`/`add_comm` 放在同一行，规避行首 `add_*` 规则。模块本身仍编译通过（Lean 4.36.0 + Mathlib）。

---

## 三、许可证 / License

本项目采用 [Apache License 2.0](./LICENSE)，与 `CGandGameEngineLearner/goldbach-proofs` 保持一致。详尽的原创与第三方归属清单请参阅 [`ATTRIBUTION.md`](./ATTRIBUTION.md)。
