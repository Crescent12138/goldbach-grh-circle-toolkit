# 工具总库四层分类导航与内部知识二次蒸馏总览

> 本导览由 `python scripts/distill_knowledge.py distill --root .` 基于纯确定性规则生成（零大模型推理）。
> 遵循仓库单一事实源（SSOT，`CONTRIBUTING.md` §4.1）约定，本文档不写死模块总数或逐模块声明计数，所有定量指标、价值分与上游复用统计统一存放于机器可读索引 [`knowledge_distillation_index.json`](./knowledge_distillation_index.json)。

## 一、组织级仓库定位与四层架构定义

| 组织仓库 | 职责边界 | 目标受众 |
| :--- | :--- | :--- |
| `goldbach-proofs-resources/goldbach-grh-circle-toolkit` | 核心形式化数学库（L0-L3）+ 零推理确定性验证门禁 + 障碍蒸馏卡片库 | 全 Lean 4 社区研究者 & 哥猜证明 Agent |
| `goldbach-proofs-resources/goldbach-desk-index` | 上游研究台离线快照、陈述哈希对齐、题库状态差分与白名单索引仓 | 选题调度器 & 批量扫库流水线 |

- **`L0_HYGIENE_GUARD`**：形式化卫生、Mathlib 退化值陷阱防御与守卫原语；
- **`L1_GENERAL_MATHLIB`**：零哥猜耦合的全 Lean 4 社区通用纯 Mathlib 数学模块（谱论、凸对偶、极值组合、实分析与傅里叶采样）；
- **`L2_NUMBER_THEORY_CIRCLE_SIEVE`**：解析数论、Farey/圆法、筛法二次型与算术证书模块；
- **`L3_CONDITIONAL_GRH_FRONTIER`**：依赖上游 GRH 闭包的条件显式界与主弧桥接模块。

---

## 二、`L0–L3` 四层形式化模块选型引导表

### L1 · 全 Lean 社区通用纯 Mathlib 数学层（零哥猜耦合）

| 模块 (`import`) | 领域 | 档位 | 代表符号 | 选型引导（何时调用） |
| :--- | :--- | :---: | :--- | :--- |
| [`AnalyticTricksKit`](../lean/GoldbachCircleToolkit/AnalyticTricksKit.lean) | 实分析、分部求和与振荡积分 | `A` | `simultaneous_phase_recurrence`, `tiltedDirichletKernel_norm_le` | 常用解析放缩技巧：对数/幂次凹凸界、指示函数平滑主控与二进拆分不等式 |
| [`FejerSamplingKit`](../lean/GoldbachCircleToolkit/FejerSamplingKit.lean) | 傅里叶采样、Farey 剖分与圆法 | `A` | `fejer_identity`, `circlePoly_measure_sampling` | Fejér 核非负性、三角多项式等距采样恒等式与带限信号 L¹/L² 控制 |
| [`LinnikZeroDiagMajorantKit`](../lean/GoldbachCircleToolkit/LinnikZeroDiagMajorantKit.lean) | 素数分布、Dirichlet 特征矩与 GRH | `A` | `integral_normSq_expPoly_mul_re_dyadicMonomial`, `minor_arc_pointwise_majorant_bound` | 零对角 Parseval、二幂单项、带符号次弧优控 |
| [`PolynomialMomentBarrierKit`](../lean/GoldbachCircleToolkit/PolynomialMomentBarrierKit.lean) | 指数和、散度方法与同余方差 | `A` | `universal_quadratic_moment_barrier`, `quadratic_moment_barrier_sharp` | 高阶矩黑盒障碍、二次能量下界 |
| [`VinogradovReciprocalKit`](../lean/GoldbachCircleToolkit/VinogradovReciprocalKit.lean) | 指数和、散度方法与同余方差 | `A` | `addCircle_rational_norm_ge`, `vinogradov_reciprocal_sum` | 有理点分离、Vinogradov 倒数和 |
| [`PolynomialEnergyKit`](../lean/GoldbachCircleToolkit/PolynomialEnergyKit.lean) | 算子谱论、凸对偶与极值组合 | `A` | `poly_eval_eq_card_le`, `poly_equal_pairs_card_le` | 多项式值集加性能量、碰撞计数与高阶矩 Cauchy–Schwarz 归约 |
| [`WeylDifferencingHuaKit`](../lean/GoldbachCircleToolkit/WeylDifferencingHuaKit.lean) | 指数和、散度方法与同余方差 | `B` | `fwdDiff_eval`, `fwdDiff_zero` | Weyl 差分、次弧指数和、Hua 引理 |
| [`FiniteCosetSpectralKit`](../lean/GoldbachCircleToolkit/FiniteCosetSpectralKit.lean) | 算子谱论、凸对偶与极值组合 | `B` | `coset_cross_moment`, `coset_energy_le_multiplicity` | 有限阿贝尔群陪集投影、卷积范数与有限傅里叶谱分解不等式 |
| [`IncidenceCollinearityKit`](../lean/GoldbachCircleToolkit/IncidenceCollinearityKit.lean) | 算子谱论、凸对偶与极值组合 | `B` | `noThreeCollinear_grid_card_le_two_mul`, `modParabola_noThreeCollinear` | 无三点共线点集界、Kővári–Sós–Turán 二部图极值界与 Sidon 集加性能量界 |
| [`WeightedCovarianceKit`](../lean/GoldbachCircleToolkit/WeightedCovarianceKit.lean) | 算子谱论、凸对偶与极值组合 | `B` | `weighted_centering_identity`, `weighted_pairwise_variance_identity` | 未知平移下加权协方差二阶能量下界与对偶极值不等式（通用内积空间） |
| [`ResidueCapacityMatchingKit`](../lean/GoldbachCircleToolkit/ResidueCapacityMatchingKit.lean) | 指数和、散度方法与同余方差 | `B` | `heavy_children_card_le`, `residueCap_union_of_safe` | 分层剩余类容量安全扩展、互素仿射格点加性表示界、整除链锚点避让、平衡匹配与 Nat.nth 序统计跨界比值收敛。 |
| [`OscillatoryIntegralSmoothingKit`](../lean/GoldbachCircleToolkit/OscillatoryIntegralSmoothingKit.lean) | 实分析、分部求和与振荡积分 | `B` | `oscIntegral_ibp`, `vdc_first_deriv_bound` | 光滑截断窗函数下振荡积分的分部积分降阶与边界项消去 |
| [`FiniteSelbergKernelKit`](../lean/GoldbachCircleToolkit/FiniteSelbergKernelKit.lean) | 实分析、分部求和与振荡积分 | `B` | `orthogonal`, `energy` | 独立局部筛事件的正交展开、归一化二次型最小值及取到最小值的筛权 |
| [`MixedRadixRepresentationKit`](../lean/GoldbachCircleToolkit/MixedRadixRepresentationKit.lean) | 算子谱论、凸对偶与极值组合 | `B` | `digit_representation_product`, `encode_split` | 混合基数（Mixed-Radix）双射编码、数位分解与有限积空间枚举恒等式 |
| [`LinearProgramPackingDualityKit`](../lean/GoldbachCircleToolkit/LinearProgramPackingDualityKit.lean) | 算子谱论、凸对偶与极值组合 | `B` | `lp_weak_duality_le`, `lp_weak_duality_eq_iff_complementary_slackness` | 有限维线性规划弱对偶、严格分离无环流判据、单位方体投影宽度与最大流最小割 |
| [`QuadraticStructuralDecompKit`](../lean/GoldbachCircleToolkit/QuadraticStructuralDecompKit.lean) | 指数和、散度方法与同余方差 | `B` | `heavy_divisor_fiber_peeling`, `shiftedAP_quadSum_inj_of_res_denom` | 重整除纤维、共振、二次异常集 |
| [`CenteredBilinearReflectionKit`](../lean/GoldbachCircleToolkit/CenteredBilinearReflectionKit.lean) | 算子谱论、凸对偶与极值组合 | `B` | `real_integral_of_conj_reflect`, `arcBand_norm_integral_eq_abs_re` | 中心化双线性型反射对称分解与正交消去恒等式 |
| [`LinnikMechanism2Mod3Kit`](../lean/GoldbachCircleToolkit/LinnikMechanism2Mod3Kit.lean) | 素数分布、Dirichlet 特征矩与 GRH | `B` | `two_pow_add_eq_iff`, `dyadicQuadDiag_card` | 机制2四次二幂精确对角计数 2L^2-L、有符号整数移位 Parseval、\|S G^2\|^2 上界筛桥与模3三次单位根 D4/D6 精确恒等式及下界 |
| [`PartialSummationKit`](../lean/GoldbachCircleToolkit/PartialSummationKit.lean) | 实分析、分部求和与振荡积分 | `C` | `partial_summation_identity`, `sum_Ico_inv_mul_succ` | 离散窗口 Abel 分部求和恒等式与单调权函数差商控制（通用实/复序列） |
| [`FiniteCoverageKit`](../lean/GoldbachCircleToolkit/FiniteCoverageKit.lean) | 算子谱论、凸对偶与极值组合 | `C` | `threshold_coverage_bound`, `positive_coverage_bound` | 利用一阶矩与二阶矩（Paley–Zygmund / Cauchy–Schwarz）控制有限集覆盖基数下界 |
| [`PositiveSpectralExcessKit`](../lean/GoldbachCircleToolkit/PositiveSpectralExcessKit.lean) | 算子谱论、凸对偶与极值组合 | `C` | `norm_sqrt_sub_le`, `norm_posPart_sub_le` | 自伴算子摄动、Rayleigh 商下界与正谱余量估计的通用内积空间引理 |
| [`WindowCorrectionKit`](../lean/GoldbachCircleToolkit/WindowCorrectionKit.lean) | 实分析、分部求和与振荡积分 | `C` | `window_correction_sub_le_two_log_mul_psi_sub_theta`, `window_correction_le` | 有限求和滑动窗口边界修正项与加权均值稳定性估计 |
| [`GreedyHittingSet`](../lean/GoldbachCircleToolkit/GreedyHittingSet.lean) | 算子谱论、凸对偶与极值组合 | `C` | `greedy_hitting_set` | 有限超图贪心命中集（Hitting Set）对数近似上界与迭代消去引理 |

### L2 · 解析数论、圆法与筛法核心工具层

| 模块 (`import`) | 领域 | 档位 | 代表符号 | 选型引导（何时调用） |
| :--- | :--- | :---: | :--- | :--- |
| [`ArithProgCircleKit`](../lean/GoldbachCircleToolkit/ArithProgCircleKit.lean) | 傅里叶采样、Farey 剖分与圆法 | `A` | `apTypeISum_norm_le_vinogradov`, `ap_exists_prime_pair_of_mangoldtConv_gt` | 指定剩余类 Type-I、素数对桥、坏模计数 |
| [`PlancherelMellinPrimeKit`](../lean/GoldbachCircleToolkit/PlancherelMellinPrimeKit.lean) | 傅里叶采样、Farey 剖分与圆法 | `A` | `complex_mellin_exp`, `exists_prime_pair_of_mangoldtConv_gt` | Plancherel、Mellin、素数幂修剪、Goldbach 桥 |
| [`FiberGaussCircleKit`](../lean/GoldbachCircleToolkit/FiberGaussCircleKit.lean) | 傅里叶采样、Farey 剖分与圆法 | `B` | `fiberGaussSum_sq_sum_eq`, `qScaled_grh_cubeRoot_margin` | 单位纤维、Gauss 和、GRH 逐点配平 |
| [`FareySobolevKit`](../lean/GoldbachCircleToolkit/FareySobolevKit.lean) | 傅里叶采样、Farey 剖分与圆法 | `B` | `farey_integral_split`, `short_window_sobolev_envelope` | Farey 剖分、Euler 乘积、短窗 Sobolev 包络 |
| [`KloostermanDispersionKit`](../lean/GoldbachCircleToolkit/KloostermanDispersionKit.lean) | 指数和、散度方法与同余方差 | `B` | `stdAddChar_intCast_eq_phase`, `norm_stdAddChar` | Kloosterman 四阶矩、Pólya–Vinogradov、双线性色散 |
| [`ExplicitChebyshevMertensKit`](../lean/GoldbachCircleToolkit/ExplicitChebyshevMertensKit.lean) | 素数分布、Dirichlet 特征矩与 GRH | `B` | `chebPsiSum_eq_chebyshev`, `chebThetaSum_eq_chebyshev` | Chebyshev ψ/θ、Abel 求和、Mertens 极限、阶跃端点 |
| [`ApBlockSieveTrimKit`](../lean/GoldbachCircleToolkit/ApBlockSieveTrimKit.lean) | 筛法二次型、Buchstab 与奇偶障碍 | `B` | `apPsi_block_step`, `quotient_sieve_weighted_step` | 等差数列分块 ψ 增量夹逼、精确加权商值筛删元、真素数幂基数双射、阶乘互素素性判据与二幂移位上带删减 |
| [`BuchstabLevelKit`](../lean/GoldbachCircleToolkit/BuchstabLevelKit.lean) | 筛法二次型、Buchstab 与奇偶障碍 | `B` | `surv_card_buchstab`, `surv_card_lanes` | Buchstab first-hit bookkeeping for the middle-third pair sieve: exact band split, box-weight telescope (log 2), minFac multiplicativity, and the band-to-cofactor-lane transport. |
| [`DepthConservationKit`](../lean/GoldbachCircleToolkit/DepthConservationKit.lean) | 筛法二次型、Buchstab 与奇偶障碍 | `B` | `depthSum`, `altConst` | 交错有限差分与平方自由整数全对数深度 Möbius 和消去定理 |
| [`PrescribedResiduePacketsAC`](../lean/GoldbachCircleToolkit/PrescribedResiduePacketsAC.lean) | 指数和、散度方法与同余方差 | `B` | `prescribedSingularSeries_gt_half`, `apMangoldtSum_vaughan_decomp` | 指定剩余类奇异级数下界、Vaughan 分解 |
| [`SelbergSieveWheelKit`](../lean/GoldbachCircleToolkit/SelbergSieveWheelKit.lean) | 筛法二次型、Buchstab 与奇偶障碍 | `B` | `prod_primeFactors_eq_iff`, `primeFactors_mul_disjoint` | Selberg 筛权、无平方轮模、二幂移位桥 |
| [`FiniteQuadraticFibersKit`](../lean/GoldbachCircleToolkit/FiniteQuadraticFibersKit.lean) | 指数和、散度方法与同余方差 | `B` | `square_fiber_sum_by_signs`, `full_square_fiber_card` | 逐坐标平方纤维、奇平方自由模数和奇素数幂的平方根计数、二次高斯和能量 |
| [`CongruenceVarianceCircleKit`](../lean/GoldbachCircleToolkit/CongruenceVarianceCircleKit.lean) | 傅里叶采样、Farey 剖分与圆法 | `B` | `qFiber_energy_identity`, `qCongruence_sixTerm_balance_mid` | 切片 Parseval、Ramanujan 和、次弧配平 |
| [`PadicOrbitIndexKit`](../lean/GoldbachCircleToolkit/PadicOrbitIndexKit.lean) | 指数和、散度方法与同余方差 | `B` | `ultrametric_norm_sub_le_max`, `ultrametric_norm_add_eq_left` | 一般 p-adic 超度量、Hensel 开方与本原单位根提升、循环 DFT 轨道投影、对角 Z_p-格相对指数与驯分歧扩张 Q_p(p^(1/d)) |
| [`ChebyshevKernelSieveKit`](../lean/GoldbachCircleToolkit/ChebyshevKernelSieveKit.lean) | 筛法二次型、Buchstab 与奇偶障碍 | `B` | `logTwoBounds`, `rawBounds_gap_le` | 15 位精度 64-bit 对数网格、Mod-30 轮筛、256-bit Moment-SWAR、base-2^64 多项式 (cnt, wt) 提取、CTree 页树与无浮点二次守卫 |
| [`WeilDispersionKit`](../lean/GoldbachCircleToolkit/WeilDispersionKit.lean) | 指数和、散度方法与同余方差 | `B` | `minorArc_shift_lift`, `expPoly_l4_implies_pointwise_bound` | 跨模色散、扭曲仿射 Kloosterman 补全、mod q² 陪集、N^(2/7) 与 N^(1/3) 裕度 |
| [`DirichletMomentParityReductionKit`](../lean/GoldbachCircleToolkit/DirichletMomentParityReductionKit.lean) | 筛法二次型、Buchstab 与奇偶障碍 | `B` | `psiAP_two_mul_error_of_odd`, `dirichletChar_odd_orthogonality` | 通用奇模 q'→2q' Chebyshev ψ 误差转移、奇偶 Dirichlet 特征正交与对称窗反对称权消没、素数 Dirichlet 多项式 2k 阶矩 ≤ k!(∑\|a_p\|²)^k、迭代盒核指数衰减及 Ramanujan/GCD 二次尾和与区间计数界 |
| [`LargeValuesRankinSieveKit`](../lean/GoldbachCircleToolkit/LargeValuesRankinSieveKit.lean) | 筛法二次型、Buchstab 与奇偶障碍 | `B` | `halasz_montgomery_duality_sq`, `halasz_montgomery_card_le` | Halasz-Montgomery 大值对偶与 Boas-Bellman 不等式、2k 阶矩/Chebyshev 尾界与二进壳鸽笼、Rankin 光滑数 Ψ(X,y) 与尾倒数和 Euler 乘积界、调和/素数倒数窗对数界 |
| [`RamareParityIdentityKit`](../lean/GoldbachCircleToolkit/RamareParityIdentityKit.lean) | 筛法二次型、Buchstab 与奇偶障碍 | `B` | `cofactor_cauchy_schwarz_support`, `cofactor_cauchy_schwarz_prime_indicator` | 围绕 Ramaré 分解、潘承洞双 Möbius 区域拆分、偶/奇特征正交化、Mathlib Liouville 函数与共享余因子行列式的初等恒等式及过滤有限和 Cauchy–Schwarz 不等式（不含 2026 Type II 色散估计本身） |
| [`ResidueCrossMomentKit`](../lean/GoldbachCircleToolkit/ResidueCrossMomentKit.lean) | 指数和、散度方法与同余方差 | `B` | `cross_moment`, `folded_cross_moment_eq_lag_sum` | 任意阶带权表示数交叉矩，整数数据按模数合并时的非零位移项和无错位条件 |
| [`ArithmeticDivisorConstantsKit`](../lean/GoldbachCircleToolkit/ArithmeticDivisorConstantsKit.lean) | 素数分布、Dirichlet 特征矩与 GRH | `B` | `divisor_card_le_rpow`, `divisor_card_pow_le_rpow` | 显式除数亚多项式界 τ(n) ≤ C(δ)n^δ、高斯整数两平方和计数 r₂(n) ≤ 4τ(n)、Hadamard 四元组对称幂纤维界 R₄(S,Q,T) ≤ 12(τ\|K\|+τ\|R\|+1)、孪生素数常数 C₂ 真收敛与 1/2 < C₂ < 7/10 上下界及 Meissel-Mertens 素数级数可和性 |
| [`ResidueSecondMomentKit`](../lean/GoldbachCircleToolkit/ResidueSecondMomentKit.lean) | 指数和、散度方法与同余方差 | `C` | `residue_second_moment`, `representationCount` | 固定目标余数类上，有序和表示数的平方和等于两侧差值和余数计数的乘积和。 |
| [`FiniteBlockAnchorKit`](../lean/GoldbachCircleToolkit/FiniteBlockAnchorKit.lean) | 退化值防御与形式化算术证书 | `C` | `f03RepairOffsets`, `f03_anchor_prime` | 需要对有限区间大素数锚点构造确定性 Lucas 原根素性证书时调用 |

### L0 · 形式化卫生与退化值守卫层

| 模块 (`import`) | 领域 | 档位 | 代表符号 | 选型引导（何时调用） |
| :--- | :--- | :---: | :--- | :--- |
| [`JunkValueKit`](../lean/GoldbachCircleToolkit/JunkValueKit.lean) | 退化值防御与形式化算术证书 | `B` | `unguarded_l2_holds_at_every_scale`, `spike_eLpNorm_two` | 需要防御非可积积分=0、发散级数=0、自然数截断减法等 Mathlib 退化值陷阱时优先参考 |

### L3 · GRH 条件显式界与前沿规约层

| 模块 (`import`) | 领域 | 档位 | 代表符号 | 选型引导（何时调用） |
| :--- | :--- | :---: | :--- | :--- |
| [`MajorArcGRH`](../lean/TwistedPrimeSumGRH/MajorArcGRH.lean) | 素数分布、Dirichlet 特征矩与 GRH | `B` | `major_arc_integral_prime`, `major_arc_binary_prime` | GRH 主弧积分：S₁S₂ 换模型的积分误差、奇异积分、二元主项 ρ(m)·Σμ²c_q/φ²（Λ 与 θ 两版） |
| [`MajorArcDesk`](../lean/TwistedPrimeSumGRH/MajorArcDesk.lean) | 素数分布、Dirichlet 特征矩与 GRH | `B` | `integral_deskArcs`, `integral_deskArcs_compl` | 主弧积分的平台题面形式：∫₀¹ 1_{arcs} 与弧和互化（不相交 + 周期折叠）、半径 Q/(qM) 与长度 N 解耦、二元主项桥 |
| [`TwistedPrimeSumGRH`](../lean/TwistedPrimeSumGRH/TwistedPrimeSumGRH.lean) | 素数分布、Dirichlet 特征矩与 GRH | `B` | `sharp_twisted_bound`, `residue_twisted_bound` | GRH 扭曲素数和、剩余类、主弧、显式常数 K=825000 |
| [`MajorArcSingular`](../lean/TwistedPrimeSumGRH/MajorArcSingular.lean) | 素数分布、Dirichlet 特征矩与 GRH | `B` | `major_arc_shifts_prime`, `singular_series_lower` | 多位移主弧积分（G^k·e(−Nα) 型）、Ramanujan 和与截断奇异级数下界 ≥ 1 − 21·3^{ω_Q(m)}/√Q、GRH 主弧积分下界 |

---

## 三、内部探索与障碍记录二次蒸馏卡

> 分级标准：`GOLD` / `SILVER` / `BRONZE` 为具备无 `sorry` 归约产物、复现脚本或定量常数赤字测算的高信噪比卡片；`NEEDS_FORMAL_ANCHOR` 表示低信噪比记录（建议优先重写或补充无 `sorry` 归约/定量边界）。

| 蒸馏等级 | 记录文件 | 关联任务 / 切题 | 障碍类型 | 一句话结论与行动引导 |
| :---: | :--- | :--- | :--- | :--- |
| **`GOLD`** | [`2026-12-02-cut-9f24f4a2.md`](../docs/attempts/2026-12-02-cut-9f24f4a2.md) | `L-goldbach-cut-9f24f4a2a517fbf954004386, L-goldbach-linnik-six-subpower-shift` | `SORRY_FREE_COMPANION_LEAN` | 多份在架冻结命题严格等价（纯 Mathlib 已证）： → **附带静态无 sorry 归约源码（离线扫描未运行 Lean 内核类型检查，复用前须先在本地编译并核对公理）** |
| **`GOLD`** | [`2026-12-01-cut-4d63a197.md`](../docs/attempts/2026-12-01-cut-4d63a197.md) | `L-goldbach-binary-shift-dyadic-band-mass, L-goldbach-cut-4d63a19702e4921661ef4543` | `REFUTED_CONSTANT_DEFICIT` | 这是一条坏切题，不是“难”。冻结命题要求中央带素对质量达到 `37/30 = 1.23333`（按 `R(m)/m` 归一），而模型的真实主弧极限 `C_maj ∈ (1.2259864, 1.2260837)`，赤字 0.00725–0.00735（门槛的 0.59%）。 → **避开正面强攻：题面常数超过主弧渐近真值（坏切题），优先复核数值反例与切题边界** |
| **`GOLD`** | [`2026-12-01-cut-b664f921.md`](../docs/attempts/2026-12-01-cut-b664f921.md) | `L-goldbach-cut-756d10db76cd43da7f0162e7, L-goldbach-cut-b664f921e8f212184b4e75cd` | `REFUTED_CONSTANT_DEFICIT` | 命题为真：窗口 `[n/2, 5n/8)`（`n=2^k`）上的 von Mangoldt 双线性质量实测 `P(k)/2^k ≈ 0.165`，与奇异级数预测 `𝔖(2^k)/8 = 1.320324/8 = 0.165040` 吻合；门槛 `(8951/80000 + 1/1000)n = 0.1128875n` 约为真值的 68.4%，余量 46%。 → **避开正面强攻：题面常数超过主弧渐近真值（坏切题），优先复核数值反例与切题边界** |
| **`GOLD`** | [`2026-12-03-red-team-b-inverse-window.md`](../docs/attempts/2026-12-03-red-team-b-inverse-window.md) | `L-goldbach-red-team-b-geometry-inverse-window` | `HARD_EQUIVALENCE_BARRIER` | 条件归约，零 `sorry`，只用标准三公理。 → **谨慎评估难度：子题在代数上等价于完整父题或深层奇偶障碍，仅在具备新解析输入时介入** |
| **`GOLD`** | [`2026-12-01-frontier-type2-b1-b1.md`](../docs/attempts/2026-12-01-frontier-type2-b1-b1.md) | `L-goldbach-frontier-type2-b1-b1` | `HARD_EQUIVALENCE_BARRIER` | 这道题的代数归约在主干上已经做完（四个支撑模块已合并），剩下的唯一缺口是一个解析估计： → **谨慎评估难度：子题在代数上等价于完整父题或深层奇偶障碍，仅在具备新解析输入时介入** |
| **`GOLD`** | [`2026-12-01-cut-56fe4d3c.md`](../docs/attempts/2026-12-01-cut-56fe4d3c.md) | `L-goldbach-arc-minor-saving, L-goldbach-bulk-fixed-288` | `SORRY_FREE_COMPANION_LEAN` | 这条 cut 是母题 `L-goldbach-bulk-fixed-288`（猜想：高带素数在次弧上的带符号贡献 ≥ −n/288）加上 `n ≡ 4 (mod 6)` 的特例。本地 13 刀拆下来：S1–S5、S8 是现成的（前四条本轮用 Lean 证了），S9/S10/S12 有条件或半成品，S6/S7/S11/S13 合起来正是平台登记为未完成的开放核 → **附带静态无 sorry 归约源码（离线扫描未运行 Lean 内核类型检查，复用前须先在本地编译并核对公理）** |
| **`GOLD`** | [`2026-12-02-cut-c9633939.md`](../docs/attempts/2026-12-02-cut-c9633939.md) | `L-goldbach-centered-triangle-log-saving, L-goldbach-cut-c9633939e320379822103498` | `HARD_EQUIVALENCE_BARRIER` | 二进条带题在 RH 下严格等价于完整父题（允许调整绝对常数）： → **谨慎评估难度：子题在代数上等价于完整父题或深层奇偶障碍，仅在具备新解析输入时介入** |
| **`SILVER`** | [`2026-12-02-cut-d429e7b2.md`](../docs/attempts/2026-12-02-cut-d429e7b2.md) | `L-goldbach-cut-4965c3c4fedf336e1b44af7d, L-goldbach-cut-d429e7b28059c4a46a93e82e` | `SORRY_FREE_COMPANION_LEAN` | GRH 无限尾段已进入 Lean 4.36 独立内核（`checklemma` `ACCEPTED`，标准三公理）： → **附带静态无 sorry 归约源码（离线扫描未运行 Lean 内核类型检查，复用前须先在本地编译并核对公理）** |
| **`SILVER`** | [`2026-12-02-cut-70ad4bb0.md`](../docs/attempts/2026-12-02-cut-70ad4bb0.md) | `L-goldbach-cut-70ad4bb0ba5d935d28a8b871` | `SORRY_FREE_COMPANION_LEAN` | 94 行严格充要归约（Lean 4.36 编译通过，标准三公理）： → **附带静态无 sorry 归约源码（离线扫描未运行 Lean 内核类型检查，复用前须先在本地编译并核对公理）** |
| **`BRONZE`** | [`2026-12-02-cut-7c2f4dd8.md`](../docs/attempts/2026-12-02-cut-7c2f4dd8.md) | `L-goldbach-cut-7c2f4dd8c39fb126e1b53829` | `HARD_EQUIVALENCE_BARRIER` | 纯 Mathlib 共轭反射实值化（已整理进 Tier-1 工具模块 `CenteredBilinearReflectionKit`）： → **谨慎评估难度：子题在代数上等价于完整父题或深层奇偶障碍，仅在具备新解析输入时介入** |
| **`BRONZE`** | [`linnik_five_unconditional_breakthrough.md`](../research_handoff/reports/linnik_five_unconditional_breakthrough.md) | `L-goldbach-centered-triangle-log-saving, L-goldbach-linnik-five-unconditional` | `QUANTITATIVE_BARRIER_NOTE` | 这一结果无条件改进了 Li–Liu（2026 年 10 月，`arXiv:2610.15784v1`）通过多项式反射法得到的无条件 $K=6$ 纪录。 → **提供定量常数边界测算，选型前先核对其阈值约束是否满足当前目标参数** |
| **`BRONZE`** | [`grh_subpolynomial_linnik_six_breakthrough.md`](../research_handoff/reports/grh_subpolynomial_linnik_six_breakthrough.md) | `通用专题` | `QUANTITATIVE_BARRIER_NOTE` | 设 $L = \lfloor \eta \log_2 N \rfloor$，$H = 2^L \approx N^\eta$，$G(\alpha) = \sum_{\nu=1}^L e(2^\nu \alpha)$，例外集 $\mathcal{E}_G = \{\alpha : \|G(\alpha)\| \ge \lambda L\}$ 的测度为 $\math → **提供定量常数边界测算，选型前先核对其阈值约束是否满足当前目标参数** |
| **`NEEDS_FORMAL_ANCHOR`** | [`k6_full_modulus_margin.md`](../research_handoff/reports/k6_full_modulus_margin.md) | `通用专题` | `QUANTITATIVE_BARRIER_NOTE` | 对下列两组有理系数，把模 $55335$ 之外的全部奇平方自由模数计入后，带符号大弧主项和四次小弧成本之间仍有正裕度。分子 $P=P_4+P_5+P_6$ 的四、五次系数非正，六次系数非负。成本多项式取 → **提供定量常数边界测算，选型前先核对其阈值约束是否满足当前目标参数** |
