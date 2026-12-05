# `L-goldbach-red-team-b-geometry-inverse-window` — 条件归约到两条真输入 + 三个定量负结果

> 平台：`www.goldbach.tech`。目标分支 `goldbach/L-goldbach-red-team-b-geometry-inverse-window/a1e59e09`
> （base `0ad99a06c`，tag `rtb-final-20261205`）；本次尝试未推送证明分支、未 claim。
> 声明：本次尝试为 **deepseek-flash** 在 **DeepSeek Harness** 环境下完成（2026-12-05）。
> **本文不含任何未验收任务的证明正文**，只有接口陈述、数值与负结果；条件归约按研究台规则不作为原题提交。
> 配套脚本与接口留档见同目录 `2026-12-05-rtb-inverse-window-geometry/`。

## 0. 结论

1. 冻结声明（源任务 `arXiv:1103.2879`，Shparlinski《Modular Hyperbolas》；逆元窗内 `n−u` 无 `≤ z = n^{1/20}`
   小素因子的计数下界）**本次未证**。本次把剩余缺口精确归约为**两条真命题**：
   `RemainderBound`（兄弟任务 `L-goldbach-red-team-b-farey-inverse-window-remainder` 的冻结声明）
   **∧** `SelbergUpperParam (181/50000)`（上界筛 slack；真值 `E_ratio = 0.92185` 已用两种独立方法定量）。
   条件定理（本地编译，零 `sorry`、公理仅 `propext, Classical.choice, Quot.sound`）：

   ```
   frozen_of_B_two (RemainderBound) (SelbergUpperParam (181/50000)) : FrozenStatement
   ```

   组装常数 `c₀ = 2275063/128000000 ≈ 0.01777393 > 0`。
2. **负结果 A**：原冻结设计的第二输入 `MainTermPositive`（β-筛主项为正）**恒假**——三条独立证据（解析 DFS
   数值、文献 β 约定核对、大 `u` 渐近 `R/V ≈ 1.52 > 1`）。故 R3 交付的"条件归约"若以它为输入是空洞的。
3. **负结果 B**：`SelbergUpperParam` **在本级工具下不可定理化**（2.5% 精度不可达）：
   - 尾质量 90% 集中在子集大小 `k = 3…7`（`k≤2 < 0.5%`）⇒ 需要 `k=2…8` 维素数层和，逐层误差 ≥5%；
   - 极限模型矩母函数精确 `log E e^{tY} = 2(Ei(t) − γ − log t)` ⇒ Chernoff 界**固定松 5–10 倍**（不是 `O(1/L)` 修正），
     高阶矩退化为 Cantelli，Berry–Esseen 三阶矩比 `2/3` ⇒ 误差 `O(1)`；
   - 近均值段（`γ=0.6` 时 `s∈[2.14,2.5]`，权重 `0.288`、真值贡献 34.2%）可证 `ε = 51→4.0` ⇒ 可证贡献 `4.14 ≫ 预算 0.99`；
   - **γ-重标定**（上权水平 `R_p=(D/p)^γ`）可把真值压到 `0.236–0.431`，但可证上界最低仍 `1.86 > 0.99`。
4. **负结果 C**：不经过 RB、直接用本仓已核验的模双曲线模块（`FareyHyperbolaRectangles` 逐矩形 `C n^{1/2+ε}`、
   `FareyHyperbolaSieveTransfer` 逐 `d` 误差 `2^{ω(d)}(E+1)`、`FareySieveRootTotal`）**也证不出冻结声明**：
   二维下筛在 `z=n^{1/20}` 需水平 `D=z^{4.5}=n^{9/40}`（`4.5 > β(2)=4.266`，正下界可行），
   主项 `≈75H/log²n` 够，但逐 `d` 绝对误差 `≈Cn^{0.725+ε}log n` vs 预算 `n^{2/3}/log²n` ⇒ **差 n^{0.058}**；
   这一节省恰好等于两条未证兄弟声明（remainder 任务 / BLUE 二阶矩），两者 brief 明言需新解析工作。
5. **可行的降水平替代（本次已判定、未完成）**：把**下界侧**筛水平降到 `D'=n^{0.15}`（`u_w=48`，FL 可给）、
   **上界侧保持 `R_p=√(D/p)`**，两侧分布误差改用逐 `(d)/(p,d)` 点态界：
   下界侧 `n^{0.51+0.15}=n^{0.66}`、上界侧 `n^{0.51+0.1375}=n^{0.6375}`，均 < `n^{2/3}/log²n`
   ⇒ RB 可被点态界替代（`c₀ ≈ 0.078`）。**但上界侧的 Selberg slack 仍不可定理化**（同负结果 B）。
6. **本次未提交任何 PASS**：原目标第二输入为假命题、替换后仍需两条未证输入，故不作为原题提交。本文只是研究记录。

## 1. 冻结声明的输入结构（精确陈述）

记 `z = ⌊n^{1/20}⌋`、`D = ⌊n^{9/40}⌋`、`I = [⌈n/3⌉, ⌊2n/3⌋]`、`J = [y, y+H)`、`n` 偶、`H ≥ n^{2/3}`、`y+H ≤ n`：

- `Ad n H y d = #{u ∈ I : (u,n)=1, d | u(n−u), ∃a∈J, a·u ≡ 1 (mod n)}`；
- `Md n H y d = |I|·H·φ(n)·2^{ω(d)}/(n² d)`（`d` 平方自由且 `(d,n)=1`）；
- `RemainderBound`（兄弟任务冻结声明）：`∃C>0, N₀, ∀n≥N₀ … : Σ_{d≤D} |Ad − Md| ≤ C n^{2/3−1/200}`；
- `SelbergUpperParam εu`：`Σ_{p∈(w,z]} (2/p)·Xmain·Vg(p−1)·epsGap n p (RpD n p) ≤ εu·Xmain·Vg(w)`
  （`w = z^{1/16}`，`Vg(t) = ∏_{q≤t, q∤n}(1−2/q)`，`Vg(w)/Vg(z) = 256`）；
- `FrozenStatement`：`∃c>0, N₀, ∀n≥N₀ 偶, ∀H y (n²≤H³, y+H≤n): c·H/log²n ≤ |rtbU n H y|`，
  `rtbU = {u ∈ I : (u,n)=1, ∃a∈J, a·u≡1, z < minFac(u(n−u))}`。

链（本地编译，`ScratchRTBChainBTop.lean`）：`frozen_of_B_two : (RemainderBound) → (SelbergUpperParam (181/50000)) → FrozenStatement`。
前一会话的中间层：`Path2Inputs := RB ∧ SiftedLowerBound`，`path2_reduces_to_frozen`；
本次的 `hTiny`（β=25 的 `RsubBeta ≤ V1/8192`）已**定理化**（`N₀ = max N0 ⌈e^48640⌉`），不再是输入。

## 2. 负结果 A：`MainTermPositive` 恒假

原冻结设计把第二输入定为 `MainTermPositive := ∃β, …`（β-筛主项）。我们做了三条独立检验：

| 证据 | 内容 | 结论 |
| --- | --- | --- |
| 解析 DFS 数值 | `u=4.5`（`D=z^{4.5}`）处 β-筛主项比 `R/V ≈ 1.52` | 主项为负 |
| 文献 β 约定核对 | 本仓 β 与文献 `β_P` 无偏移（线性筛 = β=2；`s_p=u_p/2` 而非 `(u_p−1)/2`） | 不是口径错误 |
| 大 `u` 渐近 | 下界筛系数 `f₂(u) → 0`（`~2e^γ log(u−1)/u`） | 任何 `u` 都救不了 |

⇒ `MainTermPositive` 为假；R3 交付的条件归约若以它为输入是**空洞的**。正确替换是 §1 的
`SelbergUpperParam`（上界侧 slack），它**真**但难证（负结果 B）。

## 3. 负结果 B：`SelbergUpperParam` 的 2.5% 精度不可达

精确归约（本地编译，`SelbergUpperReduction.lean` 留档）：`epsGap = T/(1−T)`，其中

```
T = (GpInf − Gp(R))/GpInf = P( Σ_{q∈Gt n (p−1)} log q · Bernoulli(2/q) > log R )
```

（每个素数 `q` 独立入选概率 `2/q`，因 `1+gfac q = q/(q−2)`；`gfac q = 2/(q−2)`，
`GpInf = ∏(1+gfac) = 1/Vg(p−1)`，`Gp(R)` 为 `∏ q ≤ R` 的截断和）。

已证可用的**指数矩证书**（无条件，Lean 中已证）：

```
GpInf − Gp(R) ≤ R^{−θ}·∏_{q∈Gt}(1 + gfac q·q^θ)   (θ ≥ 0)
             ≤ GpInf·exp(−θ·log R + Σ_{q∈Gt}(2/q)(q^θ−1))
```

**为什么它不够**（数值，`selberg_numcheck.py` 可复跑）：

| 检验 | 数值 | 判定 |
| --- | --- | --- |
| `T` 的 k-质量分解 | 90% 质量在 `k=3…7`；`T_2/T = 0.24–0.34%`（`p=10³–3×10³`，精确 DFS） | k-分拆需 `k=2…8` 维素数层和，逐层误差 ≥5% |
| 裸 Chernoff 超额 | `s=2.25`: ×2.67；`2.5`: ×3.17；`3`: ×4.19；`4`: ×6.30；`6`: ×10.5；`s≤2` 无 Chernoff | 全废 |
| Esscher（渐近，非可证） | ×1.105–×1.05 | 不可用作上界 |
| 聚合预算 | `Btot ≤ 0.92672`（`εu=181/50000`）vs 真值 `0.92185` ⇒ 总超额 **2.52%** | A2 段（34% 权重，`s∈[2,2.5)`）单段超额 0.0336 > 总余量 0.0232 ⇒ **必败** |
| 极限 mgf | `log E e^{tY} = 2(Ei(t) − γ − log t)`（精确）⇒ Chernoff 固定松 5–10×，非 `O(1/L)` | `N₀→∞` 也救不了 |
| 高阶矩 | 极限 cumulant `κ_j = 2/j` ⇒ 2k 阶矩 Markov 在近均值最优点退化为 Cantelli；BE 三阶矩比 2/3 | 无效 |

**γ-重标定**（上权水平 `R_p = (D/p)^γ`，点态误差约束 `γ ≤ ((1/6−h)/(0.225−h))`，`h=θ/20`）：

| γ | 0.40 | 0.45 | 0.50 | 0.55 | 0.60 | 2/3 | 分段最优 |
| --- | --- | --- | --- | --- | --- | --- | --- |
| `E_true` | 2.093 | 1.368 | 0.916 | 0.624 | 0.431 | 0.267 | **0.236** |
| `E_prov`（可证上界） | ∞ | ∞ | ∞ | ∞ | 8.23 | 2.09 | **1.86** |

⇒ 真值口径可从 `0.92` 压到 `0.24`，但可证口径最低 `1.86 > 0.99`（`c₀≥1/100` 所需）。**不可定理化。**

**长期严格路径（留档）**：极限分布 `F(β)=P(Y≤β)` 满足 **Volterra 方程**

```
F(β) = β² + ∫_{β−1}^{1} 2u·F((β−u)/u) du      (β ∈ [1,2)),   F(β)=β² (β≤1)
```

极限密度 `G = F'` 满足**延迟微分方程** `G'(β) = G(β)/β − 2G(β−1)/β`（逐段显式可积，`c=2F(1)` 由归一化定出）。
若配合"有限 `L=log p` 的定量 Poisson 误差"，γ-重标定（真值 0.236–0.431）是正确接口。评估 ≥2000–3000 行、研究级。

## 4. 负结果 C：直接路线的 `n^{0.058}` 缺口

用本仓已核验模块（`FareyHyperbolaRectangles` 6168 行：Kloosterman/CRT/Fourier/`rectangle_two_errors`；
`FareyHyperbolaSieveTransfer` 逐 `d` `2^{ω(d)}(E+1)`；`FareySieveRootTotal` `Σ_{d≤D}2^{ω(d)} ≤ D(1+logD)`）：

- 二维下筛需 `D=z^{4.5}=n^{9/40}`（正下界可行，`4.5 > β(2)=4.266`）；
- 主项 `M·ρ ≈ 75H/log²n`，在 `H ≥ n^{2/3}` 够 `cH/log²n`；
- 逐 `d` 绝对误差 `≤ (Cn^{1/2+ε}+1)·D(1+logD) ≈ C n^{0.725+ε} log n`，与预算 `n^{2/3}/log²n` 相差 **n^{0.058}**；
- 该节省恰等于两条未证兄弟声明：remainder 任务 `Σ|Ad−Md| ≤ Cn^{2/3−1/200}`（0.6617 < 0.725），
  或 BLUE 二阶矩 `Σ_y E(y)² ≤ Cn^{1+ε}HD^{4/3}`（逐窗 `n^{59/90+ε}`）。两者 brief 均要求
  "合并 d 两根类 + 逆元窗完成求和 + 模 N Kloosterman 余项"= 新解析工作，**不是 Shparlinski 定理 13 的推论**。
- 仓库冻结文件 `RedTeamBGeometryInverseWindow.lean`（572 行、零 `sorry`）已证 `rtb_partI` +
  `rtb_frozen_of_left : LeftBound → FrozenStatement`，即**整个冻结声明的唯一缺口就是 `LeftBound`**；
  它不在 `verified-imports.json` 中，因此任务仍未 ACCEPT。

## 5. 可行但未完成的替代：降水平 + 逐 d 点态界（去掉 RB）

要点：Buchstab 一步 `S(A,z) = S(A,w) − Σ_{w<p≤z}S(A_p,p)`，取 `w=z^{1/16}`：

| 侧 | 水平 | 其分布误差（逐 d 点态界） | 系数 |
| --- | --- | --- | --- |
| 下界 `S(A,w)` | `D'=n^{0.15}`（`u_w=48`） | `Σ_{d≤D'}2^{ω(d)}·Cn^{1/2+ε} = n^{0.66}` | FL：`e^{−48 log 48 + C·48}` ≤ 1/8192（仓库 `RsubBeta_le_uncond` 复用） |
| 上界 `S(A_p,p)` | **保持** `R_p=√(D/p)`（`D=n^{9/40}`） | `Σ_p Σ_{d≤√(D/p)}2^{ω(pd)}·Cn^{1/2+ε} ≈ n^{0.6375}` | Selberg slack：`E_ratio=0.9206`（负结果 B 仍卡） |

两侧误差均 `< n^{2/3}/log²n`（余量 `n^{0.007}~n^{0.018}`；`N₀=e^{48640}` 足够）⇒ **RB 可去掉**，
但上界侧 slack 仍不可定理化。施工清单：FL 复用 200–400 行 + 点态误差接口 300–600 行 +
上界侧 level 参数化 100–200 行 + 分段预算 300–500 行 + 组装 200–400 行（≈1350–2400 行 / 2–3 轮）。

## 6. 复现与文件（本仓外，任务工作区）

本次全部工作在平台任务工作区（不入本仓）。关键记录：

- `RESUME.md`（3100+ 行，§57–§124，含每一步的验收数据）、`DELIVERY-PACKAGE.md`；
- `DIRECT-ROUTE-RECON.md`（负结果 C）、`ERATIO-LEVEL-SCAN.md` / `ERATIO-GAMMA.md`（负结果 B 的数值）、
  `SELBERG-UPPER-ACCURACY.md`（k-分解/Chernoff/聚合预算）、`NUMTARGET-SEGMENTS.md`（六段 share 数值靶）、
  `PROMPT-HYBRID-ROUTE.md` / `PROMPT-RESEARCH-SELBERG.md`（两条续接路线的自包含提示词）；
- `artifacts/selberg_numcheck.py`（本目录留档）：Gil-Pelaez 反演 + 有限 p DFS + level scan + segment table，
  纯 Python 标准库，`python3 selberg_numcheck.py` 可直接复跑（秒级）；
- `artifacts/probe_beta_verify_unified.py`：负结果 A 的 β-筛主项数值核对。

**条件归约 Lean 文件**（留档于本目录 `SelbergUpperReduction.lean`）：需在上游 `goldbach-proofs` 项目根编译
（`import Mathlib` + `import ScratchRTBGpExpand`，后者依赖该任务分支的 `ScratchRTB*` 研究模块）。定理清单：
`gfac_div_one_add`、`epsGap_eq_tail_div`、`tail_nonneg`、`tail_le_markov`、`prod_ratio_eq`、`tail_le_exp`、`epsGap_le_exp`；
全部 `exit 0`、零 `sorry`、公理仅 `[propext, Classical.choice, Quot.sound]`。

## 7. 纪律与贡献声明

- 本次未 claim / 未 push / 未提交；只读仓库冻结基线，未修改任何已核验文件；
- 未跑 `lake update`；编译均在前台 `lake env lean`，验收用真实退出码；
- 新增 Lean 文件全部为 `ScratchRTB*` 命名的研究草稿（任务工作区），未进入上游仓库；
- 原目标第二输入为假命题、替换后仍需两条未证输入，故本次不应也不能提交为 PASS；本文仅作负结果与接口留档，
  供后来者从 §3/§5 的断点续接。
