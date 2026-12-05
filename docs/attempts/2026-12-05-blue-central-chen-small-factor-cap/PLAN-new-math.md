# A-阶段"新数学"攻坚策划（sharp 2D sieve / level of distribution）

日期：2026-12-05｜任务 `L-goldbach-blue-central-chen-small-factor-cap`｜
配套：`A-feasibility.md`（原路线定量否定）、`A-farey-route-memo.md`（已核验引擎清单）

---

## 0. 结论先行（给决策者）

1. 目标 `S ≤ (5/8)Θ`（= 1.224×局部模型）**低于一切已知筛法的可达常数**；缺的不是"工程量"，
   而是一条**至少 Elliott–Halberstam 强度**的分布定理。
2. 两条候选路线中：
   - **sharp 2D Selberg**：需要 level `D ≈ z^{3.1} ≈ N^{1.55}`，而区间支撑的初等余项
     **无条件封死** `D ≲ (N/(2q))^{1/2} ≤ N^{5/12}` ⇒ 数学上死路（再多新数学也救不了：
     余项 `|R_d| = O(2^{ω(d)})` 是精确格点计数误差，不可能更好）。
   - **一维素对筛 + level of distribution**：理想主项 = `0.918·目标`，**只要捕获 ≥ 91.8% 的
     Euler 积即可**；捕获 91.8% 需要 `logD ≈ 1.98·logz ⇒ D ≈ N^{0.99}`（任何非零误差预算
     都要求 `D = N^{1+o(1)}`）——即需要 **level 1（Elliott–Halberstam 级）**。BV 只有 `N^{0.5}`。
     这是唯一数学上自洽的路线，也是唯一值得策划的。
3. 策划结论：可交付的分水岭在 **Stage 1（1–4 会话，把缺口压成单一、可证伪的解析假设）**；
   **Stage 2（证明该假设）≈ 解决 parity 障碍，成功概率 <10%**。建议：做 Stage 0+1 留下接口，
   Stage 2 只做 ≤1 会话文献核查，达不到即止损。

---

## 1. 缺口精确化（本轮新算）

### 1.1 一维素对筛的设定

候选集（把 q、r 的素性先固定，只筛 p 的素性）：

```
A = {(q,r) : q 素, N^{1/6} < q ≤ N^{1/4}, r 素, N/(4q) ≤ r ≤ 3N/(4q)}
T = |A| ≈ 0.2554·N/log N
p(q,r) = N − q·r    （A → {N−qr} 是单射，故可等价看成整数集合 A'）
```

局部密度（A 内被 ℓ 整除的比例）：`ν(ℓ) = 1/(ℓ−1)`（ℓ ∤ N；ℓ|N 时 ν≈0），
`g(ℓ) = ν/(1−ν) = 1/(ℓ−2)`，`G(D) = Σ_{d≤D, d odd, (d,N)=1, d|P(z)} μ²(d)∏_{ℓ|d} 1/(ℓ−2)`，
筛层 `z = √N`；`G_full = G(∞) = ∏_{ℓ}(1+1/(ℓ−2))`。

### 1.2 关键常数（C 数值 + B 解析）

| 量 | 值 | 说明 |
|---|---|---|
| `G_full` | `≈ 1.349·log z / D(N)` | 解析；N=10⁸ 数值 9.3297 ✓（z=10⁴） |
| 理想主项 `T/G_full` | `= 0.3787·D(N)·N/log²N` | 解析 |
| 目标 `0.625Θ` | `= 0.4126·D(N)·N/log²N` | `Θ=C₀D(N)N/log²N` |
| **理想主项 / 目标** | **0.918**（与 N、D(N) 无关）| ⇒ **需捕获 c ≥ 0.918** |
| 目标达标判据 | `T/G(D) + Err ≤ 目标` | `Err` = Selberg 余项 |

数值验证（`probe_plan.py`，T 用 li 近似；`probe_plan2.py` 捕获曲线）：

```
N=1e8  z=1e4  Gfull=9.3297
logD/logz :  0.25  0.50  0.75  1.00  1.25  1.50  1.575
capture   : 0.236 0.384 0.523 0.663 0.765 0.843 0.862
```

外推（捕获曲线在尾部近似线性、斜率 ≈0.25/单位 log 比）：

| 误差预算 | 需捕获 | 需 `logD/logz` | 需 level `D` |
|---|---|---|---|
| 0（仅主项）| 0.918 | 1.98 | **≈ N^{0.99}** |
| 2% target | 0.937 | 2.08 | ≈ N^{1.04}（超 level 1）|
| 5% target | 0.966 | 2.20 | ≈ N^{1.10}（超 level 1）|

⇒ **唯一需要的"新数学"：素对乘积集合 `{qr}` 在模 d 下的分布达到 level `D = N^{1−o(1)}`
（即 level 1，Elliott–Halberstam 级），且误差 ≤2% 主项。**

数值校验（`probe_plan.py` 精确素数计数）：N=10⁸ 时 T=1.2522×10⁶（精确）、
`main_ideal/target = 0.828`；有限 N 的比例低于渐近值 0.918，故**渐近**要求的捕获就是 91.8%。

### 1.3 为什么这不是普通的技术缺口

- BV 定理：素数在 AP 的 level `x^{1/2}`；GRH 个体 level 也是 `x^{1/2+ε}`。
- 本问题渐近要求 `x^{1−o(1)}`，且对象是"两素数乘积"（Ω=2 结构）——比素数本身更难。
- 量级上它就是 Elliott–Halberstam 级（素数 level 1）的强度，且是对 P₂ 型双线性计数——
  现有最好结果通常 ≤ `x^{1/2}` 或需强假设。EH 猜想本身未证；本假设至少与它同强度。
- 直觉：`D` 到 `N^{0.99}` 时，多数模数 d 的"主项" `T·ν(d)/d` 已 ≪1，`R_d` 变为 0/1 的
  不规则计数；控制其 Selberg 加权和 = 控制奇偶性（parity），即 parity barrier 本身。

### 1.4 二维 sharp 路线为何是死路（B 推导）

- 2-形式密度 `g(ℓ)=ν/(ℓ−ν)`，`ν=2`：`E[log d] = Σ(ν/ℓ)logℓ ≈ 2log z`，`std ≈ log z`；
- 需捕获 ≥ `1.30/1.54 ≈ 0.85` ⇒ `logD ≈ 2logz + 1.05logz = 3.05logz`，
  `z=√(N/2)` ⇒ `D ≈ N^{1.52}`；
- 但区间支撑的精确余项 `|R_d| ≤ 2^{ω(d)}`，Selberg 误差 `≈ Σ_{d≤D²}3^{ω}2^{ω} ≈ D²·polylog`，
  要求 `≪ 主项 ≈ X_q/log²N` ⇒ **无条件 `D ≲ (N/(2q))^{1/2} ≤ N^{5/12}`**。
- 差距是 `N^{1.1}` 量级的指数缺口；且余项是**精确格点计数**，没有任何"分布假设"能改善它。
  ⇒ 此路线以现有表述不可救；不必投入。

---

## 2. 攻坚策划（分阶段，含验收与止损）

### Stage 0（0.5–1 会话，低风险，纯文档/接口）

产物：
1. 本文件；
2. 把"最终消费接口"写成 Lean 定理（可选、便宜）：
   `frozen_of_sharp : (∀ε>0, 最终 ∀q∈band, F_q ≤ (1.2609+ε)Θ/q) → 冻结命题`
   —— 与现有 `frozen_of_count`（常数 3/2）并列，提供最弱充分假设版本。
3. 文献核查清单（见 §3）。

止损：无（纯收益）。

### Stage 1（2–4 会话，中等风险，核心可交付）

**目标**：把"新数学缺口"压缩成**单一、标量、可证伪**的解析假设，其余全部 Lean 证明。

1. **实例化一维 Λ² 筛**（用 Mathlib `Mathlib.NumberTheory.SelbergSieve` 的 `BoundingSieve`：
   `support = A' ⊆ ℕ`（整数 p）、`weights ≡ 1`、`totalMass = T`、
   `nu(ℓ) = 1/(ℓ−1)`（ℓ ∤ N）且 ℓ | N 时 ν=0（排除出 prodPrimes）；
   `prodPrimes = ∏_{odd ℓ ≤ z, ℓ∤N} ℓ`；`level = D`。
   最优权重与主项界：直接复用已核验社区模块 `CofactorTwoLinearSieve`
   （含 `optimalWeight`、`mainSum_optimalWeight`、`abs_optimalWeight_le`、`siftedSum_le`）。
   验收：`siftedSum ≤ T·mainSum + errSum`，`mainSum ≤ 1/G(D)`。
2. **集合恒等**：`siftedSum = S`（因为 `p ≤ 3N/4 < z²`，z-rough ⇒ p 素；且 A→A' 单射）。
   需要：`Nat.minFac` 基本引理 + `p > 1`；~100 行。
3. **捕获下界**：`G(D) ≥ (0.918/0.98)·G_full` 在 `D = ⌈N^{0.99}⌉` 下成立
   （即 `T/G(D) ≤ 0.98·目标`）。需要 Euler 积 `∏(1+1/(ℓ−2))` 与截断和的
   Rankin/鞍点估计——复用 `MertensAbelBridge` + 自建 `Σ1/p`、`Σlogp/p` 界
   （`HarmonicBandBound` 已有基础设施）。~400–700 行。这是 Stage 1 的主要技术风险。
4. **缺口假设化**：定义 `SelbergRemainder N D := errSum`（在上述实例化下），
   陈述假设并证明：
   ```
   (∀ 大偶 N, SelbergRemainder N (N^{0.99}) ≤ 0.02·(T/G(D)))
     → S ≤ 0.98·目标·(1+…) ≤ (5/8)Θ
   ```
   验收：`frozen_of_selberg_remainder`（结论 token 级 = 冻结命题，仅一条假设）。

产物估计：800–1500 行；导入：Mathlib + `CofactorTwoLinearSieve` + `MertensAbelBridge`
（社区模块 2 个，远低于 16 上限）。
验收命令：`lake build`、0 sorry、三公理、与冻结命题逐字比对。

止损：若第 3 步捕获界在 2 个会话内证不出（预计可以，属标准 Euler 积估计），
则降级为"把捕获下界也假设化"，仍交付接口。

### Stage 2（研究，成功概率 <10%，最多投入 1 会话做核查）

**目标**：证明 Stage 1 的 `SelbergRemainder ≤ 2% 主项` 假设（level `N^{0.99}`）。

子任务（按先后）：
1. **文献核查**（≤1 会话，必须最先做）：检索并记录已知 level：
   `level of distribution for P_2 / semiprimes`、`Bombieri–Vinogradov for almost primes`、
   `Elliott–Halberstam conjecture status`、`Titchmarsh divisor problem in AP`、
   `bilinear forms in primes in AP`。判据：若已知最好 level < 0.6 ⇒ **立即止损**。
2. **大筛尝试**（仅当 1 有希望）：仓库有 `AnalyticLargeSieve`、`SharpMultiplicativeLargeSieve`、
   `MultiplicativeLargeSieve`；目标是把 `Σ_d|R_d|²` 控到 level N^{0.99}。障碍：我们的 `R_d` 是
   **双线性同余** `qr ≡ N (mod d)` 的计数，标准大筛（单变量 AP）不能直接套；需自建
   "双线性大筛/CRT 分解"（研究级）。
3. **Farey/hyperbola 精确计数尝试**：仓库 `FareyHyperbola*` 能对**整数**变量做
   `x₁x₂ ≡ c (mod n)` 的精确计数（误差 `O(n^{1/2+ε})`），可处理大 d 尾部的"主项 ≪1"区域；
   但对象是整数而非素对——需先把 q、r 的素性转成筛权重，回到原问题（循环）。
4. 若三项均失败：在 `A-feasibility.md` 增补"parity 障碍"结论，关闭 A 阶段研究。

止损判据（任一）：
- 文献 best level < 0.6；
- 2 个会话内没有可证明的 level > 0.6 的中间命题；
- 任何一步需要超过 16 个社区模块或超过 30 分钟服务端编译。

### Stage 3（仅 Stage 2 成功后）：组装 + 提交

把 Stage 1 的接口与 Stage 2 的定理合成 `BlueCentralChenSmallFactorCap.lean`
（冻结命题逐字、守卫合规、≤16 导入、≤2 MiB），在租约下 submit + status。
预计 1–2 会话。

---

## 3. 文献核查清单（Stage 2.1 用，具体检索式）

1. `"level of distribution" semiprimes Bombieri-Vinogradov` / `almost primes in arithmetic progressions level`
2. `Elliott-Halberstam conjecture P_2` / `Bombieri-Vinogradov for almost primes Motohashi`
3. `bilinear form primes congruence qr ≡ a mod d average`
4. `sharp Selberg sieve level constant twin primes best upper bound`
5. `parity problem upper bound sieve factor 2`（确认 parity 障碍的量化形式）
6. 论文 2207.09452v6 及其引文中关于 "level of distribution / 例外零" 的章节
   （`papers/chen.html` 已下载；论文用 Siegel–Walfisz 级 + 例外零处理，level 只是 `log^A`）

判据模板：把查到的 best level 记为 `θ_best`。
- `θ_best ≥ 0.99`（= level 1，EH 级）⇒ Stage 2 有戏（继续）；
- `0.6 ≤ θ_best < 0.99` ⇒ 缺口仍大，需 EH 级突破，评估后决定；
- `θ_best < 0.6`（预计结果）⇒ 关闭 A 阶段。

---

## 4. 备选产出（若 ACK 目标放弃）

| 产物 | 内容 | 工作量 | 平台价值 |
|---|---|---|---|
| P1（已做）| 条件归约 `frozen_of_count`（仅假设 A）| 完成 | 中 |
| P2 | Stage 1 接口（仅假设 Selberg 余项，常数最紧 1.54）| 2–4 会话 | 中高（可复用接口）|
| P3 | 无条件弱定理：`S ≤ C·Θ`，C 显式（一维筛在 BV level 0.5 下约 C≈2.4–3；或二维初等筛 C≈12）| 需先形式化 BV 或 Selberg 2D；3–8 会话 | 低（非目标命题，但为真定理）|
| P4 | 负结果备忘（parity 障碍 + level 需求 N^{0.99}）| 本文件即含 | 中（研究记录）|

---

## 5. 复现与证据

```bash
cd artifacts && python3 probe_plan.py    # 理想主项/目标 = 0.918 的数值
cd artifacts && python3 probe_plan2.py   # 捕获曲线 G(D)/G_full
cd goldbach-work/lean && export PATH="$HOME/.elan/bin:$PATH"
lake build Conjectures.Goldbach.BlueCentralChenSmallFactorCapAssembly  # 现有接口
grep -n "theorem mainSum_optimalWeight\|theorem siftedSum_le\|def optimalWeight" \
  Conjectures/Goldbach/CofactorTwoLinearSieve.lean   # Stage 1 复用点
```
