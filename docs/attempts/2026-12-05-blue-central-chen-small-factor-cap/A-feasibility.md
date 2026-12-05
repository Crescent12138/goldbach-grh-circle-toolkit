# A 阶段可行性评估（brief 指定路线适配性）

日期：2026-12-05｜任务 `L-goldbach-blue-central-chen-small-factor-cap`｜分支 `.../2dbc3aa5`
结论：**A（即冻结命题的实质证明）在当前可用资产下不可达**；\`ChenG3SwitchedUpper\` /
\`FiniteChenUnweightedCountPartition\` **不能适配**本带。所有已尝试路线给出 ≥2.8× 目标的主项。
以下按证据分级（A 引用 / B 推导 / C 数值）给出。

---

## 0. 冻结命题与目标（回顾）

```
S(N) = #{p : p 素数, N/4 ≤ p ≤ 3N/4,
          q := minFac(N−p) 素数, (N−p)/q 素数, N < q^6, q^4 ≤ N}
待证：S(N) ≤ (5/8)·Θ,  Θ = C₀·D(N)·N/log²N
```
等价写法：对 band 内每个素数 q，`F_q = #{r ∈ I_q : r 素, N−qr 素}`，
`I_q = [N/(4q), 3N/(4q)]`，`X_q = |I_q| ≈ N/(2q)`；`S ≤ Σ_q F_q`。

真值（C，probe2）：`S/Θ ≈ 0.47–0.50`；band 局部模型系数 `Σ_q 1/(q(1−u)) → log(5/3)`
（B，与 brief 一致），故 `model(S) = log(5/3)·Θ = 0.5108Θ`。
**目标 0.625Θ = 1.224×model** —— 这是"22% 余量"的 sharp 型要求。

---

## 1. 解码 source（A 引用）

`gap.source = arxiv.org/html/2207.09452v6#Thmtheorem6`。已抓取原文（`papers/chen.html`）：
论文 = *An explicit version of Chen's theorem and the linear sieve*。
`Theorem 6` = **显式一维线性筛**（F(s)/f(s)、`s = logD/logz`、要求 `D ⩾ z`（上界分支）或
`D ⩾ z²`（下界分支）、ε ≤ 1/74）。论文全文中**不存在** 1.925 / 1.98 / 5/8 / log(5/3)
等平台数字 ⇒ 平台 brief 是合成的研究方向，不是论文定理（skill 所述"论文结论的强化版"）。

关键点：论文 Thm 6 要 `D ≥ z`。本任务二维计数的天然层级 `D ≲ sqrt(X_q)`、而检测 p 素性需
`z ≈ sqrt(N)`，于是 `D/z ≈ sqrt(1/(2q)) < 1` —— **连定理假设都不满足**（B）。

---

## 2. 原 A-2 蓝图（二维 Selberg 逐 q）常数不可达（C）

`A2-blueprint` 的常数 1.32 假设 `G_q(z₀) = ∏(1−ν/ℓ)`（满 Euler 积）。实际 Selberg 主项是
`X_q/G_q(D)`，`G_q(D) = Σ_{d≤D} g(d)`，**层级 D 截断**剧烈损失。

`artifacts/probe_level.py`（N=10¹⁰、10¹²，band 内 5+ 个 q）：

| 量 | 数值 |
|---|---|
| 满积主项 / `1.32·Θ/q` | **1.005–1.06**（sharp 常数 1.26 成立，接近但略超 1.32） |
| `G(D)/G_full(z)`（D=8√X）| **0.18–0.27** |
| 可实现主项 / 目标 | **4.0–5.6×** |
| 使主项 ≤ 目标所需 D* | > 8√X（实为 `z^{3.6} ≈ N^{1.8}`；误差要求 `D² ≲ X ≤ N^{5/12}`） |

补证（C）：经典孪生型 `g(p)=2/(p−2)` 的 `G(√X)/G_full(√X)` = 0.25–0.28（X=10⁸…10¹²，
D=16√X 才 0.30–0.35）⇒ 满积常数是 `D→∞` 的形式极限，素性计数不可达。
**结论：A-2 蓝图常数 ≥4× 目标，数学上不可达；与 G0 附录"朴素 5.76"一致。**

r-形式（筛 r ∈ I_q）：满积主项本身即 **2.75–4.3×** 目标（log z 只有 `0.5 log X`）⇒ 更差。

---

## 3. brief 建议的两模块适配性（B/C）

| 模块 | 内容 | 适配结论 |
|---|---|---|
| `ChenG3SwitchedUpper`（9906 行）| 终定理：`τ ∈ (1/3,1/2)`、`r,q ≥ N^τ`、`r<q`、常数 `8log((1−τ)/τ)+η` | **不可适配**：本带 `q ∈ [N^{1/6},N^{1/4}]`（τ ≤ 1/4）区域不交；常数 τ=1/6 时 12.9 ≫ 1.54；内部只有固定几何的具体证明。仅 `selberg_upper_sieve` / `selberg_main_form` 两条通用不等式可复用（一维筛 p 素性的框架）。|
| `FiniteChenUnweightedCountPartition`（116 行）| 精确指示函数分解 `1_{Ω(m)≤2} = 1_{prime}+1_{sq}+1_{mixed}+1_{m=1}` | **只是收尾分解**，不提供计数上界；可用作最终把 S 归入 mixedPair 部分。|
| `FiniteChenDistinctFactorBandCap`（38 行）| `Σ_{p∈P} w(p) ≤ B·Σ_{r∈(D,E]} (min(Q,n/r)−r)`（矩形计数）| 可给出 `Σ_q |I_q| = Σ_q N/(2q) ≈ 0.2N` 的**平凡**界，比目标大 `~0.5 log²N` 量级，单独无用。|

---

## 4. 另外两条路线也已定量排除

### 4.1 一维化：先把 q,r 限制为素数，只对 p=N−qr 做一维筛（最接近可行）

`A = {(q,r): q 素 ∈ band, r 素 ∈ I_q}`，`T = |A| = Σ_q π(I_q) ≈ (N/2)log(5/3)/logN`
（B）。只筛 p 的素性，局部密度 `g(ℓ)=1/(ℓ−1)`（ℓ∤N 时；ℓ|N 或 ℓ=2 无坏类）。
主项 `= T/G(D)`，`G(D)=Σ_{d≤D,d odd,(d,N)=1} μ²(d)/φ(d)`。

数值（C，N=10¹⁰/10¹²/10¹⁴，取 Bombieri–Vinogradov 极限层级 `D=N^{5/12}/log^B`）：

| N | D_BV | G(D) | T/G | T/G ÷ 目标 |
|---|---|---|---|---|
| 10¹⁰ | 1.47e4 | 4.64 | 2.22e7 | **2.85×** |
| 10¹² | 1.00e5 | 5.41 | 1.64e9 | **3.04×** |
| 10¹⁴ | 6.81e5 | 6.17 | 1.24e11 | **3.12×** |

要压到目标需 `G(D)` 再大 3 倍 ⇒ `D ~ N^{1.09}`（B：`G` 仅按 `log D` 增长，且需
`z=√N` 处 `D ≳ z^{2.17}`）。这需要**素数对在 AP 模 d 下的 level of distribution
≈ N^{1.09}**，远超 Bombieri–Vinogradov（√N）与非条件已知结果；且仓库只有
Siegel–Walfisz 级 PNT（G0 报告）与解析大筛（`AnalyticLargeSieve` 等），**无 BV**，
在 Lean 自建 BV 属不可行工程量。
⇒ 此路线常数差 2.9–3.1×，且被 level of distribution 硬阻塞。

### 4.2 Farey 反筛（本任务 track 的现成引擎）

仓库 farey-inverse-sieve 路线有**已验证的 sharp 筛**（A 引用，均在 verified-imports）：

- `FareyInitialSieveUpper`：`S(n,z) ≤ V(n,z) + V(n,√n)/8`，
  `S = #{u ∈ [n/3,2n/3] : gcd(u,n)=1, z < minFac(u(n−u))}`，
  `V(n,z) = |I|·φ(n)/n·∏_{p≤z,p∤n}(1−2/p)`；`z = n^{1/U}`，`U ≥ U₀ ≥ 8`。
  主项是**满积**、相对误差 `(2/U)²/8 ≈ 1/128` —— 绕开了层级缺口（因计数误差 `O(2^{ω(d)}τ(n))`
  与区间长无关）。
- `FareyFullSieveRemainder`、`FareyCoprimeProgressionCount`（AP 计数误差 `τ(n)`）、
  `FareyLateFirstHitFactorSwitch`（因子切换恒等式，阈值 `n^{1/3}`）。

**不能直接用**（B）：它服务的是"`u(n−u)` 粗糙"集合，窗口是**中间三分之一** `[n/3,2n/3]`、
含 `gcd(u,n)=1`；我们的集合是**中央半窗** `[N/4,3N/4]` 上 `p` 素且 `N−p=qr`（q∈band）。
且其筛层上限 `z ≤ n^{1/8}` 低于本带下端 `n^{1/6}`。映射 = 新研究（把"粗糙"升级为"素数"又回到
parity 问题）。可复用价值：其 AP 计数/尾部截断/切换恒等式等技术件。

---

## 5. 判定

1. **A-2 蓝图 → 不可达**（≥4×，常数核算把层级截断当满积）。
2. **brief 两模块 → 不可适配**（区域/常数/内容均不符）。
3. **一维化路线 → 常数 2.9–3.1×，且需超 BV 的 level of distribution**（硬阻塞）。
4. **Farey 引擎 → 集合不匹配、筛层上限不足；改造属新研究**。
5. 冻结命题 `S ≤ (5/8)Θ` 是 **1.224× 局部模型**的 sharp 型上界，其证明强度相当于把
   二元素数对计数做到优于 parity 障碍的量级；以当前仓库/文献可形式化资产判断：**不可 ACK**。

⇒ 本任务判为"需新数学/新大型形式化（level of distribution 或 sharp 2D sieve），当前不可达"。

---

## 6. 保留的已验证产物（可交付工具箱）

| 文件 | 状态 | 价值 |
|---|---|---|
| `artifacts/lean/ChenSmallFactorCapReduction.lean` | lake build ✓、0 sorry、三公理 | L3 条件归约：把冻结命题归约为 (A) 计数假设 + (B) 调和假设，**结论逐字等于冻结命题** |
| `artifacts/lean/HarmonicBandBound.lean` | ✓ | 通用件：`∀η>0, 最终 Σ_{q∈band}1/q ≤ log(3/2)+η`（用 Mathlib θ-PNT + Mertens Abel 桥） |
| `artifacts/lean/Phase1_SetReduction.lean` | ✓ | r-形 ≤ p-形（注入），通用换元件 |
| `artifacts/lean/Phase1_Sieve.lean` | ✓ | 二维筛脚手架（nu/gFun/sieveInterval 及其初等引理）|
| `artifacts/probe_level.py` | 新 | 定量缺口脚本：Selberg 截断捕获率/主项倍数（负结果证据）|
| 本文件 | 新 | A 阶段可行性/负结果报告 |

## 7. 复现

```bash
cd objects/../goldbach-work/lean && export PATH="$HOME/.elan/bin:$PATH"
lake build Conjectures.Goldbach.Phase1_Sieve Conjectures.Goldbach.HarmonicBandBound
python3 ../../artifacts/probe_level.py     # 需 cwd=artifacts
```
