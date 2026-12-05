# A 阶段 · 新路线研究备忘录（farey-inverse-sieve 引擎适配）

日期：2026-12-05｜任务 `L-goldbach-blue-central-chen-small-factor-cap`｜
配套：`artifacts/A-feasibility.md`（原 A-2 / brief 模块评估）、`RESUME.md`

## 0. 结论摘要

1. 本任务 track = `farey-inverse-sieve`，仓库该路线有 **40+ 个已核验模块**（含 sharp 筛、带显式
   误差的模双曲线计数、Farey 逆元结构），但它们的对象是
   `{u ∈ [n/3,2n/3] : gcd(u,n)=1, u(n−u) 粗糙}`，**不是**冻结命题的
   `{p ∈ [N/4,3N/4] : p 素, N−p=qr, q∈band, r 素}`。
2. 用它们能直接得到的最近结果是 **minFac-带计数上界**（见 §2.2），数值上比目标大 **~10.6×**；
   差距来源 = parity（该集合不要求 p、r 素）。
3. 所有"再加素数条件"的升级都需要 sharp 2D sieve 或超 BV 的 level of distribution——见
   `A-feasibility.md` §4；新路线不改变这个障碍。
4. 建议：本任务在现有数学/形式化资产下不可 ACK；若继续，唯一自洽的动作是 **把缺口形式化为
   一条具名解析假设的条件归约**（类似已有 L3），或等待新的深层输入。

---

## 1. farey-inverse-sieve 已核验工具清单（A 引用，均在 `verified-imports.json`）

| 模块 | 内容（主定理要点） |
|---|---|
| `FareyInsertionInverse` | `u` 与 `n` 互素 ⇒ 唯一逆 `a`，且给出 Bezout 邻居 `b,c`（Farey 插入层结构）|
| `FareyInverseFullWeight` | 逆元求和恒等式：`Σ_a Σ_{u: au≡1} w u = Σ_{u 互素} w u` |
| `FareyCoprimeProgressionCount` | `|#{u∈[l,h]: u≡b mod d, gcd(u,n)=1} − L·φ(n)/(dn)| ≤ τ(n)` |
| `FareyFullSieveRemainder` | `|#{u∈[l,h]: gcd(u,n)=1, d∣u(n−u)} − L·φ(n)2^{ω(d)}/(dn)| ≤ 2^{ω(d)}τ(n)` |
| `FareySieveRootTotal` | `Σ_{d≤D}2^{ω(d)} ≤ D(1+log D)` |
| `FareyInitialSieveUpper` | `S(n,z) ≤ V(n,z) + V(n,√n)/8`，`z=n^{1/U}, U≥U₀≥8`；`V=|I|(φ(n)/n)∏_{p≤z,p∤n}(1−2/p)` |
| `FareyInitialSieveLower` | 对应下界（`S(n,z) ≥ V(n,z) − V(n,√n)/8`，具体阈值见原文件）|
| `FareyFirstHitMiddleReduction` | **带计数**：`L ≤ V(n,Z₀) − V(n,Z₁) + V(n,√n)/4`，`L=#\{u: Z₀<minFac(u(n−u))≤Z₁\}` |
| `FareyLateFirstHitFactorSwitch` | **因子切换恒等式**：`Hit.card = Σ_{p∈P}(Q_p(1).card+Q_p(n−1).card)`（阈值 n^{1/3}）|
| `FareyHyperbolaRectangles` | `|#\{x₁x₂≡c mod n\}(矩形) − |I||J|φ(n)/n²| ≤ C n^{1/2+ε}`（谱误差/大筛）|
| `FareyHyperbolaSieveTransfer` | 把上述误差转移到 `d∣u(n−u)` 结构（含 `2^{ω(d)}` 因子）|
| `FareyHyperbolaShift` | 超曲线计数的平移/裁剪恒等式 |
| `FareyShortWindowRoughVariance`、`FareySieveCutoffRatio`、`FareySieveTerminalFloor`、`FareySeparation`、`FareyComplementQuadrature`、`DeepThreeQuartersFromFareyError` | 尾部/裁剪/分离/补集求积/指数和误差等配套件 |

关键优势：`u` 是**整数变量**（只要求 `gcd(u,n)=1`），AP/CRT 计数可精确（误差 `τ(n)2^{ω(d)}`，
与区间长无关）⇒ **绕开层级缺口**。这正是原 A-2 二维 Selberg 无法做到的。

---

## 2. 与冻结命题的映射尝试（B 推导 / C 数值）

### 2.1 直接包含（为什么不够）

`p ∈ W=[N/4,3N/4]` 素 ⇒ `gcd(p,N)=1`（p>N/4，p∤N 除非 N 小），且
`N−p=qr`（q<r 素）⇒ `minFac(p(N−p)) = q ∈ band`。故

```
S ⊆ {u ∈ W : gcd(u,N)=1, N^{1/6} < minFac(u(N−u)) ≤ N^{1/4}}   （设 W ⊆ 中间三分之一）
```

但该集合计数 **≫ S**：它包含 u 合数 / 余因子合数的全部情形。

### 2.2 用 Farey 带计数定量（C）

取 `FareyFirstHitMiddleReduction` 的带界（`n=N`，`I` 为中间三分之一，`Z₀=N^{1/6}`，
`Z₁=N^{1/4}`，`Z₂=√N`）：

```
L ≤ V(N,Z₀) − V(N,Z₁) + V(N,√N)/4
V(N,z) = |I|·(φ(N)/N)·∏_{2<p≤z,p∤N}(1−2/p)
```

代入 `∏_{2<p≤z}(1−2/p) ≈ 0.8324/log²z`、`|I|=N/3`：
`V(Z₁) ≈ 4.44φ(N)/log²N`，`V(Z₀) ≈ 2.25·V(Z₁)`，`V(√N) ≈ V(Z₁)/4`
⇒ `L ≤ 1.31·V(Z₁) ≈ 5.8·φ(N)/log²N`。

目标 `0.625Θ = 0.4125·C₀D·N/log²N ≈ 0.272·D·N/log²N`。
对 `N=2^k`（D=1，φ/N=1/2）：`L ≈ 2.9N/log²N` vs 目标 `0.272N/log²N` ⇒ **差 ~10.6×**。
（A-feasibility §4.1 的一维化路线差 2.9–3.1×；此处差 10.6×，因为多算了合数 u / 合数余因子。）

### 2.3 两个窗口问题

Farey 工具的窗口是**中间三分之一** `[n/3,2n/3]`；冻结命题是**中央半窗** `[N/4,3N/4]`。
若要覆盖，需：
- 把 `[N/4,N/3)` 与 `(2N/3,3N/4]` 分别用子窗映射 `u ↦ N−u` 或 `u ↦ 2u`（不保 `gcd(u,N)=1` 的
  局部密度结构，需重建 `V` 的局部因子）；或
- 重做 `FareyInitialSieveUpper/Lower` 到任意窗口 `[αN,βN]`（工作量中等，但**不解决 parity**）。

---

## 3. 三条续做子方案（按可行性排序）

### 方案 A（低成本、可交付）：把"sharp 输入"形式化为具名解析假设 + 条件归约

- 内容：在已有 `ChenSmallFactorCapReduction` 基础上，给出**精确接口**：
  `(Sharp2DSift) : ∀ q ∈ band, F_q ≤ (K)·Θ/q`（`K < 1.5413`），并证明
  `Sharp2DSift ⇒ 冻结命题`（几乎与现有 L3 相同，只改常数与叙述）。
- 价值：把缺口收敛为单条可独立研究的假设；若未来某团队证出 sharp 2D 上界即可拼接。
- 工作量：1 会话、~200 行、风险低。
- **不能**使任务 ACK。

### 方案 B（中成本、大概率不达）：Farey 带计数 + parity 升级

- 内容：(1) 把 `FareyInitialSieveUpper/Lower` 与 `FareyFirstHitMiddleReduction` 重做到中央半窗；
  (2) 在带内再叠加 `p` 与余因子的素性条件（可用 `FareyHyperbolaSieveTransfer` 做乘积结构计数）。
- 障碍：第 (2) 步等价于 sharp 2D sieve / 超 BV level of distribution（见 A-feasibility §4），
  常数会回到 ≥2.8–10.6×。
- 工作量：3–6 会话 + 需新数学；**不建议**。

### 方案 C（高成本、长线）：自建 Bombieri–Vinogradov 型 level of distribution

- 内容：用 `AnalyticLargeSieve`/`SharpMultiplicativeLargeSieve` 形式化素数对在 AP 模 d 的
  分布达到 `D ≈ N^{1.09}`（一维化路线所需，见 A-feasibility §4.1）。
- 障碍：BV 只到 √N；`N^{1.09}` 超出现有无条件技术（本质需 GRH 级输入）。
- 工作量：≥5k 行、多会话；**不可行**。

---

## 4. 给下一会话的最小行动

1. 若只为"留下可复用件"：做**方案 A**（1 会话）。
2. 若追求 ACK：在没有新深层输入前**不要**做方案 B/C；本任务判为
   "平台强化命题，当前不可证"。
3. 保留租约、不 release、不 push（用户硬约束）。

## 5. 复现/证据

- `artifacts/A-feasibility.md`（原 A-2 常数的层级缺口、一维化路线常数表）
- `artifacts/probe_level.py`（Selberg 截断捕获率与主项倍数）
- `artifacts/lean/*`（L3 归约、B 调和界、A-1、A-2 脚手架；全部 build ✓、三公理）
- `papers/chen.html`（source 论文全文；Thm 6 = 显式一维线性筛）
