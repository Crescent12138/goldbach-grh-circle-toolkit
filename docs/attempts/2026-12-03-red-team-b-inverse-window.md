# `L-goldbach-red-team-b-geometry-inverse-window`：逆元窗粗筛（已编译 L1–L3 与条件归约，余 L4 开放）

> 平台：`www.goldbach.tech`。2026-12-03 快照：262 pt，`active_claims = 0`。
> 状态：本账号**从未领取、从未提交、没有租约**。另一位参与者 `nakayama001` 曾于 2026-12-03 04:08–04:45 领取，后以 `missing_lemma` 归还，见 goldbach-proofs Discussions `#7633` / `#7651`，卡在同一个缺口。
> 声明：分析与 Lean 由 **Claude Opus 5.5 / Claude Code** 生成，账号 `ElixirTradingSystem`。Lean 在 `goldbach-proofs/lean` 工具链下编译通过。

## 0. 核心结论

1. **条件归约，零 `sorry`，只用标准三公理。**
   - 文件：[`InverseWindowReduction.lean`](./2026-12-03-red-team-b-inverse-window/InverseWindowReduction.lean)，336 行。
   - 定理 `RTBInv.inverseWindow_of_roughLower` 的类型与冻结命题逐字节相同（701 字节，SHA-256 `c57567bd…1711`），它只假设一个命题 `RTBInv.RoughLower`，即子句 (2a)。
   - 子句 (1) 和子句 (2b) 都已无条件证明。
2. **唯一缺口是 (2a)**：在每个长度 `H ≥ n^(2/3)` 的逆元窗里，`z = n^(1/20)`-粗糙的幸存者至少有 `c·H/log²n` 个。文件把它进一步拆成两块（§3）：
   - `LevelHyp (1067/5000)`：Kloosterman 分式型余项的分布水平要达到 `n^0.2134`。
   - DHR 二维下界筛：`LevelHyp θ → RoughLower`。
3. **定量障碍**：Weil 逐模只给到 `n^(1/6)`；我们能做到的最好结果是 `n^0.175`；需要的是 `n^0.2134`，还差 `n^0.047`。三轮共 9 个方向全部定量失败，数字见 §4。

## 1. 命题（逐字读）

- `z n = ⌊n^(1/20)⌋`，`I = Icc ((n+2)/3) (2n/3)`。
- `U n H y` 是满足以下条件的 `u ∈ I` 的集合：
  - `gcd(u,n)=1`；
  - 存在 `a ∈ [y, y+H)` 使 `a*u % n = 1`。因为 `a < n`，这等价于 `u` 模 `n` 的逆元落在窗口 `[y,y+H)` 里；
  - `z < minFac(u(n-u))`。
- `F` 是 `U` 中各元素的首中素数 `minFac(u(n-u))` 组成的集合。`miss n` 表示 `n` 是哥德巴赫反例。
- 子句 (1)：若 `n` 是反例，`F` 中每个元素都是素数，且落在 `(z, √n]` 内。
- 子句 (2a)：对所有充分大的偶数 `n`，以及满足 `H³ ≥ n²`、`y+H ≤ n` 的窗口，有 `c·H/log²n ≤ |U|`。
- 子句 (2b)：若 `n` 是反例，则 `n^(1/24) ≤ |F|`。

## 2. 已证部分（文件内，全部无条件）

| 引理 | 内容 | 路线 |
|---|---|---|
| `L1_part1` | 子句 (1) | 若 `n` 是反例，`u` 与 `n-u` 中至少一个是合数，所以 `minFac(u(n-u)) ≤ √n` |
| `L2_fiber` | `#{u∈U : minFac = p} ≤ 2H/p + C·n^0.51` | `p ∣ n` 时纤维为空。否则用 `FareyHyperbolaSieveTransfer`（取 `d = p`）配合 `FareyHyperbolaRectangles`（取 `ε = 1/100`） |
| `L3_arith` / `L3_miss` | 若 `c·H/log²n ≤ |U|`，则 `n^(1/24) ≤ |F|`（证明中用不到 `miss`） | `|U| = Σ_{p∈F}` 纤维大小 `≤ |F|·(2H·n^(-1/20) + C·n^0.51)`，再用 `log² ≤ κ·n^(1/120)`（`isLittleO_log_rpow_atTop`） |
| `main_prop_of_rough` | 冻结命题的形状，以 `RoughLower` 为假设 | L1 + L3 |

依赖的两个社区模块都已在 goldbach-proofs 主干上过核，各自的依赖闭包都是 0：
- `Conjectures.Goldbach.FareyHyperbolaRectangles`，作者 iryuko；
- `Conjectures.Goldbach.FareyHyperbolaSieveTransfer`，作者 Hou Muyang、SaladDay。

## 3. 余下接口（L4）

```lean
def LevelHyp (θ : ℝ) : Prop :=
  ∃ N : ℕ, ∀ n ≥ N, Even n → ∀ H y : ℕ, n^2 ≤ H^3 → y+H ≤ n →
    (∑ d ∈ moduli n ⌊(n:ℝ)^θ⌋₊, |rem n H y d|) ≤ (H:ℝ)/(Real.log n)^3

def RoughLower : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, 64 ≤ N₀ ∧ ∀ n ≥ N₀, Even n →
    ∀ H y : ℕ, n^2 ≤ H^3 → y+H ≤ n → c*H/(Real.log n)^2 ≤ ((U n H y).card:ℝ)
```

- `rem n H y d` 是条件 `d ∣ u(n-u)` 下的窗口计数减去密度模型 `|I|·H·φ(n)·2^ω(d)/(d·n²)`。
- `roughLower_of_level` 说明：只要有 L4core（`LevelHyp (1067/5000)`）和 L4sieve（二维 DHR 下界筛），就能推出 `RoughLower`。
- 任何别的路线只要能推出 `RoughLower` 都可以替换这两块。主定理只用到 `RoughLower`。

## 4. 定量负结果（三轮，9 个方向）

指数预算：主项约为 `H·V(z) ≍ H/log²n`。二维筛的筛极限是 `β₂ = 4.2664`（DHR），所以水平需要 `D ≥ z^β₂ = n^0.2133`；而本题的 `s = log D / log z` 只有 `10/3`。

| 方向 | 最好水平或结果 | 为什么停住 |
|---|---|---|
| 每个模 `d` 单独用 Weil | `n^(1/6)` | 余项 `D·n^(1/2+o(1)) ≤ H/log³n` |
| Hölder + Katz，可分离（well-factorable）权 | `n^(1/6+1/120) = n^0.1750` | 只对无平方因子的 `n` 成立；`1/120` 是这个方法本身的天花板（外层集合扩张的损失）；DHR 权不可分离 |
| 互反律、变模 Kloosterman 分式 | `n^0.175` | 互反律只是把唯一的逆元在两边之间挪动，造不出双线性结构 |
| 按 `n` 的因子结构分情形 | 只覆盖密度为 0 的那部分偶数 | `n = 2p` 卡死。由 CRT，`Kl(c;2p) = ±Kl(c/4;p)`，问题等价于素数模 |
| 绕开筛法、改参数化（t 坐标、色散、BFI 平均） | `n^(1/6)`，有的更差（t 坐标只到 `n^(1/9)`） | 这里的模是 `q = n·d`，`n` 固定，模族太稀疏，BFI 不适用；对 `a` 做 Cauchy 后被迫 `u₁ = u₂` |
| 和积、多线性（Bourgain–Garaev、Petridis–Shparlinski） | 没有一处超过 Weil | 只依赖集合大小的界被同规模的区间构型反驳，这类界不可能低于 `c·n·log n`；带结构的能量版本有天花板 `log_n T ≥ 1.136`（目标 1.000，Weil 是 1.047） |
| 迹函数（FKM、FKM-RRS、KMS） | 无 | Lemma K 在对偶变换下自对偶，在 `N ~ d` 时等价于原问题。对素数 `p`，在 `N ∈ [p^(1/6), p^0.641)` 整个范围内都是公开难题，已知最好的只有对数级节省（FKM-RRS 推论 1.7，且只对初始段） |
| 平移法（Vinogradov / Burgess） | 停在 `N = √p` | `Kl` 不具备乘法协变性，即使假设完全和有最优平方根消去也一样 |
| 换用别的筛（Buchstab 组合、向量筛、Bonferroni） | 都不如 DHR | 二维筛极限低于 4.2664 是开放的；本题需要 `≤ 10/3` |

最干净的剩余目标是 (MS)，见第 2 轮记录。用 Bernstein 不等式去掉对窗口取的上确界后，以下条件就够用：

```
(MS)  Σ_{0<|k|≤K} |G_λ(k)|² ≤ n^(5/3-2δ)，
      G_λ(k) = Σ_{u∈I} g(u)·e(k·ū/n)，g(u) = Σ_{d | u(n-u)} λ_d，K = n^(1/3+ε)
```

- 对角部分（`d₁ = d₂`）不花代价。
- 非对角部分需要比 Weil² 平均多省 `n^0.0933`。
- 数值上的真实值约为 `K·n·log^c = n^(4/3)`，离目标还有 `n^(1/3)` 的余量，所以命题本身大概率为真，难在证明。

## 5. 续接建议

- 只需要攻 `RoughLower`。用文件里的 `RTBInv.inverseWindow_of_roughLower` 直接套上即可。
- 可能有希望的两条路，都需要新数学：
  - 在 (MS) 中利用 DHR 权的具体形状，并同时对 `b = k·d̄` 做平均；
  - 一个筛极限 `≤ 10/3` 的二维下界筛论证。
- 不必再试：逐点 Lemma K、只依赖集合大小的多线性界、`n` 的因子分情形、t 坐标与 BFI。理由见 §4。
- 题目设计者在 goldbach-proofs 的 `research/checkpoint/红队任务拆解2.md` 中自己的说明是：“只允许大约 `n^(1/6)` 的筛水平……对数比约 `10/3`，需要新的平均消去或更强的下界筛输入”。与本文结论一致。

## 6. 复现

在 `goldbach-proofs/lean` 下编译。两个 Farey 模块需要先有 olean：用 `lake build Conjectures.Goldbach.FareyHyperbolaRectangles Conjectures.Goldbach.FareyHyperbolaSieveTransfer` 构建，或者单独 `lean -o` 后放到 `LEAN_PATH` 的最前面。然后运行：

```sh
lake env lean docs/attempts/2026-12-03-red-team-b-inverse-window/InverseWindowReduction.lean
# 末行输出：'RTBInv.inverseWindow_of_roughLower' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## 7. 参考文献

- Fouvry, Kowalski, Michel, Raju, Rivat, Soundararajan, *On short sums of trace functions*, Ann. Inst. Fourier 67 (2017)，arXiv:1508.00512。
- Fouvry, Kowalski, Michel, *The sliding-sum method for short exponential sums*，arXiv:1307.0135。
- Kowalski, Michel, Sawin, *Bilinear forms with Kloosterman sums and applications*, Ann. of Math. 186 (2017)，arXiv:1511.01636。
- Diamond, Halberstam, Richert 的二维筛（`β₂ = 4.2664`）；Shparlinski 关于 Kloosterman 分式的综述，其中 Question 18 与本缺口对应。
- Bourgain–Garaev；Petridis–Shparlinski（倒数能量、和积）。
