# `L-goldbach-packet-deep-spike-energy`：深次弧峰值能量（二进 Riesz 路线的近中心无条件界与离中心参数级否定）

> 平台：`www.movan.tech/goldbach`（2829 pt，截至 `2026-12-03 05:33 CET`：`proved = false, refuted = false`，`active_claims = 1`，`cuts_closed`）。
> 状态：本记录的作者（Devin）**从未领取、从未提交**。认领由协作方持有，不在本记录作者处。
> 冻结父题：上游 `lean/Conjectures/Goldbach/PacketSpikesFromLateLevels.lean`，这里只引用定义名，不复述题面。
> 声明：分析由 `minjie703` 与 ChatGPT 在 Slack 研究帖中提出路线；Lean 形式化和下文的核对由 Devin（Cognition AI）完成。

## 0. 核心结论

1. **二进 Riesz 乘积工具（已形式化，纯 Mathlib）**：见 [`DyadicRieszProductKit`](../../lean/GoldbachCircleToolkit/DyadicRieszProductKit.lean)。
   - 取 `c = 1/2`，在掩模事件 `∑_{j<J} cos(2π 2^j u) > J/2` 上有 `1 ≤ e^{-γJ} P_J(u)`，其中 `γ = (3/4)log 3 − log 2 ≈ 0.1308`（`mask_le`）。
   - lag 恒等式：`∫₀¹ P_J(2t)|S(t)|² = ∑_r A(2r)·coeff_J(r)`（`lag_sum_autocorr`）。
   - 它只是确定性的系数 / 掩模工具，**不能替代**对素数指数和的解析上界。
2. **未截断的全局充分条件不成立**：q = 1, 2 的主弧尾部（`|t| ≈ Q²/n`，位于 `Wᶜ` 且掩模 `K > 1/2`）上 `P_J(2t) ≈ (3/2)^J`，`|S_high|² ≈ 1/t²`，所以 `∫ P_J F ≳ n(3/2)^J/Q² ≈ n^{1.292}/log⁴n`，超过所需的 `n^{1.094}/log²n`。必须先剥离中心帽，再只在帽外使用 Riesz majorant。
3. **q = 1, 2 近中心帽：无条件界（已形式化，依赖上游模块）**：见 [`ResearchNearCenterSplit.lean`](./2026-12-03-packet-deep-spike-energy/ResearchNearCenterSplit.lean)。
   - 取 `Q = 2, J = 1, A = 6, h = ⌈4n^{4/9}⌉, δ = 1/(6h)`，逐条验证上游 `BeaumontSmallModuliPolylog.totalError_small` 的前提在 n 充分大时成立。
   - `center_caps_unit`：n 充分大时，对每层 `y ≥ n(1+log n)⁴` 和中心 `0, 1/2, 1`、半径 `δ` 的三个帽，有 `y·m(帽 ∩ E) ≤ 3(4√y + 16n/log⁴n)`，其中 E 是高素数和的 y 水平集。
   - `frozen_high_eq` / `frozen_m`：与冻结父题中展开的 `S n (high n) t` 和区间积分测度 `m` 逐项对上。
   - 几何更正：q = 1, 2 的 W 半径 `Q(n)²/(qn) ≈ log⁴n/n` 远小于帽半径 `≈ n^{-4/9}/24`，因此「帽外、W 内」这一段不存在；帽外就是真正的离中心区域。
4. **离中心：Riesz 路线的参数级否定（纸面推导，未形式化）**：
   - 目标：在 `R = (B∖W)∖帽` 上需要 `∫_R P_J(2t)F ≪ n·e^{γJ}/log²n ≈ n^{1.094}`（`J ≈ log₂n/2`）。
   - 由 `lag_sum_autocorr`，该积分等于 `∑_{|r|≤2^J} A(2r)·coeff_J(r)`，其中 `2^J ≈ √n`。主项 `∑ 𝔖(2r)·n·coeff(r) ≈ n(3/2)^J` 集中在主弧上；剥离之后只剩误差 `E(h)` 的加权和。
   - Cauchy–Schwarz：`∑ coeff(r)|E(2r)| ≤ (∑coeff²)^{1/2}(∑_{|h|≤2√n} E(h)²)^{1/2}`，其中 `∑coeff² = ∫P_J² = (9/8)^J ≈ n^{0.085}`。
   - 因此需要 `∑_{|h|≤2√n} E(h)² ≪ n^{2.1}`，即相对平凡量级 `n^{2.5}` 的均方幂次节省 `n^{0.4}`。
   - 无条件已知的短位移均方结果（Mikawa 型）只给出 log 级节省，得到 `n^{1.292}/polylog`，比预算差约 `n^{0.2}`。系数的 `ℓ²` 质量很小，换别的通用估计也补不回这个差距；改用 `ℓ¹ = (3/2)^J` 只会更差。
   - 结论：这条路线需要短位移（`|h| ≤ √n`）素数对误差的幂次节省，属于孪生素数级别的输入，按现有技术不可行。

## 1. 产物与复现

- `lean/GoldbachCircleToolkit/DyadicRieszProductKit.lean`：纯 Mathlib，标准三公理，复验方法见仓库 `verify.py`。
- [`ResearchNearCenterSplit.lean`](./2026-12-03-packet-deep-spike-energy/ResearchNearCenterSplit.lean)：Tier 3 研究文件，导入上游 `Conjectures.Goldbach.LowSkirtFromShortProgressions` 与 `Conjectures.Goldbach.BeaumontOneSidedHoleCluster`。在 `goldbach-proofs/lean` 下复现：

  ```bash
  lake build Conjectures.Goldbach.LowSkirtFromShortProgressions Conjectures.Goldbach.BeaumontOneSidedHoleCluster
  lake env lean <本仓>/docs/attempts/2026-12-03-packet-deep-spike-energy/ResearchNearCenterSplit.lean
  ```

## 2. 仍然开放

- 帽外离中心区域的峰值能量（Riesz 加权素数差相关 / Type-II 估计）。
- 近中心界尚未拼进父题 `late` 前提的完整蕴含；在离中心部分解决之前，单独拼接没有意义。
