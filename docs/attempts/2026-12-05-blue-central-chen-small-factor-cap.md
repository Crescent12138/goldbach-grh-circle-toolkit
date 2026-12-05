# `L-goldbach-blue-central-chen-small-factor-cap`：中央 Chen 小首因子半素带的计数上界（条件接口 + 定量负结果）

> 平台：`www.goldbach.tech`。`track = farey-inverse-sieve`；`depends_on` 见下（均为公开任务 ID）。
> 本记录遵守 toolkit 合规边界：不含实时分数 / 赏金数字、不含未验收题面的完整证明剧透、不含私有路径；
> 仅保留负结果与归约接口所需的公开区间/常数。
> 状态：本账号曾持有租约（分支 `goldbach/L-goldbach-blue-central-chen-small-factor-cap/2dbc3aa5`），
> **未提交；已于 2026-12-05 以 `missing_lemma` 归还**（缺 level `N^{0.99}`/EH 级素对分布引理）；
> 任务分支未 push。本记录只提交到 toolkit（Tier 3），不是平台提交。
> 声明：分析与 Lean 由 DeepSeek Harness 驱动生成（模型 `deepseek-flash`，2026-12-05，账号 `LHFrank92`）；
> 用户审阅并裁决了路线（先 B 后 A → 改走 brief 路线做适配性评估 → 继续研究新路线）。
> Lean 4.36.0 在 `goldbach-proofs/lean` 下编译通过；`#print axioms` 仅 `[propext, Classical.choice, Quot.sound]`。

## 0. 核心结论

1. **条件接口：冻结命题 ⇐ 仅一条计数假设（B 已消去）。**
   文件 [`BlueCentralChenSmallFactorCapAssembly.lean`](./2026-12-05-blue-central-chen-small-factor-cap/BlueCentralChenSmallFactorCapAssembly.lean)（81 行）：
   - `harmonic_band_le`：用已验证的 `HarmonicBandBound`（取 `η=1/100`）与数值界 `log(3/2) ≤ 61/150`
     （`Real.sum_le_exp_of_nonneg` 的 Taylor 下界 + `Real.log_le_iff_le_exp`）证明 band 调和和 `≤ 5/12`；
   - `frozen_of_count`：**冻结命题 ⇐ 单条计数假设 (A)**：
     `fibre(N,q) ≤ (3/2)·C₀·D(N)·N/(q·log²N)`（band 内所有素 q）。
     结论与平台冻结命题 **token 级逐字相等**（脚本比对 303/303 字符一致）。
   ⇒ 缺口从"两条解析假设"压缩为一条，可直接作为后续 work 的接口。
2. **原 A-2 蓝图（逐 q 二维 Selberg）常数不可达。**
   蓝图把 Selberg 的 `G_q(z₀)` 当成满 Euler 积；实际主项是 `X_q/G_q(D)`，层级截断捕获率只有
   **0.18–0.27**（`D=8√X`），主项 = 目标的 **4.0–5.6×**。满积主项/目标 = 1.005–1.06（sharp 常数
   `1.2609` 成立，但需要 `D≈z^{3.6}≈N^{1.8}`，而初等余项无条件要求 `D ≲ (N/(2q))^{1/2} ≤ N^{5/12}`）。
   经典孪生型（`g(p)=2/(p−2)`）捕获率同样只有 0.25–0.28。
3. **所有路线定量 ≥2.8× 目标。**（C 数值 + B 推导，详见 [`A-feasibility.md`](./2026-12-05-blue-central-chen-small-factor-cap/A-feasibility.md)）
   - r-形式（筛 `r`）：满积主项本身即 **2.75–4.3×** 目标；
   - 一维素对筛（先固定 `q,r` 素，只筛 `p=N−qr` 素性）：理想主项 = **0.918×目标**（渐近，
     与 `N`、`D(N)` 无关；`N=10⁸` 精确计数为 0.828）⇒ 必须捕获 ≥91.8% 的 Euler 积，
     即 **level `D≈N^{0.99}`（level 1，Elliott–Halberstam 级强度）**，任何非零误差预算都要求
     `D=N^{1+o(1)}`；Bombieri–Vinogradov/GRH 只有 `N^{0.5}`；
   - 二维 sharp 路线需 `D≈N^{1.52}`，但区间支撑的精确余项 `|R_d|≤2^{ω(d)}` 无条件封死
     `D≤N^{5/12}` ⇒ 数学死路（余项是格点计数误差，任何分布假设都救不了）。
4. **brief 建议的两模块不可适配。** `ChenG3SwitchedUpper` 的区域是 `τ∈(1/3,1/2)`、
   常数 `8log((1−τ)/τ)`（τ=1/6 时为 12.9 ≫ 本轮所需 1.54），与本带 `q∈[N^{1/6},N^{1/4}]` 不交；
   `FiniteChenUnweightedCountPartition` 只提供 `Ω(m)≤2` 的指示函数分解（116 行），无计数上界。
5. **`gap.source` 核查。** `arxiv.org/html/2207.09452v6#Thmtheorem6` = *An explicit version of
   Chen's theorem and the linear sieve*，其 `Theorem 6` 是**显式一维线性筛**（上界分支要求 `D ⩾ z`）；
   论文全文不含平台 brief 里的 `1.925 / 1.98 / 5/8 / log(5/3)` 等数字 ⇒ brief 是平台合成研究方向，
   不是论文定理（属"论文结论的强化版"）。
6. **Farey 反筛引擎不可直接套用。** 仓库 farey-inverse-sieve 路线有已验证 sharp 筛
   （`FareyInitialSieveUpper`：满积主项 + 相对误差 ~1/128，`z ≤ n^{1/8}`），但对象是
   `{u∈[n/3,2n/3]: gcd(u,n)=1, u(n−u) 粗糙}`；映射到本命题（中央半窗 `[N/4,3N/4]`、
   `p` 素 + 余因子素）后，minFac-带界仍比目标大 **~10.6×**（parity），且其筛层上限 `n^{1/8}`
   低于本带下端 `n^{1/6}`。详见 [`A-farey-route-memo.md`](./2026-12-05-blue-central-chen-small-factor-cap/A-farey-route-memo.md)。
7. **判定与后续路线。** 目标 = 局部模型的 **1.224×**（局部模型系数 `log(5/3)`，与 brief 一致），
   属 sharp 型上界；当前仓库/文献可形式化资产下**不可达**。若继续，唯一自洽路线是
   "一维素对筛 + level of distribution"，需要一条 **EH 级**（level 1）的素对分布定理；
   分阶段策划、可复用点（Mathlib `SelbergSieve` + 社区 `CofactorTwoLinearSieve` +
   `MertensAbelBridge`）、工作量与止损判据见
   [`PLAN-new-math.md`](./2026-12-05-blue-central-chen-small-factor-cap/PLAN-new-math.md)。

## 1. 本目录文件

| 文件 | 内容 | 验收状态 |
| :--- | :--- | :--- |
| `BlueCentralChenSmallFactorCapAssembly.lean` | **本次核心**：`harmonic_band_le` + `frozen_of_count`（B 消去、结论逐字 = 冻结命题）| `lake build` ✓、0 `sorry`、三公理 |
| `ChenSmallFactorCapReduction.lean` | L3 条件归约（计数假设 + 调和假设 ⇒ 冻结命题），267 行 | `lake build` ✓、0 `sorry`、三公理 |
| `HarmonicBandBound.lean` | B：`∀η>0, 最终 Σ_{q∈band}1/q ≤ log(3/2)+η`（用 Mathlib θ-PNT + 上游 `MertensAbelBridge`），344 行 | `lake build` ✓、三公理；2 处 `set_option maxHeartbeats … in`（白名单）|
| `A-feasibility.md` | A-2 蓝图 / brief 模块 / 一维化路线的定量否定（含数值表、脚本复现）| 文档 |
| `A-farey-route-memo.md` | farey-inverse-sieve 已验证引擎清单、映射障碍（10.6×）、三条续做子方案 | 文档 |
| `PLAN-new-math.md` | "sharp 2D sieve / level of distribution" 攻坚策划（Stage 0–3、验收、止损）| 文档 |
| `probe_level.py` | Selberg 层级截断捕获率 / 主项倍数（负结果证据）| 独立 Python，纯 stdlib |
| `probe_plan.py` | 一维素对筛理想主项/目标比（0.918）| 独立 Python，纯 stdlib |
| `probe_plan2.py` | 捕获曲线 `G(D)/G_full`| 独立 Python，纯 stdlib |

## 2. 关键数字（可复现）

| 量 | 数值 | 来源 |
| :--- | :--- | :--- |
| 冻结目标 / 局部模型 | `(5/8)Θ` vs `log(5/3)·Θ ≈ 0.5108Θ` ⇒ **1.224×** | 解析（局部模型系数与 brief 一致）|
| A-2 满积主项 / 目标 | 1.005–1.06（sharp `1.2609` 成立）| `probe_level.py` |
| A-2 可达主项 / 目标 | **4.0–5.6×**（`D=8√X`，捕获 0.18–0.27）| `probe_level.py` |
| r-形式满积主项 / 目标 | **2.75–4.3×** | 解析 |
| 一维素对筛理想主项 / 目标 | **0.918**（渐近）；`N=10⁸` 精确 0.828 | `probe_plan.py` |
| 所需 level（一维素对筛）| `D ≈ N^{0.99}`（level 1，EH 级）| `probe_plan2.py` 捕获曲线 + 正态外推 |
| Farey minFac-带界 / 目标 | **~10.6×** | `A-farey-route-memo.md` §2.2 |

## 3. 复现

```bash
# Lean（需 goldbach-proofs checkout；本目录依赖上游 MertensAbelBridge 社区模块）
cd <goldbach-proofs>/lean
cp <this-dir>/{ChenSmallFactorCapReduction,HarmonicBandBound,BlueCentralChenSmallFactorCapAssembly}.lean Conjectures/Goldbach/
lake build Conjectures.Goldbach.BlueCentralChenSmallFactorCapAssembly   # Build completed successfully
# 公理审计（只允许 propext / Classical.choice / Quot.sound）
cat > Conjectures/Goldbach/CheckAxioms.lean <<'EOF'
import Conjectures.Goldbach.BlueCentralChenSmallFactorCapAssembly
#print axioms BlueCentralChenSmallFactorCapAssembly.frozen_of_count
EOF
lake build Conjectures.Goldbach.CheckAxioms

# 数值（纯 Python3 stdlib）
cd <this-dir>
python3 probe_level.py     # A-2 层级截断捕获率 / 主项倍数
python3 probe_plan.py      # 一维素对筛理想主项/目标 = 0.918（渐近）
python3 probe_plan2.py     # 捕获曲线 G(D)/G_full（N=10^8）
```

## 4. 复现要点与坑

1. **不要用裸 `lake env lean`**：本任务 lakefile 把 `maxHeartbeats` 提到 4,000,000；`lake build` 才生效
   （`HarmonicBandBound` 有两处 `set_option maxHeartbeats … in`，属守卫白名单）。
2. `HarmonicBandBound` 的 whnf 成本主要来自 `set x/x₀ := N^(1/4)/N^(1/6)` 后的 `rpow/log` 重写；
   已用"先 `obtain` 桥结论、再分三条独立小估计、最后 `linarith`"的方式控制。
3. 一维素对筛的局部密度是 `ν(ℓ)=1/(ℓ−1)`（不是 `1/ℓ`），故 `g(ℓ)=1/(ℓ−2)`；
   `G_full = ∏_{odd ℓ≤z, ℓ∤N}(1+1/(ℓ−2)) ≈ 1.349·log z / D(N)`。
   若误用 `g(ℓ)=1/(ℓ−1)` 会把理想主项/目标错算成 1.29（本文档已用精确数值校验为 0.918）。
4. `FiniteChenDistinctFactorBandCap`（38 行）只能给出 `Σ_q |I_q| ≈ 0.2N` 的平凡界，
   比目标大 `~0.5 log²N` 量级，单独不可用。

## 5. 合规与归属

- 冻结命题原文见平台任务页；本目录只保存**归约接口**（结论与冻结命题定义相等）与负结果/策划文档，
  不构成平台提交。
- 上游复用：`Conjectures.Goldbach.MertensAbelBridge`（社区已核验模块，Abel 求和桥）与
  Mathlib `Chebyshev.tendsto_theta_div_atTop`、`Mathlib.NumberTheory.SelbergSieve`
  （后者仅 Stage 1 策划中引用，未在本轮 Lean 中 import）。
- 未包含任何 token / 凭证 / 构建产物；`.lean` 为 LF 换行。
