# `L-goldbach-dyn-short-restricted-power-saving`：受限加数的超短窗（已编译零占位符条件归约；论文亦不含该对象）

> 平台：`www.goldbach.tech`。2026-12-03 快照：2901 pt，`active_claims = 1`。
> 状态：本账号于 2026-12-03 20:10 领取，20:25 以 `missing_lemma` 归还，此后无租约、未提交。
> 声明：分析与 Lean 由 DeepSeek Harness 驱动生成，账号 `LHFrank92`；Lean 4.36.0 在 `goldbach-proofs/lean` 下编译通过。

## 0. 核心结论

1. **条件归约，零占位符，只用标准三公理。** 文件
   [`DynShortRestrictedPowerSaving.lean`](./2026-12-03-dyn-short-restricted-power-saving/DynShortRestrictedPowerSaving.lean)，282 行。
   定理 `Conjectures.Goldbach.DynShortRestrictedPowerSaving` 的类型是「`WindowEnergyGap → 平台冻结命题`」，
   结论部分与平台冻结命题**定义相等**（仓库内附 `example` 由 Lean 亲自核验）。
2. **`WindowEnergyGap` 只是充分条件，且很可能为假**（2026-12-03 审阅后修正）：它要求窗内
   `Σ(R−M)² ≤ C·W·M²·X^(−δ)`。按精确分解 `Σ(R−M)² = Σ(R−R̄)² + |E|(R̄−M)² ≥ |E|(R̄−M)²`，
   整段 `[X,2X]` 复算 `X=10⁴` 得 `R̄/M = 3.672421`，故**归一化后**该能量 **≥ 7.14**；
   而 `WindowEnergyGap` 要求归一化后 `≤ C·X^(−δ) → 0`。
   注意：原式右端 `C·|E|·M²·X^(−δ)` 中 `|E|·M² ≈ W·X/log⁴X ≈ X^(238/225)/log⁴X` 随 `X` 增长，
   故**仅由 `δ > 0` 无法断定原式右端的极限**：`0 < δ < 238/225` 时发散，`δ ≥ 238/225` 时趋于 0
   （如 `δ = 2` 给出 `O(X^(−212/225)/log⁴X)`）。趋于 0 的只有归一化后的上界 `C·X^(−δ)`（对一切 `δ > 0`），
   两者必须先在 `|E|·M²` 上归一化才能比较。
   另：均值取自整段而非每个短窗 `Ew y`，且 `X=10⁴` 是单点样本（`X₀` 可超过它），
   故仅为数值动机；只有"归一化下界在任意大 `X` 的短窗上保持"才构成排除。
   原表述「唯一缺口 / 精确所需输入」**不成立**；若要保留归约，中心应换成经论证的真实主项 `c₀·M`
   （备忘录 N5 与 §2 限定）。
3. **定量障碍**：所需窗口指数 `13/225 ≈ 0.0578`；仓库现有全部二阶矩/碰撞预算资产的窗口下限是 `3/4 = 0.75`。
   把现有预算直接接到零计数，只能得到「零计数 ≤ 块长 + 窗长」，比窗口本身还大，无任何节省。
4. **原文不覆盖本题**：arXiv:2308.04458v8 的定理 6、7 均为**推论**（分别由定理 1 与文献 [31] 组合得到），
   且都是**无加数限制**的密度趋于 1；本题要求**受限加数 + 幂次节省**，是强化版。
5. **论文全文检索（6 组模式，2026-12-03 补）**：加数限制型（`p ≥ √x` / `√x ≤ p`）**0 次**、
   `summand`/`addend` **0 次**、`restricted prime` **0 次**、`second moment` **0 次**、
   `variance`/`mean square` **0 次**。唯一命中的 "primes in the interval" 讲的是 `[x−x^θ, x]` 的素数，
   与加数限制无关。**结论：本题所需对象不在该论文框架内**，因此不存在"照论文形式化"的路线。
6. **结构性质（关键）**：右端为 `C(W+1)X^(−δ)`，而 `W ≈ X^0.0578`。
   - 若 `δ > 13/225`，右端 `→ 0`，命题**等价于"最终零例外"**（点态成立，而非"几乎所有"）；
   - 若 `δ < 13/225`，右端 `≈ C·X^(0.0578−δ)`，是密度界。

   两种情形都**严格强于**论文定理 6 的 `o(W)`。这题不是"再省一点"，而是从"几乎所有"跳到"逐个"。
7. **数值（两段脚本见备忘录附录，可复现）**：在 `10⁴ ≤ X ≤ 10⁷` 的抽样中，零例外仅见于
   `10⁴`（36 个）与 `10⁵`（18 个），`10⁶`/`10⁷` 为 0；平均 `R ≈ 3.6·M`（`10⁴–10⁶` 三档比值 3.52–3.67）。
   该命题在**抽样范围内**无法被数值证伪，不构成一般性结论。

### 0.1 两个格式陷阱（会让"已经证完"的成果仍被拒收）

本轮在把 `sorry` 改成假设时发现，原文件即使数学做完也交不上去：

| 陷阱 | 现象 | 修法 |
| :--- | :--- | :--- |
| 命名空间污染 | 定理写在 `namespace DynShortRestricted` 内，全名变成 `DynShortRestricted.Conjectures.Goldbach.DynShortRestrictedPowerSaving`，与 `gap.module` 不符 | 定理名加 `_root_.` 前缀，或移出命名空间 |
| 命题形状不一致 | 辅助缩写 `InRange X y := X ≤ y ∧ y + W y ≤ 2*X`，于是结论是 `(A∧B) → C`；平台冻结命题是两个独立箭头 `A → B → C`。二者逻辑等价但**非定义相等** | 提交前显式 curry：`fun X hX y h1 h2 => hrest X hX y ⟨h1, h2⟩` |

`rfl` 检查是发现第二个陷阱的唯一可靠手段。

## 1. 命题（逐字读）

窗口长度取位置的 `13/225` 次幂；表示数只数落在 `[√X, 2√X]` 素数带内的加数：

```lean
let W := fun y : ℕ => Nat.floor ((y : ℝ) ^ ((13 : ℝ) / 225)); let P := fun X : ℕ => (Finset.Icc (Nat.sqrt X) (2 * Nat.sqrt X)).filter Nat.Prime; let R := fun (X n : ℕ) => ((P X).filter (fun p => p ≤ n ∧ Nat.Prime (n-p))).card; ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀, ∀ y : ℕ, X ≤ y → y + W y ≤ 2 * X → (((Finset.Icc y (y + W y)).filter (fun n => Even n ∧ R X n = 0)).card : ℝ) ≤ C * ((W y : ℝ) + 1) * (X : ℝ) ^ (-δ)
```

## 2. 已证部分（文件内，全部无条件）

| 引理 | 内容 | 路线 |
| :--- | :--- | :--- |
| `card_exceptions_le_window` | 窗口内例外数 ≤ 窗长 + 1 | 基数单调 + `Nat.card_Icc` |
| `zeros_mul_sq_le_energy` | `零计数 · L² ≤ Σ(r−b)²` | 直接调用 `DynExceptionEnergy` |
| `window_bound_of_energy` | 能量界 ⇒ 零计数窗界（抽象形式） | 上一行的实例化 |
| `Wb_ge_sqrt` / `W_le_self` / `W_mono` | 块尺度与窗长的基本性质 | `Nat.sqrt_le_self`、单调性 |
| `block_card_le` / `Ew_card_le` | 块与窗内的候选计数上界 | 基数估计 |
| `R_eq_zero_iff` / `R_le_band` / `band_card_le` | 受限表示数为零的判别与带状上界 | 定义展开 + `card_filter_le` |
| `block_second_moment` | 块尺度二阶矩：`Σ H² ≤ C·W·M²` | 转写已过核的 `DynBlockCollisionBudget` |
| `sq_mass_le_nonzero_card` | `S² ≤ 非零个数 · Σr²`（Cauchy–Schwarz，**天然通用**） | `sq_sum_le_card_mul_sum_sq` |
| `block_nonzero_lower` | 质量下界 + 二阶矩 ⇒ 非零项正比例 | 上一行的实例化 |
| `M_sq_eq` / `M_pos` | 主项 `M X = √X / log²X` 的基本性质 | 代数 |
| `frozen_of_window_energy` | **`WindowEnergyGap` ⇒ `Frozen`**（核心归约） | 用 `window_bound_of_energy` 把能量界转成零计数界，再对齐集合 |

## 3. 余下接口

`WindowEnergyGap`（文件第 266 行）：

```lean
def WindowEnergyGap : Prop :=
  ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ ∃ X₀ : ℕ, 2 ≤ X₀ ∧
    ∀ X : ℕ, X₀ ≤ X → ∀ y : ℕ, InRange X y →
      ∑ n ∈ Ew y, ((R X n : ℝ) - M X) ^ 2
        ≤ C * ((Ew y).card : ℝ) * (X : ℝ) ^ (-δ) * (M X) ^ 2
```

即：每个窗口内，受限计数**围绕主项 `M X` 的平方偏差**要被 `窗长 × X^(−δ) × M²` 控制。

## 4. 定量负结果

| 项 | 数值 | 来源 |
| :--- | :--- | :--- |
| 本题所需窗口指数 | `13/225 ≈ 0.0578` | 题目冻结命题 |
| `DynBlockFirstMass.short_principal_window` 的窗口下限 | `h ≥ X^(3/4)/16` | 已过核模块的定理陈述 |
| `DynBlockCollisionBudget` 的块尺度 | `W X = √X · X^(1/4) = X^(3/4)` | 同上 |
| `DynExceptionEnergy` 的尺度 | 无数值尺度，仅是抽象 Cauchy–Schwarz | 15 行 |

**结论**：现有资产的窗口下限比所需宽 `X^(0.75−0.0578) ≈ X^0.69`。在 `X = 10¹²` 处相当于 `10^9` 对 `10^0.7` 的差距，不是重参数化能消除的。

社区工具包检索（`scripts/tool_catalog.py`）四轮：`Goldbach` → 3 条、`--stage sieve` → 1 条、`mean` → **0 条**、`interval` → 1 条；**无窗尺度二阶矩工具**。

## 5. 续接建议

1. **不要**从零重证主定理——先用 `frozen_of_window_energy` 把工作压缩到 `WindowEnergyGap`。
2. 若拿到 `WindowEnergyGap`，主定理**一行**即可闭合（本文件已备好）。
3. ~~把 `WindowEnergyGap` 拆成「主项误差项」与「方差项」两块分别估计~~ —— **此路已证否（2026-12-03）**：
   两块共享同一项超短窗（`X^0.058`）分析，拆开并不降低难度；且 `DynBlockCollisionBudget`
   只在 `X^(3/4)` 成立、无幂节省，`DynExceptionEnergy` 也不能产生 `X^(−δ)`。
   定量依据见备忘录「N1/N2」。
4. `P_mono`（短窗覆盖长窗）**对本题不产生推进**：传递方向是"短→长"，而目标是短端。
   但它作为"短窗覆盖长窗"的通用技术可复用。
5. 真正该问的是**数学家**：带限制（`p ∈ [√x, 2√x]`）的主弧主项是否已有显式公式？
   若有，本题降为"次弧控制"；若无，需先建立它。
6. 完整研究备忘录（缺口形式化、文献矩阵、路线分级、定量负结果、下一步分工）见
   [`RESEARCH_MEMO.md`](./2026-12-03-dyn-short-restricted-power-saving/RESEARCH_MEMO.md)。

## 6. 复现

在 `goldbach-proofs/lean` 下编译（依赖三个已过核模块的 olean）：

```sh
lake env lean /path/to/DynShortRestrictedPowerSaving.lean
# 无输出即通过
```

附公理审计（把下面一行追加到文件末尾后重跑）：

```lean
#print axioms Conjectures.Goldbach.DynShortRestrictedPowerSaving
```

末行输出：

```
'Conjectures.Goldbach.DynShortRestrictedPowerSaving' depends on axioms: [propext, Classical.choice, Quot.sound]
```

实测：编译 3.6 秒，占位符 0 处。

## 7. 参考文献

- Runbo Li, *The number of primes in short intervals and numerical calculations for Harman's sieve function*, arXiv:2308.04458v8。定理 6（`[x, x+x^(13/225)]`）、定理 7 均为组合推论。
- 仓库已过核依赖：`Conjectures.Goldbach.DynExceptionEnergy`、`DynBlockFirstMass`、`DynBlockCollisionBudget`。
- 社区工具包：`github.com/Crescent12138/goldbach-grh-circle-toolkit`。
