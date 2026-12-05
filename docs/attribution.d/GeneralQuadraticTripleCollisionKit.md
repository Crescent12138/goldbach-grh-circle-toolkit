# GeneralQuadraticTripleCollisionKit

**性质**：独立原创的纯 Mathlib 模块（非改编），复用同一仓库中 `PolynomialMomentBarrierKit` / `PolynomialEnergyKit` / `ArithmeticDivisorConstantsKit` 的**公共接口**（未复制其代码）。
**许可**：Apache-2.0（见 [LICENSE](../../LICENSE)）。
**校验状态**：Lean 4.36.0 + 锁定 Mathlib 编译通过，`exit 0`，编译器 `warning` 计数 0；纯内核 `#print axioms` 审计只含 `propext` / `Classical.choice` / `Quot.sound`（见 §四）。

[模块](../../lean/GoldbachCircleToolkit/GeneralQuadraticTripleCollisionKit.lean) · [示例](../../lean/Examples/GeneralQuadraticTripleCollisionKitDemo.lean) · [目录条目](../catalog.d/GeneralQuadraticTripleCollisionKit.json) · [许可](../../LICENSE)

## 一、内容

记 `A ⊆ ℤ` 为有限集、`P(X) = aX² + bX + c`（常数 `c` 在碰撞条件里消掉），定义

`E_3(P, A) = ∫₀¹ ‖∑_{x∈A} e(t·P(x))‖⁶ dt = #{(x, y) ∈ A³ × A³ : ∑_j P(x_j) = ∑_j P(y_j)}`。

模块把 `E_3` 的计数版本 `quadTripleCollisions a b A` 形式化，并证明：

* `tripleCube` / `mem_tripleCube` / `tripleCube_card`：`A³` 作为 `Finset (Fin 3 → ℤ)`，`card = |A|³`；
* `quadForm a b v = a·∑_j v_j² + b·∑_j v_j`：`P` 的二次型部分；
* `quadTriplePairs` / `quadTripleCollisions`：碰撞对集合与其基数（即 `E_3`）；
* `quadSlice a b A k`：`A³` 中 `quadForm a b v = k` 的**切片**；
* `quadTripleCollisions_one_zero`：`b = 0, a = 1` 时退化为 `∑_j x_j²` 相等，与 `PolynomialEnergyKit` 的 `quadEnergy 3` 同一个对象；
* `quadSlice_card_le`：**切片界**
  ```lean
  theorem quadSlice_card_le (a b : ℤ) (ha : a ≠ 0) (M : ℕ) (A : Finset ℤ)
      (h0 : ∀ x ∈ A, 0 ≤ x) (hM : ∀ x ∈ A, x ≤ (M : ℤ)) (T : ℕ)
      (hT : ∀ m : ℕ, 1 ≤ m → m ≤ 9 * M ^ 2 → m.divisors.card ≤ T) (k : ℤ) :
      (quadSlice a b A k).card ≤ (3 * M + 1) * max 1 (6 * T)
  ```
* `quadTripleCollisions_le`：**主计数界**
  ```lean
  theorem quadTripleCollisions_le (a b : ℤ) (ha : a ≠ 0) (M : ℕ) (A : Finset ℤ)
      (h0 : ∀ x ∈ A, 0 ≤ x) (hM : ∀ x ∈ A, x ≤ (M : ℤ)) (T : ℕ)
      (hT : ∀ m : ℕ, 1 ≤ m → m ≤ 9 * M ^ 2 → m.divisors.card ≤ T) :
      quadTripleCollisions a b A ≤ (3 * M + 1) * max 1 (6 * T) * A.card ^ 3
  ```
* `quadTripleCollisions_le_pow`：消去 `T` 的无条件版本
  ```lean
  theorem quadTripleCollisions_le_pow (a b : ℤ) (ha : a ≠ 0) (ε : ℝ) (hε : 0 < ε) :
      ∃ C : ℝ, 0 < C ∧ ∀ (M : ℕ) (A : Finset ℤ), 1 ≤ M →
        (∀ x ∈ A, 0 ≤ x) → (∀ x ∈ A, x ≤ (M : ℤ)) →
        (quadTripleCollisions a b A : ℝ) ≤ C * (M : ℝ) ^ (1 + ε) * (A.card : ℝ) ^ 3
  ```

即 `E_3(P, A) ≪_ε M^{1+ε} |A|³`，**对一切非退化二次 `P` 一致**。

### 证明结构

1. **按线性和切片**（这是常数是 `3M+1` 而不是 `3M²+1` 的全部原因）：`∑_j x_j ∈ [0, 3M]`，故
   `quadTripleCollisions a b A = ∑_k (quadSlice … k).card² ≤ (max_k card) · |A|³`，
   外层只有 `3M + 1` 个可能的 `k`。
2. **每个切片内的纤维界**：固定 `k` 后，`a·∑x² + b·∑x = k` 与 `∑x = S` 联立唯一确定 `∑x²`，
   再用 `PolynomialEnergyKit.triple_fixed_lin_sq_card_le` 得到 `≤ max 1 (6T)`。
3. **除数界**：`∑x² − (∑x)²` 的奇偶性把 `N = (3Q − S²)/2` 定成整数且 `|N| ≤ 9M²`，
   于 `T` 取 `[1, 9M²]` 上除数函数的界。
4. **消参**：`hT` 取 `⌈C₀ · (9M²)^{ε/2}⌉₊`，用 `ArithmeticDivisorConstantsKit.divisor_card_le_rpow`。

## 二、与仓库既有内容的差别（**必读**）

本仓库 `main` 上已有的 `PolynomialEnergyKit` 覆盖了**平方**情形，本 Kit 与它的差别只有两条，
但两条都不是装饰：

| 对象 | `PolynomialEnergyKit`（`main` 已有） | 本 Kit |
| :--- | :--- | :--- |
| 多项式 | `quadEnergy 3 A`，即 `∑_j x_j²`（**`b = 0`**） | `a·∑x² + b·∑x`，**`b` 任意** |
| 区间因子 | `shiftedInterval_quadEnergy_three_le` 给 `2·(3L²/(2N₀)) + 1`，`N₀ = 1` 时是 `3M² + 1` | `3M + 1`（差一个 `~M` 的因子） |

具体地：

* `shiftedInterval_quadEnergy_three_le` 先对 `∑_j x_j² ∈ [0, 3M²]` 切片，故有 `3M²` 个切片；
  本 Kit 先对 `∑_j x_j ∈ [0, 3M]` 切片（`3M` 个），把 `∑x²` 留给纤维界处理。
* 线性项 `b ≠ 0` **不能**用整数平移归约到 `b = 0`：`P(X) = aX² + bX` 的顶点在 `X = −b/(2a)`，
  当 `2a ∤ b` 时不存在整数平移；示例文件里的 `linearShiftNotCentredDemo` 对 `P = 2X² + 3X`
  显式证明了这一点。
* 纤维界本身**不重复实现**：直接调用 `PolynomialEnergyKit.triple_fixed_lin_sq_card_le`
  （其 `hT` 参数正是本 Kit 的 `T`）。

其余被复用的公共接口：`PolynomialMomentBarrierKit.collisionCount` / `quadEnergy`、
`ArithmeticDivisorConstantsKit.divisor_card_le_rpow`。**没有复制任何兄弟模块的代码**，
也没有重新证明 `ℤ[ω]` 的单位/范数理论。

## 三、尖锐性

本界在整区间上是**尖锐**的，不只是量级记录：

* 取 `A = {1, …, M}`、`P(X) = X²`，则 `|A| = M`，本界给 `E_3 ≪ M · M³ = M⁴`；
* 数值上 `E_3(X², [1,M]) / M⁴` 在 `M = 11, …, 24` 上稳定在 `0.843 – 0.874`
  （`M = 24`：`E_3 = 279768`，`M⁴ = 331776`），即 `E_3 = Θ(M⁴)`。

故 `M^1` 这个指数**不能**再降，`(3M + 1)` 这个因子也**不能**去掉（只能换常数）。

## 四、门禁与公理审计

* `#print axioms` 对 `quadTripleCollisions_le`、`quadSlice_card_le`、`quadTripleCollisions_le_pow`
  均为 `[propext, Classical.choice, Quot.sound]`；
* 模块与示例均无 `sorry` / `admit` / `axiom` / `unsafe` / `native_decide`；
* 行尾全部为 LF；无 BOM。

## 五、生成模型与工具声明

```
生成模型: deepseek-flash
Harness: DeepSeek Harness
```

- 代码、证明与门禁执行由上述工具生成/驱动。
- **人工复核范围**（提交者执行）：核对主定理逐字类型；核对 `#print axioms` 三条公理白名单；
  核对 4 个新增文件的 LF/BOM/禁用 token；核对各门禁退出码。
- **证明正文的逐行数学复核留给代码评审**，本卡片不作「已逐行复核」的声明。

## 六、边界声明

- 本 Kit 是 **`E_3`（三阶能量）**的界，不是 `E_4`；它与 `E_4` 之间没有可用的 Hölder 桥
  （`E_3` 与 `E_4` 在加权指数上不对齐），因此它**不是**任何四次矩/八阶矩猜想的中间步骤。
- 只处理 `deg P = 2`。`deg P ≥ 3` 完全没有涉及。
- 结论是**上界**，不涉及任何下界或渐近主项。
- 不引用、也不转述任何文献结论；全部证明只用到 Mathlib 与本仓库既有 Tier-1 模块。
