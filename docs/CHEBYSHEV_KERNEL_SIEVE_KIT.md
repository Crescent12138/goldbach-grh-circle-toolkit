# ChebyshevKernelSieveKit：面向内核验证的 Chebyshev $\psi/\theta$ 筛法、64 位对数网格与 256-bit Moment-SWAR 底座

> **模块路径**：[`lean/GoldbachCircleToolkit/ChebyshevKernelSieveKit.lean`](../lean/GoldbachCircleToolkit/ChebyshevKernelSieveKit.lean)  
> **依赖**：纯 `import Mathlib`（0 社区依赖，0 `sorry`，严格标准公理集 `[propext, Classical.choice, Quot.sound]`，直接通过 `to_delivery_fragment.py` 与上游 `local_check_proof`）。  
> **贡献者**：`@xiyveyveyve`（Apache-2.0 许可，独立从零编写，面向 Lean 4.36.0）。

---

## 1. 解决的核心痛点（对照 `docs/MIDSEG_EXTENSION_NOTES.md`）

[`docs/MIDSEG_EXTENSION_NOTES.md`](./MIDSEG_EXTENSION_NOTES.md) 系统总结了把显式 Chebyshev 走步证书（如 $|\psi(x)-x| \le c\sqrt{x}$）从 $2.5\times 10^{10}$ 推进到 $10^{12}$ 乃至更大区间的 4 类结构性瓶颈。`ChebyshevKernelSieveKit` 将一套**通用的、与具体题目和常数解耦的纯 Mathlib 内核算术基础设施**沉淀为可复用定理库，逐项化解这些瓶颈：

| `MIDSEG_EXTENSION_NOTES.md` 瓶颈 | 原方案痛点 | `ChebyshevKernelSieveKit` 的纯 Mathlib 解法 | 核心公开定理 |
| :--- | :--- | :--- | :--- |
| **§2 对数网格误差膨胀** | $b=34$ ($10^{12}$) 时旧 `rawBounds` 宽度膨胀到 $1.95\times 10^{22}$（约 $1.95\times 10^{-8}$），接近 $D/(40G)$ 极限 | 64 步 `log(128)-log(64)` 给出 $7\times 10^{-15}$ 精度的 `log 2` 夹逼，32 桶 128-bit 打包表最大桶宽 $3.75\times 10^{-13}$；**无需扩表**，对全部 64 位自然数 $2049 \le n < 2^{64}$ 统一证得 `rawBounds` 宽度 $\le 10^{18}$（即 $10^{-12}$，收紧 $> 19,000\times$）且 `tagOK n = true` | `logTwoBounds`、`logBucketBounds_sound`、`rawBounds_gap_le`、`tightOK_and_gap`、`qLogHi_sound`、`tagOK_sound` |
| **§4 BLOCKED-1 / 4 24-bit 计数溢出与大银行膨胀** | `PsiPacked` 24-bit 计数字段在 $\text{cap}\approx 1.26\times 10^7$ 以上顶穿；14.8 MB 素数银行导致树深膨胀 | **Base-$2^{64}$ 多项式算术**（每条 64-bit 通道可承接 $< 2^{64}$ 计数）、单次模 $(2^{64}-1)^2$ 的 $O(1)$ 精确 `(cnt, wt)` 提取、单次乘 `repOnes64` 并行前缀累加 + 离散 Abel 求和、`Piece.merge` 稀疏偏移合并，以及零损二分页树 `CTree` (`mkPageTree` / `seek`) | `polySum_mul`、`loSlice_polySum`、`hiSlice_polySum`、`polySum_cnt_wt_exact`、`digit64_mul_repOnes64`、`abel_sum_identity`、`Piece.eval_merge`、`seek_mkPageTree`、`digit64_seek_page512` |
| **§4 BLOCKED-1b 小纤维基数 `card ≤ 4` 失效** | 高 cap 下单标签桶纤维基数突破 `4` 导致旧引理失效 | 与纤维基数完全无关的通用标签下界桥 `fiberSum_lower_of_tag`（对任意 `Finset α`、任意 `scale > 0` 与任意误差偏移 `err` 成立） | `fiberSum_lower_of_tag`、`sum_vonMangoldt_not_rough_le` |
| **§4 BLOCKED-2 & §6 单核 120.5 h 筛法瓶颈** | Mod-6 轮筛位宽大（密度 1/3），逐块累加慢 | **Mod-30 轮筛**（仅保留 8/30 = 26.67% 互素槽位，`repK` 倍增掩码 + `groupAllows` 周期预合组）配合 **通用 SWAR 与 256-bit Moment-SWAR**（4,194,304-bit 单字并行追踪 16,384 个轮槽的 `(count, first-moment)` 一阶矩），再配参数化整数切线上界与无浮点二次守卫 | `testBit_repK`、`seed30_testBit`、`pat30Fast_testBit`、`groupAllows_testBit`、`isPrimeFast_of_prime`、`allPrimesCoveredRec_sound`、`swarStep_masked_inv`、`swarStep_fast_inv`、`momStep256_inv`、`momStripUpper256_sound`、`roomCheckExact_sound` |

---

## 2. 五大组件速查 / Component Overview

所有声明位于命名空间 `GoldbachCircleToolkit.ChebyshevKernelSieve` 下：

1. **Section 1 — 15 位精度 64-bit 对数网格（`LogGrid`）**
   - `logInc_bounds` / `logTwoBounds`：3 项 $\operatorname{arctanh}$ 级数 + 几何余项，64 步证得 `loTwo ≤ 10^30 * log 2 ≤ hiTwo`（相对/绝对宽 $7\times 10^{-15}$）。
   - `rawBounds_sound` / `rawBounds_gap_le` / `tightOK_and_gap`：对全部 $2049 \le n < 2^{64}$ 统一证得 `(rawBounds n).2 ≤ (rawBounds n).1 + 10^18`（$10^{-12}$ 宽度）与 `tagOK n = true`，同时提供任意尺度整数上界 `qLogHi_sound (scale n : ℕ)` 与区间结构递归检查器 `checkTagRange_sound`。
   - `log_le_tangent` / `log_ge_secant`：对数凹性切线上界与割线下界。

2. **Section 2 — 位倍增 `repK`、Mod-30 轮筛与结构递归素性覆盖**
   - `repK`、`testBit_repK`、`repK_lt`：以 $O(k)$ 次移位按位或构造 $2^k$ 份周期位图。
   - `val30_inj`、`val30_coprime_30`、`seed30_testBit`、`pat30Fast_testBit`、`groupAllows_testBit`：Mod-30 轮筛的完整按位等价定理，支持将小素数按周期 $M$ 预合组后以一次移位 `>>> (8 * (b mod M))` 复用于任意基块 $b$。
   - `isPrimeFast_of_prime`、`allPrimesCoveredRec_sound`：基于 `Nat.rec` 的无良基递归开销素性完备性与区间素数覆盖校验。

3. **Section 3 — 通用 SWAR 与 256-bit Moment-SWAR**
   - `swarInv_zero`、`fld_add_no_carry`、`swarStep_masked_inv`、`swarStep_fast_inv`：任意 $2^k$ 位宽的并行 SWAR 汉明权重不变式（前两步双掩码、$r \ge 2$ 单掩码高速步）。
   - `momInv256`、`momInv256_zero`、`momStep256_inv`：在 4,194,304-bit 字（16,384 个 256-bit 子块）上逐层折叠并精确保持 `count + 2^24 * first_moment`（通过参数化 `L = 4194304` 避免 `omega` 展开 $2^{4194304}$）。

4. **Section 4 — Base-$2^{64}$ 多项式算术、`mod (2^64-1)^2` 提取、Abel 求和、`Piece` 与 `CTree`**
   - `polySum_mul`、`loSlice_polySum`、`hiSlice_polySum`、`digit64_binPoly`：64-bit 通道多项式卷积与零溢出切片。
   - `polySum_cnt_wt_exact`：利用 $(2^{64})^k \equiv 1 + k M_{64} \pmod{M_{64}^2}$（$M_{64} = 2^{64}-1$），**单次大整数取模**以 $O(1)$ 同步读出总计数 `S.card` 与加权和 `S.sum f`。
   - `digit64_mul_repOnes64`、`abel_sum_identity`：单次乘全 1 多项式并做离散 Abel 分部求和。
   - `Piece.eval_merge`、`Piece.toPoly_shift`：稀疏偏移多项式片段的无填充合并。
   - `seek_mkPageTree`、`digit64_seek_page512`：任意位宽与深度的零损二分查找树（特化至 13 层 512-entry 页树覆盖 $2^{22}$ 个 64-bit 槽位）。

5. **Section 5 — 参数化精确整数守卫与 Rough / Fiber 桥接**
   - `roomCheckExact_sound (scale cNum cDen a u : ℕ)`：完全无浮点的整数二次判据，对任意有理阈值 $c_{\mathrm{num}}/c_{\mathrm{den}}$（如 $47/50 = 0.94$）推出 $u/\text{scale} \le a + (c_{\mathrm{num}}/c_{\mathrm{den}})\sqrt{a}$。
   - `momStripUpper256_sound` / `cellLogHi_sound`：参数化 `scale > 0` 的一阶矩切线条带上界与单格切线上界。
   - `sum_vonMangoldt_not_rough_le`：非 $R$-rough 整数的 $\Lambda(n)$ 精确素数幂总和上界。
   - `fiberSum_lower_of_tag`：无基数上限的标签到对数和下界桥。

---

## 3. Lean 4.36.0 内核性能实测与 GMP 原语优化（实战踩坑）

在 Lean 4.36.0 内核（`decide +kernel`）上实测百万比特级整数算子时发现两个关键工程规律：

1. **避免对数百万比特整数直接调用 `Nat.shiftLeft` / `Nat.shiftRight`**：在 Lean 4.36.0 内核中，这两个移位算子没有 GMP 原语，会退化为线性按位递归（例如 `repK 21 1 2` 耗时 `> 43s`、峰值内存 `> 2.3 GB`）；而使用基于 `Nat.mul x (Nat.pow 2 s)` / `Nat.div x (Nat.pow 2 s)` 的 GMP 友好算子（`repKMul`、`fldDiv`、`digit64Div`）时，可通过以下等价定理直接复用 `testBit_repK`、`repK_lt`、`fld_*` 与 `digit64_*` 全部证明：
   - `repKMul_eq_repK`
   - `fldDiv_eq_fld`
   - `digit64Div_eq_digit64`
2. **分块 `decide +kernel` 控制内存驻留**：单个 `decide +kernel` 循环中产生的 `4M`-bit 中间值会驻留至该定理结束；按约 `40` 块拆成独立子定理可将峰值内存从 `~9.2 GB` 降至 `~1.3 GB`（`Stage-2` 内存硬限为 `~6.5 GB` / `16 GB`）。

---

## 4. 快速调用示例与复验命令

完整可编译示例见 [`lean/Examples.lean`](../lean/Examples.lean) 中的 Examples 22a–22c（`chebyshevLogGrid64BitDemo`、`chebyshevPolyCntWtCTreeDemo`、`chebyshevRoomGuardAndWheelDemo`）。

```bash
# 1. 全仓 Lean 4.36.0 + Mathlib 编译与严格三公理审计
python verify.py --project /path/to/goldbach-proofs/lean

# 2. 导出无头交付片段并用上游 local_check_proof 静态守卫检查
python scripts/to_delivery_fragment.py --module ChebyshevKernelSieveKit --repo /path/to/goldbach-proofs

# 3. 校验工具目录与静态安全守卫
python scripts/check_tool_catalog.py
python .github/scripts/main_guard.py
```
