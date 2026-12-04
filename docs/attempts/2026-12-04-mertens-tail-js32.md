# `L-goldbach-mertens-tail-js32` — 条件归约到三条命名论文事实 + RS 证书扩展的定量不可行性

> 平台：`www.goldbach.tech`。分支 `goldbach/L-goldbach-mertens-tail-js32/9d166a65`（未推送、未提交证明）。
> 声明：本次尝试为 **deepseek-flash** 在 **DeepSeek Harness** 环境下完成（2026-12-04）。
> **本文不含任何未验收任务的证明正文**，只有接口陈述、数值与负结果；条件归约按研究台规则不作为原题提交。
> 配套脚本与本接口定义见同目录 `2026-12-04-mertens-tail-js32/`。

## 0. 结论

1. 冻结命题（`x > 10^12` 的 Mertens 尾双侧界，Johnston–Starichkova Lemma 3.2）的**全部剩余缺口**可以精确归约为**三条命名论文事实**：
   Büthe 2018 Theorem 2 的 (1.6)、(1.7)（限制到 `[10^12, 10^19]`），以及 BKLNW 2021 的
   `8.6315e-7` 尾行（`t ≥ 10^19`）。条件定理形态：`h16 → h17 → h4 → Frozen`。
2. 条件归约本地编译通过、无 `sorry/admit`、公理只有 `propext, Classical.choice, Quot.sound`、
   平台静态守卫 PASS；**不依赖任何已验覆盖模块**（原方案的 `Task19b04fac` / `Task7beeddf` / `Task647` 全部去掉），
   社区 import 闭包 = 8（Mathlib 不计入 16 上限）。
3. 两条结构性简化：① BKLNW 的 `6.9322e-5/log²x` 行**不需要**；② 端点绝对值控制改由 Büthe 单侧界完成，
   这是下界在 `x = 10^12` 附近几乎无余量的直接来源，也是能去掉覆盖模块的原因。
4. 负结果：把 `Task7beeddf` 的零点盒证书往下推到 `10^12` 在平台限额下**定量不可行**（需要约
   90–100 倍的零点、`13–15 MB` 数据、`1,100–1,300` 分钟内核证书）。纯 RH + Schoenfeld、现有 Axler 行同样不够。
5. 平台得分仍差三条论文事实本身（显式计算机辅助结果，Mathlib 无形式化）。当前研究台 cut 通道为
   **关闭（surplus）** 状态，本文不包含任何 cut 提交。

## 1. 接口定义（三条前提的精确陈述）

记 `θ(t) = Σ_{p ≤ t} log p`（`p` 取素数），`Frozen` 为冻结式（下式中的严格素数和
`Σ_{p<x} 1/p`，`x > 10^12` 双侧界，常数 `2.964e-6` / `6.836e-6`，`M0` 为 Meissel–Mertens 常数）。

| 编号 | 陈述 | 区间 | 出处 |
| --- | --- | --- | --- |
| `h16` | `t - θ(t) ≤ 1.95 √t` | `10^12 ≤ t ≤ 10^19` | Büthe 2018, Thm 2, (1.6) |
| `h17` | `0.05 √t < t - θ(t)` | `10^12 ≤ t ≤ 10^19` | Büthe 2018, Thm 2, (1.7) |
| `h4` | `|θ(t) - t| ≤ 8.6315e-7 · t / log t` | `t ≥ 10^19` | BKLNW 2021, Table 15 尾行（accompanying tables） |

条件归约（本地已编译）：

```
h16 → h17 → h4 → Frozen
```

分区使用方式：

- `x ≤ 10^19`：端点用 `h16`（上界）/ `h17`（下界）控制符号；区间 `[x, 10^19]` 的 Abel 积分估计用
  `h16`/`h17`，再与 `x = 10^19` 处衔接。
- `x > 10^19`：只用 `h4`；端点项 `≤ 8.6315e-7 / log²x`，尾积分由原函数 `-1/log` 控制，得
  `|E₂p x| ≤ 8.6315e-7 (1/log x + 2/log²x)`。

精确的 Lean 陈述形态见同目录 `interface.lean`（仅 `def`，无证明、无 `sorry`）。

## 2. 数值余量表（条件归约内部，全部通过）

预算：下界 `2964e-9 / log x`，上界 `6836e-9 / log x`；`ctail = 8.6315e-7 (1/log(10^19) + 1/log²(10^19))`。
脚本：同目录 `audit-R7-numeric.py`（严格有理区间，0 失败项）。

| 项目 | 数值 | 预算/对照 | 余量 |
| --- | --- | --- | --- |
| `ctail ≤ 2.02e-8` | 2.018481e-8（用 `log(10^19) > 43.74`） | 2.02e-8 | 0.075% |
| log 链 `19 · log 10 < 43.75` | 19 × 2.302585094 = 43.749117 | 43.75 | 0.002% |
| Mathlib `log 10` 字面量界 | 2.3025850934 < 2.302585094 | — | 绝对 6e-10（最紧常数步） |
| 下界直接不等式 @ `x=10^12` | 9.075e-8 | 1.0727e-7 | 15.4% |
| 上界直接不等式 @ `x=10^12` | 2.319e-7 | 2.474e-7 | **6.27%**（最紧 x-依赖） |
| tail @ `x=10^19` 下界 | C = 2.0631e-8 | 6.775e-8 | 用量 30.5% |
| tail @ `x=10^19` 上界 | C = 2.0631e-8 | 1.5625e-7 | 用量 13.2% |

说明：这些是**条件归约内部**的形式化常数余量，不是三条论文事实本身的证明余量（后者由论文给出）。

## 3. 负结果 A：RS 零点盒证书扩展到 `10^12` 定量不可行

对 `Task7beeddf` 的 hgrid 引擎解码内嵌的 **10,142 个零点**（高度 14.14–9,998.85，`δ ≤ 9.7e-3`），
按同一公式复算（`L = log x`）：

| `L` | `x` | `reqUpper(L)` | 现有零点最优前缀增益 | 缺口 |
| --- | --- | --- | --- | --- |
| 29.9336 | `10^13` | 8.4097 | 8.4161 | −0.006（刚好打平） |
| 29.5 | `10^12.81` | 11.85 | 8.37 | 3.48 |
| 27.63 | `10^12` | 20.4842 | 8.4573 | 12.03 |

- 每个零点每项最大贡献 `4|a|`；现有 10,142 个零点在**全部相位对齐**时的绝对上限为 `17.2316 < 20.4842`，
  即相位全部有利也不够。
- 平滑参数 `λ ∈ [10^3, 8·10^6]` 细扫：最小需求 `18.8274`（`λ ≈ 2.7·10^5`），仍高于全同相位上限 ⇒ 任意 `λ` 不可行。
- 按密度 `N(T) ≈ (T/2π) log(T/2π)` 反推：需要 `T ≈ 5.5·10^5`、`N ≈ 0.9–1.03·10^6` 个零点
  （现有数量的约 90–100 倍）。按 ≈116 bit/零点**位压缩下界**约 12.6 MB（超 2 MiB 约 6–7 倍）；
  但按本仓库 `Task7beeddf` 实际十进制大 `Nat` 编码（实测 126.5 B/零点，是位宽的 8.7 倍）约 **110 MB**
  （超 55 倍）——L4 的 "13–15 MB" 是乐观口径，修正后不可行性更强。
  内核证书开销按现有 10,142 零点 ≈749 s 外推约 **1,100–1,300 分钟**（超出 20 分钟内核复核上限约 40 倍）。
  ⇒ 该路线在平台资源模型下结构封死，不要继续下推。

与讨论区本地推进（上界 `2.2·10^13`、下界 `9.58·10^13`、低端 `1.000019·10^12`）一致：这些结果停在
证书体量允许的边界内，不是方法缺陷。

## 4bis. 负结果 C：三条论文事实整体形式化不可行（L5 侦察）

- **Büthe 2018 Thm 2** 的数值输入是虚部到 `1e11` 的零点表（L1 §4.1 转述，未回原文复核）：
  `N ≈ 3.58·10^11` 个零点，位压缩 4.95 TB、按本仓库编码 41 TB，按现有引擎内核速率外推约 **838 年**。
- **BKLNW 2021 尾行**所需零点高度未核实；若同为 `1e11` 量级则与 Büthe 同阶，低一个数量级仍 >30 GB。
- 平台 `grh_show_term` 已把 RH 作为**免费可信输入**（`ResearchSupport/GRHSource/Main.lean` 的
  `riemannHypothesis`），因此"无条件形式化 Büthe"即使可行也不比现有 RH 路线更强——Büthe 的价值正是绕开 RH。
- 窄区间混合（只假设 Büthe (1.6)(1.7) 在 `[1e12,1e15]`、复用已验证覆盖模块）经数值判定**不成立**：
  上界方向最好组合用掉 81% 预算、下界方向 **129% 必败**；且 `h4` 的 `[1e19,∞)` 尾部无论如何都需要。
- 结论：想拿平台分，只剩"等平台重开 cut 通道"（不可控）或寻找量级更低的证书方案；形式化三条事实不要启动。

## 4. 负结果 B：更弱的现成上界不够

- 纯 RH + Schoenfeld `|ψ(t)-t| ≤ √t (log t)²/(8π)` 代入 Abel 尾积分，在 `x = 10^12` 约为
  `(3 log x + 6)/(8π√x)`，比下界预算弱 **33×**、比上界预算弱 **14×**（要到 `10^15` 附近才勉强够）。
- 已验 Axler 2018 Prop. 7 行（`x ≥ 46,909,074`）在 `x = 10^12` 给 `2.37e-6`，比冻结预算 `1.07e-7`
  弱约 **22×**，要到 `x ≈ 10^34` 才够。
- 结论：现成模块无法替代三条论文事实；形式化它们（或等待可信模块）是唯一得分路径。

## 5. 复现脚本

同目录 `2026-12-04-mertens-tail-js32/`：

| 文件 | 作用 |
| --- | --- |
| `interface.lean` | 三条前提与 `Frozen` 的精确 `def`（无证明、无 `sorry`） |
| `audit-R7-numeric.py` | 条件归约全部数值不等式的严格有理区间审计（0 失败） |
| `rs_route_feasibility.py` | 零点解码 + hgrid 复算 + 高度/体量反推 |
| `rs_lambda_sweep.py` | 平滑参数细扫（最小需求 vs 全同相位上限） |
| `rs_route_feasibility.json` | 上述复算的机器可读输出 |
| `numeric_probe.py` | 早期 `R(x) = Σ1/p − loglog x − M0` 数值探测 |
| `L5-hybrid-check.py` / `.json` | 窄区间混合方案的数值判定与预算核算（上界 81% / 下界 129%） |

外部 checkout 依赖：`rs_route_feasibility.py` 与 `rs_lambda_sweep.py` 需要 `--repo <goldbach-proofs 根目录>`（缺参数或源文件缺失时打印 `ERROR` 并以非 0 退出）；JSON 与审计输出都写到脚本同目录。

## 6. 状态与声明

- 条件归约未作为原题提交、未领取新租约；本记录作为文档随 PR #250 公开（不含证明正文）。
- 当前平台 cut 通道为关闭（surplus）状态；讨论区帖中的 cut 拆分建议仅为留档，不是提交。
- PNT+ 现状（2026-11-26 HEAD `471f10c8`）：`BKLNW.lean` 单文件只剩 `thm_1b_table`（Table 15 行界，
  含 `8.6315e-7` 行）；但同目录 `BKLNW_app.lean` 另有 6 处附录 `sorry`（其中 `theorem_2` 被
  `Pre_inputs.default` 使用，属载重）；`Buthe.lean` 的 Theorem 2 (a)–(f) 全为 `by sorry`。
  上游对应 issue #1761 / PR #1768（未合并）。详见 Discussion #7156 第三帖与补充评论。
- 本文与配套文件不含任何未验收任务的证明正文；只有接口陈述、数值与负结果。

## 7. 依赖路径实测（上游 coverage table 补注，2026-12-04）

> 背景：Discussion #7156 的 review 指出，12-03 帖中的“已验覆盖”表（区间 × 下界/上界模块）未体现
> 证明路径是否经过 `Main`（`ResearchSupport/GRHSource`，RH 开发）。本节按该建议补一列 `path`，
> 并给出实测口径；不改变任何形式状态，也不改变本记录第 0–6 节的结论。

实测方法：在本仓库 `lean/**.lean` 上解析 import 图，`Main` 解析为
`Migrated/lsernau/grh-lean/grh_show_term/src/Main.lean`，计算各模块到 `Main` 的最短传递链。

| 区间 | 下界 | 上界 | path |
| --- | --- | --- | --- |
| `2 ≤ x ≤ exp 10` | `MertensSmallRangeCert` | `MertensSmallRangeCert` | bare |
| `exp 10 < x ≤ 10^12` | `MertensMidRangeLower` / `Bjv16` / `Task3e06bb4c` | `MertensMidRangeUpper` / `Bjv16` / `Task3e06bb4c` | Main |
| `10^12 < x ≤ 10^13` | 缺 | 缺 | — |
| `10^13 < x ≤ 10^14` | 缺 | `Task7beeddf` | Main |
| `[10^14, 10^15]` | `Task647b6b0f` | `Task8c9bd3bf` / `Task7beeddf` | Main |
| `x > 10^15` | `Task19b04fac` | `Task19b04fac` | Main |

逐项证据：

- `Task19b04fac…` 第 1 行 `import Main`，根定理直接应用 `riemannHypothesis`；
  本地 `#print axioms Conjectures.Cuts.Task19b04fac…` = `[propext, Classical.choice, Quot.sound]`。
- `MertensMidRangeUpper` / `MertensMidRangeLower` / `MertensMidRangeBjv16` 均 `import Main`，
  并在证明中使用 `riemannHypothesis`。
- `Task7beeddf`、`Task647b6b0f`、`Task8c9bd3bf` 均直接 `import Main`。
- `Task3e06bb4c` 为传递依赖：其 import 的 `Taskab70c3fc` 有 `import Main` 且使用 `riemannHypothesis`。
- `RhSchoenfeldPsi` 本身为 bare（只 import Mathlib），把非零性假设作为显式参数接收，RH 实体只经
  `Main` 进入；`MertensSmallRangeCert` 的闭包只含自身，为 bare。

边界：本表描述的是 12-03 帖的**上游已验资产清单**。本轮 12-04 条件归约已去掉
`Task19b04fac` / `Task7beeddf` / `Task647`；其本地构建 trace 的 imports 只有 `Mathlib`、
`Conjectures.Goldbach.MertensAbelBridge`、`Conjectures.Cuts.Task6a8e3533`，闭包不含 `Main`；
公开的 `interface.lean` 只 import Mathlib。故本轮条件归约的路径为 bare，不继承上述 RH 基线。
平台逻辑内 `Main` 的定理仍只依赖标准三公理，因此该补注只影响表格可读性，不影响任何已验证
或未验证状态。
