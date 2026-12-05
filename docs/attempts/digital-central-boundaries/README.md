# 数字集中心哥德巴赫表示的两条边界

本包保存中心表示研究中可以独立复用的三条 Lean 定理。筛分模块给出小 gcd 补数稀少时的幂节省，以及从另一支估计回到字串计数的条件归约。预算模块给出旧逐位窗口预算的渐近反例。两份 Lean 源码沿用专题归档的命名空间和声明。

| 手头的输入 | 调用入口 | 得到的结论 |
|---|---|---|
| 有合法的逐行、逐候选模数，并关注小 gcd 补数不超过阈值的目标 | [`scarce_clean_power_saving`](SievedComplements.lean#L430) | 数字盒中此类目标至多 `C · card(S)^(15/16)`。 |
| 已证明某种合法模数选择下，小 gcd 补数多于阈值的目标也有幂节省 | [`unpaired_words_of_survivors`](SievedComplements.lean#L469) | 两支合并，得到 `lacksComplement` 的全部数字字串计数。 |
| 尝试靠随字长选择分界深度，给旧窗口预算取得统一幂节省 | [`no_power_window_split`](SplitBudgetObstruction.lean#L1760) | 四进制全数字表上，每个深度的旧预算最终都超过任何固定幂节省上界。 |

## 筛后的中心补数

`trueCandidates n` 包含满足 `p ≤ n`、`p.Prime`、`p ≤ n-p` 和 `dist(p,n-p)^3 ≤ n^2` 的素数 `p`。`lacksComplement n` 同时要求 `n` 为偶数、`n < card(trueCandidates n)^2`，以及每个候选的补数 `n-p` 都非素数。它只描述候选充足的无配对目标。

固定进制 `b ≥ 2` 和实数 `B > 0`。设 `D ⊆ {0,…,b-1}`、`card(D) ≥ 2`，字长为 `k`。写 `u = ⌊k/16⌋`，`H = b^(4u)`，令 `L` 为低 `4u` 位的数字盒、`S` 为全长数字盒，允许前导零。模数映射 `m a p` 可以依高位字 `a = ⌊n/H⌋` 和候选 `p` 改变，在同一行内对给定候选固定。要求所有 `m a p ≠ 0`，并且 `m a p ≤ card(L)^B`。对每个 `n` 数满足 `gcd(n-p, m a p) < b^(2u)` 的候选。

- **小 gcd 候选至多 `H`。** `scarce_clean_power_saving` 同时对所有 `k,D,m` 给出 `C · card(S)^(15/16)`，常数只依赖 `b,B`。起点足够大的行能为所有被计入目标选出同一批超过 `3H` 个候选。双计数将问题转化为逐候选控制大 gcd 的低位字。固定行内较高的 `2u` 位后，对模数的每个大因子，最低 `2u` 位对指定余类至多命中一次。除数界把每行的计数控制在 `O(card(L)^(3/4))`。乘上高位字数后得到 `O(card(D)^(15u + k % 16))`，起始行和余下位数计入统一常数。
- **小 gcd 候选多于 `H`。** `unpaired_words_of_survivors` 把这支的界保留为显式前提 `hsurv`。固定同一个 `B`，每个进制需有统一的 `0 < η < 1` 和 `K > 0`，使每个合法 `k,D` 能选出一组合法 `m`，把这支压到 `K · (1 + card(S))^(1-η)`。调用后得到 `wordSaving lacksComplement`，指数节省可取 `min(η,1/16)`，常数可取 `C + K`。整个归约需要另行提供 `hsurv`。

[示例 `ternary_scarce_clean`](Examples.lean) 取三进制数字表 `{0,2}`、`B=1` 和恒为 `1` 的模数，并在 Lean 中证明低位盒含零，从而验证模数的规模条件。

## 旧窗口预算的分界反例

令 `b=4`、`D={0,1,2,3}`、字长 `16u`，低、高位长度分别为 `10u,6u`，预算参数 `m=u`。令 `Y = card(S) = 4^(16u)`，`Budget(u,j)` 为源码中的 `digitWindowBudget 4 (10*u) (6*u) j u (by decide) (Finset.range 4)`。证明先建立存在统一常数 `C > 0`，使充分大的 `u` 和每个自然数 `j` 满足

```text
Y ≤ C · Budget(u,j) · (log Y)^2.
```

这个下界来自素数窗中足够多的可计费行。模一的素数短窗平均界排除了大部分网格异常，窗内的双素数配对给剩余网格贡献。随后吸收已知有幂节省的部分目标项。由对数增长慢于任意正幂，公开定理得到

```text
对于每个固定 ε > 0、A > 0，存在 u₀，使 u ≥ u₀ 时对每个 j，
    A · Y^(1-ε) < Budget(u,j).
```

[示例 `adaptive_split_obstruction`](Examples.lean) 取 `ε=1/100`、`A=7`，允许 `j` 为 `u` 的任意函数。反例适用于这一定义的旧预算、四进制的全数字表及长度子序列 `16u`，足以排除要求覆盖这些输入的统一幂节省。它只下界预算的过计数，对真实无表示目标的数目没有下界结论。

## 来源与依赖

两份源码抽自原题 `L-goldbach-digital-central-representations` 的历史研究稿 `d572a0651c84`，当时的文件是 `lean/Conjectures/Goldbach/DigitalCentralRepresentations.lean`。原稿的 `scarce_clean_power_saving`、`unpaired_words_of_survivors`、`no_power_window_split` 分别在第 8359、8586、7451 行。这里收录的是该专题的两份 Lean 归档及新写的调用例。所用除数界、位值恢复和素数短窗平均界来自上游，采用原声明和命名。

| 依赖 | 本包用到的内容 |
|---|---|
| [`Conjectures.Goldbach.QuarticSquareSlice`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/58d2255e0715e949bd4a13926ec3f7542e18c8de/lean/Conjectures/Goldbach/QuarticSquareSlice.lean#L50) | `QuarticSquareSlice_aux.divisor_bound`。对每个实数 `ε>0` 有统一的 `τ(r) ≤ Cε r^ε`。 |
| [`Conjectures.Cuts.Task4d7b04832d9857dba5e25f27`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/58d2255e0715e949bd4a13926ec3f7542e18c8de/lean/Conjectures/Cuts/Task4d7b04832d9857dba5e25f27.lean) | 从有界位值和恢复每一位，用于由整数盒计数得到字串计数。 |
| [`Conjectures.Goldbach.ShortProgressionsMeanTheta`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/58d2255e0715e949bd4a13926ec3f7542e18c8de/lean/Conjectures/Goldbach/ShortProgressionsMeanTheta.lean#L23029) | `ShortAPPrincipalWindow.principal_window` 及其窗口和积分接口。模数取 1，充分大的 `x` 上对所有 `x^(3/5) ≤ h ≤ x` 控制 `[x,2x]` 的平均绝对误差。 |
| [`Conjectures.Goldbach.FrontierSkirtPolylogModuli`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/58d2255e0715e949bd4a13926ec3f7542e18c8de/lean/Conjectures/Goldbach/FrontierSkirtPolylogModuli.lean) | 上一模块的传递依赖。 |

目标是复用专题结论。模块均使用 Mathlib，外加表中的 Goldbach 社区模块。依赖从公开上游取用，压缩包只含本包源码、调用例、复验程序和文档。独立重编锁文件见 [`dependencies.json`](dependencies.json)。三条定理均无 GRH 前提，`hsurv` 是第二条定理的数学输入。

## 复验

需要 Git、Python 3.9 或更新版本和 Lean 4.36.0。可以复用已有的 Goldbach `lean/` 目录，其中的锁文件、四份输入源码与 Mathlib 版本需通过脚本校验。从零准备依赖时可运行下列命令。将 `<package-dir>` 换成解压后的本包路径。

```sh
git clone https://github.com/CGandGameEngineLearner/goldbach-proofs.git
git -C goldbach-proofs checkout 58d2255e0715e949bd4a13926ec3f7542e18c8de
cd goldbach-proofs/lean
lake exe cache get
cd ../..
python <package-dir>/verify.py --project goldbach-proofs/lean
```

若 Lake 不在搜索路径上，可传 `--lake <lake executable>`。验证程序比对 Lean 编译器提交、Mathlib 提交、锁文件和社区源码。默认从源码重建四份社区依赖、两个专题模块和示例，然后在独立 Lean 进程审计三条定理、两条例子的传递公理。已有对应的 Goldbach 模块构建时，可加 `--use-built-dependencies` 复用四份社区模块，再重编并审计包内源码。运行需要包目录可写，临时构建目录在结束时自动清理。

本地重编的结果见 [复验记录](VERIFICATION.md)。
