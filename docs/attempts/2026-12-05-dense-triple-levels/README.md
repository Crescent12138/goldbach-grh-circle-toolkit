# 三项多项式等和碰撞的剩余估计

任务 `L-goldbach-cut-6d144aee7efb40f09b48b213` 仍未解决。本页给出接手者要估计的量及其量词。附带的通用有限图引理可单独复核。

## 已到达的约化

固定整数多项式 $P$，$\deg P\ge4$，以及 $0<\varepsilon\le1$。任取 $M\ge2$、$A\subseteq\{1,\ldots,M\}$，记 $n=|A|$。$r(t)$ 数和值为 $t$ 的有序输入三元组。$N$ 数同和值、两边不互为排列的有序三元组对。$\nu(t)$ 是在 $t$ 的表示中能选出的两两不共用输入的最多组数。

局部 Lean 结论 `GoldbachPackedLevelCore.frozen_le_dense_levels` 给出正数 $C,K,G$ 和正整数 $J$，只依赖 $P,\varepsilon$。每个 $M,A$ 都可选取一个有限和值集合 $T$，满足

$$
N \le K M^\varepsilon n^3 + J\sum_{t\in T}r(t)^2.
$$

下列条件在**同一个** $T$ 上成立，允许 $T$ 为空。

| 审计项 | 条件 |
| --- | --- |
| 重数与不交性 | 对每个 $t\in T$，$M^{\varepsilon/2}<r(t)<CM^{\varepsilon/2}n$，且 $\nu(t)>M^{\varepsilon/2}$。 |
| 组内重数 | 对每对 $t,u\in T$，$r(u)\le M^{\varepsilon/4}r(t)$。 |
| 不同邻居数 | 每个 $t\in T$ 在 $T$ 内有超过 $nM^{\varepsilon/4}/G$ 个不同邻居。$u\ne t$ 与 $t$ 相邻，当且仅当存在 $x,y,a,b\in A$ 使 $t-P(x)=u-P(y)=P(a)+P(b)$。 |

**待证估计。** 对上述选出的 $T$，若能证明 $\sum_{t\in T}r(t)^2\ll_{P,\varepsilon}M^\varepsilon n^3$，代回即得原题。单个非零差值的解数界已经用在不同邻居数的推导中。同一和值可以有许多不同的差值，这一步仍缺总体控制。

## 复核边界

原题专用约化由本地审计从源码重建。上游 `goldbach-proofs` 固定于 `16713d0992b933bd991e3c1cf0383faaaa472b4a`，Lean 为 4.36.0。主定理的公理输出为 `propext`、`Classical.choice`、`Quot.sound`。上文按原题范围陈述；本地约化也覆盖 $\deg P\ge3$ 和任意 $\varepsilon>0$。

本 PR 可独立重放的部分是 [WeightedPeeling.lean](WeightedPeeling.lean)。它对任意对称、零对角、取自然数权的有限图和任意逐点删除成本成立。留下的每行权重严格超过其成本，丢失的有向总权重至多为被删点成本和的两倍。

在已构建的上游 `goldbach-proofs/lean` 目录中运行下列命令；`TOOLKIT` 为本仓库绝对路径。末行会打印 `WeightedPeeling.exists_peeling` 的公理依赖。

```sh
lake env lean "$TOOLKIT/docs/attempts/2026-12-05-dense-triple-levels/WeightedPeeling.lean"
```
