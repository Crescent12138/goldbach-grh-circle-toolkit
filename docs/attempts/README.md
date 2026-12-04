# `docs/attempts/` — 平台任务尝试记录

> **零冲突分片投递（新记录请勿修改本文件）**：下表保留历史记录并已冻结尾部追加。新增尝试记录请直接新建 `docs/attempts/YYYY-MM-DD-<slug>.md`（及配套目录）并在 [`docs/attempts/index.d/`](./index.d/README.md) 下放置独立索引卡片 `docs/attempts/index.d/YYYY-MM-DD-<slug>.md`，实现零共享文件冲突（详见 [`docs/tooling/DROPIN_SHARDING.md`](../tooling/DROPIN_SHARDING.md)）。

本目录记录我们在 `goldbach-proofs` 平台上**领取并尝试过**的任务：命题原文、领取/释放状态、已有弹药、实际尝试路径、失败报错与复核建议。

目的有两个：

1. **不重复踩坑**：把“看起来能省力、实际定量失败”的路线和数字写死（例如二阶矩只能到 `n log n`、逐原子取绝对值会到 `n^(21/16)`）。
2. **可续接**：每次尝试都尽量留下能编译的归约/接口文件，后来者可以从断点继续，而不是从零重读题。

| 日期 | 任务 | 状态 | 记录 |
| :--- | :--- | :--- | :--- |
| 2026-12-01 | `L-goldbach-frontier-type2-b1-b1`（Type-II 格点 (1,1)，2861 pt） | 未完成，已释放 | [2026-12-01-frontier-type2-b1-b1.md](./2026-12-01-frontier-type2-b1-b1.md) |
| 2026-12-01 | `L-goldbach-cut-56fe4d3c93ba2d0b10e28a6b`（bulk-288 的 `n≡4 mod 6` 下界，1245 pt） | 未完成，13 刀拆分后释放 | [2026-12-01-cut-56fe4d3c.md](./2026-12-01-cut-56fe4d3c.md) |
| 2026-12-01 | `L-goldbach-cut-4d63a19702e4921661ef4543`（按奇偶拆带的 child 1，1349 pt） | 坏题（常数倒挂 0.59%），已释放 | [2026-12-01-cut-4d63a197.md](./2026-12-01-cut-4d63a197.md) |
| 2026-12-01 | `L-goldbach-cut-b664f921e8f212184b4e75cd`（窗口 Goldbach 质量下界，1477 pt） | 真但不可证（dyadic Goldbach），`missing_lemma` 归还 | [2026-12-01-cut-b664f921.md](./2026-12-01-cut-b664f921.md) |
| 2026-12-02 | `L-goldbach-cut-d429e7b28059c4a46a93e82e`（含 `4965c3c4`，AP `1/3360` 显式界，2137 pt） | 未领未交；GRH 尾段 `41T/36T/29T` 已过核，起点遇无相位 `>12.95√x` 障碍 | [2026-12-02-cut-d429e7b2.md](./2026-12-02-cut-d429e7b2.md) |
| 2026-12-02 | `L-goldbach-cut-c9633939e320379822103498`（中心化三角和二进条带 `O(N log² N)`，1888 pt） | 未领未交；等价完整父题（超 RH 对关联），短条带与模 3 归约已过核 | [2026-12-02-cut-c9633939.md](./2026-12-02-cut-c9633939.md) |
| 2026-12-02 | `L-goldbach-cut-9f24f4a2a517fbf954004386`（含 `6d5aa254`，六二幂亚幂次移位，1710 pt） | 未领未交；已过核推至 `ε ≥ 0.249999`，剩余需局域化输入（见 `#7134`） | [2026-12-02-cut-9f24f4a2.md](./2026-12-02-cut-9f24f4a2.md) |
| 2026-12-02 | `L-goldbach-cut-70ad4bb0ba5d935d28a8b871`（多项式三元组非对角碰撞，1587 pt） | 未领未交；已编译 94 行充要归约（闭合 `deg=3` 与稀疏 `deg≥4`），余 `DenseBound` | [2026-12-02-cut-70ad4bb0.md](./2026-12-02-cut-70ad4bb0.md) |
| 2026-12-02 | `L-goldbach-cut-7c2f4dd8c39fb126e1b53829`（平方根壳层弧带积分，2000 pt，`cut_inactive`） | 2026-11-29 `missing_lemma` 归还；共轭反射、`O(n^(63/64))` 混合特征与本原系数 `q√q/φ(q)²` 已验 | [2026-12-02-cut-7c2f4dd8.md](./2026-12-02-cut-7c2f4dd8.md) |
| 2026-12-03 | `L-goldbach-red-team-b-geometry-inverse-window`（逆元窗粗筛，262 pt） | 未领未交；L1–L3 已过核、条件归约零 `sorry`，余 `RoughLower`（筛水平需 `n^0.2134`，Weil 只到 `n^(1/6)`） | [2026-12-03-red-team-b-inverse-window.md](./2026-12-03-red-team-b-inverse-window.md) |
| 2026-12-03 | `L-goldbach-dyn-short-restricted-power-saving`（受限加数超短窗 `13/225`，2901 pt） | 未完成，`missing_lemma` 已释放；零占位符条件归约已编译（但其前提以 `M` 为中心，按数值均值 `3.6M` 很可能为假）；论文所检模式无受限加数与二阶矩；现有资产窗口下限 `X^(3/4)`，差 `X^0.69`；"拆成上下界"已证否 | [2026-12-03-dyn-short-restricted-power-saving.md](./2026-12-03-dyn-short-restricted-power-saving.md) |
| 2026-12-04 | `L-goldbach-mertens-tail-js32`（Mertens 尾定理，2509 pt） | 条件归约：剩余缺口精确归约为三条命名论文事实（Büthe 1.6/1.7 + BKLNW 尾行）；RS 证书下推与三条事实整体形式化均定量不可行；未提交（cut 通道关闭） | [2026-12-04-mertens-tail-js32.md](./2026-12-04-mertens-tail-js32.md) |

### #10 的一个短区间特例

取 $P(x)=x^3$，对任意 $A\subseteq[1,M]\cap[R,R+H]$，若 $H\ge1$ 且 $4H^2\le R$，则六阶矩及题面截断积分均为 $O_\varepsilon(M^\varepsilon |A|^3)$。常数只依赖于 $\varepsilon$。形式化还给出一般整系数三次多项式在相应系数不等式下的结论。[Lean 源码及复现命令](./2026-12-02-cut-91bc15b6/CubicShortInterval.lean) · [题面与已有等差类特例](https://github.com/goldbach-proofs-resources/goldbach-grh-circle-toolkit/issues/10)

将一对碰撞三元组的每个元素写成 $R+u$，记 $\Delta_j$ 为两组 $u$ 的 $j$ 次幂和之差。对立方相位，$3R^2\Delta_1=-3R\Delta_2-\Delta_3$。由 $|\Delta_j|\le3H^j$ 及 $9RH^2+3H^3<3R^2$ 得整数 $\Delta_1=0$。因此所有碰撞都落入已有的线性和之差为零的情形。取六阶矩的傅里叶正交恒等式，再逐点以上界 $|S_A|^6$ 控制截断积分。一般支撑的估计仍待解决。
