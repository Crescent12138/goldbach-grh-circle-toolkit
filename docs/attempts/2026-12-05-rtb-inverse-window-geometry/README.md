# 配套材料 — `L-goldbach-red-team-b-geometry-inverse-window` 尝试记录

| 文件 | 内容 |
| :--- | :--- |
| `selberg_numcheck.py` | `SelbergUpperParam` 可行性数值核实（纯 Python 标准库）：Gil-Pelaez 特征函数反演求极限分布 `F(β)`、有限 `p` 精确 DFS 的 k-质量分解、Chernoff/Esscher 超额表、level scan（`E(α)`）、六段 share 表。复跑：`python3 selberg_numcheck.py`（秒级，无网络/无外部依赖）。 |
| `SelbergUpperReduction.lean` | `SelbergUpperParam` 的精确归约（研究沙箱留档，**非** Tier-1 模块）：`epsGap = (GpInf−Gp(R))/Gp(R)`、尾部概率形态、Markov/指数矩证书 `tail_le_markov` / `tail_le_exp` / `epsGap_le_exp`。需在上游 `goldbach-proofs` 项目根编译（`import Mathlib` + `import ScratchRTBGpExpand`）；留档时未作任何修改，全部 `exit 0`、零 `sorry`、公理仅 `[propext, Classical.choice, Quot.sound]`。 |

正文见同目录上一级的 [`2026-12-05-rtb-inverse-window-geometry.md`](../2026-12-05-rtb-inverse-window-geometry.md)。
