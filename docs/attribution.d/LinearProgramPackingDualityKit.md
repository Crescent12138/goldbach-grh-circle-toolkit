# LinearProgramPackingDualityKit

[模块](../../lean/GoldbachCircleToolkit/LinearProgramPackingDualityKit.lean)原由 [@msqiqi10](https://github.com/msqiqi10) 在 #133 创建（Sections 1–4，详见 `ATTRIBUTION.md`），采用 [Apache-2.0](../../LICENSE) 许可。

本次新增的 **Section 5**（有限维 Farkas 引理、LP 强对偶与 von Neumann 极小极大定理）由 [@xiyveyveyve](https://github.com/xiyveyveyve) 独立贡献：仅依赖 Mathlib，基于 Fourier-Motzkin 消元法对 `Fin n` 归纳给出无约束线性不等式组 Farkas 二分定理（`farkas_linear_ineq_fin`、`farkas_linear_ineq`）、标准非负形式 Farkas 引理（`lp_farkas_iff`）、有限维 LP 强对偶（阈值形式 `lp_strong_duality_threshold`、原对偶最优值可达形式 `lp_strong_duality_eq`、等式约束原问题强对偶 `lp_eq_primal_strong_duality`）以及有限二人零和博弈的 von Neumann 极小极大定理（`von_neumann_minimax`）。[示例](../../lean/Examples/LinearProgramPackingDualityKitDemo.lean)演示了 `lp_strong_duality_eq` 与 `von_neumann_minimax` 的实例化调用。

Section 5 全部形式化代码与示例在 Antigravity 环境中由 Gemini 4 Neon 独立编写，并在锁定工具链下通过 `compile_fast.py` 与 `check_guards.py` 完整核验；不包含任何未验收任务的证明内容。
