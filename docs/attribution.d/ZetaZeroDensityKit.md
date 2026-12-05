# Attribution Shard: `ZetaZeroDensityKit`

- **所属系列**：Part 1/3（Zeta 零点密度与 Hadamard 基础）
- **组件路径**：[`lean/GoldbachCircleToolkit/ZetaZeroDensityKit.lean`](../../lean/GoldbachCircleToolkit/ZetaZeroDensityKit.lean)、[`docs/catalog.d/ZetaZeroDensityKit.json`](../catalog.d/ZetaZeroDensityKit.json)、[`lean/Examples/ZetaHadamardFoundationDemo.lean`](../../lean/Examples/ZetaHadamardFoundationDemo.lean)
- **作者与许可**：`@waw129420-tech` 原创 Lean 4 形式化实现（基于 `Mathlib` 与 Lean `v4.36.0`），Apache-2.0 许可。
- **内容与条件边界**：建立 `Re(s)=2` 处 `‖ζ(s)‖ ≥ 1/4` 下界、Jensen 圆盘几何、一阶 Euler–Maclaurin 公式、整函数 `riemannXi s = s(s-1)Λ(s) = 2ξ(s)`（为标准 `ξ(s)` 的 2 倍规范化）以及临界线零点有限集的无条件局部 `O(log T)`（`criticalLineZeros_card_le_log`）与全局 `O(T log T)`（`criticalLineZeros_global_card_le`）计数界。
- **数学文献参考**：E. C. Titchmarsh, *The Theory of the Riemann Zeta-Function* (2nd ed., Oxford, 1986), Ch. 2 & Ch. 9; H. Davenport, *Multiplicative Number Theory* (3rd ed., Springer, 2000), Ch. 15.
