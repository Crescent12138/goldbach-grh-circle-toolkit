# PolynomialSquareCongruenceKit

@Jaysama137 贡献了有限和同余定理及其调用示例。代码使用 GPT-6 和 Codex CLI 0.172.0 辅助编写，按 Apache-2.0 许可证发布。[模块](../../lean/GoldbachCircleToolkit/PolynomialSquareCongruenceKit.lean) · [示例](../../lean/Examples/PolynomialSquareCongruenceKitDemo.lean) · [许可证](../../LICENSE)

证明使用 Mathlib 的 `Polynomial.exists_mul_sq_add_linear_part_eq_eval_add`。在同一个模 $q$ 剩余类上逐项作一阶泰勒展开，余项都被 $q^2$ 整除。两族使用相同的有限指标集，求和后常数项抵消。导数与 $q$ 互素即可在模 $q^2$ 的同余式中消去导数。形式化仅依赖 Mathlib。[Mathlib 的多项式泰勒展开](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/Taylor.lean#L172-L179)
