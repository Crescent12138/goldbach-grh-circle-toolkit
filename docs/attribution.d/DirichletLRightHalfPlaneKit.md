# Attribution: `DirichletLRightHalfPlaneKit`

- **Module**: [`lean/GoldbachCircleToolkit/DirichletLRightHalfPlaneKit.lean`](../../lean/GoldbachCircleToolkit/DirichletLRightHalfPlaneKit.lean)
- **Demo**: [`lean/Examples/DirichletLRightHalfPlaneDemo.lean`](../../lean/Examples/DirichletLRightHalfPlaneDemo.lean)
- **Author / Contributor**: `@waw129420-tech`
- **License**: Apache-2.0
- **Upstream Provenance**: Inspired by and generalized from the recurring `32–33`-file Dirichlet L-function strip-bound and non-vanishing lower-bound cluster in [`CGandGameEngineLearner/goldbach-proofs`](https://github.com/CGandGameEngineLearner/goldbach-proofs) (`Conjectures/**`, author `@CGandGameEngineLearner`, commit `f2566a035f7d8d52d5a12e28e66f966e8c425e52`, Apache-2.0; Issue #175 Candidate E). Rewritten from scratch in pure Mathlib (`v4.36.0`) with zero external axioms (`[propext, Classical.choice, Quot.sound]`).
- **与仓内已有模块的边界**：聚焦 `DirichletCharacter.LFunction` 在 `Re(s) > 1` 的显式上/下/导数界与 `Re(s) = 1` 附近紧致性非零下界，与主干 `FiberGaussCircleKit.dirichletChar_plancherel` / `dirichletChar_dual_plancherel`（特征正交/Plancherel）及 `DirichletMomentParityReductionKit` 互不重叠。
