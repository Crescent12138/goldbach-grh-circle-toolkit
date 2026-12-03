# Attribution: `ContinuousParsevalTrigKit`

- **Module**: [`lean/GoldbachCircleToolkit/ContinuousParsevalTrigKit.lean`](../../lean/GoldbachCircleToolkit/ContinuousParsevalTrigKit.lean)
- **Demo**: [`lean/Examples/ContinuousParsevalTrigDemo.lean`](../../lean/Examples/ContinuousParsevalTrigDemo.lean)
- **Author / Contributor**: `@waw129420-tech`
- **License**: Apache-2.0
- **Upstream Provenance**: Distilled and generalized from the #1 recurring `37`-file continuous Parseval / exponential-sum orthogonality cluster in [`CGandGameEngineLearner/goldbach-proofs`](https://github.com/CGandGameEngineLearner/goldbach-proofs) (`Conjectures/**`, author `@CGandGameEngineLearner`, commit `f2566a035f7d8d52d5a12e28e66f966e8c425e52`, Apache-2.0; Issue #175 Candidate A). Rewritten in pure Mathlib (`v4.36.0`) with zero external axioms.
- **Relationship to Existing `GoldbachCircleToolkit` Modules**: Bridged to `GoldbachCircleToolkit.FareySobolevKit.phase` via `eChar_eq_phase` and recovers `FareySobolevKit.trigPoly_parseval` via `trigPoly_parseval_of_continuous`. Whereas `FareySobolevKit.trigPoly_parseval` treats `range N` on `[0, 1]`, `FejerSamplingKit.circlePoly_parseval` uses `AddCircle 1`, `FiberGaussCircleKit` treats discrete `ZMod q` character Plancherel, and `PlancherelMellinPrimeKit` treats `L¹ ∩ L²(ℝ)`, this kit provides continuous Plancherel/Parseval on arbitrary shifted unit intervals `[a, a + 1]` for arbitrary `Finset ℤ`, `Finset ℕ`, and injective `Finset ι` frequency sets, plus Fourier coefficient extraction and sub-interval `L²` upper bounds.
