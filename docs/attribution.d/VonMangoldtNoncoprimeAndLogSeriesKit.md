# Attribution: `VonMangoldtNoncoprimeAndLogSeriesKit`

- **Module**: [`lean/GoldbachCircleToolkit/VonMangoldtNoncoprimeAndLogSeriesKit.lean`](../../lean/GoldbachCircleToolkit/VonMangoldtNoncoprimeAndLogSeriesKit.lean)
- **Demo**: [`lean/Examples/VonMangoldtNoncoprimeAndLogSeriesDemo.lean`](../../lean/Examples/VonMangoldtNoncoprimeAndLogSeriesDemo.lean)
- **Author / Contributor**: `@waw129420-tech`
- **License**: Apache-2.0
- **Upstream Provenance**: Distilled and generalized from the recurring `32`-file non-coprime von Mangoldt and hyperbolic logarithm-series lemma cluster in [`CGandGameEngineLearner/goldbach-proofs`](https://github.com/CGandGameEngineLearner/goldbach-proofs) (`Conjectures/**`, author `@CGandGameEngineLearner`, commit `f2566a035f7d8d52d5a12e28e66f966e8c425e52`, Apache-2.0; Issue #175 Candidate F). Rewritten in pure Mathlib (`v4.36.0`) with zero external axioms.
- **Relationship to Existing `GoldbachCircleToolkit` Modules & Mathlib**:
  - `vonMangoldt_noncoprime_sum_eq` gives the exact prime-factor identity `∑ = ∑_{p ∣ q} ⌊log_p N⌋ log p`, from which both the `(log₂ X) log q` bound and `vonMangoldt_noncoprime_sum_le_omega_mul_log` (equivalent on `Finset.Icc 1 N` to `CenteredBilinearReflectionKit.nonunit_mangoldt_sum_le` since `Λ 0 = 0`) follow directly; unlike `ChebyshevKernelSieveKit.sum_vonMangoldt_not_rough_le` (rough-number list sieves) and `DirichletMomentParityReductionKit.sum_even_vonMangoldt_le_log` (even integers only), this targets arbitrary modulus `q ≥ 1`.
  - `hasSum_log_one_add_div_one_sub` and `hasSum_log_one_add_inv'` are derived directly from Mathlib's `Real.hasSum_log_sub_log_of_abs_lt_one` and `Real.hasSum_log_one_add_inv`, while `log_one_add_inv_ge_partial_sum` and `log_one_add_inv_sub_partial_sum_le` give certified `N`-term lower bounds and explicit geometric tail bounds (complementing the fixed-order two-sided bounds in `ChebyshevKernelSieveKit.log_one_add_inv_bounds`).
