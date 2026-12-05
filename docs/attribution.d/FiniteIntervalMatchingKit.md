# Finite interval matching

Original contribution by @beigerice, developed with OpenAI GPT-6 in Codex. Released under Apache-2.0.

The [module](../../lean/GoldbachCircleToolkit/FiniteIntervalMatchingKit.lean) chooses one witness per interval and uses disjointness to prove injectivity. Positive natural weights and a bound on their sum force the chosen witnesses to exhaust the points, each with weight one. The predicate version also applies to unordered index types. Both proofs use Mathlib's finite cardinality and sum lemmas.

The [example](../../lean/Examples/FiniteIntervalMatchingKitDemo.lean) applies the interval theorem to two points with unspecified positive weights.
