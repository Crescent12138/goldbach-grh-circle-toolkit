# CenteredSignCoupling

Prepared in ZanyDReam’s mathematics workspace with OpenAI Codex assistance. The local Lean proof and its independent three-point example implement classical finite identities for the positive and negative parts of a real signed weight. The contribution is the Lean interface, the class-by-class assembly and the checked example. The mathematical identities are classical.

The underlying workspace version was named `LateProgress.CenteredSignCoupling`. Its source SHA-256 was `c522e16e8199bfd5b6ee367b7b01e50e6485ed5de26ed529cfab5ea0faabe6da`. The public-facing namespace is `GoldbachCircleToolkit.CenteredSignCoupling`. The only library import is Mathlib. The proof uses Mathlib’s `posPart_sub_negPart`, `Finset.sum_comm`, and `Finset.sum_fiberwise_of_maps_to` among other lemmas.

License: Apache-2.0. AI assistance: OpenAI Codex (GPT-6 family) for implementation, example and packaging. The standalone verifier uses Python’s standard library and an existing locked Lean/Mathlib project.
