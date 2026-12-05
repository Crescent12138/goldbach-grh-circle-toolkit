# Attribution: `DirichletCharacterCountingKit`

- **Author**: `@waw129420-tech` (independent clean-room Lean 4 formalization, Apache-2.0)
- **Origin & Scope**: Distilled as a standalone pure-Mathlib module (`import Mathlib`, zero external axioms) from local Goldbach AP explicit-formula work (`L-goldbach-cut-69bf9ed2e4d2814782b983b3`), providing reusable Dirichlet character counting (`φ(d)` total, exact even/odd parity split for `d ≥ 3`, conductor divisibility `#{χ : cond(χ) ∣ k} = φ(k)`) and the exact classical average log-conductor identity `∑ log(cond χ) = φ(d) * (log d - ∑_{p ∣ d} log p / (p - 1))`.
- **Generation metadata (§8)**: `Model: Gemini 2.5 Pro / harness: Gemini CLI (sandbox harness)`
