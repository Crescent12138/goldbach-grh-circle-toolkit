# Attribution: `ReflectedGcdStepKit`

- **Author**: `@waw129420-tech` (independent clean-room Lean 4 formalization, Apache-2.0)
- **Scope & Design Reference**: Implements the two pure-Mathlib finite arithmetic interfaces listed in `docs/ReflectedParityLiterature.md` §Suggested extraction order (#1 Exact reflected gcd slice and Möbius support without `Coprime g Q`; #2 Shared-cofactor effective-step uniqueness criterion `min(3Y, H/q₀) < r₀ / gcd(r₀, q₀)` with explicit counterexample for the raw step `r₀`).
- **Non-Overclaiming Boundary**: Formalizes only the finite arithmetic/divisibility/Möbius support identities and spacing uniqueness criterion; does not prove any GRH analytic estimate or parity-breaking theorem.
- **Generation metadata (§8)**: `Model: Gemini 2.5 Pro / harness: Gemini CLI (sandbox harness)`
