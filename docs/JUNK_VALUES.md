# Junk values: a statement-hygiene guide and auditor

Lean and Mathlib make every function total. Where the mathematics leaves a value undefined, Mathlib picks one:

| Construct | Junk value | Mathlib lemma |
|---|---|---|
| divergent `∑' n, f n` | 0 | `tsum_eq_zero_of_not_summable` |
| non-multipliable `∏' n, f n` | 1 | `tprod_eq_one_of_not_multipliable` |
| `∫ x, f x` for non-integrable f | 0 | `integral_undef` |
| `deriv f x` where f is not differentiable | 0 | `deriv_zero_of_not_differentiableAt` |
| `logDeriv f x` at a zero of f | 0 | `logDeriv_apply`, `div_zero` |
| `x / 0`, `0⁻¹` | 0 | `div_zero`, `inv_zero` |
| `Real.log 0`, `Real.log (-x)` | 0, `log x` | `Real.log_zero`, `Real.log_neg_eq_log` |
| `Real.sqrt (-1)` | 0 | `Real.sqrt_eq_zero_of_nonpos` |
| `(3 - 5 : ℕ)`, `(7 / 0 : ℕ)` | 0, 0 | truncated subtraction, `Nat.div_zero` |
| `sSup` of an unbounded or empty set of reals | 0 | `Real.sSup_of_not_bddAbove`, `Real.sSup_empty` |
| `(⊤ : ℝ≥0∞).toReal`, `(-3 : ℤ).toNat` | 0 | `ENNReal.toReal_top` |
| `riemannZeta 1` | (γ − log 4π)/2 ≈ −0.98 | `riemannZeta_one` |
| `Complex.Gamma (-n)` | 0 | `Complex.Gamma_neg_nat_eq_zero` |

A frozen statement that reaches one of these values can be proved or refuted for reasons that have nothing to do with the mathematics it encodes. Both directions have happened on the desk.

## Incidents on goldbach-proofs

1. **`L-goldbach-li-liu-spectral-norm-region`**, refuted in commit 96a5ffa5c (`Conjectures.Cuts.Refute3b538edaab3251e40f95b467`). The premise formalizes the spectral hypothesis S behind Li–Liu's conditional proof of Goldbach under GRH. The refutation uses two junk values:
   - The model kernel contains `Sser w = ∑' k, 𝔖(kN)/k^w`. That series diverges for Re w ≤ 1, so it is 0 on the lines used, and the model term disappears.
   - The bound is quantified over every `g` with `∑ ∫ ‖g‖² ≤ 1`, with no square-integrability hypothesis. The test function `a · t^(-1/2)` on (0, δ) is integrable, but its square is not, so `∫ ‖a·g‖² = 0` for every a while the output grows like a².

   Li–Liu's hypothesis itself is untouched; see #6861 for its real status.
2. **The Ratios family** (#7125, still open):
   - `L-goldbach-ratios-conditional-pointwise`, `-prime-conductor-pointwise` and `-uniform-prime-pairs` were all closed vacuously. Their frozen Ratios premise evaluates ζ at a + b = 1, where Mathlib's finite `riemannZeta 1` replaces the cancelling poles, so the premise contradicts itself (for example `frozenPrimeRatiosPremise_false`).
   - The fourth statement, `L-goldbach-ratios-prescribed-classes`, has the same Euler-product shape.

## The auditor

`scripts/audit_statements.py` uses only the Python standard library and needs no Lean or desk access. Only `fetch` uses the network.

```bash
python3 scripts/audit_statements.py text 'STATEMENT'
```

```bash
python3 scripts/audit_statements.py file Path/To/File.lean
```

```bash
python3 scripts/audit_statements.py proofs Path/To/Proof.lean
```

```bash
python3 scripts/audit_statements.py fetch --tasks tasks.json --out task-records
```

```bash
python3 scripts/audit_statements.py repo /path/to/goldbach-proofs --tasks tasks.json --catalogue catalogue.json --details task-records --md audit.md --json audit.json
```

- `text` scans one statement.
- `file` scans theorem and lemma statements in the supplied files.
- `toolkit` scans this repository's `lean/GoldbachCircleToolkit/*.lean`, `lean/TwistedPrimeSumGRH/*.lean`, and `lean/Examples.lean`. Run `python3 scripts/audit_statements.py toolkit . --fail-on high` from this repository's root; the command prints the number of statements scanned.
- `proofs` finds junk-value lemmas in proofs. Uses inside a `by_contra` or `by_cases` are marked benign; uses in refutations are marked for review. It also flags lemmas that close a statement by refuting its own premise (rule P1).
- `repo` audits an upstream `goldbach-proofs` checkout, including `research/gaps.json`, every cut premise (`Cut*.lean` binders), and every accepted Task/Refute statement and proof. With saved `--details` records it can also audit those records without a checkout. It exits with an error if both checkout markers (`research/gaps.json` and `lean/Conjectures/`) are absent and there are no saved records to scan. `--tasks` takes the output of `goldbach.py tasks`, and `--catalogue` takes the output of `goldbach.py catalogue-status`.
- How `repo` reads a cut (`Cut*.lean`):
  - The cut theorem is the one named after the file (`theorem Conjectures.Cuts.CutX`, or `theorem CutX` inside `namespace Conjectures.Cuts`), also when it is indented or has attributes or `private`.
  - Its premises are the explicit `(name : …)` binders of the signature, whatever the name (`h₁`, `h1`, `hUpper`, `hsmooth`). Implicit and instance binders, binders of a data type (`(n : ℕ)`, `(x : ℝ)`, `(S : Finset ℕ)`, `(f : ℕ → ℝ)`), default values (`(n : ℕ := 5)`) and the proof are not read.
  - After the colon, a named `(h : P) →` is always a premise. An unnamed `(P) →` is a premise when the goal after the last arrow is one bracket group, as in the desk template, or when the cut has no premise in its signature and no `-- child k en:` comments. Otherwise only as many are read as there are child comments, and the rest are taken as hypotheses of the goal.
  - Premise k takes the wording of `-- child k en:`. That is the numbering of the desk's verifier (goldbach-proofs `deploy/jenkins/verdict_manifest.py`), which gives the k-th premise the description of child k. The auditor uses it only when its premise list is likely the verifier's: every described child has a premise, and either the counts agree or every premise is named `h{k}` at position k. Otherwise the wording is left empty, so the premise is still scanned but never attributed to a task.
  - The verifier reads descriptions only from lines that begin `-- child k zh:` or `-- child k en:`. A cut that writes them in a block comment, or not at all, has no English description on the desk, so its premises are scanned but cannot be linked to a task by wording.
  - The report lists every cut whose premises may not all have been read under "Cut files not fully read" (`cuts_not_fully_read` in the JSON), with the reason: no cut theorem; no premise; bracketed hypotheses after the colon taken as part of the goal; or more than two unnamed premises after the colon with no child comments and a goal not in brackets, where the last may belong to the goal. On desk main b86361a08 that is 13 of 2425 cuts.
  - Reports name a premise `Cut….lean#h2` when its binder is `h₂`, `h2` or unnamed, and by its binder name otherwise (`#hsmooth`).
- Without `--details`, a cut premise is matched to an open task only when its `-- child k en:` wording is unique. Wordings such as "Large range: for every x1 above 1, ..." are reused by up to 15 cuts, so a shared wording is reported separately and never attributed to a task.
- `fetch` saves the public `/api/task?lemma=ID` record of every listed task, one request per second; run one fetch at a time, since it stops at the first HTTP 429 (rate limit) and a rerun resumes. With `--details`, `repo` scans those exact frozen statements, so every open task is covered. This is the only command that uses the network.
- `--fail-on high` makes the exit status 1 when a HIGH finding exists, so the auditor can gate statement publication.

| Rule | Severity | Flags |
|---|---|---|
| J1 / J1D | MEDIUM / HIGH | `∑'` without `Summable`/`HasSum`; HIGH when the summand is a Dirichlet-type term in a free exponent |
| J2 / J2D | MEDIUM / HIGH | `∏'` without `Multipliable`/`HasProd`; HIGH for an Euler-type product in a free complex exponent |
| J3 / J3B | HIGH / MEDIUM | an integral of a ∀-quantified function with no `Continuous`/`Integrable`/`MemLp`/`ContDiff` guard; HIGH when it is a norm bound used as a hypothesis |
| J4 / J4L | MEDIUM | `deriv`, `fderiv`, `logDeriv` |
| J5 | LOW / MEDIUM | ζ, `LFunction`, Γ at an argument that may be a pole; MEDIUM for ζ at a parameter sum with no `≠ 1` guard |
| J6 / J7 | MEDIUM / LOW | cast of a natural-number subtraction or division. J6 skips a simple `b - a` in the conclusion when the signature declares `a b : ℕ` and directly assumes `a ≤ b` (or `b ≥ a`). It does not infer indirect bounds. |
| J8, J9 | LOW | division by a term that may vanish; `log`, `sqrt`, real power of a possibly nonpositive argument |
| J10, J11, J12, J13 | MEDIUM / LOW | `sSup`/`⨆`, `limUnder`/`limsup`, `toReal`/`toNat`, `Classical.choose` |
| V1 | HIGH | `∃ x1, ∀ x2, x1 ≤ x2 → x2 ≤ C → …` with C fixed before x1 is chosen: x1 = C + 1 empties the range |
| V2 | HIGH | contradictory constant bounds on a quantified variable, such as `10^15 ≤ x → x ≤ 10^10 → …` |
| V3 | HIGH / MEDIUM | one function assumed (or asserted) to be both analytic (`ContDiff 𝕜 ⊤ f`, `ContDiff 𝕜 ω f`, `AnalyticOnNhd 𝕜 f univ`) or entire (`Differentiable ℂ f`, `ContDiff ℂ ∞ f`) and compactly supported (`HasCompactSupport f`, `tsupport f ⊆ Set.Icc a b`, `∀ x ∉ Set.Icc a b, f x = 0`, …): on ℝ or ℂ only f = 0 qualifies (HIGH); on a domain V3 does not recognize, MEDIUM |
| P1 | review | a proof closes its statement by refuting one of its premises |

The rules are heuristics. A finding means "check this by hand", not "this is wrong".

## Vacuous ranges (V1, V2)

These are not junk values, but the effect is the same: a quantified variable has no admissible value, so the statement holds whatever the mathematics says.
- **V1, existential threshold under a cap.** `∃ x1, ∀ x2, x1 ≤ x2 → x2 ≤ 1000 → P x2` is proved by `⟨1001, fun x2 h1 h2 => absurd (h1.trans h2) (by omega)⟩`, or with x1 = 1000 and a single check at x2 = 1000. The cap must be fixed before x1 is chosen. In `∃ X₀, ∀ X ≥ X₀, ∀ y, X ≤ y → y ≤ 2X → …` the cap 2X moves with X, so V1 does not apply.
- **V2, contradictory bounds.** Lower and upper bounds are evaluated exactly. The evaluator folds casts, evaluates the whole bound and only then compares, so `(10 : ℝ) ^ (15 : ℕ)` is 10^15 rather than 15, and `(75 : ℝ) * (10 : ℝ) ^ (9 : ℕ)` is 75·10^9. Strict bounds on ℕ and ℤ are tightened by 1.

Both shapes come from cuts that split "for all large x" into a small range and a large range. The cut is valid, but the small-range premise says nothing. On desk main 9f6ccbb52, 106 accepted Task proofs close a V1 statement (for example `Task1c9940a9a71e7613ac9c5632` takes x1 = 1000) and 42 close a V2 statement. No open task has either shape.

Credit: yanshiqwq proposed the rule in the review of goldbach-proofs-resources/goldbach-grh-circle-toolkit#110, including the evaluation order that avoids reading exponents as bounds. MarchBeta2087's `tools/check_nonvacuity.py` (CGandGameEngineLearner/goldbach-proofs#7275) checks V2-type bounds over whole modules. V1 covers the existential form, which that check does not.

## Analytic weights with compact support (V3)

In current Mathlib, `ContDiff 𝕜 n f` takes `n : WithTop ℕ∞`. Its top element `⊤` (scoped notation `ω`) means analytic; smooth is `∞`, which is `((⊤ : ℕ∞) : WithTop ℕ∞)`. An analytic function on ℝ that vanishes outside a compact set vanishes on an open set, so by the identity theorem it is 0 everywhere. A complex-differentiable function on ℂ with compact support is bounded, so by Liouville's theorem it is constant, hence 0. Either way, the function class has one member:
- `∀ w : ℝ → ℝ, ContDiff ℝ ⊤ w → Function.support w ⊆ Set.Icc 0 1 → …` says something only about w = 0;
- `∃ w : ℝ → ℝ, ContDiff ℝ ⊤ w ∧ Function.support w ⊆ Set.Ioo 0 1 ∧ (∀ t ∈ Set.Icc (1/4) (3/4), w t = 1)` is false.

A smooth bump is written `ContDiff ℝ ∞ w` (with `open scoped ContDiff`) or `ContDiff ℝ (⊤ : ℕ∞) w`. `HyperbolicLaplacianKit` pairs `ContDiff ℝ ∞ f` with `HasCompactSupport f`, and V3 leaves it alone.

V3 needs the same variable name in both conditions, and the two conditions must hold together. It splits the statement at `→`, `↔`, `,`, `:` and binder lists, bracket by bracket, and skips a pair when:
- either condition is negated (`¬ HasCompactSupport f`), sits in a disjunct (`ContDiff ℝ ⊤ f ∨ HasCompactSupport f`) or on one side of `↔`;
- one is concluded from the other (`ContDiff ℝ ⊤ f → HasCompactSupport f`, or `→ False`), since that states the trap instead of falling into it.

The severity depends on where f lives. When V3 finds f declared on ℝ or ℂ (`f : ℝ → ℝ`, `w : ℂ → ℂ`), the class is {0} and the finding is HIGH. On any other domain it is MEDIUM: on a one-point type such as `Fin 0 → ℝ` the constant 1 is analytic with compact support, so `∃ f : (Fin 0 → ℝ) → ℝ, ContDiff ℝ ⊤ f ∧ HasCompactSupport f ∧ f 0 = 1` is true.

It reads `HasCompactSupport f`, `IsCompact (tsupport f)`, `support f` or `tsupport f` contained in an `Icc`/`Ioo`/`Ico`/`Ioc`/`uIcc`/`closedBall`/`ball`, and `∀ x ∉ Set.Icc a b, f x = 0`. It does not see a lambda (`ContDiff ℝ ⊤ (fun x => …)`), `ContDiffOn` on a set, or analyticity stated pointwise (`∀ x, AnalyticAt ℝ f x`).

On desk main b86361a08 (2026-12-01), `repo` mode flags 3 of 6088 statements, and `file` mode on the 43 desk files that write `ContDiff _ ⊤` or `ContDiff _ ω` flags 5 theorem statements. Together that is 6 distinct statements, and each was checked by hand:
- two accepted Task proofs. `Taskc533cb9c86017c7e5b59e469` is a statement about w = 0 only. `Taskd12de998877c9b9fd69a36e0` also assumes w = 1 on [1/8, 7/8], so its premises contradict each other;
- one research target in `research/gaps.json`;
- three cut theorems whose premises carry the same shape.

The last four are not named here because they may be open. The other 38 files use `ContDiff ℝ ⊤` for analytic functions without compact support (for example `fourierInv_decay`), and V3 does not flag them.

Credit: the trap is entry [F-LEAN-001](https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier/blob/b9a1090c996159da138958e0939535a836e49d63/ledger/LEDGER-FAILED-ROUTES.md#f-lean-001) of goldbach-frontier's failed-routes ledger (Apache-2.0, unrefereed), which records the same mistake in two frozen interfaces there.

## The Lean cheat sheet

`lean/GoldbachCircleToolkit/JunkValueKit.lean` imports only Mathlib, passes `local_check_proof`, and every theorem uses only `[propext, Classical.choice, Quot.sound]`. It proves each convention above concretely:
- `tsum_harmonic`: `∑' 1/n = 0`;
- `deriv_abs_at_zero`;
- `zeta_at_one`;
- `sSup_unbounded`.

It also reproduces the Li–Liu exploit, and shows that the guarded form excludes it:
- `spike`: t^(-1/2) on (0, δ), with `spike_integrable` and `spike_sq_not_integrable`;
- `unguarded_l2_holds_at_every_scale`: `∫ (a · spike)² = 0` for all a;
- `spike_eLpNorm_two`: `eLpNorm spike 2 = ⊤`, so `eLpNorm g 2 volume ≤ 1` rules the spike out.

The helpers `integrable_of_integral_ne_zero`, `summable_of_tsum_ne_zero`, `multipliable_of_tprod_ne_one` and `differentiableAt_of_deriv_ne_zero` cover the benign uses: a nonzero value certifies that the object is well defined.

## Checklists

**Statement authors:**
- write `HasSum f a` or add `Summable f`; write `HasProd` or add `Multipliable`;
- bound L² norms by `eLpNorm g 2 volume ≤ 1`, or add `MemLp g 2 volume`;
- add `DifferentiableAt`/`ContDiff` before `deriv`;
- write a smooth compactly supported weight as `ContDiff ℝ ∞ w`, not `ContDiff ℝ ⊤ w`, which means analytic and forces w = 0 (V3);
- exclude poles explicitly (`a + b ≠ 1`), or state the analytic continuation as a separate definition;
- cast natural numbers to ℝ before subtracting or dividing;
- add `BddAbove`/`Set.Nonempty` before `sSup`;
- check the edge cases no scan sees (`ContDiff ℝ ⊤` means analytic, so write `ContDiff ℝ ∞` for smooth; modulus 0; empty index types; exact endpoints; quantifier scope) with the checklist in [FAILED_ROUTE_LESSONS.md](./FAILED_ROUTE_LESSONS.md).

**Solvers:**
- run `scripts/audit_statements.py text` on a statement before investing;
- if a closure goes through a junk value, say so in the submission; it proves the encoding, not the mathematics.

**Reviewers:**
- check every refutation that uses `tsum_eq_zero_of_not_summable`, `integral_undef`, `tprod_eq_one_of_not_multipliable` or `riemannZeta_one`;
- check every proof flagged P1.

## Desk-guard traps found while writing the cheat sheet

`local_check_proof` scans comments and docstrings too. It rejects:
- the word `Lean`;
- the substring `native`, which also appears inside the word "alternatives";
- `"`, `partial`, `prefix`, `#print`;
- any line that starts with `add_`.

Keep these out of docstrings in delivery files.

The audit of goldbach-proofs main on 2026-12-02 is in [`docs/audits/2026-12-02-junk-value-audit.md`](./audits/2026-12-02-junk-value-audit.md).
