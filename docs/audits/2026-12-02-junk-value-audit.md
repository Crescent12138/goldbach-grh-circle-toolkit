# Junk-value and vacuous-range audit of goldbach-proofs (2026-12-02)

Run with `scripts/audit_statements.py repo` on goldbach-proofs main 9f6ccbb52, using `goldbach.py tasks` (1,286 open tasks) and `goldbach.py catalogue-status` (4,936 gaps, 2,491 proved) taken the same day. The exact frozen statements of all 1,286 open tasks were fetched with `scripts/audit_statements.py fetch` (`--details`). Every item below was checked by hand. See [`docs/JUNK_VALUES.md`](../JUNK_VALUES.md) for the rules.

**Correction (revised version).** The first version of this report matched cut premises to open tasks through their `-- child k en:` wording. That wording is not unique: "Large range: for every x1 above 1, the remaining conditions hold." is used by 15 cuts. The first version therefore covered only the open tasks it could match, and it listed 93 open tasks with findings. This version scans the exact frozen statement of every open task. It also adds the vacuous-range rules V1 and V2.

## Coverage

7,438 statement records:
- 1,286 open tasks, from their exact frozen statements;
- 1,246 named gaps from `research/gaps.json`;
- 3,199 cut premises from `Cut*.lean` binders;
- 1,580 accepted Task statements and 127 accepted refutations.

Open tasks also appear among the named gaps and cut premises, so the per-rule counts below count overlapping records. The proof check covers every file under `lean/Conjectures/`.

| Rule | What it flags | Records |
|---|---|---|
| J1 | `∑'` without a summability guard | 326 |
| J1D | `∑'` of a Dirichlet-type series in a free exponent | 2 |
| J2 | `∏'` without a multipliability guard | 140 |
| J2D | `∏'` of an Euler-type product in a free complex exponent | 5 |
| J3 | unguarded integral-norm hypothesis on a quantified function | 2 |
| J3B | unguarded integral of a quantified function | 19 |
| J4, J4L | `deriv`, `logDeriv` | 17, 9 |
| J5 | ζ, L, Γ at a possible pole | 206 |
| J6, J7 | cast of ℕ subtraction, ℕ division | 234, 73 |
| J8, J9 | division by a possibly vanishing term; log, sqrt, power of a possibly nonpositive argument | 884, 293 |
| J12 | `toReal`, `toNat` | 22 |
| V1 | existential threshold under a fixed cap | 190 |
| V2 | contradictory constant bounds | 84 |

## HIGH findings: junk values (6 statements, all real)

| Statement | State | Rules | What happens |
|---|---|---|---|
| `L-goldbach-li-liu-spectral-norm-region` | refuted, 96a5ffa5c | J1D, J3 | `Sser = ∑' 𝔖(kN)/k^w` diverges on the lines used (value 0), and the L² bound has no `MemLp` guard (`∫ ‖a·t^(-1/2)‖² = 0` for every a). The refutation disproves the encoding, not hypothesis S. |
| `Refute3b538edaab3251e40f95b467` | accepted | J1D, J3 | the statement of the refutation above |
| `L-goldbach-ratios-conditional-pointwise` | closed vacuously | J2D, J5 | the frozen premise evaluates ζ at a + b = 1, where Mathlib's finite `riemannZeta 1` replaces the cancelling poles; closed via `ratiosPremise_false` (#7125) |
| `L-goldbach-ratios-prime-conductor-pointwise` | closed vacuously | J2D, J5 | same mechanism; `frozenPrimeRatiosPremise_false` uses `riemannZeta_one` |
| `L-goldbach-ratios-uniform-prime-pairs` | closed vacuously | J2D, J5 | same mechanism (#7125, comment of SomeoneKong) |
| `L-goldbach-ratios-prescribed-classes` | **open** | J2D | same Euler-product shape in free complex parameters; #7125 also reports a quantifier-order problem |

The auditor flags both known incidents without being told about them.

## HIGH findings: vacuous ranges (V1, V2)

| Rule | Accepted Task statements | Cut premises | Open tasks |
|---|---|---|---|
| V1: `∃ x1, ∀ x2, x1 ≤ x2 → x2 ≤ C → …` | 106 | 84 | 0 |
| V2: contradictory constant bounds | 42 | 42 | 0 |

- **V1.** Every cap is a numeral, from 2 to 10^30; 10^6, 10^12 and 1000 are the most common. Example: `Task1c9940a9a71e7613ac9c5632` takes x1 = 1000, so the range is the single point 1000.
- **V2.** Examples:
  - `∀ x1 ≤ (0 : ℝ), (10 : ℝ) ^ (12 : ℕ) < x1 → …` (`Taska2a3996146c0b326af14abb0`);
  - `∀ x1 ≤ (9999999999999999999 : ℝ), (10 : ℝ) ^ (19 : ℕ) ≤ x1 → …` (`Task0cc0b4fa0fcad2ad89a97a2c`).
- Both shapes come from cuts that split "for all large x" into a small and a large range. The cut is valid, but the vacuous premise says nothing. No open task has either shape.

## Open tasks with MEDIUM or HIGH findings (160)

| Pattern | Tasks | Assessment |
|---|---|---|
| Mertens constant `∑' (log(1 − 1/p) + 1/p)` (J1) | 61 | absolutely summable, so Lean computes the true value; low risk |
| twin-prime constant `∏' (1 − 1/(p−1)²)` (J2) | 45 | multipliable, so Lean computes the true value; low risk |
| cast of ℕ subtraction (J6) | 55 | check by hand that the subtrahend cannot exceed the minuend in the quantified range; the common shapes are `x + 1 − y`, `n + 2k − 2 − p` and `2^a − 2^b` |
| Euler product in a free complex exponent (J2D) | 1 | `L-goldbach-ratios-prescribed-classes`; see above |

Two tasks contain both a Mertens-constant sum and a ℕ-subtraction cast, so the rows add up to 162. The full per-task list is [`2026-12-02-junk-value-audit-full.md`](./2026-12-02-junk-value-audit-full.md); rerun with `--json` for machine-readable output.

## Junk-value lemmas in accepted proofs

40 hits: 38 uses of junk-value lemmas and 2 lemma names that refute a premise (P1).
- **Benign (30):** "the integral is nonzero, so the function is integrable" (`integral_undef` inside `by_contra`), and similar.
- **Review (10):**
  - The Li–Liu refutation: 4 uses (`tprod_eq_one_of_not_multipliable`, `tsum_eq_zero_of_not_summable`, `integral_undef` twice). These are the exploit.
  - The Ratios proofs: 3 hits (`riemannZeta_one`, and P1 for `ratiosPremise_false` and `frozenPrimeRatiosPremise_false`). These are the vacuous closures.
  - `Task00462c65` and `Taskf16657ba` (`intervalIntegral.integral_undef`) and `Taskfe1606f2` (`tprod_eq_one_of_not_multipliable`). All three are benign case splits: the claimed identity or bound also holds in the non-integrable or non-multipliable branch.

## Recommendations

1. **Maintainers:**
   - Restate the Li–Liu spectral premise with `eLpNorm g 2 volume ≤ 1` (or `MemLp`) and a convergent or explicitly continued 𝔖-series. Restate the four Ratios statements with `a + b ≠ 1` (and the other pole combinations), or with the analytic continuation as a separate definition. Reopen the closed ones; the current closures prove nothing about the mathematics.
   - Reject cut premises that are vacuous under V1 or V2, or at least do not issue them as tasks.
2. **Publication pipeline:** run `scripts/audit_statements.py text` on every new frozen statement and cut premise with `--fail-on high`.
3. **Solvers and reviewers:** a refutation or proof that goes through a junk value or an empty range should say so. Check P1 hits and junk-lemma uses in refutations before accepting.
