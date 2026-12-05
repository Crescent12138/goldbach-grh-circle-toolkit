# Multi-File Proof Bundle & Compilation Acceleration Guide (`#8181`)

Community contributors routinely hit 25–51 GB RSS out-of-memory failures and 60-minute CI timeouts when submitting monolithic or kernel-unexpanded Lean 4 proofs. This guide documents two zero-dependency Python 3.10+ tools designed to eliminate compilation bombs before `lean` / `leanchecker` runs and to structure parallel multi-file proof bundles for upstream `goldbach-proofs#8181`:

1. [`scripts/lean_perf_lint.py`](../../scripts/lean_perf_lint.py) — millisecond static analyzer catching Lean 4 elaboration and memory bombs (`P1`–`P6`).
2. [`scripts/bundle_packager.py`](../../scripts/bundle_packager.py) — `#8181` multi-file bundle validator, deterministic `schema_version: 2` manifest & `.tar.gz` packager, and zero-`sorry` / zero-`axiom` **Proof-Irrelevance `Cut`-implication** parallel planner.

Related single-file & binary-budget utilities: [`scripts/assemble_module.py`](../../scripts/assemble_module.py), [`scripts/olean_budget.py`](../../scripts/olean_budget.py), and [`scripts/build_grh_stub.py`](../../scripts/build_grh_stub.py).

---

## 1. Pre-Flight Compilation & Memory Hazard Scan (`lean_perf_lint.py`)

`lean_perf_lint.py` strips nested block comments (`/- ... -/`), line comments (`--`), raw strings (`r#"..."#`), character literals, and string text while preserving exact line numbers and interpolated string `{...}` holes, ensuring commented-out code never triggers false positives.

### Quick Usage

```bash
# Scan a proof file or bundle directory (exits 1 if any HIGH hazard is found)
python scripts/lean_perf_lint.py path/to/MyProof.lean

# Strict Fast-Track preflight: escalate GRH closure imports to HIGH and fail on MEDIUM+
python scripts/lean_perf_lint.py path/to/bundle_dir --fast-track --fail-on medium

# Emit deterministic JSON report for CI / automated agent pipelines
python scripts/lean_perf_lint.py path/to/bundle_dir --max-thm-lines 250 --json
```

### Hazard Rules (`P1`–`P6`)

| Rule ID | Severity | What It Detects & Why It Matters | Recommended Fix |
| :--- | :--- | :--- | :--- |
| `P1_GIANT_SHIFT_OR_POW` | `HIGH` | Bitwise shifts (`<<<`, `>>>`, `Nat.shiftLeft`, `Nat.shiftRight`) with literal shift `>= 16`, power towers (`2 ^ 2 ^ 16`), enumerated ranges `>= 2^16`, or `>= 256`-bit literal powers inside bare `decide`, `rfl`, or `norm_num`. | Switch finite boolean certificates to `decide +kernel` over packed words (see [`ChebyshevKernelSieveKit.lean`](../../lean/GoldbachCircleToolkit/ChebyshevKernelSieveKit.lean)) or rewrite symbolically via `Nat.shiftLeft_eq` / `Nat.shiftRight_eq_div_pow`. |
| `P2_DECIDE_WITHOUT_KERNEL` | `MEDIUM` | Bare `decide` (without `+kernel`) on non-trivial propositions, which builds huge `Decidable` proof terms in the elaborator. | Replace with `decide +kernel` (e.g., `interval_cases k <;> decide +kernel`). |
| `P3_MONOLITHIC_PROOF_BODY` | `MEDIUM` (`>250` lines) / `HIGH` (`>600` lines) | Single `theorem`/`lemma` proof body spanning hundreds of lines without `private lemma` decomposition. | Extract intermediate `have` blocks into separate top-level `private lemma` declarations. Lean 4's `Elab.async` elaborates separate `private lemma` bodies **in parallel across worker threads**, whereas a single monolithic proof body forces sequential elaboration and `~1.56x` working-set RSS blowup. |
| `P4_BROAD_MATHLIB_UNBOUNDED_SIMP` | `MEDIUM` | Top-level `import Mathlib` paired with `>= 10` unbounded `simp` / `simpa` / `dsimp` / `aesop` calls (instead of `simp only [...]`). | Replace with `simp only [...]` (discoverable locally via `simp?`) and narrow `import Mathlib` where practical. |
| `P5_HEAVY_GRH_IMPORT_ALERT` | `MEDIUM` (`HIGH` with `--fast-track`) | Direct imports of `New.*` (`New.grh`), `Main`, `Conjectures.Goldbach.Main`, or `TwistedPrimeSumGRH.*`. | Heavy GRH closure imports route verification into the ~75-minute replay lane instead of the ~30s unconditional Fast-Track lane. Drop unused GRH imports for Fast-Track tasks. |
| `P6_HEARTBEAT_INFLATION` | `MEDIUM` / `HIGH` | `set_option maxHeartbeats` `>= 800000` (or `0` = unlimited) or `maxRecDepth` `>= 10000`. | Keep `maxHeartbeats <= 400000` and `maxRecDepth <= 4096` by splitting deep expressions with typed `have` / `private lemma` steps. |

---

## 2. The 4,000–8,000 Line Cold-Import Crossover Rule

Before splitting a proof into many small `.lean` files, account for Lean 4's per-process `.olean` import overhead:

- Every separate `lean` invocation importing `Mathlib` deserializes and initializes the ~808-module `.olean` transitive closure header.
- **Below ~4,000–8,000 lines of work**: keeping a **single `.lean` file** decomposed into small `private lemma` blocks (elaborated concurrently by `Elab.async` inside one warm `Mathlib` environment, or merged via [`scripts/assemble_module.py`](../../scripts/assemble_module.py)) is typically **faster and uses less aggregate CPU/disk** than spawning dozens of tiny `.lean` processes.
- **Above ~4,000–8,000 lines of work** (or when isolating heavy certificate tables from analytic bridges): multi-file `#8181` bundles structured as wide DAG waves win decisively across multi-core CI workers. `bundle_packager.py validate` automatically warns (`[COLD_IMPORT_CROSSOVER]`) when a multi-shard bundle contains `< 4,000` work lines.

---

## 3. Multi-File Bundle Validation & Packing (`bundle_packager.py`)

Upstream `goldbach-proofs#8181` accepts multi-file proof bundles subject to strict structural and security invariants:

- `1 <= file_count <= 64` `.lean` files;
- Total UTF-8 source bytes `<= 8 MiB` (`8,388,608` bytes), strict LF (`\n`) line endings, zero NUL/Trojan-Unicode bytes;
- Zero symlinks and zero `..` path escapes outside the bundle root, zero case-insensitive path collisions;
- Zero `sorry`, `admit`, `axiom`, `native_decide`, or kernel-trust escapes outside comments/strings, and zero mid-file `import` statements;
- Acyclic intra-bundle `import` DAG, every auxiliary `.lean` file transitively reachable from the single entry sink module, and `<= 32` distinct external community dependencies (`Conjectures.*`, `Main`, `New.*`, etc.).

### Validate & Inspect Topological Parallel Waves

```bash
# Auto-detect unique sink entry module and print parallel build waves
python scripts/bundle_packager.py validate path/to/bundle_dir

# Explicitly pin the entry module and emit JSON metrics
python scripts/bundle_packager.py validate path/to/bundle_dir --entry MyProof/Entry.lean --json
```

`validate` computes level-by-level Kahn topological waves (`Wave 0`, `Wave 1`, ...), critical-path depth, and theoretical wave parallelism (`total_files / len(waves)`).

### Pack Deterministic `manifest.json` (`schema_version: 2`) & Archive

```bash
python scripts/bundle_packager.py pack path/to/bundle_dir \
  --entry MyProof/Entry.lean \
  --out-manifest build/manifest.json \
  --out-tar-gz build/bundle.tar.gz
```

`pack` runs `validate` first and refuses to emit artifacts on any error. Both `manifest.json` (`schema_version: 2`) and `bundle.tar.gz` (`mtime=0`, `GNU_FORMAT`, sorted POSIX entries) are 100% byte-for-byte reproducible across machines.

---

## 4. Proof-Irrelevance `Cut`-Implication Parallelism (`stub-interfaces`)

A sequential chain of theorems (`stepA -> stepB -> stepC -> stepD`) normally forces `depth = 4` serial compilation waves. Because every `P : Prop` in Lean 4 satisfies **Proof Irrelevance** (`∀ h₁ h₂ : P, h₁ = h₂`), `stepB`'s typechecker only needs `stepA`'s `Prop` signature — never its proof term.

`bundle_packager.py stub-interfaces` extracts `theorem`/`lemma` signatures while preserving `import`, `namespace`, `section`, `open`, `variable`, and transparent `def`/`abbrev`/`structure` definitions, generating **`Cut`-implication wrappers that use ZERO `sorry` and ZERO `axiom`**:

```bash
python scripts/bundle_packager.py stub-interfaces path/to/ChainProof.lean \
  --out-dir scratch_preflight/cut_check
```

Generated preflight layout (marked **LOCAL PREFLIGHT ONLY — NEVER FOR SUBMISSION**):

1. `<Stem>_Interface.lean`: lightweight `def <thm>_stmt : Prop`, `def <thm>_cut_goal : Prop`, and pure Modus-Ponens stitchers `theorem <thm>_of_cut (h_cut : ...) (h_dep : ...) : <thm>_stmt := h_cut h_dep`.
2. `segments/<NN>_<Stem>_<thm>_Cut.lean`: independent per-theorem wrapper `theorem <thm>_cut (<dep> : ∀ ..., ...) <binders> : <ResultProp> := <original_proof_body>` — every segment compiles **simultaneously in Wave 1** across CPU cores with zero `sorry` and zero `axiom`.
3. `parallel_cut_plan.json`: machine-readable dependency table and single-wave parallel check plan.
