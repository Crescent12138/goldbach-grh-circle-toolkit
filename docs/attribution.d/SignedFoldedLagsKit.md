# SignedFoldedLagsKit

倍增折叠保留有符号滞后及重复深度，再对有限行和分块误差求界。

The folding proof uses `ContinuousParseval.integral_eChar_int_unit` through a private phase conversion. The public results track signed lags and retain repeated depths. GPT-6.2-sol / OpenAI Codex assisted with this review update.

Local Lean implementation from ZanyDReam’s mathematics workspace, adapted with OpenAI Codex (GPT-6 family). Classical identities and Mathlib foundations are credited as such; no claim of mathematical priority. Apache-2.0.

Origins in the local archive:

- `tooling/late-progress-folded-lags/FoldedLags.lean`
- `tooling/late-progress-block-excess/FrequencyBlocks.lean`
- `tooling/late-progress-fiber-pairs/SparseRows.lean`
- `tooling/late-progress-cell-moment/TriangleSmoothing.lean`
- `tooling/late-progress-fiber-pairs/SignedLagBudget.lean`
- `tooling/late-progress-folded-lags/FoldedLagsExample.lean`
- `tooling/late-progress-block-excess/FrequencyBlocksAudit.lean`
- `tooling/late-progress-fiber-pairs/SparseRowsAudit.lean`
- `tooling/late-progress-cell-moment/TriangleSmoothingExample.lean`
- `tooling/late-progress-fiber-pairs/SignedLagBudgetAudit.lean`
