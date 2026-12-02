# Review kit (`scripts/review_pr.py`)

One command does the mechanical part of reviewing a pull request and prints a receipt. People and large models then only do the reading the kit can't do. The kit never comments, approves, pushes or merges.

```bash
python scripts/review_pr.py 156 --lean-project ../goldbach-proofs/lean
python scripts/review_pr.py --local upstream/main my-branch      # a local branch, no GitHub
```

Requirements:
- Python 3.9+ and `git`;
- for PR numbers, `gh` logged in (read-only use);
- for Lean checks, a `goldbach-proofs/lean` checkout with its Mathlib cache built.

## What it checks

| Step | What happens | Runs PR code? |
|---|---|---|
| Collect | Author, head SHA, CI state, touched files, commits behind the base. "Waiting for a maintainer to approve the workflow" is reported as such, not as a pass. Your own PR is skipped. | no |
| Triage | The strictest lane among the touched paths, G > C > M > A > D:<br>• **G**: governance and gates<br>• **C**: executable code<br>• **M**: Lean mathematics<br>• **A**: agent-facing instructions<br>• **D**: docs<br>A `verify.py` change counts as M only if it adds `AUDIT_DECLS` entries and nothing else. A catalog `argv` change counts as C. | no |
| Scan | In the added lines it flags:<br>• hidden or direction-changing characters;<br>• lines a person must read: text aimed at agents, download-and-run commands, `subprocess`, network, dynamic code, credentials;<br>• Lean metaprogramming definitions (`elab`, `macro`, `syntax` and similar). | no |
| Guard | The base branch's `main_guard.py`, run on the PR tree. The PR's own copy is put back afterwards. | no |
| Lean statements | `audit_statements.py` on statements the PR adds or changes.<br>`AUDIT_DECLS` registration (when `verify.py` still uses the list). A new module with no registered theorem, or a new demo left out, blocks. Unregistered helper lemmas are a follow-up, because CONTRIBUTING asks only for the declarations to be audited.<br>New theorems whose statement already exists in the toolkit. | no |
| Sandbox self-test | Inside the sandbox it tries to reach the network, read `~/.ssh`, `~/.config/gh`, keychains and similar, and looks for token-like environment variables. Any success means nothing from the PR runs. | no |
| Tests | `unittest discover` on the PR and on the base, so a failure that already exists on main is not blamed on the PR. | yes, sandboxed |
| Lean | Compiles the changed modules (plus the toolkit modules they import) and the added worked examples, then runs `#print axioms` on every public theorem and demo. | yes, sandboxed |

## Sandboxes

- **macOS:** `sandbox-exec`, built in. It blocks network and writes outside the work directory, and denies reads in your home directory except the Lean toolchain, the Lean project and the Python install.
- **Linux:** `bwrap`. It runs with a private network namespace, an empty home directory, a cleared environment, and read-only binds of the same three paths.
- **Windows, CI or anything else:** run the kit inside a container or VM that holds no credentials, and pass `--sandbox isolated`. The self-test still has to pass.
- **No usable sandbox:** the receipt says "PR code: not run" and lists only the static results.

Compiling Lean runs code written in the file, and unit tests run on your machine. That is why both happen only behind the self-test.

## The receipt

The receipt gives:
- the lane;
- the CI and guard results;
- the scan counts;
- the result of each check, with evidence;
- the blocking items and the non-blocking follow-ups;
- what a reader still has to do (the "For the reader" line);
- a mechanical decision;
- the human action needed.

Flagged lines are listed after the receipt with their diff line numbers.

| Decision | Meaning |
|---|---|
| `BLOCKED-SECURITY` | Hidden characters, or non-standard axioms |
| `CHANGES-REQUESTED` | A mechanical blocker. For example: a new module or demo missing from `AUDIT_DECLS`, a HIGH audit finding, a compile failure, tests failing on the PR but passing on the base, or the base guard failing. |
| `ESCALATE-R4` | Governance lane: the owner reviews it |
| `NEEDS-R2` | Nothing mechanical blocks the PR (apart from CI that has not run yet). A reader still has to do the reading listed in the receipt. |

The kit never says "approve". Approval stays with a maintainer who is not the author and has read what the receipt lists.

Other options:
- `--json` prints the full report as JSON;
- `--out FILE` also saves the receipt;
- `--keep` keeps the work directory for inspection.

## Queue dashboard (`scripts/pr_queue.py`)

`review_pr.py` looks at one PR. `pr_queue.py` looks at all open PRs at once and sorts them by what each needs next:

```bash
python scripts/pr_queue.py                         # Markdown dashboard
python scripts/pr_queue.py --format json --out queue.json
```

It makes one `gh pr list` call and one call for workflow runs waiting for approval, then fetches every open PR's head into the local clone. On each head it runs the same static checks as `review_pr.py`, without running PR code. That takes about a minute for 40 PRs.

| Bucket | Meaning |
|---|---|
| Ready to merge | Approved, CI green. A note says when the branch must be updated first. |
| Ready for review | CI green and no mechanical blocker. It needs a reader who is not the author. |
| Waiting for CI approval | A workflow run waits for a maintainer. "Safe to approve" when the PR touches no workflow or script. |
| Owner review | Governance lane. |
| Waiting on the author | Changes requested, conflicts with the base, CI failed, or a mechanical blocker. |
| Drafts | Drafts. |

The dashboard opens with a short list for whoever runs it:
- what to review next (oldest first);
- what is ready to merge;
- which CI runs are safe to approve;
- which PRs are your own.

It also predicts conflicts between open PRs. `git merge-tree` is run on every pair of heads that touch the same file. The output gives:
- the files where PRs collide;
- a batch that can be merged back to back without rebasing, most advanced first.

It never comments, approves, merges or approves workflow runs. It deletes the `refs/queue/*` refs it fetched unless `--keep-refs` is given.
