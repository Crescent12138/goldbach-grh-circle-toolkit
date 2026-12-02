#!/usr/bin/env python3
"""Open-PR queue for maintainers: what can be merged, reviewed, approved to run CI, or waits on someone.

    pr_queue.py                       # Markdown dashboard of every open PR
    pr_queue.py --format json --out queue.json

For each open pull request it combines GitHub's state (CI, runs waiting for a maintainer
to approve them, reviews, merge state) with the static checks of review_pr.py, run on
the PR's head in a local clone: lane, hidden characters, lines to read, Lean
metaprogramming, AUDIT_DECLS registration, statement audit, commits behind the base.
It never runs PR code (use review_pr.py for that) and never comments, approves or merges.

It also predicts which open PRs conflict with each other, using `git merge-tree` on
their heads, and suggests a merge order inside each conflicting group.

Buckets, in the order a maintainer usually works through them:
  ready to merge     approved, CI green, up to date or only behind
  ready for review   CI green and no mechanical blocker; needs a reader (not its author)
  CI approval        a workflow run waits for a maintainer to approve it
  owner review       governance lane (G)
  waiting on author  changes requested, conflicts with the base, CI failed, or a
                     mechanical blocker (missing AUDIT_DECLS entry, HIGH audit finding …)
  drafts

Requires git >= 2.38 and an authenticated `gh` (read-only). Standard library only.
"""

from __future__ import annotations

import argparse
import datetime as dt
import json
import re
import subprocess
import sys
from collections import defaultdict
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import review_pr as RP  # noqa: E402

BUCKETS = [
    ("merge", "Ready to merge"),
    ("review", "Ready for review"),
    ("ci", "Waiting for CI approval"),
    ("owner", "Owner review (governance)"),
    ("author", "Waiting on the author"),
    ("draft", "Drafts"),
]
SHARED_FILES = ("lean/Examples.lean", "docs/tool_catalog.json", "ATTRIBUTION.md", "verify.py", "README.md")


# --------------------------------------------------------------------------- GitHub
def gh_json(args):
    res = RP.run(["gh", *args], timeout=180)
    if res.returncode != 0:
        raise SystemExit(f"gh {' '.join(args[:3])} … failed: {res.stderr.strip()}")
    return json.loads(res.stdout)


def fetch_github(repo, limit):
    prs = gh_json(["pr", "list", "--repo", repo, "--state", "open", "--limit", str(limit), "--json",
                   "number,title,author,headRefOid,baseRefName,isDraft,createdAt,updatedAt,mergeable,"
                   "mergeStateStatus,reviewDecision,latestReviews,statusCheckRollup,files"])
    waiting = {}
    page = 1
    while page <= 5:
        data = gh_json(["api", f"repos/{repo}/actions/runs?status=action_required&per_page=100&page={page}"])
        for r in data.get("workflow_runs", []):
            waiting.setdefault(r["head_sha"], []).append({"id": r["id"], "url": r["html_url"], "name": r["name"]})
        if len(data.get("workflow_runs", [])) < 100:
            break
        page += 1
    viewer = RP.run(["gh", "api", "user", "--jq", ".login"], timeout=60).stdout.strip()
    return prs, waiting, viewer


def ci_from_rollup(pr, waiting):
    if pr["headRefOid"] in waiting:
        return "approval"
    states = [(c.get("conclusion") or c.get("state") or c.get("status") or "").lower()
              for c in pr.get("statusCheckRollup") or []]
    if not states:
        return "none"
    if any(s in ("failure", "failed", "error", "cancelled", "timed_out", "action_required") for s in states):
        return "fail" if "action_required" not in states else "approval"
    if all(s in ("success", "neutral", "skipped") for s in states):
        return "pass"
    return "pending"


CI_TEXT = {"pass": "pass", "fail": "fail", "pending": "pending", "none": "not run",
           "approval": "not run (waiting for a maintainer to approve the workflow)"}


# --------------------------------------------------------------------------- local analysis
def fetch_heads(clone, remote, base_branch, numbers):
    refspecs = [f"+refs/heads/{base_branch}:refs/queue/base"]
    refspecs += [f"+refs/pull/{n}/head:refs/queue/pr/{n}" for n in numbers]
    RP.git(clone, "fetch", "-q", remote, *refspecs, timeout=900)
    return "refs/queue/base", {n: f"refs/queue/pr/{n}" for n in numbers}


def drop_refs(clone):
    out = RP.git(clone, "for-each-ref", "--format=%(refname)", "refs/queue", check=False)
    for ref in out.split():
        RP.run(["git", "-C", clone, "update-ref", "-d", ref])


def static_report(clone, base, head):
    rep = {"number": None}
    RP.static_review(clone, base, head, rep)
    rep.pop("demo_src", None)
    return rep


def conflict_pairs(clone, heads, paths):
    """{(a, b): [files]} for open PRs whose heads do not merge cleanly with each other."""
    out = {}
    nums = sorted(heads)
    for i, a in enumerate(nums):
        for b in nums[i + 1:]:
            if not (set(paths[a]) & set(paths[b])):
                continue
            res = RP.run(["git", "-C", clone, "merge-tree", "--write-tree", "--name-only", "--no-messages",
                          heads[a], heads[b]], timeout=120)
            if res.returncode == 1:
                files = [ln for ln in res.stdout.splitlines()[1:] if ln.strip()]
                out[(a, b)] = files
    return out


def clusters(pairs):  # kept for callers that want connected groups
    parent = {}

    def find(x):
        parent.setdefault(x, x)
        while parent[x] != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x

    for a, b in pairs:
        parent[find(a)] = find(b)
    groups = defaultdict(set)
    for x in list(parent):
        groups[find(x)].add(x)
    return sorted((sorted(g) for g in groups.values()), key=lambda g: (-len(g), g))


# --------------------------------------------------------------------------- buckets
def bucket(row):
    """(bucket key, reasons)."""
    if row["draft"]:
        return "draft", ["draft"]
    v = row["verdict"]
    author = []
    if row["review_decision"] == "CHANGES_REQUESTED":
        author.append("changes requested")
    if row["merge_state"] == "DIRTY" or row["mergeable"] == "CONFLICTING":
        author.append("conflicts with the base")
    if row["ci"] == "fail":
        author.append("CI failed")
    mech = [b for b in v["security"] + v["blocking"] if b not in ("CI has not run", "CI failed")]
    author += mech
    if author:
        return "author", author
    if row["ci"] == "approval":
        safe = all(lane in "MAD" for lane in row["lanes"].values())
        return "ci", ["no workflow or script touched: safe to approve" if safe
                      else "touches code: read it before approving the run"]
    if row["lane"] == "G":
        return "owner", ["governance files"]
    if row["ci"] in ("none", "pending"):
        return "ci", [f"CI {CI_TEXT[row['ci']]}"]
    if row["review_decision"] == "APPROVED":
        notes = ["approved"]
        if row["merge_state"] == "BEHIND":
            notes.append("behind the base: update the branch before merging")
        return "merge", notes
    return "review", v["to_read"]


def merge_batch(rows, pairs):
    """Greedy: the most advanced PRs first, skipping any that conflict with one already chosen.
    The result can be merged back to back without a rebase (apart from updating the branch)."""
    rank = {k: i for i, (k, _) in enumerate(BUCKETS)}
    conflicts = defaultdict(set)
    for a, b in pairs:
        conflicts[a].add(b)
        conflicts[b].add(a)
    chosen = []
    for n in sorted((n for n, r in rows.items() if r["bucket"] not in ("author", "draft")),
                    key=lambda n: (rank[rows[n]["bucket"]], rows[n]["created"] or "", n)):
        if not conflicts[n] & set(chosen):
            chosen.append(n)
    return chosen


def hot_files(pairs):
    counts = defaultdict(int)
    for files in pairs.values():
        for f in files:
            counts[f] += 1
    return sorted(counts.items(), key=lambda kv: (-kv[1], kv[0]))


def age(ts, now):
    if not ts:
        return "?"
    t = dt.datetime.fromisoformat(ts.replace("Z", "+00:00"))
    d = now - t
    if d.days >= 1:
        return f"{d.days} d"
    return f"{max(1, d.seconds // 3600)} h"


def analyze(clone, base, heads, prs, waiting, viewer, now=None, run_static=True):
    now = now or dt.datetime.now(dt.timezone.utc)
    rows, paths = {}, {}
    for pr in prs:
        n = pr["number"]
        ci = ci_from_rollup(pr, waiting)
        if run_static:
            rep = static_report(clone, base, heads[n])
        else:
            files = [f["path"] for f in pr.get("files", [])]
            lane, lanes, notes = RP.triage(files, {"verify_decls_only": False, "catalog": {}})
            rep = {"lane": lane, "lanes": lanes, "triage_notes": notes, "hidden": [], "review_lines": [],
                   "lean_meta": [], "unregistered": [], "audit_findings": [], "duplicates": [], "behind": 0,
                   "files": [{"path": p} for p in files]}
        rep["ci"] = CI_TEXT[ci]
        rep["guard"] = {"exit": None}
        verdict = RP.decide(rep)
        row = {
            "number": n, "title": pr["title"], "author": pr["author"]["login"],
            "yours": bool(viewer) and pr["author"]["login"].lower() == viewer.lower(),
            "draft": pr.get("isDraft", False), "created": pr.get("createdAt"), "updated": pr.get("updatedAt"),
            "age": age(pr.get("createdAt"), now), "idle": age(pr.get("updatedAt"), now),
            "ci": ci, "ci_runs": waiting.get(pr["headRefOid"], []),
            "review_decision": pr.get("reviewDecision") or "",
            "reviews": [(r["author"]["login"], r["state"]) for r in pr.get("latestReviews") or []],
            "mergeable": pr.get("mergeable"), "merge_state": pr.get("mergeStateStatus"),
            "lane": rep["lane"], "lanes": rep["lanes"], "behind": rep["behind"],
            "unregistered": rep["unregistered"], "hidden": len(rep["hidden"]),
            "review_lines": len(rep["review_lines"]), "lean_meta": len(rep["lean_meta"]),
            "audit_high": sum(f["severity"] == "HIGH" for f in rep["audit_findings"]),
            "verdict": verdict,
        }
        row["bucket"], row["reasons"] = bucket(row)
        rows[n] = row
        paths[n] = [f["path"] for f in rep["files"]]
    pairs = conflict_pairs(clone, heads, paths) if run_static else {}
    for n in rows:
        rows[n]["conflicts_with"] = sorted({b if a == n else a for a, b in pairs if n in (a, b)})
    return {"generated": now.strftime("%Y-%m-%d %H:%M UTC"), "viewer": viewer, "rows": rows,
            "pairs": {f"{a}-{b}": f for (a, b), f in pairs.items()},
            "hot_files": hot_files(pairs), "merge_batch": merge_batch(rows, pairs)}


# --------------------------------------------------------------------------- output
def short(text, n=60):
    text = " ".join(str(text).split())
    return text if len(text) <= n else text[:n - 1] + "…"


def cell(text):
    return str(text).replace("|", "\\|")


def render(q, repo, base_commit=None):
    rows = q["rows"]
    counts = {k: sum(r["bucket"] == k for r in rows.values()) for k, _ in BUCKETS}
    out = [f"# Open PR queue: {repo}", "",
           f"{q['generated']}" + (f" · base `{base_commit[:10]}`" if base_commit else "")
           + f" · {len(rows)} open PRs", "",
           " · ".join(f"{title}: **{counts[k]}**" for k, title in BUCKETS), ""]
    if q["viewer"]:
        mine = [r for r in rows.values() if not r["yours"] and r["bucket"] in ("merge", "review", "ci")]
        out += [f"## For {q['viewer']}", ""]
        can_review = sorted((r for r in mine if r["bucket"] == "review"), key=lambda r: r["created"] or "")
        can_merge = [r for r in mine if r["bucket"] == "merge"]
        ci_safe = [r for r in mine if r["bucket"] == "ci" and r["reasons"][0].startswith("no workflow")]
        out.append(f"- review next (oldest first): " + (", ".join(f"#{r['number']}" for r in can_review[:8]) or "none"))
        out.append(f"- approved and green, ready to merge: " + (", ".join(f"#{r['number']}" for r in can_merge) or "none"))
        out.append(f"- CI runs safe to approve (no code touched): "
                   + (", ".join(f"#{r['number']}" for r in ci_safe) or "none"))
        yours = sorted(r["number"] for r in rows.values() if r["yours"])
        if yours:
            out.append("- yours (someone else must review): " + ", ".join(f"#{n}" for n in yours))
        out.append("")
    for key, title in BUCKETS:
        sel = sorted((r for r in rows.values() if r["bucket"] == key), key=lambda r: (r["created"] or "", r["number"]))
        if not sel:
            continue
        out += [f"## {title} ({len(sel)})", "",
                "| PR | Title | Author | Lane | Age | CI | Review | Notes |", "|--:|:--|:--|:-:|--:|:--|:--|:--|"]
        for r in sel:
            review = r["review_decision"].replace("_", " ").lower() or "none"
            notes = list(r["reasons"])
            cw = r.get("conflicts_with") or []
            if cw:
                notes.append(f"conflicts with {len(cw)} open PR{'s' if len(cw) > 1 else ''}"
                             + (": " + ", ".join(f"#{m}" for m in cw) if len(cw) <= 3 else ""))
            if r["behind"] and key != "merge":
                notes.append(f"{r['behind']} behind")
            if r["yours"]:
                notes.append("yours")
            ci = {"approval": "needs approval", "none": "not run"}.get(r["ci"], r["ci"])
            out.append(f"| #{r['number']} | {cell(short(r['title']))} | {r['author']} | {r['lane']} | {r['age']} | "
                       f"{ci} | {review} | {cell(short('; '.join(notes), 140))} |")
        out.append("")
    if q["pairs"]:
        involved = {int(x) for k in q["pairs"] for x in k.split("-")}
        out += ["## Conflicts between open PRs", "",
                f"{len(q['pairs'])} pairs of open PRs edit the same lines ({len(involved)} PRs involved). "
                "Files where they collide:", ""]
        out += [f"- `{f}`: {c} pair{'s' if c != 1 else ''}" for f, c in q["hot_files"][:8]]
        out += ["", "These can be merged back to back without a rebase, most advanced first: "
                + (", ".join(f"#{n}" for n in q["merge_batch"]) or "none")
                + ". Every other open PR needs a rebase after one of them lands.", ""]
    out += ["Lanes: G governance, C code, M Lean, A agent instructions, D docs. Static checks only; "
            "run `scripts/review_pr.py N` for the full review, including tests and Lean in a sandbox.", ""]
    return "\n".join(out)


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    ap.add_argument("--repo", default=RP.DEFAULT_REPO)
    ap.add_argument("--clone", default=".", help="a git checkout of the repository (default: .)")
    ap.add_argument("--remote", help="remote that points at --repo (default: detected)")
    ap.add_argument("--limit", type=int, default=200)
    ap.add_argument("--format", choices=("md", "json"), default="md")
    ap.add_argument("--out", help="also write the output to this file")
    ap.add_argument("--keep-refs", action="store_true", help="keep refs/queue/* after the run")
    args = ap.parse_args(argv)

    clone = str(Path(args.clone).resolve())
    remote = args.remote or RP.find_remote(clone, args.repo)
    if not remote:
        ap.error(f"no remote in {clone} points at {args.repo}; pass --remote")
    prs, waiting, viewer = fetch_github(args.repo, args.limit)
    if not prs:
        print("no open pull requests")
        return 0
    base_branch = prs[0]["baseRefName"]
    try:
        base, heads = fetch_heads(clone, remote, base_branch, [p["number"] for p in prs])
        other_base = [p["number"] for p in prs if p["baseRefName"] != base_branch]
        q = analyze(clone, base, heads, [p for p in prs if p["number"] not in other_base], waiting, viewer)
        base_commit = RP.git(clone, "rev-parse", base).strip()
    finally:
        if not args.keep_refs:
            drop_refs(clone)
    text = (json.dumps(q, ensure_ascii=False, indent=1, default=list) + "\n" if args.format == "json"
            else render(q, args.repo, base_commit))
    if args.out:
        Path(args.out).write_text(text, encoding="utf-8")
    sys.stdout.write(text)
    return 0


if __name__ == "__main__":
    sys.exit(main())
