"""Offline tests for pr_queue.py: temporary local git repositories, no GitHub."""

import datetime as dt
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from scripts import pr_queue as Q  # noqa: E402

NOW = dt.datetime(2026, 12, 2, 22, 0, tzinfo=dt.timezone.utc)
VERIFY = 'AUDIT_DECLS = [\n    "GoldbachCircleToolkit.Old.old_thm",\n]\n'


def git(repo, *args):
    return subprocess.run(["git", "-C", str(repo), *args], check=True, capture_output=True, text=True).stdout


def write(root, rel, text):
    p = Path(root) / rel
    p.parent.mkdir(parents=True, exist_ok=True)
    p.write_text(text, encoding="utf-8")


def pr(n, head, **kw):
    base = {"number": n, "title": f"PR {n}", "author": {"login": kw.pop("author", "alice")},
            "headRefOid": head, "baseRefName": "main", "isDraft": False,
            "createdAt": f"2026-12-02T{10 + n % 10:02d}:00:00Z", "updatedAt": "2026-12-02T21:00:00Z",
            "mergeable": "MERGEABLE", "mergeStateStatus": "BLOCKED", "reviewDecision": "REVIEW_REQUIRED",
            "latestReviews": [], "statusCheckRollup": [{"name": "main-guard", "conclusion": "SUCCESS"}]}
    base.update(kw)
    return base


def row(**kw):
    r = {"draft": False, "review_decision": "REVIEW_REQUIRED", "merge_state": "BLOCKED", "mergeable": "MERGEABLE",
         "ci": "pass", "lane": "M", "lanes": {"lean/X.lean": "M"},
         "verdict": {"security": [], "blocking": [], "to_read": ["read it"], "follow_ups": [], "human": []}}
    r.update(kw)
    return r


class PureTest(unittest.TestCase):
    def test_ci_from_rollup(self):
        p = pr(1, "a" * 40)
        self.assertEqual(Q.ci_from_rollup(p, {}), "pass")
        self.assertEqual(Q.ci_from_rollup(p, {"a" * 40: [{"id": 1}]}), "approval")
        self.assertEqual(Q.ci_from_rollup(dict(p, statusCheckRollup=[]), {}), "none")
        self.assertEqual(Q.ci_from_rollup(dict(p, statusCheckRollup=[{"conclusion": "FAILURE"}]), {}), "fail")
        self.assertEqual(Q.ci_from_rollup(dict(p, statusCheckRollup=[{"status": "IN_PROGRESS"}]), {}), "pending")

    def test_buckets(self):
        self.assertEqual(Q.bucket(row())[0], "review")
        self.assertEqual(Q.bucket(row(review_decision="APPROVED"))[0], "merge")
        behind = Q.bucket(row(review_decision="APPROVED", merge_state="BEHIND"))
        self.assertEqual(behind[0], "merge")
        self.assertIn("update the branch", behind[1][-1])
        self.assertEqual(Q.bucket(row(review_decision="CHANGES_REQUESTED"))[0], "author")
        self.assertEqual(Q.bucket(row(merge_state="DIRTY"))[0], "author")
        self.assertEqual(Q.bucket(row(ci="fail"))[0], "author")
        blocked = row(verdict=dict(row()["verdict"], blocking=["worked examples missing from AUDIT_DECLS: x"]))
        self.assertEqual(Q.bucket(blocked)[0], "author")
        ci_only = row(ci="approval", verdict=dict(row()["verdict"], blocking=["CI has not run"]))
        self.assertEqual(Q.bucket(ci_only), ("ci", ["no workflow or script touched: safe to approve"]))
        code = row(ci="approval", lanes={"scripts/x.py": "C"}, lane="C")
        self.assertTrue(Q.bucket(code)[1][0].startswith("touches code"))
        self.assertEqual(Q.bucket(row(lane="G", lanes={"verify.py": "G"}))[0], "owner")
        self.assertEqual(Q.bucket(row(draft=True))[0], "draft")

    def test_merge_batch_and_hot_files(self):
        rows = {1: row(bucket="merge", created="1"), 2: row(bucket="review", created="2"),
                3: row(bucket="review", created="3"), 4: row(bucket="author", created="0")}
        pairs = {(1, 2): ["lean/Examples.lean"], (2, 3): ["verify.py", "lean/Examples.lean"]}
        self.assertEqual(Q.merge_batch(rows, pairs), [1, 3])
        self.assertEqual(Q.hot_files(pairs), [("lean/Examples.lean", 2), ("verify.py", 1)])


class LocalQueueTest(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        repo = self.repo = Path(self.tmp.name) / "repo"
        repo.mkdir()
        git(repo, "init", "-q", "-b", "main")
        git(repo, "config", "user.email", "t@example.invalid")
        git(repo, "config", "user.name", "t")
        write(repo, "verify.py", VERIFY)
        write(repo, "README.md", "# readme\n")
        write(repo, "docs/A.md", "a\n")
        git(repo, "add", "-A")
        git(repo, "commit", "-q", "-m", "base")
        self.heads = {}
        for n, (path, text) in {1: ("README.md", "# readme\nline a\n"),
                                2: ("README.md", "# readme\nline b\n"),
                                3: ("docs/A.md", "a\nmore\n")}.items():
            git(repo, "checkout", "-q", "-b", f"pr{n}", "main")
            write(repo, path, text)
            git(repo, "commit", "-qam", f"pr {n}")
            self.heads[n] = f"pr{n}"
        git(repo, "checkout", "-q", "main")

    def tearDown(self):
        self.tmp.cleanup()

    def test_conflicts_buckets_and_render(self):
        shas = {n: git(self.repo, "rev-parse", h).strip() for n, h in self.heads.items()}
        prs = [pr(1, shas[1], reviewDecision="APPROVED"), pr(2, shas[2], author="me"),
               pr(3, shas[3], statusCheckRollup=[])]
        waiting = {shas[3]: [{"id": 9, "url": "https://example.invalid/run/9", "name": "guard"}]}
        q = Q.analyze(str(self.repo), "main", self.heads, prs, waiting, "me", now=NOW)
        self.assertEqual(set(q["pairs"]), {"1-2"})
        self.assertEqual(q["pairs"]["1-2"], ["README.md"])
        rows = q["rows"]
        self.assertEqual(rows[1]["bucket"], "merge")
        self.assertEqual(rows[2]["bucket"], "review")
        self.assertTrue(rows[2]["yours"])
        self.assertEqual(rows[3]["bucket"], "ci")
        self.assertEqual(rows[1]["conflicts_with"], [2])
        self.assertEqual(q["merge_batch"], [1, 3])
        md = Q.render(q, "owner/repo", "abc1234567")
        self.assertIn("Ready to merge: **1**", md)
        self.assertIn("- yours (someone else must review): #2", md)
        self.assertIn("- CI runs safe to approve (no code touched): #3", md)
        self.assertIn("`README.md`: 1 pair", md)
        self.assertIn("without a rebase, most advanced first: #1, #3", md)

    def test_drop_refs(self):
        git(self.repo, "update-ref", "refs/queue/pr/1", "pr1")
        Q.drop_refs(str(self.repo))
        self.assertEqual(git(self.repo, "for-each-ref", "refs/queue").strip(), "")


if __name__ == "__main__":
    unittest.main()
