#!/usr/bin/env python3
"""Offline unit tests for scripts/snapshot_rankings.py."""
from __future__ import annotations

import json
import shutil
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[1]
SCRIPT = REPO_ROOT / "scripts" / "snapshot_rankings.py"
if str(REPO_ROOT / "scripts") not in sys.path:
    sys.path.insert(0, str(REPO_ROOT / "scripts"))

import snapshot_rankings as sr  # noqa: E402


class SnapshotRankingsTest(unittest.TestCase):
    def _make_fixture(self) -> tuple[Path, Path]:
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        base = Path(tmp.name)
        tk = base / "toolkit"
        up = base / "upstream"
        (tk / "lean" / "GoldbachCircleToolkit").mkdir(parents=True)
        (tk / "docs").mkdir(parents=True)
        (tk / "scripts").mkdir(parents=True)
        for dep in ("audit_statements.py", "lemma_index.py"):
            shutil.copy2(REPO_ROOT / "scripts" / dep, tk / "scripts" / dep)
        (up / "lean" / "Conjectures" / "Cuts").mkdir(parents=True)
        (up / "lean" / "Conjectures" / "Goldbach").mkdir(parents=True)

        # CoreKit: unbounded distinct theorems, imported by HigherKit, and copied by statement in upstream
        core_theorems = [
            "theorem core_sobolev_envelope (X H Q : ℕ) (hQ : 2 ≤ Q) : X + H ≤ X + H + Q := by omega",
            "theorem core_parseval_grid (N : ℕ) (f : ℕ → ℝ) (hN : 1 ≤ N) : (0 : ℝ) ≤ (N : ℝ) ^ 2 := by positivity",
            # Generic helper name (`mul_conj`) that also appears in upstream with a DIFFERENT statement or as a call
            "theorem mul_conj (a b : ℕ) (hab : a ≤ b) : b - a + a = b := by omega",
        ]
        (tk / "lean" / "GoldbachCircleToolkit" / "CoreKit.lean").write_text(
            "import Mathlib\n" + "\n".join(core_theorems) + "\n",
            encoding="utf-8",
            newline="\n",
        )

        # PaddedCollisionKit: shares bare identifier `mul_conj` in body + 30 duplicate trivial aliases (must NOT inflate!)
        (tk / "lean" / "GoldbachCircleToolkit" / "PaddedCollisionKit.lean").write_text(
            "import Mathlib\n"
            "theorem mul_conj (x : ℕ) : x + 0 = x := by simp\n"
            + "\n".join(f"theorem padded_alias_{k} : True := trivial\n-- padding line {k}" for k in range(30))
            + "\n",
            encoding="utf-8",
            newline="\n",
        )

        # HigherKit: imports CoreKit + has an intentional V2 vacuous-range statement to test HIGH hygiene audit!
        (tk / "lean" / "GoldbachCircleToolkit" / "HigherKit.lean").write_text(
            "import Mathlib\nimport GoldbachCircleToolkit.CoreKit\n"
            "theorem higher_unbounded (n m : ℕ) (h : n ≤ m) : n + 1 ≤ m + 1 := by omega\n"
            "theorem higher_bad_vacuous : ∀ x : ℕ, 100 ≤ x → x ≤ 50 → x = 0 := by omega\n",
            encoding="utf-8",
            newline="\n",
        )

        # FrontierKit: 0 upstream hits, 0 internal deps, but frontier_exempt=True in catalog
        (tk / "lean" / "GoldbachCircleToolkit" / "FrontierKit.lean").write_text(
            "import Mathlib\ntheorem frontier_seed (n : ℕ) : n ≤ n + 1 := by omega\n",
            encoding="utf-8",
            newline="\n",
        )

        (tk / "lean" / "Examples.lean").write_text(
            "import GoldbachCircleToolkit.CoreKit\nimport GoldbachCircleToolkit.HigherKit\n"
            "theorem demo1 : 1 + 2 ≤ 1 + 2 + 3 := core_sobolev_envelope 1 2 3 (by decide)\n"
            "theorem demo2 : 1 + 1 ≤ 2 + 1 := higher_unbounded 1 2 (by decide)\n",
            encoding="utf-8",
            newline="\n",
        )
        (tk / "docs" / "tool_catalog.json").write_text(
            json.dumps(
                {
                    "schema_version": 1,
                    "entries": [
                        {
                            "id": "CoreKit",
                            "kind": "lean",
                            "path": "lean/GoldbachCircleToolkit/CoreKit.lean",
                            "symbols": ["core_sobolev_envelope"],
                        },
                        {
                            "id": "PaddedCollisionKit",
                            "kind": "lean",
                            "path": "lean/GoldbachCircleToolkit/PaddedCollisionKit.lean",
                            "symbols": ["mul_conj"],
                        },
                        {
                            "id": "HigherKit",
                            "kind": "lean",
                            "path": "lean/GoldbachCircleToolkit/HigherKit.lean",
                            "symbols": ["higher_unbounded"],
                        },
                        {
                            "id": "FrontierKit",
                            "kind": "lean",
                            "path": "lean/GoldbachCircleToolkit/FrontierKit.lean",
                            "symbols": ["frontier_seed"],
                            "frontier_exempt": True,
                        },
                    ],
                }
            )
            + "\n",
            encoding="utf-8",
            newline="\n",
        )

        # Upstream file 1 & 2: verified statement copies of CoreKit's headline theorem
        (up / "lean" / "Conjectures" / "Goldbach" / "SharedEnvelope.lean").write_text(
            "import Mathlib\n"
            "theorem core_sobolev_envelope (X H Q : ℕ) (hQ : 2 ≤ Q) : X + H ≤ X + H + Q := by omega\n",
            encoding="utf-8",
            newline="\n",
        )
        (up / "lean" / "Conjectures" / "Cuts" / "Task000000000001.lean").write_text(
            "import Mathlib\n"
            "theorem core_sobolev_envelope (X H Q : ℕ) (hQ : 2 ≤ Q) : X + H ≤ X + H + Q := by omega\n",
            encoding="utf-8",
            newline="\n",
        )
        # Upstream file 3: imports SharedEnvelope (transitive copy importer of CoreKit!)
        (up / "lean" / "Conjectures" / "Cuts" / "Task000000000002.lean").write_text(
            "import Conjectures.Goldbach.SharedEnvelope\n"
            "theorem task_goal (n : ℕ) : n + 1 ≤ n + 1 + 2 := core_sobolev_envelope n 1 2 (by decide)\n",
            encoding="utf-8",
            newline="\n",
        )
        # Upstream file 4: uses bare Mathlib `mul_conj` identifier in a proof — MUST NOT match PaddedCollisionKit!
        (up / "lean" / "Conjectures" / "Cuts" / "Task000000000003.lean").write_text(
            "import Mathlib\n"
            "theorem unrelated_complex (z : ℂ) : z * star z = Complex.normSq z := by\n"
            "  have _h := Complex.mul_conj z\n  simpa using _h\n",
            encoding="utf-8",
            newline="\n",
        )
        return tk, up

    def test_statement_verified_matching_hygiene_anti_inflation_and_frontier_exemption(self) -> None:
        tk, up = self._make_fixture()
        snap1 = sr.compute_snapshot(tk, upstream_root=up)
        by_id1 = {r["id"]: r for r in snap1["rankings"]}

        # 1. CoreKit gets 2 statement copies + 1 copy importer = 3 verified upstream files -> Tier S
        self.assertEqual(by_id1["CoreKit"]["upstream_statement_copies"], 2)
        self.assertEqual(by_id1["CoreKit"]["upstream_copy_importers"], 1)
        self.assertEqual(by_id1["CoreKit"]["upstream_total_files"], 3)
        self.assertEqual(by_id1["CoreKit"]["tier"], "S")

        # 2. PaddedCollisionKit gets ZERO false-positive hits from `Complex.mul_conj` and low substance despite 30 aliases
        self.assertEqual(by_id1["PaddedCollisionKit"]["upstream_total_files"], 0)
        self.assertLessEqual(by_id1["PaddedCollisionKit"]["distinct_unbounded_theorems"], 1)
        self.assertLess(by_id1["PaddedCollisionKit"]["substance_score"], 5.0)

        # 3. HigherKit's `x / 0 = 0` triggers real `audit_statements` HIGH finding -> penalizes hygiene_score
        self.assertGreaterEqual(by_id1["HigherKit"]["audit_high"], 1)
        self.assertLess(by_id1["HigherKit"]["hygiene_score"], 10.0)

        # 4. Second cycle: PaddedCollisionKit becomes archive_candidate (Tier D), while FrontierKit is exempted!
        snap2 = sr.compute_snapshot(tk, upstream_root=up, previous_snapshot=snap1)
        by_id2 = {r["id"]: r for r in snap2["rankings"]}
        self.assertTrue(by_id2["PaddedCollisionKit"]["archive_candidate"])
        self.assertEqual(by_id2["PaddedCollisionKit"]["tier"], "D")
        self.assertTrue(by_id2["FrontierKit"]["frontier_exempt"])
        self.assertFalse(by_id2["FrontierKit"]["archive_candidate"])
        self.assertNotEqual(by_id2["FrontierKit"]["tier"], "D")

        md = sr.render_markdown(snap2)
        self.assertIn("建议归档", md)
        self.assertIn("前沿储备豁免", md)

    def test_live_repository_cli_produces_valid_snapshot(self) -> None:
        res = subprocess.run(
            [sys.executable, str(SCRIPT), "--format", "json"],
            cwd=REPO_ROOT,
            capture_output=True,
            text=True,
            encoding="utf-8",
        )
        self.assertEqual(res.returncode, 0, res.stderr)
        data = json.loads(res.stdout)
        self.assertEqual(data["schema_version"], 2)
        self.assertGreaterEqual(len(data["rankings"]), 24)


if __name__ == "__main__":
    unittest.main()
