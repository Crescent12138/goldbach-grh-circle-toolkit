#!/usr/bin/env python3
"""Offline unit tests for scripts/snapshot_rankings.py (Phase-2 S-to-D citation grader)."""
from __future__ import annotations

import json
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
        (up / "lean" / "Conjectures" / "Cuts").mkdir(parents=True)
        (up / "lean" / "Conjectures" / "Goldbach").mkdir(parents=True)

        # CoreKit: rich proof body, imported by HigherKit, and inlined in 3 upstream tasks -> Tier S
        core_body = "\n".join(
            [f"theorem core_power_bound_{i} (n : Nat) : n <= n + {i} := by omega" for i in range(1, 9)]
            + [f"-- extra proof depth line {j}" for j in range(1, 5)]
        )
        (tk / "lean" / "GoldbachCircleToolkit" / "CoreKit.lean").write_text(
            "import Mathlib\n" + core_body + "\n" + "\n".join(f"lemma aux_step_{k} : True := trivial" for k in range(40)) + "\n",
            encoding="utf-8",
            newline="\n",
        )
        # HigherKit: imports CoreKit
        (tk / "lean" / "GoldbachCircleToolkit" / "HigherKit.lean").write_text(
            "import Mathlib\nimport GoldbachCircleToolkit.CoreKit\n"
            + "\n".join(f"theorem higher_bridge_thm_{k} : True := trivial" for k in range(6))
            + "\n",
            encoding="utf-8",
            newline="\n",
        )
        # ThinUnusedKit: 1 trivial wrapper, 0 upstream hits, 0 dependents
        (tk / "lean" / "GoldbachCircleToolkit" / "ThinUnusedKit.lean").write_text(
            "import Mathlib\ntheorem thin_unused_wrapper : True := trivial\n",
            encoding="utf-8",
            newline="\n",
        )
        (tk / "lean" / "Examples.lean").write_text(
            "import GoldbachCircleToolkit.CoreKit\nimport GoldbachCircleToolkit.HigherKit\n"
            "theorem demo1 : 1 <= 1 + 1 := core_power_bound_1 1\n"
            "theorem demo2 : True := higher_bridge_thm_1\n",
            encoding="utf-8",
            newline="\n",
        )
        (tk / "docs" / "tool_catalog.json").write_text(
            json.dumps(
                {
                    "schema_version": 1,
                    "entries": [
                        {"id": "CoreKit", "kind": "lean", "path": "lean/GoldbachCircleToolkit/CoreKit.lean", "symbols": ["core_power_bound_1"]},
                        {"id": "HigherKit", "kind": "lean", "path": "lean/GoldbachCircleToolkit/HigherKit.lean", "symbols": ["higher_bridge_thm_1"]},
                        {"id": "ThinUnusedKit", "kind": "lean", "path": "lean/GoldbachCircleToolkit/ThinUnusedKit.lean", "symbols": ["thin_unused_wrapper"]},
                    ],
                }
            )
            + "\n",
            encoding="utf-8",
            newline="\n",
        )

        # Populate 3 upstream merged tasks citing `core_power_bound_1`
        for idx in range(1, 4):
            (up / "lean" / "Conjectures" / "Cuts" / f"Task00000000000{idx}.lean").write_text(
                f"import Mathlib\n-- Inlined from CoreKit\ntheorem use_{idx} := core_power_bound_1\n",
                encoding="utf-8",
                newline="\n",
            )
        return tk, up

    def test_upstream_citations_promote_core_to_tier_s_and_two_cycle_unused_to_tier_d(self) -> None:
        tk, up = self._make_fixture()
        snap1 = sr.compute_snapshot(tk, upstream_root=up)
        by_id1 = {r["id"]: r for r in snap1["rankings"]}
        self.assertEqual(by_id1["CoreKit"]["tier"], "S")
        self.assertEqual(by_id1["CoreKit"]["upstream_task_hits"], 3)
        self.assertEqual(by_id1["CoreKit"]["internal_dependents"], 1)

        # Second cycle with zero usage marks ThinUnusedKit as archive_candidate -> Tier D
        snap2 = sr.compute_snapshot(tk, upstream_root=up, previous_snapshot=snap1)
        by_id2 = {r["id"]: r for r in snap2["rankings"]}
        self.assertTrue(by_id2["ThinUnusedKit"]["archive_candidate"])
        self.assertEqual(by_id2["ThinUnusedKit"]["tier"], "D")

        md = sr.render_markdown(snap2)
        self.assertIn("**S**", md)
        self.assertIn("建议归档", md)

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
        self.assertEqual(data["schema_version"], 1)
        self.assertGreaterEqual(len(data["rankings"]), 24)


if __name__ == "__main__":
    unittest.main()
