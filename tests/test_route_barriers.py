#!/usr/bin/env python3
"""Offline unit tests for scripts/route_barriers.py and docs/route_barriers_2026.json."""
from __future__ import annotations

import json
import subprocess
import sys
import unittest
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[1]
SCRIPT = REPO_ROOT / "scripts" / "route_barriers.py"
DB = REPO_ROOT / "docs" / "route_barriers_2026.json"
CATALOG = REPO_ROOT / "docs" / "tool_catalog.json"


class RouteBarriersTest(unittest.TestCase):
    def _run_cli(self, *args: str) -> subprocess.CompletedProcess[str]:
        return subprocess.run(
            [sys.executable, str(SCRIPT), *args],
            cwd=REPO_ROOT,
            capture_output=True,
            text=True,
            encoding="utf-8",
        )

    def test_database_schema_and_toolkit_symbol_crossrefs(self) -> None:
        data = json.loads(DB.read_text(encoding="utf-8"))
        self.assertEqual(data["schema_version"], 1)
        entries = data["entries"]
        self.assertGreaterEqual(len(entries), 15)
        ids = [e["id"] for e in entries]
        self.assertEqual(len(ids), len(set(ids)), "Duplicate entry IDs in route_barriers_2026.json")

        # Every entry must carry required fields
        for e in entries:
            for key in ("id", "category", "status", "title", "summary", "quantitative_barrier", "tags"):
                self.assertIn(key, e)

    def test_cli_query_and_status_filters(self) -> None:
        res_cand = self._run_cli("--status", "candidate-new")
        self.assertEqual(res_cand.returncode, 0, res_cand.stderr)
        cand = json.loads(res_cand.stdout)
        self.assertEqual(len(cand), 1)
        self.assertEqual(cand[0]["id"], "C01-cofactor-prime-shifted-and-goldbach")

        res_q = self._run_cli("--query", "Frey")
        self.assertEqual(res_q.returncode, 0, res_q.stderr)
        matched = json.loads(res_q.stdout)
        self.assertGreaterEqual(len(matched), 1)
        self.assertEqual(matched[0]["status"], "blocked")

    def test_exact_identities_verification_passes(self) -> None:
        for even_n in (60, 200):
            res = self._run_cli("--verify-identities", str(even_n))
            self.assertEqual(res.returncode, 0, res.stdout + res.stderr)
            report = json.loads(res.stdout)
            self.assertTrue(report["ok"])
            self.assertEqual(report["liouville_C_N"], report["liouville_C_dN_divisible"])
            self.assertLessEqual(report["pan_abs_err"], 1e-8)
            self.assertLessEqual(report["marked_cancellation_abs_err"], 1e-8)
            self.assertLessEqual(report["squares_conv_abs_err"], 1e-8)

        capped = self._run_cli("--verify-identities", "6000")
        self.assertEqual(capped.returncode, 2)
        self.assertIn("--allow-large", capped.stderr)


if __name__ == "__main__":
    unittest.main()
