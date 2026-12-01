"""Regression tests for ``scripts/scan_open_gaps.py`` gaps-path resolution (#29).

The scanner used to read only ``<repo>/gaps.json`` while upstream keeps the
metadata at ``<repo>/research/gaps.json``, so the documented invocation died with
a bare traceback on a current checkout.  These tests pin the new contract:
auto-detect both layouts, explicit ``--gaps`` override, and a clean non-zero
exit (no traceback) when nothing is found.
"""
import json
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[1]
SCRIPT_PATH = REPO_ROOT / "scripts" / "scan_open_gaps.py"


def write_gaps(repo: Path, relative: str, gaps: list[dict]) -> Path:
    path = repo / relative
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps({"gaps": gaps}), encoding="utf-8")
    return path


class ScanOpenGapsTest(unittest.TestCase):
    def run_cli(self, *args: str) -> subprocess.CompletedProcess:
        with tempfile.TemporaryDirectory() as working_dir:
            return subprocess.run(
                [sys.executable, str(SCRIPT_PATH), *args],
                cwd=working_dir,
                text=True,
                capture_output=True,
            )

    def test_research_layout_is_detected(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            repo = Path(tmp) / "upstream"
            (repo / "lean" / "Conjectures").mkdir(parents=True)
            write_gaps(
                repo,
                "research/gaps.json",
                [{"id": "L-goldbach-a", "file": "lean/Conjectures/A.lean", "statement": "stmt"}],
            )
            result = self.run_cli("--repo", str(repo))
            self.assertEqual(result.returncode, 0, result.stderr)
            self.assertIn("Total in gaps.json: 1, missing on local checkout: 1", result.stdout)
            self.assertIn("L-goldbach-a", result.stdout)

    def test_root_layout_still_works(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            repo = Path(tmp) / "legacy"
            (repo / "lean").mkdir(parents=True)
            write_gaps(repo, "gaps.json", [{"id": "L-goldbach-b", "file": "lean/X.lean"}])
            result = self.run_cli("--repo", str(repo))
            self.assertEqual(result.returncode, 0, result.stderr)
            self.assertIn("L-goldbach-b", result.stdout)

    def test_explicit_gaps_override(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            repo = Path(tmp) / "upstream"
            repo.mkdir()
            custom = write_gaps(Path(tmp) / "meta", "elsewhere/gaps.json", [{"id": "L-goldbach-c", "file": "nope.lean"}])
            result = self.run_cli("--repo", str(repo), "--gaps", str(custom))
            self.assertEqual(result.returncode, 0, result.stderr)
            self.assertIn("L-goldbach-c", result.stdout)

    def test_missing_gaps_lists_tried_paths_without_traceback(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            repo = Path(tmp) / "empty"
            repo.mkdir()
            result = self.run_cli("--repo", str(repo))
            self.assertEqual(result.returncode, 2)
            self.assertIn("gaps metadata not found", result.stderr)
            self.assertIn("gaps.json", result.stderr)
            self.assertIn("research", result.stderr)
            self.assertNotIn("Traceback", result.stderr)


if __name__ == "__main__":
    unittest.main()
