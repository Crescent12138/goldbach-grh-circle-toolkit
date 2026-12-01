"""Black-box tests for ``scripts/scan_open_gaps.py``.

The gap-metadata location moved upstream (`gaps.json` -> `research/gaps.json`)
without a compatibility symlink, so these tests pin the contract a caller now
depends on: probe both layouts, honour an explicit ``--gaps``, and fail with a
diagnosable message instead of a bare traceback.

Every case runs the script as a subprocess against a throwaway checkout fixture,
so nothing here depends on a real ``goldbach-proofs`` clone.
"""
import json
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[1]
SCRIPT_PATH = REPO_ROOT / "scripts" / "scan_open_gaps.py"

GAPS_LEGACY = [
    {"id": "L-goldbach-root", "file": "lean/Conjectures/Present.lean", "imports": ["Mathlib"]},
    {"id": "L-goldbach-missing", "file": "lean/Conjectures/Absent.lean", "imports": ["Mathlib"]},
    {"id": "L-goldbach-cut-deadbeef", "file": "lean/Conjectures/Cuts/Absent.lean", "imports": []},
]
GAPS_MOVED = [
    {"id": "L-goldbach-moved", "file": "lean/Conjectures/Absent.lean", "imports": ["Mathlib"]},
]


class ScanOpenGapsTest(unittest.TestCase):
    """Pins the CLI contract for both metadata layouts."""

    def setUp(self) -> None:
        self._tmp = tempfile.TemporaryDirectory()
        self.repo = Path(self._tmp.name)
        (self.repo / "lean" / "Conjectures").mkdir(parents=True)
        (self.repo / "lean" / "Conjectures" / "Present.lean").write_text(
            "import Mathlib\nimport Conjectures.Helper\n", encoding="utf-8"
        )
        (self.repo / "lean" / "Conjectures" / "Helper.lean").write_text(
            "import Mathlib\n", encoding="utf-8"
        )

    def tearDown(self) -> None:
        self._tmp.cleanup()

    def write_gaps(self, relative: str, payload) -> Path:
        path = self.repo / relative
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(json.dumps(payload if isinstance(payload, dict) else {"gaps": payload}), encoding="utf-8")
        return path

    def run_cli(self, *args: str) -> subprocess.CompletedProcess:
        with tempfile.TemporaryDirectory() as working_dir:
            return subprocess.run(
                [sys.executable, str(SCRIPT_PATH), *args],
                cwd=working_dir,
                capture_output=True,
                text=True,
            )

    def test_detects_moved_research_gaps_layout(self):
        """A checkout with only research/gaps.json is scanned, not crashed on."""
        self.write_gaps("research/gaps.json", GAPS_MOVED)
        completed = self.run_cli("--repo", str(self.repo))
        self.assertEqual(completed.returncode, 0, msg=completed.stderr)
        self.assertIn("research/gaps.json", completed.stdout)
        self.assertIn("L-goldbach-moved", completed.stdout)
        self.assertNotIn("Traceback", completed.stderr)

    def test_root_layout_still_wins_when_both_exist(self):
        """Legacy root metadata keeps precedence so older checkouts behave as before."""
        self.write_gaps("gaps.json", GAPS_LEGACY)
        self.write_gaps("research/gaps.json", GAPS_MOVED)
        completed = self.run_cli("--repo", str(self.repo))
        self.assertEqual(completed.returncode, 0, msg=completed.stderr)
        self.assertIn("Gap metadata: gaps.json", completed.stdout)
        self.assertIn("L-goldbach-missing", completed.stdout)
        self.assertNotIn("L-goldbach-moved", completed.stdout)

    def test_explicit_gaps_flag_overrides_probing(self):
        """--gaps points at any readable metadata file, including an unusual name."""
        self.write_gaps("gaps.json", GAPS_LEGACY)
        custom = self.write_gaps("meta/custom.json", GAPS_MOVED)
        completed = self.run_cli("--repo", str(self.repo), "--gaps", str(custom))
        self.assertEqual(completed.returncode, 0, msg=completed.stderr)
        self.assertIn("L-goldbach-moved", completed.stdout)
        self.assertNotIn("L-goldbach-missing", completed.stdout)

    def test_cut_tasks_are_hidden_by_default_and_shown_on_request(self):
        """The --include-cuts switch still controls whether cut ids are listed."""
        self.write_gaps("research/gaps.json", GAPS_LEGACY)
        without = self.run_cli("--repo", str(self.repo))
        self.assertNotIn("L-goldbach-cut-deadbeef", without.stdout)
        with_cuts = self.run_cli("--repo", str(self.repo), "--include-cuts")
        self.assertIn("L-goldbach-cut-deadbeef", with_cuts.stdout)

    def test_missing_metadata_exits_nonzero_without_traceback(self):
        """With neither layout present the failure names both probed paths."""
        completed = self.run_cli("--repo", str(self.repo))
        self.assertNotEqual(completed.returncode, 0)
        self.assertNotIn("Traceback", completed.stderr)
        self.assertIn("gaps.json", completed.stderr)
        self.assertIn("research/gaps.json", completed.stderr)
        self.assertIn("--gaps", completed.stderr)

    def test_unreadable_explicit_gaps_path_exits_nonzero(self):
        """A --gaps path that does not exist is reported, not silently ignored."""
        completed = self.run_cli("--repo", str(self.repo), "--gaps", str(self.repo / "nope.json"))
        self.assertNotEqual(completed.returncode, 0)
        self.assertIn("nope.json", completed.stderr)
        self.assertNotIn("Traceback", completed.stderr)

    def test_check_module_mode_is_unaffected(self):
        """The import-closure branch does not touch gap metadata at all."""
        completed = self.run_cli("--repo", str(self.repo), "--check-module", "Conjectures.Present")
        self.assertEqual(completed.returncode, 0, msg=completed.stderr)
        self.assertIn("1 Conjectures.* transitive imports", completed.stdout)
        self.assertIn("Conjectures.Helper", completed.stdout)


if __name__ == "__main__":
    unittest.main()
