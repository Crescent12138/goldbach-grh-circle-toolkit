#!/usr/bin/env python3
"""Tests for lockless Git-ref Lean signature verification in scripts/check_api_signatures.py."""
from __future__ import annotations

import shutil
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[1]
CHECKER = REPO_ROOT / "scripts" / "check_api_signatures.py"
GUARD = REPO_ROOT / ".github" / "scripts" / "main_guard.py"


class ApiSignatureLocklessTest(unittest.TestCase):
    def _make_git_fixture(self) -> Path:
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        root = Path(tmp.name)
        (root / ".github" / "scripts").mkdir(parents=True)
        (root / "scripts").mkdir(parents=True)
        (root / "lean" / "GoldbachCircleToolkit").mkdir(parents=True)
        shutil.copy2(GUARD, root / ".github" / "scripts" / "main_guard.py")
        shutil.copy2(CHECKER, root / "scripts" / "check_api_signatures.py")

        (root / "lean" / "GoldbachCircleToolkit" / "SampleKit.lean").write_bytes(
            (
                "import Mathlib\n"
                "namespace GoldbachCircleToolkit\n"
                "section Basics\n"
                "variable (N : Nat)\n"
                "/-- Docstring comment changes must not invalidate the signature hash. -/\n"
                "theorem sample_bound (hN : 2 <= N) : 1 <= N := by omega\n"
                "private lemma helper_priv : True := trivial\n"
                "end Basics\n"
                "end GoldbachCircleToolkit\n"
            ).encode("utf-8")
        )
        (root / "verify.py").write_bytes(
            (
                'AUDIT_DECLS = [\n'
                '    "GoldbachCircleToolkit.sample_bound",\n'
                ']\n'
            ).encode("utf-8")
        )
        subprocess.run(["git", "init", "-q"], cwd=root, check=True)
        subprocess.run(["git", "config", "user.email", "test@example.com"], cwd=root, check=True)
        subprocess.run(["git", "config", "user.name", "Test"], cwd=root, check=True)
        subprocess.run(["git", "add", "."], cwd=root, check=True)
        subprocess.run(["git", "commit", "-q", "-m", "baseline"], cwd=root, check=True)
        return root

    def _run(self, root: Path, *extra: str) -> subprocess.CompletedProcess[str]:
        return subprocess.run(
            [sys.executable, str(root / "scripts" / "check_api_signatures.py"), "--root", str(root), *extra],
            capture_output=True,
            text=True,
            encoding="utf-8",
        )

    def test_live_repository_signatures_pass_without_lockfile(self) -> None:
        """Live repository passes lockless check with zero committed lockfile."""
        self.assertFalse((REPO_ROOT / "lean" / "api_signatures.lock.json").exists())
        res = subprocess.run(
            [sys.executable, str(CHECKER)],
            cwd=REPO_ROOT,
            capture_output=True,
            text=True,
            encoding="utf-8",
        )
        self.assertEqual(res.returncode, 0, res.stdout + res.stderr)
        self.assertIn("PASS: Lean API signatures verified", res.stdout)

    def test_comment_and_proof_body_edits_preserve_signature_hash(self) -> None:
        root = self._make_git_fixture()
        (root / "lean" / "GoldbachCircleToolkit" / "SampleKit.lean").write_bytes(
            (
                "import Mathlib\n"
                "namespace GoldbachCircleToolkit\n"
                "section Basics\n"
                "variable (N : Nat)\n"
                "/-- Reworded docstring and reformatted proof tactics! -/\n"
                "theorem   sample_bound   (hN : 2 <= N) :\n"
                "    1 <= N := by\n"
                "  exact Nat.le_trans (by decide) hN\n"
                "end Basics\n"
                "end GoldbachCircleToolkit\n"
            ).encode("utf-8")
        )
        res = self._run(root)
        self.assertEqual(res.returncode, 0, res.stdout + res.stderr)

    def test_additive_new_declaration_passes_automatically_with_zero_lockfile(self) -> None:
        """Concurrent PRs adding new Lean declarations pass without touching any lockfile."""
        root = self._make_git_fixture()
        kit = root / "lean" / "GoldbachCircleToolkit" / "SampleKit.lean"
        kit.write_bytes(
            kit.read_bytes().replace(
                b"end GoldbachCircleToolkit",
                b"theorem brand_new_lemma : True := trivial\nend GoldbachCircleToolkit",
            )
        )
        res = self._run(root)
        self.assertEqual(res.returncode, 0, res.stdout + res.stderr)
        self.assertIn("+1 additive", res.stdout)

    def test_weakening_theorem_conclusion_is_blocked(self) -> None:
        root = self._make_git_fixture()
        kit = root / "lean" / "GoldbachCircleToolkit" / "SampleKit.lean"
        kit.write_bytes(kit.read_bytes().replace(b": 1 <= N :=", b": 0 <= N :="))

        res = self._run(root)
        self.assertEqual(res.returncode, 1)
        self.assertIn("[SIGNATURE_CHANGED]", res.stderr)

    def test_section_variable_vacuous_hypothesis_poisoning_is_blocked(self) -> None:
        root = self._make_git_fixture()
        kit = root / "lean" / "GoldbachCircleToolkit" / "SampleKit.lean"
        kit.write_bytes(kit.read_bytes().replace(b"variable (N : Nat)", b"variable (N : Nat) (hFalse : False)"))

        res = self._run(root)
        self.assertEqual(res.returncode, 1)
        self.assertIn("[SIGNATURE_CHANGED]", res.stderr)
        self.assertIn("GoldbachCircleToolkit.sample_bound", res.stderr)

    def test_dropping_entry_from_audit_decls_is_blocked_while_auto_discovery_upgrade_passes(self) -> None:
        root = self._make_git_fixture()
        (root / "verify.py").write_bytes(b"AUDIT_DECLS = []\n")
        res = self._run(root)
        self.assertEqual(res.returncode, 1)
        self.assertIn("[AUDIT_DECL_REMOVED]", res.stderr)

        # Upgrading verify.py to auto-enumerate declarations (removing AUDIT_DECLS altogether) passes cleanly
        (root / "verify.py").write_bytes(b"# Automatic Lean.collectAxioms enumeration\n")
        res_auto = self._run(root)
        self.assertEqual(res_auto.returncode, 0, res_auto.stdout + res_auto.stderr)
        self.assertIn("auto-discovered module declarations", res_auto.stdout)

    def test_optional_external_snapshot_roundtrip(self) -> None:
        root = self._make_git_fixture()
        snap_dir = tempfile.TemporaryDirectory()
        self.addCleanup(snap_dir.cleanup)
        snap = Path(snap_dir.name) / "release_sigs.json"
        self.assertEqual(self._run(root, "--write-lock", str(snap)).returncode, 0)
        self.assertEqual(self._run(root, "--lock", str(snap)).returncode, 0)

        kit = root / "lean" / "GoldbachCircleToolkit" / "SampleKit.lean"
        kit.write_bytes(kit.read_bytes().replace(b"theorem sample_bound", b"private theorem sample_bound"))
        bad = self._run(root, "--lock", str(snap))
        self.assertEqual(bad.returncode, 1)
        self.assertIn("[REMOVED_DECL]", bad.stderr)


if __name__ == "__main__":
    unittest.main()
