#!/usr/bin/env python3
"""Offline tests for scripts/create_backup_bundle.py."""
from __future__ import annotations

import importlib.util
import json
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path
from unittest import mock

REPO_ROOT = Path(__file__).resolve().parents[1]
SCRIPT = REPO_ROOT / "scripts" / "create_backup_bundle.py"


def _load_mod():
    spec = importlib.util.spec_from_file_location("create_backup_bundle_mod", SCRIPT)
    assert spec and spec.loader
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


class CreateBackupBundleTest(unittest.TestCase):
    def test_create_and_verify_manifest_roundtrip_and_tamper_detection(self) -> None:
        mod = _load_mod()
        with tempfile.TemporaryDirectory() as td:
            base = Path(td)
            repo = base / "sample_repo"
            repo.mkdir(parents=True)
            (repo / "Hello.lean").write_bytes(b"theorem ok : True := trivial\n")
            out_dir = base / "cold_backups"

            fake_sha = "a" * 40

            def fake_check_output(cmd, stderr=None, text=False, encoding=None):
                if "rev-parse" in cmd:
                    return fake_sha + "\n"
                if "ls-files" in cmd:
                    return b"Hello.lean\x00"
                raise AssertionError(f"unexpected check_output: {cmd}")

            def fake_run(cmd, check=True, capture_output=True, text=True):
                if "bundle" in cmd and "create" in cmd:
                    bundle_target = Path(cmd[cmd.index("create") + 1])
                    bundle_target.write_bytes(b"FAKE-GIT-BUNDLE-PAYLOAD\n")
                return subprocess.CompletedProcess(cmd, 0, "", "")

            with mock.patch.object(mod.subprocess, "check_output", side_effect=fake_check_output):
                with mock.patch.object(mod.subprocess, "run", side_effect=fake_run):
                    rc = mod.main(["--root", str(repo), "--out", str(out_dir)])
            self.assertEqual(rc, 0)

            manifests = list(out_dir.glob("*.manifest.json"))
            self.assertEqual(len(manifests), 1)
            data = json.loads(manifests[0].read_text(encoding="utf-8"))
            self.assertEqual(data["head_sha"], fake_sha)
            self.assertEqual(data["tracked_files_count"], 1)

            ver = subprocess.run(
                [sys.executable, str(SCRIPT), "--verify-manifest", str(manifests[0])],
                capture_output=True,
                text=True,
                encoding="utf-8",
            )
            self.assertEqual(ver.returncode, 0, ver.stdout + ver.stderr)
            self.assertIn("PASS: Verified backup bundle", ver.stdout)

            bundle_path = out_dir / data["bundle_filename"]
            bundle_path.write_bytes(bundle_path.read_bytes() + b"tamper")
            bad = subprocess.run(
                [sys.executable, str(SCRIPT), "--verify-manifest", str(manifests[0])],
                capture_output=True,
                text=True,
                encoding="utf-8",
            )
            self.assertEqual(bad.returncode, 1)
            self.assertIn("mismatch", bad.stderr)

    def test_refuses_in_repo_output_directory(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            repo = Path(td) / "sample_repo"
            repo.mkdir(parents=True)
            res = subprocess.run(
                [sys.executable, str(SCRIPT), "--root", str(repo), "--out", str(repo / "backups")],
                capture_output=True,
                text=True,
                encoding="utf-8",
            )
            self.assertEqual(res.returncode, 2)
            self.assertIn("must point outside the repository", res.stderr)


if __name__ == "__main__":
    unittest.main()
