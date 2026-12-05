#!/usr/bin/env python3
"""Offline unit tests for scripts/lit_fetch.py (zero real network access)."""
from __future__ import annotations

import contextlib
import hashlib
import io
import json
import sys
import tempfile
import unittest
from pathlib import Path
from unittest import mock

REPO_ROOT = Path(__file__).resolve().parents[1]
SCRIPTS_DIR = REPO_ROOT / "scripts"
if str(SCRIPTS_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPTS_DIR))

import lit_fetch  # noqa: E402


def _write_json(path: Path, obj: dict) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(obj, ensure_ascii=False, indent=2) + "\n", encoding="utf-8", newline="\n")


class _FakeResponse:
    def __init__(self, payload: bytes) -> None:
        self._payload = payload

    def read(self) -> bytes:
        return self._payload

    def __enter__(self) -> _FakeResponse:
        return self

    def __exit__(self, *args: object) -> None:
        return None


class LitFetchTest(unittest.TestCase):
    def test_plan_priority_and_safe_output_guard(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            payload = b"% fake tex archive"
            good_sha = hashlib.sha256(payload).hexdigest()
            _write_json(
                root / "docs/literature/index.d/demo-2026-paper.json",
                {
                    "schema_version": 1,
                    "id": "demo-2026-paper",
                    "title": "Demo Paper",
                    "venue": "arXiv",
                    "digest_path": "docs/literature/digests/demo-2026-paper.md",
                    "identifiers": {"arxiv_base": "2601.00001"},
                    "acquisition": {
                        "access": "open_access",
                        "text_provenance": "latex_src",
                        "preferred_source": "latex_src",
                        "copyright_note": "OA test",
                        "sources": [
                            {"kind": "oa_pdf", "url": "https://arxiv.org/pdf/2601.00001.pdf"},
                            {"kind": "latex_src", "url": "https://arxiv.org/e-print/2601.00001", "sha256": good_sha},
                        ],
                    },
                },
            )

            # 1. Offline plan prefers latex_src over oa_pdf
            out = io.StringIO()
            with contextlib.redirect_stdout(out):
                rc = lit_fetch.main(["--root", str(root), "--id", "demo-2026-paper"])
            self.assertEqual(rc, 0)
            plan = json.loads(out.getvalue())
            self.assertEqual(plan["selected_source"]["kind"], "latex_src")
            self.assertEqual(plan["status"], "READY_TO_FETCH")

            # 2. Refuses to download into tracked docs/ directory
            err = io.StringIO()
            with contextlib.redirect_stderr(err):
                rc = lit_fetch.main(["--root", str(root), "--id", "demo-2026-paper", "--out", str(root / "docs"), "--download"])
            self.assertEqual(rc, 2)

            # 3. Mocked download into .cache/literature succeeds and verifies sha256
            out2 = io.StringIO()
            with mock.patch("urllib.request.urlopen", return_value=_FakeResponse(payload)):
                with contextlib.redirect_stdout(out2):
                    rc = lit_fetch.main(
                        ["--root", str(root), "--id", "demo-2026-paper", "--out", str(root / ".cache/literature"), "--download"]
                    )
            self.assertEqual(rc, 0)
            res = json.loads(out2.getvalue())
            self.assertTrue(res["downloaded"]["sha256_verified"])
            self.assertTrue(Path(res["downloaded"]["file"]).is_file())

            # 4. SHA-256 mismatch aborts cleanly with exit code 1
            err2 = io.StringIO()
            with mock.patch("urllib.request.urlopen", return_value=_FakeResponse(b"tampered bytes")):
                with contextlib.redirect_stderr(err2):
                    rc = lit_fetch.main(
                        ["--root", str(root), "--id", "demo-2026-paper", "--out", str(root / ".cache/literature"), "--download"]
                    )
            self.assertEqual(rc, 1)
            self.assertIn("SHA-256 mismatch", err2.getvalue())


if __name__ == "__main__":
    unittest.main()
