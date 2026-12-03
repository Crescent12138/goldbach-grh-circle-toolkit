#!/usr/bin/env python3
"""CLIs must print UTF-8 even when the console codec cannot encode their output.

On Windows a piped stdout uses the locale codec (cp936, cp1252, ...). Forcing cp1252
here reproduces that on any platform: before `scripts/utf8_stdio.py`, route_barriers
died with UnicodeEncodeError on its own database text.

Run from the repository root:
  python -m unittest discover -s tests -p test_utf8_stdio.py -v
"""
from __future__ import annotations

import json
import os
import subprocess
import sys
import unittest
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[1]


class Utf8StdioTest(unittest.TestCase):
    def test_route_barriers_survives_cp1252_console(self) -> None:
        script = [sys.executable, str(REPO_ROOT / "scripts" / "route_barriers.py")]
        module = [sys.executable, "-m", "scripts.route_barriers"]  # helper import must work here too
        for entry in (script, module):
            for encoding in ("cp1252", "utf-8"):
                with self.subTest(entry=entry[1], encoding=encoding):
                    res = subprocess.run(
                        [*entry, "--status", "candidate-new"],
                        cwd=REPO_ROOT,
                        env=dict(os.environ, PYTHONIOENCODING=encoding),
                        capture_output=True,
                    )
                    self.assertEqual(res.returncode, 0, res.stderr.decode("utf-8", "replace"))
                    rows = json.loads(res.stdout.decode("utf-8"))
                    self.assertTrue(any(not s.isascii() for s in json.dumps(rows, ensure_ascii=False)))


if __name__ == "__main__":
    unittest.main()
