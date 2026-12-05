"""UTF-8 stdout/stderr for the repository CLIs, whatever the console code page.

When output goes to a pipe on Windows, Python encodes it with the locale codec (cp936,
cp1252, ...). Lean statements, Chinese summaries and symbols such as `≤` or `√` then
either crash the script with UnicodeEncodeError or reach the reader in a codec it does
not expect. Call `configure_stdio()` once at the CLI entry point.
"""
from __future__ import annotations

import sys


def configure_stdio() -> None:
    """Switch stdout/stderr to UTF-8 and never crash on output."""
    for stream in (sys.stdout, sys.stderr):
        reconfigure = getattr(stream, "reconfigure", None)
        if reconfigure is None:
            continue
        try:
            reconfigure(encoding="utf-8", errors="replace")
        except (ValueError, OSError):
            pass
