"""Regression tests for scripts/to_delivery_fragment.py catalog loading (issue #107).

``discover_toolkit_modules()`` uses the order of ``docs/tool_catalog.json`` when it
can, and falls back to sorted disk order otherwise. A catalog that exists but is
unreadable/invalid used to fall back **silently**; it must now warn on stderr.
A valid-JSON-but-wrong-shape catalog (e.g. ``[]``) used to crash at import time
with ``AttributeError``; it now goes through the same warning + fallback path.
"""
import contextlib
import io
import json
import sys
import tempfile
import unittest
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(REPO_ROOT / "scripts"))

import to_delivery_fragment  # noqa: E402  (import after sys.path tweak)


def make_repo(root: Path, modules: list[str], catalog=None, catalog_text=None) -> Path:
    """Create a minimal repo layout with toolkit modules and an optional catalog."""
    kit = root / "lean" / "GoldbachCircleToolkit"
    kit.mkdir(parents=True, exist_ok=True)
    for name in modules:
        (kit / (name + ".lean")).write_text("import Mathlib\n", encoding="utf-8")
    docs = root / "docs"
    docs.mkdir()
    if catalog is not None:
        (docs / "tool_catalog.json").write_text(json.dumps(catalog), encoding="utf-8")
    elif catalog_text is not None:
        (docs / "tool_catalog.json").write_text(catalog_text, encoding="utf-8")
    return root


def call(root: Path) -> tuple[list[str], str]:
    """Call discover_toolkit_modules, returning (order, captured stderr)."""
    err = io.StringIO()
    with contextlib.redirect_stderr(err):
        order = to_delivery_fragment.discover_toolkit_modules(root)
    return order, err.getvalue()


class CatalogLoadingTest(unittest.TestCase):
    def test_catalog_order_is_respected(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = make_repo(
                Path(tmp),
                ["AlphaKit", "ZetaKit"],
                catalog={
                    "schema_version": 1,
                    "entries": [
                        {"id": "ZetaKit", "kind": "lean", "path": "lean/GoldbachCircleToolkit/ZetaKit.lean"},
                        {"id": "AlphaKit", "kind": "lean", "path": "lean/GoldbachCircleToolkit/AlphaKit.lean"},
                    ],
                },
            )
            order, err = call(root)
        self.assertEqual(order, ["ZetaKit", "AlphaKit"])
        self.assertEqual(err, "")

    def test_malformed_catalog_warns_and_falls_back(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = make_repo(Path(tmp), ["AlphaKit", "ZetaKit"], catalog_text="{ not valid json")
            order, err = call(root)
        self.assertEqual(order, ["AlphaKit", "ZetaKit"])
        self.assertIn("tool_catalog.json", err)
        self.assertIn("cannot be used", err)

    def test_wrong_shape_catalog_warns_and_falls_back(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = make_repo(Path(tmp), ["AlphaKit"], catalog_text="[]")
            order, err = call(root)
        self.assertEqual(order, ["AlphaKit"])
        self.assertIn("cannot be used", err)

    def test_missing_catalog_falls_back_without_warning(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = make_repo(Path(tmp), ["AlphaKit", "ZetaKit"])
            order, err = call(root)
        self.assertEqual(order, ["AlphaKit", "ZetaKit"])
        self.assertEqual(err, "")


if __name__ == "__main__":
    unittest.main()
