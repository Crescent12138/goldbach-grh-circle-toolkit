"""Tests for scripts/tool_catalog.py (stdlib unittest, offline)."""
from __future__ import annotations

import contextlib
import io
import json
import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from scripts.tool_catalog import load_merged_entries, load_valid_shard, main  # noqa: E402


def write(root: Path, rel: str, payload) -> Path:
    path = root / rel
    path.parent.mkdir(parents=True, exist_ok=True)
    text = payload if isinstance(payload, str) else json.dumps(payload)
    path.write_text(text, encoding="utf-8")
    return path


def entry(**overrides) -> dict:
    base = {
        "id": "Kit",
        "kind": "lean",
        "stage": "test",
        "summary": "fixture",
        "path": "lean/Pkg/Kit.lean",
        "import": "Pkg.Kit",
        "imports": ["Mathlib"],
    }
    base.update(overrides)
    return base


class LoadValidShardTest(unittest.TestCase):
    def test_accepts_single_entry_object(self):
        with tempfile.TemporaryDirectory() as tmp:
            path = write(Path(tmp), "docs/catalog.d/Kit.json", entry())
            self.assertEqual(load_valid_shard(path)["id"], "Kit")

    def test_rejects_invalid_json(self):
        with tempfile.TemporaryDirectory() as tmp:
            path = write(Path(tmp), "docs/catalog.d/Broken.json", "{not json")
            err = io.StringIO()
            with contextlib.redirect_stderr(err):
                self.assertIsNone(load_valid_shard(path))
            self.assertIn("unreadable", err.getvalue())

    def test_rejects_monolith_shape(self):
        with tempfile.TemporaryDirectory() as tmp:
            path = write(
                Path(tmp),
                "docs/catalog.d/Monolith.json",
                {"schema_version": 1, "entries": [entry()]},
            )
            err = io.StringIO()
            with contextlib.redirect_stderr(err):
                self.assertIsNone(load_valid_shard(path))
            self.assertIn("single entry object", err.getvalue())

    def test_rejects_missing_required_fields(self):
        with tempfile.TemporaryDirectory() as tmp:
            payload = entry()
            del payload["stage"]
            path = write(Path(tmp), "docs/catalog.d/Partial.json", payload)
            err = io.StringIO()
            with contextlib.redirect_stderr(err):
                self.assertIsNone(load_valid_shard(path))
            self.assertIn("missing stage", err.getvalue())

    def test_rejects_non_object_json(self):
        with tempfile.TemporaryDirectory() as tmp:
            path = write(Path(tmp), "docs/catalog.d/List.json", [entry()])
            err = io.StringIO()
            with contextlib.redirect_stderr(err):
                self.assertIsNone(load_valid_shard(path))
            self.assertIn("single entry object", err.getvalue())

    def test_missing_file_is_skipped(self):
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "docs" / "catalog.d" / "Absent.json"
            err = io.StringIO()
            with contextlib.redirect_stderr(err):
                self.assertIsNone(load_valid_shard(path))
            self.assertIn("unreadable", err.getvalue())


class LoadMergedEntriesTest(unittest.TestCase):
    def test_merges_monolith_then_shards_in_filename_order(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            write(root, "docs/tool_catalog.json",
                  {"schema_version": 1, "entries": [entry(id="Base")]})
            write(root, "docs/catalog.d/B.json", entry(id="Bee"))
            write(root, "docs/catalog.d/A.json", entry(id="Ay"))
            ids = [row["id"] for row in load_merged_entries(root)]
            self.assertEqual(ids, ["Base", "Ay", "Bee"])

    def test_skips_malformed_shards_but_keeps_the_rest(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            write(root, "docs/catalog.d/Good.json", entry(id="Good"))
            write(root, "docs/catalog.d/Bad.json", "{oops")
            err = io.StringIO()
            with contextlib.redirect_stderr(err):
                ids = [row["id"] for row in load_merged_entries(root)]
            self.assertEqual(ids, ["Good"])
            self.assertIn("Bad.json", err.getvalue())

    def test_missing_monolith_is_allowed(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            write(root, "docs/catalog.d/Only.json", entry(id="Only"))
            self.assertEqual([row["id"] for row in load_merged_entries(root)], ["Only"])

    def test_ignores_non_json_files(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            write(root, "docs/catalog.d/Kit.json", entry(id="Kit"))
            write(root, "docs/catalog.d/README.md", "# not a shard")
            self.assertEqual([row["id"] for row in load_merged_entries(root)], ["Kit"])


class MainCliTest(unittest.TestCase):
    def run_cli(self, root: Path, *argv: str) -> list[dict]:
        buf = io.StringIO()
        with contextlib.redirect_stdout(buf):
            main(["--root", str(root), *argv])
        return json.loads(buf.getvalue())

    def fixture(self, root: Path) -> None:
        write(root, "docs/tool_catalog.json", {"schema_version": 1, "entries": [
            entry(id="LeanKit", kind="lean", stage="alpha", summary="lean fixture"),
            entry(id="Helper", kind="cli", stage="beta", summary="cli fixture",
                  path="scripts/helper.py", argv=["python", "scripts/helper.py"]),
        ]})
        write(root, "docs/catalog.d/Extra.json",
              entry(id="Extra", kind="lean", stage="beta", summary="extra shard"))

    def test_no_filter_returns_everything(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            self.fixture(root)
            self.assertEqual(len(self.run_cli(root)), 3)

    def test_filters_by_exact_id(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            self.fixture(root)
            rows = self.run_cli(root, "--id", "Extra")
            self.assertEqual([row["id"] for row in rows], ["Extra"])

    def test_filters_by_kind_and_stage(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            self.fixture(root)
            self.assertEqual([row["id"] for row in self.run_cli(root, "--kind", "cli")], ["Helper"])
            self.assertEqual(
                sorted(row["id"] for row in self.run_cli(root, "--stage", "beta")),
                ["Extra", "Helper"],
            )

    def test_query_is_case_insensitive_substring(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            self.fixture(root)
            self.assertEqual([row["id"] for row in self.run_cli(root, "--query", "SHARD")], ["Extra"])

    def test_unknown_kind_is_rejected_by_argparse(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            self.fixture(root)
            with contextlib.redirect_stderr(io.StringIO()):
                with self.assertRaises(SystemExit):
                    self.run_cli(root, "--kind", "nope")


if __name__ == "__main__":
    unittest.main()
