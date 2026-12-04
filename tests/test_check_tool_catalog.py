"""Tests for scripts/check_tool_catalog.py (stdlib unittest, offline)."""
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

from scripts.check_tool_catalog import check_catalog, main  # noqa: E402

LEAN_SOURCE = """\
/-
Copyright header for the fixture.
import Ghost.Module.From.HeaderComment
-/
-- import Ghost.Module.From.LineComment
import Mathlib

open Nat
"""
CLI_SOURCE = "print('helper')\n"
DOC_SOURCE = "# fixture document\n"

BASE_CATALOG = {
    "schema_version": 1,
    "entries": [
        {
            "id": "Kit",
            "kind": "lean",
            "stage": "test",
            "summary": "lean fixture",
            "path": "lean/Pkg/Kit.lean",
            "import": "Pkg.Kit",
            "imports": ["Mathlib"],
        },
        {
            "id": "helper",
            "kind": "cli",
            "stage": "test",
            "summary": "cli fixture",
            "path": "scripts/helper.py",
            "argv": ["python", "scripts/helper.py"],
            "requires": "Python 3.10+",
            "output": "stdout",
        },
        {
            "id": "guide",
            "kind": "document",
            "stage": "test",
            "summary": "document fixture",
            "path": "docs/guide.md",
            "references": ["docs/other.md"],
        },
    ],
}


class CatalogCheckerTest(unittest.TestCase):
    def setUp(self) -> None:
        self._tmp = tempfile.TemporaryDirectory()
        self.root = Path(self._tmp.name)
        self.write("lean/Pkg/Kit.lean", LEAN_SOURCE)
        self.write("scripts/helper.py", CLI_SOURCE)
        self.write("docs/guide.md", DOC_SOURCE)
        self.write("docs/other.md", DOC_SOURCE)
        self.write_catalog(BASE_CATALOG)

    def tearDown(self) -> None:
        self._tmp.cleanup()

    def write(self, rel: str, text: str) -> None:
        path = self.root / rel
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(text, encoding="utf-8", newline="\n")

    def write_catalog(self, catalog: dict) -> None:
        self.write("docs/tool_catalog.json", json.dumps(catalog, indent=2, ensure_ascii=False) + "\n")

    def load_catalog(self) -> dict:
        return json.loads((self.root / "docs/tool_catalog.json").read_text(encoding="utf-8"))

    def mutate(self, **changes: object) -> None:
        catalog = self.load_catalog()
        catalog["entries"][0].update(changes)
        self.write_catalog(catalog)

    def assert_issue(self, issues: list[str], rule: str, entry_id: str, field: str) -> str:
        prefix = f"[{rule}] ID={entry_id} field={field}"
        matches = [issue for issue in issues if issue.startswith(prefix)]
        self.assertTrue(matches, f"expected {prefix!r} in {issues!r}")
        return matches[0]

    def test_repository_catalog_is_consistent(self) -> None:
        self.assertEqual(check_catalog(ROOT), [])

    def test_valid_fixture_is_consistent(self) -> None:
        self.assertEqual(check_catalog(self.root), [])

    def test_duplicate_id(self) -> None:
        catalog = self.load_catalog()
        catalog["entries"].append(dict(catalog["entries"][1]))
        self.write_catalog(catalog)
        self.assert_issue(check_catalog(self.root), "duplicate-id", "helper", "id")

    def test_missing_file_path(self) -> None:
        catalog = self.load_catalog()
        catalog["entries"][2]["path"] = "docs/missing.md"
        self.write_catalog(catalog)
        self.assert_issue(check_catalog(self.root), "missing-path", "guide", "path")

    def test_missing_reference(self) -> None:
        catalog = self.load_catalog()
        catalog["entries"][2]["references"] = ["docs/other.md", "docs/gone.md"]
        self.write_catalog(catalog)
        issue = self.assert_issue(check_catalog(self.root), "missing-path", "guide", "references")
        self.assertIn("docs/gone.md", issue)

    def test_stale_import(self) -> None:
        self.mutate(imports=["Mathlib", "Pkg.Ghost"])
        issues = check_catalog(self.root)
        issue = self.assert_issue(issues, "stale-import", "Kit", "imports")
        self.assertIn("Pkg.Ghost", issue)
        self.assertFalse([line for line in issues if "[missing-import]" in line])

    def test_missing_import(self) -> None:
        self.mutate(imports=[])
        issue = self.assert_issue(check_catalog(self.root), "missing-import", "Kit", "imports")
        self.assertIn("Mathlib", issue)

    def test_header_comments_are_not_imports(self) -> None:
        self.mutate(imports=["Mathlib", "Ghost.Module.From.HeaderComment"])
        issues = check_catalog(self.root)
        self.assert_issue(issues, "stale-import", "Kit", "imports")
        self.assertFalse([line for line in issues if "[import-order]" in line])

    def test_import_order_mismatch(self) -> None:
        source = "import Pkg.Base\nimport Mathlib\n"
        self.write("lean/Pkg/Kit.lean", source)
        self.mutate(imports=["Mathlib", "Pkg.Base"])
        self.assert_issue(check_catalog(self.root), "import-order", "Kit", "imports")

    def test_lean_import_does_not_match_path_derived_module(self) -> None:
        catalog = self.load_catalog()
        catalog["entries"][0]["import"] = "Pkg.Wrong"
        self.write_catalog(catalog)
        issue = self.assert_issue(check_catalog(self.root), "import-mismatch", "Kit", "import")
        self.assertIn("Pkg.Kit", issue)

    def test_cli_argv_does_not_match_path(self) -> None:
        catalog = self.load_catalog()
        catalog["entries"][1]["argv"] = ["python", "scripts/other.py"]
        self.write_catalog(catalog)
        issue = self.assert_issue(check_catalog(self.root), "argv-mismatch", "helper", "argv")
        self.assertIn("scripts/other.py", issue)

    def test_path_escaping_root(self) -> None:
        catalog = self.load_catalog()
        catalog["entries"][2]["path"] = "../outside.md"
        self.write_catalog(catalog)
        self.assert_issue(check_catalog(self.root), "path-escape", "guide", "path")

        catalog = self.load_catalog()
        catalog["entries"][1]["path"] = "C:/tmp/helper.py"
        catalog["entries"][1]["argv"] = ["python", "C:/tmp/helper.py"]
        self.write_catalog(catalog)
        self.assert_issue(check_catalog(self.root), "path-escape", "helper", "path")

    def test_bad_schema_version(self) -> None:
        catalog = self.load_catalog()
        catalog["schema_version"] = 2
        self.write_catalog(catalog)
        self.assert_issue(check_catalog(self.root), "schema-version", "<catalog>", "schema_version")

    def test_main_exit_codes(self) -> None:
        with contextlib.redirect_stdout(io.StringIO()) as out:
            self.assertEqual(main(["--root", str(self.root)]), 0)
        self.assertIn("PASS", out.getvalue())

        catalog = self.load_catalog()
        catalog["entries"].append(dict(catalog["entries"][0]))
        self.write_catalog(catalog)
        with contextlib.redirect_stdout(io.StringIO()) as out:
            self.assertEqual(main(["--root", str(self.root)]), 1)
        self.assertIn("[duplicate-id] ID=Kit", out.getvalue())

    def test_unregistered_script_or_tooling_doc_is_flagged(self) -> None:
        self.write("scripts/zz_unregistered.py", "print('x')\n")
        self.write("docs/tooling/ORPHAN.md", "# orphan\n")
        issues = check_catalog(self.root)
        unreg = [line for line in issues if line.startswith("[unregistered-path]")]
        self.assertEqual(len(unreg), 2)
        self.assertTrue(any("scripts/zz_unregistered.py" in line for line in unreg))
        self.assertTrue(any("docs/tooling/ORPHAN.md" in line for line in unreg))

    def test_unknown_library_kind_is_rejected(self) -> None:
        self.write("scripts/shared_lib.py", "X = 1\n")
        catalog = self.load_catalog()
        catalog["entries"].append(
            {
                "id": "shared_lib",
                "kind": "library",
                "stage": "test",
                "summary": "shared library module",
                "path": "scripts/shared_lib.py",
            }
        )
        self.write_catalog(catalog)
        problems = check_catalog(self.root)
        self.assertTrue(any("[invalid-kind] ID=shared_lib" in line for line in problems))


if __name__ == "__main__":
    unittest.main()
