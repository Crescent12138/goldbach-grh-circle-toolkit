"""Black-box tests for ``scripts/tool_catalog.py``, the offline catalog CLI.

Every test starts the CLI as a subprocess from an empty temporary working
directory, so the contract under test is exactly the one a scheduler depends
on: an absolute script path, filters passed on the command line, a JSON array
on stdout, and a meaningful exit code.  Expected records are derived from
``docs/tool_catalog.json`` on every run instead of being hardcoded here, so
adding or reordering catalog entries does not require touching this file.
"""
import json
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[1]
SCRIPT_PATH = REPO_ROOT / "scripts" / "tool_catalog.py"
CATALOG_PATH = REPO_ROOT / "docs" / "tool_catalog.json"


def load_catalog_entries() -> list[dict]:
    """Return the catalog records (monolith + docs/catalog.d/*.json) the CLI is expected to filter."""
    with CATALOG_PATH.open(encoding="utf-8") as handle:
        entries = list(json.load(handle)["entries"])
    shard_dir = REPO_ROOT / "docs" / "catalog.d"
    if shard_dir.is_dir():
        for sp in sorted(shard_dir.glob("*.json")):
            if sp.is_file():
                entries.append(json.loads(sp.read_text(encoding="utf-8")))
    return entries


def serialized(record: dict) -> str:
    """Flatten a record to the case-folded text the --query filter scans."""
    return json.dumps(record, ensure_ascii=False).casefold()


class ToolCatalogCliTest(unittest.TestCase):
    """Exercises the documented CLI contract against the real catalog data."""

    @classmethod
    def setUpClass(cls) -> None:
        cls.entries = load_catalog_entries()

    def run_cli(self, *args: str) -> subprocess.CompletedProcess:
        """Run the CLI from a temporary directory and return the completed process."""
        with tempfile.TemporaryDirectory() as working_dir:
            return subprocess.run(
                [sys.executable, str(SCRIPT_PATH), *args],
                cwd=working_dir,
                capture_output=True,
                text=True,
            )

    def run_json(self, *args: str) -> list:
        """Run the CLI expecting success and return the parsed JSON array."""
        completed = self.run_cli(*args)
        self.assertEqual(completed.returncode, 0, msg=completed.stderr)
        rows = json.loads(completed.stdout)
        self.assertIsInstance(rows, list)
        return rows

    def test_no_filters_returns_every_catalog_entry(self):
        """Without filters the CLI prints every catalog record and nothing else."""
        rows = self.run_json()
        self.assertEqual(len(rows), len(self.entries))
        self.assertCountEqual(rows, self.entries)

    def test_exact_id_returns_only_that_entry(self):
        """--id matches one exact, case-sensitive id and returns a one-row array."""
        entry = next(item for item in self.entries if item["id"] == "verify_full_mathlib")
        rows = self.run_json("--id", entry["id"])
        self.assertEqual(rows, [entry])

    def test_unknown_id_returns_empty_array(self):
        """--id is exact, so a derived non-existent id matches nothing."""
        existing_ids = [entry["id"] for entry in self.entries]
        missing = self.entries[0]["id"] + "-suffix"
        self.assertNotIn(missing, existing_ids)
        self.assertEqual(self.run_json("--id", missing), [])

    def test_kind_filter_alone_returns_every_entry_of_that_kind(self):
        """--kind on its own returns all catalog records of that kind."""
        expected = [entry for entry in self.entries if entry["kind"] == "cli"]
        self.assertTrue(expected, "catalog suddenly has no cli entries")
        self.assertEqual(self.run_json("--kind", "cli"), expected)

    def test_kind_and_stage_combination_is_an_intersection(self):
        """--kind and --stage together keep only rows that match both fields."""
        expected = [
            entry for entry in self.entries
            if entry["kind"] == "lean" and entry["stage"] == "residue"
        ]
        self.assertTrue(expected, "catalog suddenly has no lean/residue entries")
        rows = self.run_json("--kind", "lean", "--stage", "residue")
        self.assertEqual(rows, expected)
        for row in rows:
            self.assertEqual((row["kind"], row["stage"]), ("lean", "residue"))

    def test_query_is_case_insensitive(self):
        """A lowercase --query still matches catalog symbols with mixed case."""
        query = "qfiber_energy_identity"
        expected = [entry for entry in self.entries if query.casefold() in serialized(entry)]
        self.assertTrue(expected, "catalog no longer contains a match for %r" % query)
        for variant in (query, query.upper()):
            with self.subTest(query=variant):
                rows = self.run_json("--query", variant)
                self.assertEqual(rows, expected)
                self.assertIn("qFiber_energy_identity", json.dumps(rows, ensure_ascii=False))

    def test_query_without_matches_returns_empty_array_and_exit_zero(self):
        """A query that matches nothing still succeeds and prints an empty array."""
        query = "no-such-catalog-token-%d" % len(self.entries)
        self.assertFalse([entry for entry in self.entries if query.casefold() in serialized(entry)])
        completed = self.run_cli("--query", query)
        self.assertEqual(completed.returncode, 0)
        self.assertEqual(completed.stdout.strip(), "[]")
        self.assertEqual(json.loads(completed.stdout), [])

    def test_invalid_kind_exits_nonzero_and_prints_nothing(self):
        """argparse rejects unknown --kind values before the CLI prints anything."""
        completed = self.run_cli("--kind", "not-a-real-kind")
        self.assertNotEqual(completed.returncode, 0)
        self.assertEqual(completed.stdout, "")
        self.assertIn("invalid choice", completed.stderr)


if __name__ == "__main__":
    unittest.main()
