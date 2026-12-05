"""Tests for scripts/import_route_ledger.py (stdlib unittest, offline)."""
from __future__ import annotations

import json
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from scripts.import_route_ledger import (  # noqa: E402
    LISTED,
    SCHEMA_VERSION,
    SHARD_KIND,
    build_shard,
    clean,
    dumps,
    ledger_digest,
    normalize_status,
    parse_ledger,
    permalink,
)

COMMIT = "a" * 40

LEDGER = """\
| [A-1](#a) | First route | exponent | FALSE |

## Core

### A-1 · First route <a id="a"></a>
- track: exponent | status: FALSE | claim: Something fails.
- killed-by: [proved] A counterexample at n = 4 by Ramanujan.
- scope: only the stated constant.
- open: Fix the constant. | tags: alpha, beta

## Addendum

- B-2 · Second route · entry
"""


def source(**overrides) -> dict:
    base = {
        "id": "fixture",
        "title": "Fixture ledger",
        "repo": "https://github.com/Owner/Repo",
        "path": "ledger/LEDGER.md",
        "commit": COMMIT,
        "license": "Apache-2.0",
        "notice": "Repo, Copyright 2026",
    }
    base.update(overrides)
    return base


class CleanTest(unittest.TestCase):
    def test_control_characters_become_spaces(self):
        self.assertEqual(clean("a\x00b"), "a b")

    def test_markdown_in_page_link_is_unlinked(self):
        self.assertEqual(clean("see [the note](#note) here"), "see the note here")

    def test_whitespace_is_collapsed(self):
        self.assertEqual(clean("  a \t b \n c  "), "a b c")

    def test_long_text_is_capped_with_ellipsis(self):
        out = clean("abcdefghij klmno", 12)
        self.assertLessEqual(len(out), 12)
        self.assertTrue(out.endswith("…"))


class NormalizeStatusTest(unittest.TestCase):
    def test_exact_status(self):
        self.assertEqual(normalize_status("FALSE"), ("FALSE", ""))

    def test_status_with_comma_note(self):
        self.assertEqual(
            normalize_status("FALSE, POSITIVITY REPAIRED"),
            ("FALSE", "positivity repaired"),
        )

    def test_status_with_space_note(self):
        self.assertEqual(normalize_status("FALSE LOCAL FORMULA"), ("FALSE", "local formula"))

    def test_unknown_status_is_preserved(self):
        self.assertEqual(normalize_status("WEIRD"), ("WEIRD", ""))


class ParseLedgerTest(unittest.TestCase):
    def test_parses_entries_index_and_no_warnings(self):
        parsed = parse_ledger(LEDGER)
        entries = parsed["entries"]
        self.assertEqual([e["id"] for e in entries], ["A-1", "B-2"])
        first, second = entries
        self.assertEqual(first["category"], "exponent")
        self.assertEqual(first["status"], "FALSE")
        self.assertEqual(first["claim"], "Something fails.")
        self.assertEqual(first["evidence"], "proved")
        self.assertEqual(first["open"], "Fix the constant.")
        self.assertEqual(first["tags"], ["alpha", "beta"])
        self.assertEqual(first["section"], "Core")
        self.assertIn("Ramanujan", first["terms"])
        self.assertEqual(second["status"], LISTED)
        self.assertEqual(second["section"], "Addendum")
        self.assertEqual(parsed["index"]["A-1"]["category"], "exponent")
        self.assertEqual(parsed["warnings"], [])

    def test_duplicate_heading_warns(self):
        text = (LEDGER + '### A-1 · Again <a id="a2"></a>' + "\n"
                + "- track: exponent | status: FALSE" + "\n")
        warnings = parse_ledger(text)["warnings"]
        self.assertTrue(any("duplicate heading" in w for w in warnings), warnings)

    def test_missing_status_warns(self):
        text = ('### A-1 · Nameless <a id="a"></a>' + "\n"
                + "- scope: nothing" + "\n")
        warnings = parse_ledger(text)["warnings"]
        self.assertTrue(any("has no status" in w for w in warnings), warnings)

    def test_index_points_at_missing_entry(self):
        text = ("| [C-3](#c) | Third | sieve | BARRIER |\n"
                + LEDGER.split("\n", 1)[1])
        warnings = parse_ledger(text)["warnings"]
        self.assertTrue(
            any("listed in the index table but has no entry" in w for w in warnings),
            warnings,
        )


class PermalinkTest(unittest.TestCase):
    def test_anchor_permalink(self):
        entry = {"anchor": "a", "line": 3}
        self.assertEqual(
            permalink(source(), entry),
            "https://github.com/Owner/Repo/blob/" + COMMIT + "/ledger/LEDGER.md#a",
        )

    def test_line_permalink_without_anchor(self):
        entry = {"anchor": "", "line": 7}
        self.assertEqual(
            permalink(source(), entry),
            "https://github.com/Owner/Repo/blob/" + COMMIT + "/ledger/LEDGER.md?plain=1#L7",
        )


class BuildShardTest(unittest.TestCase):
    def test_builds_shard_with_counts_and_legend(self):
        shard, warnings = build_shard(LEDGER, source())
        self.assertEqual(shard["schema_version"], SCHEMA_VERSION)
        self.assertEqual(shard["kind"], SHARD_KIND)
        self.assertEqual(shard["source"]["commit"], COMMIT)
        self.assertEqual(shard["source"]["sha256"], ledger_digest(LEDGER.encode("utf-8")))
        self.assertEqual(shard["counts"], {"FALSE": 1, LISTED: 1})
        self.assertEqual(len(shard["entries"]), 2)
        self.assertEqual(
            shard["entries"][0]["url"],
            "https://github.com/Owner/Repo/blob/" + COMMIT + "/ledger/LEDGER.md#a",
        )
        self.assertEqual(warnings, [])

    def test_rejects_bad_commit(self):
        with self.assertRaises(ValueError):
            build_shard(LEDGER, source(commit="abc"))

    def test_rejects_missing_source_field(self):
        with self.assertRaises(ValueError):
            build_shard(LEDGER, source(repo=""))

    def test_rejects_empty_ledger(self):
        with self.assertRaises(ValueError):
            build_shard("# nothing here" + "\n", source())

    def test_unknown_status_gets_fallback_legend(self):
        text = ('### A-1 · Odd <a id="a"></a>' + "\n"
                + "- track: exponent | status: WEIRD" + "\n")
        shard, _ = build_shard(text, source())
        self.assertIn("WEIRD", shard["status_legend"])


class DumpsTest(unittest.TestCase):
    def test_output_is_valid_json_round_trip(self):
        shard, _ = build_shard(LEDGER, source())
        self.assertEqual(json.loads(dumps(shard)), shard)


if __name__ == "__main__":
    unittest.main()
