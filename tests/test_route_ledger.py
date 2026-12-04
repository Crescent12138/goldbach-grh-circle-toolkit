#!/usr/bin/env python3
"""Tests for scripts/import_route_ledger.py, the shards in docs/route_barriers.d/ and their search."""
from __future__ import annotations

import hashlib
import json
import re
import subprocess
import sys
import tempfile
import unittest
import unicodedata
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(REPO_ROOT / "scripts"))

import import_route_ledger as L  # noqa: E402
import route_barriers as R  # noqa: E402

IMPORTER = REPO_ROOT / "scripts" / "import_route_ledger.py"
SEARCH = REPO_ROOT / "scripts" / "route_barriers.py"
SHARD_DIR = REPO_ROOT / "docs" / "route_barriers.d"
FRONTIER = SHARD_DIR / "goldbach-frontier.json"
ATTRIBUTION = REPO_ROOT / "docs" / "attribution.d" / "import_route_ledger.md"
SHA = "0123456789abcdef0123456789abcdef01234567"
ZWSP = chr(0x200B)

# A synthetic ledger in the goldbach-frontier format, covering each layout the importer reads.
FIXTURE = f"""# Ledger of failed routes

**What this is.** A test ledger. The words below exercise the parser.

<!-- ledger-index:begin -->
| ID | One-line name | Track | Status |
|---|---|---|---|
| [F-EXP-001](#f-exp-001) | Flatness of a toy matrix | exponent | FALSE |
| [F-EXP-002](#f-exp-002) | Divisor switching | exponent | UNPROVED |
| [F-LEAN-001](#f-lean-001) | Analytic bump weights | lean | FALSE |
| [F-K3-009](#f-k3-009) | Indexed but never written | k3 | BARRIER |
<!-- ledger-index:end -->

## Exponent

### F-EXP-001 · Flatness of a toy matrix <a id="f-exp-001"></a>

- track: exponent | status: FALSE | claim: The squared norm is small | even for prime signs.
- killed-by: [proved] The Ramanujan sum and a Kim–Sarnak bound give a counterexample. The bound fails. See council/INV1-REPORT.md §2 and F-EXP-002.
- scope: Arbitrary samples; see [F-EXP-002](#f-exp-002).
- open: Control the{ZWSP} weighted mass. | tags: flat, inverse theorem

### F-EXP-002 · Divisor switching <a id="f-exp-002"></a>

- track: exponent | status: BARRIER | claim: Switching divisors\tsaves a power.
- killed-by: [checked by ds3exact.py] A Parseval identity shows the loss. GPT agreed.
- scope: Smooth moduli only. | tags: divisors, switching

## Further entries

### F-EXP-003 · A short layout without a claim <a id="f-exp-003"></a>

- track: exponent · status: FALSE LOCAL FORMULA, POSITIVITY REPAIRED
- killed-by: [proved] Hölder fails here.
- source: P3B frontier

## Lean

### F-LEAN-001 · Analytic bump weights <a id="f-lean-001"></a>

- track: lean | status: FALSE | claim: Use ContDiff ℝ ⊤ for a compactly supported weight.
- killed-by: [proved] The weight is forced to vanish. reports/DS5.md line 5.
- open: Use ContDiff ℝ (⊤ : ℕ∞). | tags: ContDiff, analytic

## Addendum (coordinator): dead ends recorded elsewhere

- F-Y1-001 · Tower moduli for one-sided bounds · entry
- F-EXP-001 · Flatness of a toy matrix · entry
- F-EXP-Y7-01 · Unsigned cycle counting · entry
"""

SOURCE = {
    "id": "fixture-ledger",
    "title": "Fixture ledger",
    "repo": "https://github.com/example/ledger/",
    "path": "ledger/LEDGER.md",
    "commit": SHA,
    "license": "Apache-2.0",
    "notice": "fixture, Copyright 2026 the authors",
    "caveat": "Fixture only.",
}


def run(script: Path, *args: str) -> subprocess.CompletedProcess[str]:
    return subprocess.run(
        [sys.executable, str(script), *args], cwd=REPO_ROOT, capture_output=True, text=True, encoding="utf-8"
    )


class ImporterTests(unittest.TestCase):
    def setUp(self) -> None:
        self.shard, self.warnings = L.build_shard(FIXTURE, SOURCE)
        self.by_id = {e["id"]: e for e in self.shard["entries"]}

    def test_every_layout_is_read(self) -> None:
        self.assertEqual(
            list(self.by_id),
            ["F-EXP-001", "F-EXP-002", "F-EXP-003", "F-LEAN-001", "F-Y1-001", "F-EXP-Y7-01"],
        )
        first = self.by_id["F-EXP-001"]
        self.assertEqual(first["category"], "exponent")
        self.assertEqual(first["status"], "FALSE")
        self.assertEqual(first["claim"], "The squared norm is small | even for prime signs.")
        self.assertEqual(first["evidence"], "proved")
        self.assertEqual(first["open"], "Control the weighted mass.")
        self.assertEqual(first["tags"], ["flat", "inverse theorem"])
        self.assertEqual(first["section"], "Exponent")
        self.assertEqual(self.by_id["F-EXP-002"]["tags"], ["divisors", "switching"])
        self.assertEqual(self.by_id["F-EXP-002"]["evidence"], "checked by ds3exact.py")
        self.assertEqual(self.by_id["F-EXP-002"]["claim"], "Switching divisors saves a power.")

    def test_free_form_status_is_normalized(self) -> None:
        short = self.by_id["F-EXP-003"]
        self.assertEqual(short["status"], "FALSE")
        self.assertEqual(short["status_note"], "local formula, positivity repaired")
        self.assertEqual(short["claim"], "")
        self.assertNotIn("status_note", self.by_id["F-EXP-001"])
        self.assertEqual(L.normalize_status("NOT APPLICABLE AS STATED"), ("NOT APPLICABLE AS STATED", ""))
        self.assertEqual(L.normalize_status("UNPROVED"), ("UNPROVED", ""))

    def test_listed_lines_become_listed_entries(self) -> None:
        listed = [e for e in self.shard["entries"] if e["status"] == L.LISTED]
        self.assertEqual([e["id"] for e in listed], ["F-Y1-001", "F-EXP-Y7-01"])
        self.assertTrue(listed[0]["url"].endswith("?plain=1#L" + str(FIXTURE.splitlines().index(
            "- F-Y1-001 · Tower moduli for one-sided bounds · entry") + 1)))
        self.assertEqual(listed[0]["title"], "Tower moduli for one-sided bounds")

    def test_terms_keep_names_and_drop_noise(self) -> None:
        terms = self.by_id["F-EXP-001"]["terms"]
        self.assertIn("Ramanujan", terms)
        self.assertIn("Kim–Sarnak", terms)
        self.assertNotIn("The", terms)  # occurs in lower case elsewhere
        self.assertNotIn("See", terms)
        for noise in ("INV1-REPORT", "F-EXP-002", "EXP", "INV"):
            self.assertNotIn(noise, terms)
        self.assertIn("Parseval", self.by_id["F-EXP-002"]["terms"])
        self.assertNotIn("GPT", self.by_id["F-EXP-002"]["terms"])
        self.assertIn("Hölder", self.by_id["F-EXP-003"]["terms"])

    def test_text_is_cleaned(self) -> None:
        for entry in self.shard["entries"]:
            for key in ("title", "claim", "open"):
                self.assertFalse(any(unicodedata.category(ch) in ("Cc", "Cf") for ch in entry[key]), entry)
        long = L.clean("word " * 400)
        self.assertLessEqual(len(long), L.TEXT_MAX)
        self.assertTrue(long.endswith("…"))
        self.assertEqual(L.clean("see [F-EXP-2](#f-exp-2) now"), "see F-EXP-2 now")

    def test_permalinks_are_pinned(self) -> None:
        self.assertEqual(
            self.by_id["F-EXP-001"]["url"],
            f"https://github.com/example/ledger/blob/{SHA}/ledger/LEDGER.md#f-exp-001",
        )
        self.assertEqual(self.shard["source"]["repo"], "https://github.com/example/ledger")
        self.assertFalse(self.shard["source"]["refereed"])

    def test_index_table_is_cross_checked(self) -> None:
        self.assertIn("F-EXP-002: index says status 'UNPROVED', entry says 'BARRIER'", self.warnings)
        self.assertIn("F-K3-009: listed in the index table but has no entry", self.warnings)

    def test_counts_and_legend(self) -> None:
        self.assertEqual(self.shard["counts"], {"BARRIER": 1, "FALSE": 3, "LISTED": 2})
        self.assertEqual(set(self.shard["status_legend"]), {"BARRIER", "FALSE", "LISTED"})

    def test_bad_input_is_refused(self) -> None:
        with self.assertRaises(ValueError):
            L.build_shard(FIXTURE, {**SOURCE, "commit": "b9a1090"})
        with self.assertRaises(ValueError):
            L.build_shard("# nothing here\n", SOURCE)
        with self.assertRaises(ValueError):
            L.build_shard(FIXTURE, {**SOURCE, "repo": ""})

    def test_output_is_one_entry_per_line(self) -> None:
        text = L.dumps(self.shard)
        self.assertEqual(json.loads(text), self.shard)
        entry_lines = [line for line in text.splitlines() if line.startswith('  {"id": ')]
        self.assertEqual(len(entry_lines), len(self.shard["entries"]))

    def test_cli_convert_like_and_check(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            ledger = Path(tmp) / "LEDGER.md"
            ledger.write_text(FIXTURE, encoding="utf-8")
            out = Path(tmp) / "fixture-ledger.json"
            res = run(
                IMPORTER, "convert", str(ledger), "--out", str(out), "--source-id", "fixture-ledger",
                "--repo-url", SOURCE["repo"], "--path", SOURCE["path"], "--commit", SHA,
            )
            self.assertEqual(res.returncode, 0, res.stderr)
            self.assertIn("6 entries", res.stdout)
            self.assertIn("warning: F-K3-009", res.stderr)
            self.assertEqual(run(IMPORTER, "check", str(ledger), str(out)).returncode, 0)

            again = Path(tmp) / "again.json"
            res = run(IMPORTER, "convert", str(ledger), "--like", str(out), "--out", str(again))
            self.assertEqual(res.returncode, 0, res.stderr)
            self.assertEqual(again.read_text(encoding="utf-8"), out.read_text(encoding="utf-8"))

            out.write_text(out.read_text(encoding="utf-8").replace("Divisor switching", "Edited"), encoding="utf-8")
            res = run(IMPORTER, "check", str(ledger), str(out))
            self.assertEqual(res.returncode, 1)
            self.assertIn("rerun convert", res.stderr)

            ledger.write_text(FIXTURE + "\n", encoding="utf-8")
            res = run(IMPORTER, "check", str(ledger), str(again))
            self.assertEqual(res.returncode, 1)
            self.assertIn("sha256", res.stderr)

            res = run(IMPORTER, "convert", str(ledger), "--out", str(out), "--source-id", "x",
                      "--repo-url", SOURCE["repo"], "--path", SOURCE["path"], "--commit", "main")
            self.assertEqual(res.returncode, 2)
            self.assertIn("40-character", res.stderr)


TAGS_FIXTURE = """# Tags on several bullets

## Exponent

### F-EXP-101 · Scope tags, open without tags <a id="f-exp-101"></a>

- track: exponent | status: FALSE | claim: One.
- scope: example | tags: divisors
- open: follow up

### F-EXP-102 · Tags on scope and open <a id="f-exp-102"></a>

- track: exponent | status: FALSE | claim: Two.
- scope: example | tags: divisors, sieve
- open: follow up | tags: sieve, moments

### F-EXP-103 · A bullet of its own <a id="f-exp-103"></a>

- track: exponent | status: FALSE | claim: Three.
- tags: parity, Chowla
- open: follow up | tags: parity

### F-EXP-104 · Tags on the track line <a id="f-exp-104"></a>

- track: exponent | status: FALSE | tags: fixture-marker
- open: follow up

### F-EXP-105 · Tags after the claim <a id="f-exp-105"></a>

- track: exponent | status: BARRIER | claim: Five, with | inside. | tags: tail-marker, sieve
- scope: example | tags: sieve, divisors

### F-EXP-106 · Short layout with tags <a id="f-exp-106"></a>

- track: exponent · status: UNPROVED | tags: short-marker
"""


class ReviewRegressionTests(unittest.TestCase):
    """Cases raised in review of #228."""

    def test_tags_from_every_bullet_are_kept(self) -> None:
        shard, _ = L.build_shard(TAGS_FIXTURE, SOURCE)
        tags = {e["id"]: e["tags"] for e in shard["entries"]}
        self.assertEqual(tags["F-EXP-101"], ["divisors"])
        self.assertEqual(tags["F-EXP-102"], ["divisors", "sieve", "moments"])
        self.assertEqual(tags["F-EXP-103"], ["parity", "Chowla"])
        opens = {e["id"]: e["open"] for e in shard["entries"]}
        self.assertEqual(opens["F-EXP-101"], "follow up")
        hits = R.filter_entries(shard["entries"], query="divisors")
        self.assertEqual([h["id"] for h in hits], ["F-EXP-101", "F-EXP-102", "F-EXP-105"])

    def test_tags_on_the_track_line_are_kept(self) -> None:
        shard, _ = L.build_shard(TAGS_FIXTURE, SOURCE)
        by_id = {e["id"]: e for e in shard["entries"]}
        self.assertEqual(by_id["F-EXP-104"]["tags"], ["fixture-marker"])
        self.assertEqual(by_id["F-EXP-104"]["status"], "FALSE")
        self.assertEqual(by_id["F-EXP-104"]["open"], "follow up")
        self.assertEqual(by_id["F-EXP-105"]["tags"], ["tail-marker", "sieve", "divisors"])
        self.assertEqual(by_id["F-EXP-105"]["claim"], "Five, with | inside.")
        self.assertEqual(by_id["F-EXP-106"]["tags"], ["short-marker"])
        self.assertEqual(by_id["F-EXP-106"]["status"], "UNPROVED")
        for marker, rid in (("fixture-marker", "F-EXP-104"), ("tail-marker", "F-EXP-105"),
                            ("short-marker", "F-EXP-106")):
            hits = R.filter_entries(shard["entries"], query=marker)
            self.assertEqual([h["id"] for h in hits], [rid], marker)

    def test_digest_is_of_the_file_bytes(self) -> None:
        lf = FIXTURE.encode("utf-8")
        crlf = FIXTURE.replace("\n", "\r\n").encode("utf-8")
        shard_lf, _ = L.build_shard(lf, SOURCE)
        shard_crlf, _ = L.build_shard(crlf, SOURCE)
        self.assertEqual(shard_lf["source"]["sha256"], hashlib.sha256(lf).hexdigest())
        self.assertEqual(shard_crlf["source"]["sha256"], hashlib.sha256(crlf).hexdigest())
        self.assertNotEqual(shard_lf["source"]["sha256"], shard_crlf["source"]["sha256"])
        self.assertEqual(shard_lf["entries"], shard_crlf["entries"])

    def test_check_rejects_a_copy_with_other_line_endings(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            ledger = Path(tmp) / "LEDGER.md"
            ledger.write_bytes(FIXTURE.encode("utf-8"))
            out = Path(tmp) / "fixture-ledger.json"
            shard, _ = L.build_shard(ledger.read_bytes(), SOURCE)
            out.write_text(L.dumps(shard), encoding="utf-8")
            self.assertEqual(run(IMPORTER, "check", str(ledger), str(out)).returncode, 0)
            ledger.write_bytes(FIXTURE.replace("\n", "\r\n").encode("utf-8"))
            res = run(IMPORTER, "check", str(ledger), str(out))
            self.assertEqual(res.returncode, 1)
            self.assertIn("sha256", res.stderr)


class CommittedShardTests(unittest.TestCase):
    def setUp(self) -> None:
        self.data = json.loads(FRONTIER.read_text(encoding="utf-8"))

    def test_schema_and_provenance(self) -> None:
        self.assertEqual(self.data["schema_version"], 1)
        self.assertEqual(self.data["kind"], L.SHARD_KIND)
        source = self.data["source"]
        self.assertEqual(source["id"], FRONTIER.stem)
        self.assertRegex(source["commit"], r"^[0-9a-f]{40}$")
        self.assertRegex(source["sha256"], r"^[0-9a-f]{64}$")
        self.assertEqual(source["license"], "Apache-2.0")
        self.assertFalse(source["refereed"])
        self.assertTrue(source["caveat"])
        self.assertTrue(source["notice"])

    def test_entries_are_well_formed(self) -> None:
        source = self.data["source"]
        prefix = f"{source['repo']}/blob/{source['commit']}/{source['path']}"
        entries = self.data["entries"]
        ids = [e["id"] for e in entries]
        self.assertEqual(len(ids), len(set(ids)))
        counts: dict[str, int] = {}
        for e in entries:
            for key in ("id", "title", "category", "status", "claim", "evidence", "open", "tags", "terms", "section", "url"):
                self.assertIn(key, e)
            self.assertTrue(e["url"].startswith(prefix + "#") or e["url"].startswith(prefix + "?plain=1#L"), e["id"])
            self.assertIn(e["status"], self.data["status_legend"])
            counts[e["status"]] = counts.get(e["status"], 0) + 1
            for key in ("title", "claim", "open", "section"):
                self.assertFalse(any(unicodedata.category(ch) in ("Cc", "Cf") for ch in e[key]), e["id"])
        self.assertEqual(counts, self.data["counts"])
        self.assertGreaterEqual(len(entries), 300)

    def test_no_id_collides_with_the_toolkit_table(self) -> None:
        toolkit = {e["id"] for e in R.load_entries(R.DEFAULT_DB)}
        shard_ids = {e["id"] for e in R.load_shards(SHARD_DIR)}
        self.assertFalse(toolkit & shard_ids)

    def test_file_is_in_importer_format(self) -> None:
        self.assertEqual(L.dumps(self.data), FRONTIER.read_text(encoding="utf-8"))

    def test_attribution_names_the_pinned_source(self) -> None:
        text = ATTRIBUTION.read_text(encoding="utf-8")
        source = self.data["source"]
        self.assertIn(source["commit"], text)
        self.assertIn(source["license"], text)
        self.assertIn(source["repo"], text)


class SearchTests(unittest.TestCase):
    def test_shards_are_searched_with_the_table(self) -> None:
        res = run(SEARCH, "--query", "Kloosterman")
        self.assertEqual(res.returncode, 0, res.stderr)
        hits = json.loads(res.stdout)
        sources = {h["source"] for h in hits}
        self.assertEqual(sources, {"toolkit", "goldbach-frontier"})
        self.assertIn("B13-kloosterman-fractions-and-level-gt-half", {h["id"] for h in hits})
        self.assertIn("F-LEAN-003", {h["id"] for h in hits})
        for hit in hits:
            if hit["source"] != "toolkit":
                self.assertIs(hit["refereed"], False)
                self.assertTrue(hit["url"].startswith("https://"))

    def test_terms_reach_entries_whose_name_does_not(self) -> None:
        shard = {e["id"]: e for e in R.load_shards(SHARD_DIR)}
        via_terms = [
            i for i, e in shard.items()
            if "Ramanujan" in e["terms"]
            and "ramanujan" not in " ".join([e["title"], e["claim"], e["open"], " ".join(e["tags"])]).lower()
        ]
        self.assertTrue(via_terms)
        hits = {h["id"] for h in R.filter_entries(list(shard.values()), query="ramanujan")}
        self.assertTrue(set(via_terms) <= hits)

    def test_filters(self) -> None:
        res = run(SEARCH, "--source", "toolkit", "--status", "candidate-new")
        self.assertEqual([h["id"] for h in json.loads(res.stdout)], ["C01-cofactor-prime-shifted-and-goldbach"])
        res = run(SEARCH, "--source", "goldbach-frontier", "--category", "lean", "--status", "false")
        hits = json.loads(res.stdout)
        expected = [
            e["id"] for e in json.loads(FRONTIER.read_text(encoding="utf-8"))["entries"]
            if e["category"] == "lean" and e["status"] == "FALSE"
        ]
        self.assertEqual([h["id"] for h in hits], expected)
        self.assertIn("F-LEAN-001", expected)

    def test_brief_output_flags_external_hits(self) -> None:
        res = run(SEARCH, "--query", "Frey", "--brief")
        self.assertEqual(res.returncode, 0, res.stderr)
        lines = res.stdout.splitlines()
        self.assertTrue(lines[0].startswith("B14-frey-curves-redei-theta3-walsh  blocked  toolkit"))
        self.assertTrue(any("goldbach-frontier (unrefereed)" in line for line in lines))
        self.assertTrue(any(re.match(r"^\d+ hit\(s\) come from external ledgers", line) for line in lines))

    def test_alternate_and_invalid_shard_dirs(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            shard, _ = L.build_shard(FIXTURE, SOURCE)
            (Path(tmp) / "fixture-ledger.json").write_text(L.dumps(shard), encoding="utf-8")
            (Path(tmp) / "README.md").write_text("not a shard\n", encoding="utf-8")
            res = run(SEARCH, "--shards", tmp, "--source", "fixture-ledger", "--query", "toy matrix")
            self.assertEqual([h["id"] for h in json.loads(res.stdout)], ["F-EXP-001"])
            res = run(SEARCH, "--shards", str(Path(tmp) / "missing"), "--query", "toy matrix")
            self.assertEqual(json.loads(res.stdout), [])
            (Path(tmp) / "bad.json").write_text('{"schema_version": 1, "entries": []}\n', encoding="utf-8")
            with self.assertRaises(ValueError):
                R.load_shards(Path(tmp))


if __name__ == "__main__":
    unittest.main()
