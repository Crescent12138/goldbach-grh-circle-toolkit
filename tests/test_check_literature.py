#!/usr/bin/env python3
"""Offline unit tests for scripts/check_literature.py."""
from __future__ import annotations

import json
import shutil
import sys
import tempfile
import unittest
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[1]
SCRIPTS_DIR = REPO_ROOT / "scripts"
if str(SCRIPTS_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPTS_DIR))

import check_literature  # noqa: E402


def _write_json(path: Path, obj: dict) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(obj, ensure_ascii=False, indent=2) + "\n", encoding="utf-8", newline="\n")


def _sample_entry(entry_id: str = "sample-2026-demo") -> dict:
    return {
        "schema_version": 1,
        "id": entry_id,
        "track": "classic",
        "resource_type": "journal_paper",
        "title": "Sample Verified Theorem",
        "authors": ["A. Author"],
        "year": 2020,
        "language": "en",
        "venue": "J. Number Theory",
        "identifiers": {"doi": "10.1000/sample-2020", "arxiv_base": "2001.00001"},
        "taxonomy": {
            "domains": ["sieve-theory"],
            "methods": ["linear-sieve"],
            "hypotheses": ["unconditional"],
            "constants_effective": True,
            "related_barriers": ["B01-rough-pigeonhole"],
            "related_toolkit_modules": ["FareySobolevKit"],
        },
        "one_line_takeaway": "Clean verified sieve estimate.",
        "key_results": ["Main theorem bound"],
        "digest_path": f"docs/literature/digests/{entry_id}.md",
        "audit": {
            "status": "VERIFIED_SOUND",
            "provenance_tier": "PEER_REVIEWED_CLASSIC",
            "unrefereed": False,
            "audited_at": "2026-12-04",
            "auditor": "test-reviewer",
            "summary": "All eight checklist items passed.",
            "caveats": [],
            "checklist": {
                "quantifiers_uniformity": "PASS",
                "log_and_boundary_terms": "PASS",
                "sign_and_parity": "PASS",
                "effectiveness_clarity": "PASS",
                "circularity_hidden_assumptions": "PASS",
                "scaling_edge_cases": "PASS",
                "citation_and_errata": "PASS",
                "empirical_or_formal_check": "PASS",
            },
        },
        "acquisition": {
            "access": "open_access",
            "text_provenance": "latex_src",
            "preferred_source": "latex_src",
            "sources": [{"kind": "latex_src", "url": "https://arxiv.org/e-print/2001.00001"}],
            "copyright_note": "arXiv OA source.",
        },
        "lifecycle": {
            "latest_version": "arXiv:2001.00001v1",
            "versions": [],
            "superseded_by": [],
            "last_checked_at": "2026-12-04",
            "watch_for_updates": False,
        },
        "crawl_state": {"refs_expanded": True, "cited_by_watermark": "2026-12-04"},
    }


def _setup_minimal_repo(root: Path) -> None:
    (root / "docs/literature").mkdir(parents=True, exist_ok=True)
    shutil.copy2(REPO_ROOT / "docs/literature/TAXONOMY.json", root / "docs/literature/TAXONOMY.json")
    _write_json(
        root / "docs/route_barriers_2026.json",
        {"schema_version": 1, "entries": [{"id": "B01-rough-pigeonhole"}]},
    )
    _write_json(
        root / "docs/tool_catalog.json",
        {"schema_version": 1, "entries": [{"id": "FareySobolevKit"}]},
    )
    entry = _sample_entry()
    _write_json(root / "docs/literature/index.d/sample-2026-demo.json", entry)
    digest = root / "docs/literature/digests/sample-2026-demo.md"
    digest.parent.mkdir(parents=True, exist_ok=True)
    digest.write_text(
        "# Sample\n\n## 纸笔核查记录\n"
        "Verified main inequality step by step; boundary case N=100 checked numerically in Python.\n",
        encoding="utf-8",
        newline="\n",
    )


class CheckLiteratureTest(unittest.TestCase):
    def test_valid_fixture_passes(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            _setup_minimal_repo(root)
            self.assertEqual(check_literature.check_literature(root), [])

    def test_blocks_unapproved_status_and_missing_audit_section(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            _setup_minimal_repo(root)
            bad = _sample_entry("bad-audit-entry")
            bad["audit"]["status"] = "PENDING_AUDIT"
            bad["identifiers"] = {"doi": "10.1000/bad-2020"}
            _write_json(root / "docs/literature/index.d/bad-audit-entry.json", bad)
            (root / "docs/literature/digests/bad-audit-entry.md").write_text("# No audit heading\n", encoding="utf-8", newline="\n")
            probs = check_literature.check_literature(root)
            joined = "\n".join(probs)
            self.assertIn("[unapproved-audit-status]", joined)
            self.assertIn("[missing-audit-section]", joined)

    def test_blocks_cross_pool_identifier_collision_and_noncanonical_arxiv(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            _setup_minimal_repo(root)
            # Rejected shard colliding on DOI with accepted entry, plus non-canonical v2 arxiv id
            _write_json(
                root / "docs/literature/rejected.d/dup-2026-rejected.json",
                {
                    "schema_version": 1,
                    "id": "dup-2026-rejected",
                    "track": "frontier",
                    "title": "Duplicate Rejected",
                    "authors": ["X. Author"],
                    "year": 2026,
                    "venue": "arXiv",
                    "identifiers": {"doi": "10.1000/sample-2020", "arxiv_base": "2601.12345v2"},
                    "audit": {
                        "status": "QUARANTINED_ERRONEOUS",
                        "provenance_tier": "HIGH_RISK_PREPRINT_OR_AI",
                        "audited_at": "2026-12-04",
                        "auditor": "test",
                        "rejection_reasons": ["Fatal sign error."],
                        "related_barriers": ["B01-rough-pigeonhole"],
                        "checklist": {
                            "quantifiers_uniformity": "PASS",
                            "log_and_boundary_terms": "PASS",
                            "sign_and_parity": "FAIL",
                            "effectiveness_clarity": "N/A",
                            "circularity_hidden_assumptions": "PASS",
                            "scaling_edge_cases": "PASS",
                            "citation_and_errata": "PASS",
                            "empirical_or_formal_check": "FAIL",
                        },
                    },
                    "re_audit_trigger": "v3 revision",
                },
            )
            probs = check_literature.check_literature(root)
            joined = "\n".join(probs)
            self.assertIn("[duplicate-external-id]", joined)
            self.assertIn("[non-canonical-arxiv]", joined)

    def test_blocks_orphan_digest_unknown_refs_and_trojan_unicode(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            _setup_minimal_repo(root)
            (root / "docs/literature/digests/orphan-2026.md").write_text("# Orphan\n", encoding="utf-8", newline="\n")
            entry = _sample_entry()
            entry["taxonomy"]["related_barriers"] = ["B99-nonexistent"]
            entry["taxonomy"]["related_toolkit_modules"] = ["NoSuchKit"]
            _write_json(root / "docs/literature/index.d/sample-2026-demo.json", entry)
            (root / "docs/literature/digests/sample-2026-demo.md").write_text(
                "# Sample\u202e\n\n## 纸笔核查记录\n" + "x" * 50 + "\n",
                encoding="utf-8",
                newline="\n",
            )
            probs = check_literature.check_literature(root)
            joined = "\n".join(probs)
            self.assertIn("[orphan-digest]", joined)
            self.assertIn("[unknown-barrier]", joined)
            self.assertIn("[unknown-toolkit-module]", joined)
            self.assertIn("[trojan-unicode]", joined)

    def test_validates_per_wave_watermark_shards(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            _setup_minimal_repo(root)
            _write_json(
                root / "docs/literature/state/watermarks.d/arxiv.json",
                {"schema_version": 1, "source": "arxiv", "last_synced_utc": "2026-12-04T00:00:00Z"},
            )
            _write_json(
                root / "docs/literature/state/watermarks.d/2026-12-04-wave3.json",
                {
                    "schema_version": 1,
                    "batch_id": "2026-12-04-wave3",
                    "sources": {"arxiv": "2026-12-04T08:50:00Z", "github": "2026-12-04T08:50:00Z"},
                },
            )
            self.assertEqual(check_literature.check_literature(root), [])

            # Malformed per-wave shard: missing timezone and empty batch_id
            _write_json(
                root / "docs/literature/state/watermarks.d/2026-12-04-bad.json",
                {
                    "schema_version": 1,
                    "batch_id": "",
                    "sources": {"arxiv": "2026-12-04T08:50:00"},
                },
            )
            probs = "\n".join(check_literature.check_literature(root))
            self.assertIn("[invalid-watermark-shard]", probs)
            self.assertIn("[invalid-watermark-timestamp]", probs)


if __name__ == "__main__":
    unittest.main()
