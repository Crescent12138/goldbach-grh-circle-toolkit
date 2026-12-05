#!/usr/bin/env python3
"""Offline unit tests for scripts/lit_index.py."""
from __future__ import annotations

import contextlib
import io
import json
import sys
import tempfile
import unittest
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[1]
SCRIPTS_DIR = REPO_ROOT / "scripts"
if str(SCRIPTS_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPTS_DIR))

import lit_index  # noqa: E402


def _write_json(path: Path, obj: dict) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(obj, ensure_ascii=False, indent=2) + "\n", encoding="utf-8", newline="\n")


def _build_fixture(root: Path) -> None:
    _write_json(
        root / "docs/literature/index.d/alpha-1975-sieve.json",
        {
            "schema_version": 1,
            "id": "alpha-1975-sieve",
            "track": "classic",
            "resource_type": "journal_paper",
            "title": "Classic Exceptional Set Bound",
            "authors": ["A. Alpha"],
            "year": 1975,
            "language": "en",
            "venue": "Acta Arith.",
            "identifiers": {"doi": "10.1000/alpha-1975", "arxiv_base": None},
            "taxonomy": {
                "domains": ["goldbach-binary", "circle-method"],
                "methods": ["hardy-littlewood-circle"],
                "hypotheses": ["unconditional"],
                "constants_effective": True,
                "related_barriers": ["B12-green-tao-and-moments"],
                "related_toolkit_modules": ["FareySobolevKit"],
            },
            "one_line_takeaway": "Unconditional power saving on binary Goldbach exceptional set.",
            "key_results": ["E(X) << X^(1-delta)"],
            "digest_path": "docs/literature/digests/alpha-1975-sieve.md",
            "audit": {
                "status": "VERIFIED_SOUND",
                "provenance_tier": "PEER_REVIEWED_CLASSIC",
                "unrefereed": False,
                "audited_at": "2026-12-04",
                "auditor": "test",
                "summary": "Checked.",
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
                "text_provenance": "born_digital",
                "preferred_source": "oa_pdf",
                "sources": [{"kind": "oa_pdf", "url": "https://example.org/alpha.pdf"}],
                "copyright_note": "OA test.",
            },
            "lifecycle": {
                "latest_version": "1975",
                "versions": [],
                "superseded_by": [],
                "last_checked_at": "2026-12-04",
                "watch_for_updates": False,
            },
            "crawl_state": {"refs_expanded": True, "cited_by_watermark": "2026-12-04"},
        },
    )
    digest = root / "docs/literature/digests/alpha-1975-sieve.md"
    digest.parent.mkdir(parents=True, exist_ok=True)
    digest.write_text("# Alpha 1975\n\n## 纸笔核查记录\nVerified all steps carefully in fixture test.\n", encoding="utf-8", newline="\n")

    _write_json(
        root / "docs/literature/index.d/beta-2026-preprint.json",
        {
            "schema_version": 1,
            "id": "beta-2026-preprint",
            "track": "frontier",
            "resource_type": "preprint",
            "title": "Frontier Dilation Preprint",
            "authors": ["B. Beta"],
            "year": 2026,
            "language": "en",
            "venue": "arXiv",
            "identifiers": {"arxiv_base": "2611.99999"},
            "taxonomy": {
                "domains": ["parity-barrier"],
                "methods": ["weighted-dilation-graph"],
                "hypotheses": ["grh"],
                "constants_effective": False,
                "related_barriers": ["B06-marked-unmarked-cancellation"],
                "related_toolkit_modules": ["RamareParityIdentityKit"],
            },
            "one_line_takeaway": "Unrefereed dilation estimate.",
            "key_results": ["C(N) << N / log N"],
            "digest_path": "docs/literature/digests/beta-2026-preprint.md",
            "audit": {
                "status": "VERIFIED_WITH_CAVEATS",
                "provenance_tier": "ARXIV_PREPRINT",
                "unrefereed": True,
                "audited_at": "2026-11-01",
                "auditor": "test",
                "summary": "Unrefereed caveat.",
                "caveats": ["Unrefereed preprint."],
                "checklist": {
                    "quantifiers_uniformity": "PASS",
                    "log_and_boundary_terms": "PASS",
                    "sign_and_parity": "CAVEAT",
                    "effectiveness_clarity": "N/A",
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
                "sources": [{"kind": "latex_src", "url": "https://arxiv.org/e-print/2611.99999"}],
                "copyright_note": "arXiv test.",
            },
            "lifecycle": {
                "latest_version": "arXiv:2611.99999v1",
                "versions": [],
                "superseded_by": [],
                "last_checked_at": "2026-11-01",
                "watch_for_updates": True,
            },
            "crawl_state": {"refs_expanded": False, "cited_by_watermark": None},
        },
    )
    (root / "docs/literature/digests/beta-2026-preprint.md").write_text(
        "# Beta 2026\n\n## 纸笔核查记录\nUnrefereed preprint checked with caveats in fixture.\n",
        encoding="utf-8",
        newline="\n",
    )

    _write_json(
        root / "docs/literature/rejected.d/gamma-2026-bogus.json",
        {
            "schema_version": 1,
            "id": "gamma-2026-bogus",
            "track": "frontier",
            "title": "Elementary Proof of Strong Goldbach",
            "authors": ["G. Gamma"],
            "year": 2026,
            "venue": "Zenodo",
            "identifiers": {"zenodo_concept_doi": "10.5281/zenodo.9999999"},
            "audit": {
                "status": "QUARANTINED_ERRONEOUS",
                "provenance_tier": "HIGH_RISK_PREPRINT_OR_AI",
                "audited_at": "2026-12-04",
                "auditor": "test",
                "rejection_reasons": ["Violates parity barrier B01 with reversed Cauchy-Schwarz."],
                "related_barriers": ["B01-rough-pigeonhole"],
                "checklist": {
                    "quantifiers_uniformity": "FAIL",
                    "log_and_boundary_terms": "FAIL",
                    "sign_and_parity": "FAIL",
                    "effectiveness_clarity": "N/A",
                    "circularity_hidden_assumptions": "FAIL",
                    "scaling_edge_cases": "FAIL",
                    "citation_and_errata": "N/A",
                    "empirical_or_formal_check": "FAIL",
                },
            },
            "re_audit_trigger": "Only if author posts a peer-reviewed correction.",
        },
    )
    _write_json(
        root / "docs/literature/state/watermarks.d/arxiv.json",
        {"schema_version": 1, "source": "arxiv", "last_synced_utc": "2026-12-04T00:00:00Z"},
    )


class LitIndexTest(unittest.TestCase):
    def _run_cli(self, argv: list[str]) -> tuple[int, str, str]:
        out, err = io.StringIO(), io.StringIO()
        with contextlib.redirect_stdout(out), contextlib.redirect_stderr(err):
            rc = lit_index.main(argv)
        return rc, out.getvalue(), err.getvalue()

    def test_filters_brief_and_rejected_isolation(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            _build_fixture(root)

            rc, out, _ = self._run_cli(["--root", str(root), "--track", "classic", "--effective-only"])
            self.assertEqual(rc, 0)
            rows = json.loads(out)
            self.assertEqual([r["id"] for r in rows], ["alpha-1975-sieve"])

            # Rejected entries are excluded by default
            rc, out, _ = self._run_cli(["--root", str(root), "--query", "Strong Goldbach"])
            self.assertEqual(rc, 0)
            self.assertEqual(json.loads(out), [])

            # Visible when --include-rejected is passed
            rc, out, _ = self._run_cli(["--root", str(root), "--include-rejected", "--query", "Strong Goldbach", "--brief"])
            self.assertEqual(rc, 0)
            self.assertIn("[REJECTED] gamma-2026-bogus", out)

    def test_barrier_module_show_digest_and_stale_days(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            _build_fixture(root)

            rc, out, _ = self._run_cli(["--root", str(root), "--barrier", "B06-marked-unmarked-cancellation"])
            self.assertEqual(rc, 0)
            self.assertEqual([r["id"] for r in json.loads(out)], ["beta-2026-preprint"])

            rc, out, _ = self._run_cli(["--root", str(root), "--module", "FareySobolevKit"])
            self.assertEqual(rc, 0)
            self.assertEqual([r["id"] for r in json.loads(out)], ["alpha-1975-sieve"])

            rc, out, _ = self._run_cli(["--root", str(root), "--id", "alpha-1975-sieve", "--show-digest"])
            self.assertEqual(rc, 0)
            self.assertIn("## 纸笔核查记录", out)

            rc, out, _ = self._run_cli(["--root", str(root), "--stale-days", "14", "--as-of", "2026-12-04"])
            self.assertEqual(rc, 0)
            self.assertEqual([r["id"] for r in json.loads(out)], ["beta-2026-preprint"])

            rc, out, _ = self._run_cli(["--root", str(root), "--stats"])
            self.assertEqual(rc, 0)
            stats = json.loads(out)
            self.assertEqual(stats["accepted_total"], 2)
            self.assertEqual(stats["rejected_total"], 1)
            self.assertEqual(stats["watch_for_updates_total"], 1)
            self.assertIn("arxiv", stats["watermarks"])

    def test_per_wave_watermark_shards_latest_timestamp_wins(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            _build_fixture(root)
            # Newer shard whose filename sorts BEFORE an older shard
            _write_json(
                root / "docs/literature/state/watermarks.d/2026-12-04-wave3.json",
                {
                    "schema_version": 1,
                    "batch_id": "2026-12-04-wave3",
                    "sources": {
                        "arxiv": "2026-12-04T09:30:00Z",
                        "github": "2026-12-04T08:50:00Z",
                    },
                },
            )
            _write_json(
                root / "docs/literature/state/watermarks.d/z-older-wave2.json",
                {
                    "schema_version": 1,
                    "batch_id": "z-older-wave2",
                    "sources": {
                        "arxiv": "2026-12-04T08:15:00Z",
                        "github": "2026-12-04T11:00:00+02:00",  # 09:00:00Z > 08:50:00Z
                    },
                },
            )
            rc, out, _ = self._run_cli(["--root", str(root), "--stats"])
            self.assertEqual(rc, 0)
            wms = json.loads(out)["watermarks"]
            self.assertEqual(wms["arxiv"], "2026-12-04T09:30:00Z")
            self.assertEqual(wms["github"], "2026-12-04T11:00:00+02:00")


if __name__ == "__main__":
    unittest.main()
