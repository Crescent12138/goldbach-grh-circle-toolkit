#!/usr/bin/env python3
"""Offline unit tests for scripts/lit_dedup.py."""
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

import lit_dedup  # noqa: E402


def _write_json(path: Path, obj: dict) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(obj, ensure_ascii=False, indent=2) + "\n", encoding="utf-8", newline="\n")


class LitDedupTest(unittest.TestCase):
    def _build_env(self, root: Path) -> None:
        (root / "docs/literature").mkdir(parents=True, exist_ok=True)
        shutil.copy2(REPO_ROOT / "docs/literature/TAXONOMY.json", root / "docs/literature/TAXONOMY.json")
        _write_json(
            root / "docs/literature/index.d/chen-1973-large-even-integer.json",
            {
                "schema_version": 1,
                "id": "chen-1973-large-even-integer",
                "title": "On the representation of a larger even integer as the sum of a prime and the product of at most two primes",
                "authors": ["Jingrun Chen"],
                "year": 1973,
                "identifiers": {"zbl": "0319.10056"},
                "lifecycle": {"latest_version": "1973-published"},
            },
        )
        _write_json(
            root / "docs/literature/index.d/lu-2026-hl-chowla.json",
            {
                "schema_version": 1,
                "id": "lu-2026-hl-chowla",
                "title": "On the Hardy--Littlewood--Chowla conjecture",
                "authors": ["Guangshi Lü", "Zhiwei Wang", "Jie Wu"],
                "year": 2026,
                "identifiers": {"arxiv_base": "2610.20242"},
                "lifecycle": {"latest_version": "arXiv:2610.20242v1"},
            },
        )
        _write_json(
            root / "docs/literature/rejected.d/slinker-2007-goldbach.json",
            {
                "schema_version": 1,
                "id": "slinker-2007-goldbach",
                "title": "A proof of Goldbach's conjecture",
                "authors": ["Kent Slinker"],
                "year": 2007,
                "identifiers": {"arxiv_base": "0712.2381"},
            },
        )
        _write_json(
            root / "docs/literature/state/crawl_queue.d/2026-12-04-wave1.json",
            {
                "schema_version": 1,
                "candidates": [
                    {
                        "id": "queued-zenodo-1",
                        "status": "pending",
                        "title": "Queued Zenodo Paper",
                        "authors": ["Q. Author"],
                        "year": 2026,
                        "identifiers": {"zenodo_concept_doi": "10.5281/zenodo.24635813"},
                    }
                ],
            },
        )
        _write_json(
            root / "docs/literature/state/query_ledger.d/2026-12-04-pilot.json",
            {
                "schema_version": 1,
                "batch_id": "2026-12-04-pilot",
                "queries": [
                    {
                        "source": "arxiv",
                        "query": "ti:Goldbach AND cat:math.NT",
                        "date_from": "2020-01-01",
                        "date_to": "2026-12-04",
                        "exhausted": True,
                    }
                ],
            },
        )

    def test_cross_pool_and_version_and_multilingual_dedup(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            self._build_env(root)
            idx = lit_dedup.DedupIndex(root)

            # 1. arXiv v2 detected as version update of existing v1; older/same versions never downgrade
            v2 = idx.classify_candidate(
                {"title": "On the Hardy-Littlewood-Chowla conjecture", "arxiv": "https://arxiv.org/abs/2610.20242v2"}
            )
            self.assertEqual(v2["decision"], "VERSION_UPDATE_CANDIDATE")
            self.assertEqual(v2["matched_id"], "lu-2026-hl-chowla")

            # Older v1 against an existing v2 must be treated as duplicate, NOT an update
            _write_json(
                root / "docs/literature/index.d/helfgott-2013-ternary-goldbach.json",
                {
                    "schema_version": 1,
                    "id": "helfgott-2013-ternary-goldbach",
                    "title": "The ternary Goldbach conjecture is true",
                    "authors": ["H. A. Helfgott"],
                    "year": 2013,
                    "identifiers": {"arxiv_base": "1312.7748"},
                    "lifecycle": {"latest_version": "arXiv:1312.7748v2"},
                },
            )
            _write_json(
                root / "docs/literature/index.d/pnt-plus.json",
                {
                    "schema_version": 1,
                    "id": "pnt-plus",
                    "title": "PrimeNumberTheoremAnd",
                    "authors": ["A. Kontorovich"],
                    "year": 2024,
                    "identifiers": {"github_repo": "AlexKontorovich/PrimeNumberTheoremAnd"},
                    "lifecycle": {"latest_version": "commit:471f10c8164d59ed782680c5cd5d884e632e43c9"},
                },
            )
            idx2 = lit_dedup.DedupIndex(root)
            older_v1 = idx2.classify_candidate({"title": "The ternary Goldbach conjecture is true", "arxiv": "1312.7748v1"})
            self.assertEqual(older_v1["decision"], "EXACT_IDENTIFIER_DUPLICATE")
            same_v2 = idx2.classify_candidate({"title": "The ternary Goldbach conjecture is true", "arxiv": "1312.7748v2"})
            self.assertEqual(same_v2["decision"], "EXACT_IDENTIFIER_DUPLICATE")
            newer_v3 = idx2.classify_candidate({"title": "The ternary Goldbach conjecture is true", "arxiv": "1312.7748v3"})
            self.assertEqual(newer_v3["decision"], "VERSION_UPDATE_CANDIDATE")
            # Explicit cross-source version (e.g. journal published) must NOT be shadowed by attached arxiv v2
            published_ver = idx2.classify_candidate(
                {"title": "The ternary Goldbach conjecture is true", "arxiv": "1312.7748v2", "version": "2026-published"}
            )
            self.assertEqual(published_ver["decision"], "VERSION_REVIEW_NEEDED")
            same_commit = idx2.classify_candidate(
                {"title": "PNT+", "github_repo": "https://github.com/AlexKontorovich/PrimeNumberTheoremAnd", "pinned_commit": "471f10c8164d59ed782680c5cd5d884e632e43c9"}
            )
            self.assertEqual(same_commit["decision"], "EXACT_IDENTIFIER_DUPLICATE")
            other_commit = idx2.classify_candidate(
                {"title": "PNT+", "github_repo": "AlexKontorovich/PrimeNumberTheoremAnd", "pinned_commit": "deadbeef1234567890"}
            )
            self.assertEqual(other_commit["decision"], "VERSION_REVIEW_NEEDED")

            # 2. Rejected paper intercepted before re-audit
            rej = idx.classify_candidate({"title": "Re-scraped withdrawn paper", "arxiv_id": "0712.2381v11"})
            self.assertEqual(rej["decision"], "EXACT_IDENTIFIER_DUPLICATE")
            self.assertEqual(rej["matched_pool"], "rejected")

            # 3. Queued Zenodo concept DOI intercepted
            qhit = idx.classify_candidate(
                {"title": "Different version title", "zenodo_concept_doi": "https://doi.org/10.5281/zenodo.24635813"}
            )
            self.assertEqual(qhit["decision"], "EXACT_IDENTIFIER_DUPLICATE")
            self.assertEqual(qhit["matched_pool"], "queued")

            # 4. Multilingual transliteration + fuzzy title match without identifiers
            fuzzy = idx.classify_candidate(
                {
                    "title": "On the representation of a large even integer as the sum of a prime and the product of at most two primes",
                    "authors": ["陈景润"],
                    "year": 1973,
                }
            )
            self.assertEqual(fuzzy["decision"], "FUZZY_HIGH_DUPLICATE")
            self.assertEqual(fuzzy["matched_id"], "chen-1973-large-even-integer")

            # 5. Intra-batch duplicate suppression
            first = idx.classify_candidate({"title": "Brand New Explicit Mertens Theorem", "authors": ["N. New"], "year": 2026, "doi": "10.9999/new-1"})
            second = idx.classify_candidate({"title": "Brand New Explicit Mertens Theorem", "authors": ["N. New"], "year": 2026, "doi": "https://doi.org/10.9999/NEW-1"})
            self.assertEqual(first["decision"], "NEW_CANDIDATE")
            self.assertEqual(second["decision"], "EXACT_IDENTIFIER_DUPLICATE")
            self.assertEqual(second["matched_pool"], "incoming_batch")

    def test_query_ledger_prevents_redundant_searches(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            self._build_env(root)
            covered = lit_dedup.check_query_ledger(root, "arxiv", "ti:Goldbach   AND cat:math.NT", "2024-01-01", "2026-12-01")
            self.assertTrue(covered["already_covered"])
            uncovered = lit_dedup.check_query_ledger(root, "arxiv", "ti:Goldbach AND cat:math.NT", "2026-12-01", "2026-12-10")
            self.assertFalse(uncovered["already_covered"])
            # Omitted endpoints mean unbounded (-inf / +inf) and are NOT covered by a bounded historical window
            open_upper = lit_dedup.check_query_ledger(root, "arxiv", "ti:Goldbach AND cat:math.NT", "2026-12-01", None)
            self.assertFalse(open_upper["already_covered"])
            open_lower = lit_dedup.check_query_ledger(root, "arxiv", "ti:Goldbach AND cat:math.NT", None, "2026-12-01")
            self.assertFalse(open_lower["already_covered"])
            open_both = lit_dedup.check_query_ledger(root, "arxiv", "ti:Goldbach AND cat:math.NT", None, None)
            self.assertFalse(open_both["already_covered"])
            # Inverted date windows must be rejected rather than reported as covered
            with self.assertRaises(ValueError):
                lit_dedup.check_query_ledger(root, "arxiv", "ti:Goldbach AND cat:math.NT", "2026-12-10", "2026-12-01")
            rc = lit_dedup.main(
                [
                    "--root",
                    str(root),
                    "--check-query",
                    "--source",
                    "arxiv",
                    "--query",
                    "ti:Goldbach AND cat:math.NT",
                    "--date-from",
                    "2026-12-10",
                    "--date-to",
                    "2026-12-01",
                ]
            )
            self.assertEqual(rc, 2)


if __name__ == "__main__":
    unittest.main()
