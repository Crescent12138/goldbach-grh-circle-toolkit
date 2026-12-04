#!/usr/bin/env python3
"""Deterministic offline consistency and pen-and-paper audit gate for docs/literature/.

Validates without network access or third-party dependencies:
* TAXONOMY.json controlled vocabularies;
* L1 shards in docs/literature/index.d/*.json (schema, id/filename match, mandatory
  8-item pen-and-paper checklist, allowed passing audit status, caveats rules);
* L2 digests in docs/literature/digests/*.md (1:1 bijection with index.d, LF-only,
  no Trojan Unicode, mandatory non-empty `## 纸笔核查记录` audit section);
* Quarantine shards in docs/literature/rejected.d/*.json (QUARANTINED_ERRONEOUS,
  at least one FAIL in checklist, non-empty rejection_reasons);
* Global cross-pool uniqueness of canonical IDs and normalized external identifiers
  (doi, arxiv_base, zbl, mr, openalex, s2, eudml, numdam, zenodo_concept_doi,
  aixiv_id, hal_id, isbn, github_repo);
* Cross-reference integrity against docs/route_barriers_2026.json and tool_catalog;
* State shard validity under docs/literature/state/{watermarks.d,query_ledger.d,crawl_queue.d}/.
"""
from __future__ import annotations

import argparse
import datetime as dt
import json
import re
import sys
from pathlib import Path
from typing import Any

SCRIPT_DIR = Path(__file__).resolve().parent
REPO_ROOT = SCRIPT_DIR.parent
if str(SCRIPT_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPT_DIR))

SCHEMA_VERSION = 1
ID_RE = re.compile(r"^[a-z0-9][a-z0-9-]{2,80}$")
ARXIV_VERSION_RE = re.compile(r"v\d+$", re.IGNORECASE)
GITHUB_REPO_RE = re.compile(r"^[A-Za-z0-9_.-]+/[A-Za-z0-9_.-]+$")
TROJAN_UNICODE_RE = re.compile(r"[\u202a-\u202e\u2066-\u2069\u200b-\u200f\u2060\ufeff]")
AUDIT_HEADING_RE = re.compile(r"^##\s+纸笔核查记录\b.*$", re.MULTILINE)
NEXT_H2_RE = re.compile(r"^##\s+", re.MULTILINE)

UNIQUE_ID_KEYS = (
    "doi",
    "arxiv_base",
    "zbl",
    "mr",
    "openalex",
    "s2",
    "eudml",
    "numdam",
    "zenodo_concept_doi",
    "aixiv_id",
    "hal_id",
    "isbn",
    "github_repo",
)


def _configure_utf8_stdio() -> None:
    for stream in (sys.stdout, sys.stderr):
        reconfigure = getattr(stream, "reconfigure", None)
        if callable(reconfigure):
            try:
                reconfigure(encoding="utf-8", errors="replace")
            except (OSError, ValueError):
                pass


def _problem(rule: str, entry_id: str, field: str, reason: str) -> str:
    return f"[{rule}] ID={entry_id} field={field}: {reason}"


def _is_nonempty_str(val: object) -> bool:
    return isinstance(val, str) and bool(val.strip())


def _is_valid_iso_date(val: object) -> bool:
    if not isinstance(val, str) or len(val.strip()) != 10:
        return False
    try:
        dt.date.fromisoformat(val.strip())
        return True
    except ValueError:
        return False


def _is_valid_iso_utc(val: object) -> bool:
    if not isinstance(val, str) or not val.strip():
        return False
    s = val.strip()
    if s.endswith("Z"):
        s = s[:-1] + "+00:00"
    try:
        parsed = dt.datetime.fromisoformat(s)
    except ValueError:
        return False
    return parsed.tzinfo is not None


def _load_known_barriers(root: Path) -> set[str] | None:
    path = root / "docs" / "route_barriers_2026.json"
    if not path.is_file():
        return None
    try:
        payload = json.loads(path.read_text(encoding="utf-8"))
    except (OSError, json.JSONDecodeError):
        return None
    return {str(e["id"]) for e in payload.get("entries", []) if isinstance(e, dict) and _is_nonempty_str(e.get("id"))}


def _load_known_catalog_ids(root: Path) -> set[str] | None:
    monolith = root / "docs" / "tool_catalog.json"
    shard_dir = root / "docs" / "catalog.d"
    if not monolith.is_file() and not shard_dir.is_dir():
        return None
    ids: set[str] = set()
    if monolith.is_file():
        try:
            payload = json.loads(monolith.read_text(encoding="utf-8"))
            for e in payload.get("entries", []):
                if isinstance(e, dict) and _is_nonempty_str(e.get("id")):
                    ids.add(e["id"].strip())
        except (OSError, json.JSONDecodeError):
            pass
    if shard_dir.is_dir():
        for sp in shard_dir.glob("*.json"):
            try:
                obj = json.loads(sp.read_text(encoding="utf-8"))
                if isinstance(obj, dict) and _is_nonempty_str(obj.get("id")):
                    ids.add(obj["id"].strip())
            except (OSError, json.JSONDecodeError):
                pass
    return ids


def _check_text_hygiene(path: Path, rel: str, problems: list[str]) -> str | None:
    try:
        raw = path.read_bytes()
    except OSError as exc:
        problems.append(_problem("unreadable-file", rel, "file", str(exc)))
        return None
    if b"\r" in raw:
        problems.append(_problem("crlf-line-endings", rel, "file", "must use LF line endings only"))
    try:
        text = raw.decode("utf-8")
    except UnicodeDecodeError as exc:
        problems.append(_problem("invalid-utf8", rel, "file", str(exc)))
        return None
    if TROJAN_UNICODE_RE.search(text):
        problems.append(_problem("trojan-unicode", rel, "file", "contains forbidden bidi/invisible Unicode codepoint"))
    return text


def _check_identifiers(
    entry_id: str,
    identifiers: object,
    seen_ext_ids: dict[tuple[str, str], str],
    problems: list[str],
) -> None:
    if not isinstance(identifiers, dict):
        problems.append(_problem("invalid-identifiers", entry_id, "identifiers", "must be a JSON object"))
        return
    for key in UNIQUE_ID_KEYS:
        val = identifiers.get(key)
        if val is None:
            continue
        if not _is_nonempty_str(val):
            problems.append(_problem("invalid-identifier", entry_id, f"identifiers.{key}", "must be null or non-empty string"))
            continue
        norm = val.strip()
        if key == "doi":
            if norm != norm.lower() or norm.startswith(("http://", "https://", "doi:")):
                problems.append(
                    _problem("non-canonical-doi", entry_id, "identifiers.doi", "must be bare lowercase DOI without URL prefix")
                )
            norm = norm.lower()
        elif key == "arxiv_base":
            if ARXIV_VERSION_RE.search(norm) or norm.startswith(("http://", "https://", "arxiv:")):
                problems.append(
                    _problem(
                        "non-canonical-arxiv",
                        entry_id,
                        "identifiers.arxiv_base",
                        "must be bare versionless arXiv id (strip vN and URL prefix)",
                    )
                )
            norm = norm.lower()
        elif key == "github_repo":
            if not GITHUB_REPO_RE.match(norm):
                problems.append(
                    _problem("non-canonical-github", entry_id, "identifiers.github_repo", "must be formatted as 'owner/repo'")
                )
            norm = norm.lower()
        else:
            norm = norm.lower()

        dedup_key = (key, norm)
        if dedup_key in seen_ext_ids:
            problems.append(
                _problem(
                    "duplicate-external-id",
                    entry_id,
                    f"identifiers.{key}",
                    f"collides with existing entry {seen_ext_ids[dedup_key]!r} on {key}={norm!r}",
                )
            )
        else:
            seen_ext_ids[dedup_key] = entry_id


def _check_checklist(
    entry_id: str,
    checklist: object,
    required_keys: list[str],
    allowed_vals: set[str],
    problems: list[str],
) -> dict[str, str]:
    if not isinstance(checklist, dict):
        problems.append(_problem("invalid-checklist", entry_id, "audit.checklist", "must be an object with 8 required keys"))
        return {}
    out: dict[str, str] = {}
    for k in required_keys:
        v = checklist.get(k)
        if not isinstance(v, str) or v not in allowed_vals:
            problems.append(
                _problem(
                    "invalid-checklist-item",
                    entry_id,
                    f"audit.checklist.{k}",
                    f"expected one of {sorted(allowed_vals)}, found {v!r}",
                )
            )
        else:
            out[k] = v
    return out


def _check_digest_file(root: Path, entry_id: str, digest_rel: object, problems: list[str]) -> None:
    expected_rel = f"docs/literature/digests/{entry_id}.md"
    if not _is_nonempty_str(digest_rel) or digest_rel.strip() != expected_rel:
        problems.append(_problem("digest-path-mismatch", entry_id, "digest_path", f"expected {expected_rel!r}"))
        return
    target = (root / expected_rel).resolve()
    try:
        target.relative_to(root.resolve())
    except ValueError:
        problems.append(_problem("path-escape", entry_id, "digest_path", "escapes repository root"))
        return
    if not target.is_file():
        problems.append(_problem("missing-digest", entry_id, "digest_path", f"missing L2 digest file {expected_rel!r}"))
        return
    text = _check_text_hygiene(target, expected_rel, problems)
    if text is None:
        return
    m = AUDIT_HEADING_RE.search(text)
    if not m:
        problems.append(
            _problem(
                "missing-audit-section",
                entry_id,
                "digest_path",
                "L2 digest must contain a `## 纸笔核查记录` section",
            )
        )
        return
    tail = text[m.end() :]
    nxt = NEXT_H2_RE.search(tail)
    section_body = tail[: nxt.start()] if nxt else tail
    non_ws = "".join(section_body.split())
    if len(non_ws) < 40:
        problems.append(
            _problem(
                "empty-audit-section",
                entry_id,
                "digest_path",
                "`## 纸笔核查记录` section must contain substantive pen-and-paper verification notes (>= 40 chars)",
            )
        )


def check_literature(root: Path = REPO_ROOT) -> list[str]:
    root = root.resolve()
    lit_root = root / "docs" / "literature"
    problems: list[str] = []

    tax_path = lit_root / "TAXONOMY.json"
    if not tax_path.is_file():
        return [_problem("missing-taxonomy", "<literature>", "TAXONOMY.json", "docs/literature/TAXONOMY.json not found")]
    tax_text = _check_text_hygiene(tax_path, "docs/literature/TAXONOMY.json", problems)
    if tax_text is None:
        return problems
    try:
        tax = json.loads(tax_text)
    except json.JSONDecodeError as exc:
        return [_problem("invalid-json", "<literature>", "TAXONOMY.json", str(exc))]

    tracks = set(tax.get("tracks", []))
    res_types = set(tax.get("resource_types", []))
    domains = set(tax.get("domains", []))
    methods = set(tax.get("methods", []))
    hypotheses = set(tax.get("hypotheses", []))
    prov_tiers = set(tax.get("provenance_tiers", []))
    accepted_statuses = set(tax.get("audit_statuses_accepted", []))
    rejected_statuses = set(tax.get("audit_statuses_rejected", []))
    checklist_keys = list(tax.get("checklist_keys", []))
    checklist_vals = set(tax.get("checklist_values", []))
    access_levels = set(tax.get("access_levels", []))
    text_provs = set(tax.get("text_provenance_values", []))

    known_barriers = _load_known_barriers(root)
    known_modules = _load_known_catalog_ids(root)

    seen_ids: dict[str, str] = {}
    seen_ext_ids: dict[tuple[str, str], str] = {}

    # 1. Validate docs/literature/index.d/*.json
    index_dir = lit_root / "index.d"
    accepted_ids: set[str] = set()
    if index_dir.is_dir():
        for shard in sorted(index_dir.glob("*.json")):
            rel = f"docs/literature/index.d/{shard.name}"
            text = _check_text_hygiene(shard, rel, problems)
            if text is None:
                continue
            try:
                obj = json.loads(text)
            except json.JSONDecodeError as exc:
                problems.append(_problem("invalid-json", rel, "shard", str(exc)))
                continue
            if not isinstance(obj, dict):
                problems.append(_problem("invalid-shard", rel, "shard", "expected JSON object"))
                continue

            if obj.get("schema_version") != SCHEMA_VERSION:
                problems.append(_problem("schema-version", rel, "schema_version", f"expected {SCHEMA_VERSION}"))

            raw_id = obj.get("id")
            if not _is_nonempty_str(raw_id) or not ID_RE.match(raw_id):
                problems.append(_problem("invalid-id", rel, "id", f"invalid canonical id {raw_id!r}"))
                continue
            entry_id = raw_id
            if shard.stem != entry_id:
                problems.append(_problem("filename-mismatch", entry_id, "id", f"filename {shard.name!r} != {entry_id}.json"))
            if entry_id in seen_ids:
                problems.append(_problem("duplicate-id", entry_id, "id", f"duplicate of {seen_ids[entry_id]}"))
            seen_ids[entry_id] = rel
            accepted_ids.add(entry_id)

            if obj.get("track") not in tracks:
                problems.append(_problem("invalid-track", entry_id, "track", f"unknown track {obj.get('track')!r}"))
            if obj.get("resource_type") not in res_types:
                problems.append(_problem("invalid-resource-type", entry_id, "resource_type", f"unknown {obj.get('resource_type')!r}"))
            for req_str in ("title", "language", "venue", "one_line_takeaway"):
                if not _is_nonempty_str(obj.get(req_str)):
                    problems.append(_problem("missing-field", entry_id, req_str, "must be a non-empty string"))

            authors = obj.get("authors")
            if not isinstance(authors, list) or not authors or not all(_is_nonempty_str(a) for a in authors):
                problems.append(_problem("invalid-authors", entry_id, "authors", "must be a non-empty list of strings"))
            year = obj.get("year")
            if not isinstance(year, int) or not (1742 <= year <= 2100):
                problems.append(_problem("invalid-year", entry_id, "year", f"expected integer in [1742,2100], got {year!r}"))
            key_results = obj.get("key_results")
            if not isinstance(key_results, list) or not key_results or not all(_is_nonempty_str(k) for k in key_results):
                problems.append(_problem("invalid-key-results", entry_id, "key_results", "must be non-empty list of strings"))

            _check_identifiers(entry_id, obj.get("identifiers"), seen_ext_ids, problems)

            # Taxonomy checks
            etax = obj.get("taxonomy")
            if not isinstance(etax, dict):
                problems.append(_problem("invalid-taxonomy", entry_id, "taxonomy", "must be an object"))
            else:
                for field_name, allowed_set in (
                    ("domains", domains),
                    ("methods", methods),
                    ("hypotheses", hypotheses),
                ):
                    vals = etax.get(field_name)
                    if not isinstance(vals, list) or not vals:
                        problems.append(_problem("invalid-taxonomy-list", entry_id, f"taxonomy.{field_name}", "must be non-empty list"))
                    else:
                        for v in vals:
                            if v not in allowed_set:
                                problems.append(_problem("unknown-taxonomy-value", entry_id, f"taxonomy.{field_name}", f"unknown {v!r}"))
                eff = etax.get("constants_effective")
                if eff is not None and not isinstance(eff, bool):
                    problems.append(_problem("invalid-effective", entry_id, "taxonomy.constants_effective", "must be bool or null"))
                rb = etax.get("related_barriers", [])
                if not isinstance(rb, list):
                    problems.append(_problem("invalid-barriers", entry_id, "taxonomy.related_barriers", "must be a list"))
                elif known_barriers is not None:
                    for b in rb:
                        if b not in known_barriers:
                            problems.append(_problem("unknown-barrier", entry_id, "taxonomy.related_barriers", f"{b!r} not in route_barriers_2026.json"))
                rm = etax.get("related_toolkit_modules", [])
                if not isinstance(rm, list):
                    problems.append(_problem("invalid-modules", entry_id, "taxonomy.related_toolkit_modules", "must be a list"))
                elif known_modules is not None:
                    for m in rm:
                        if m not in known_modules:
                            problems.append(_problem("unknown-toolkit-module", entry_id, "taxonomy.related_toolkit_modules", f"{m!r} not in tool catalog"))

            # Mandatory Pen-and-Paper Audit Gate
            audit = obj.get("audit")
            if not isinstance(audit, dict):
                problems.append(_problem("missing-audit", entry_id, "audit", "mandatory pen-and-paper audit block missing"))
            else:
                status = audit.get("status")
                if status not in accepted_statuses:
                    problems.append(
                        _problem(
                            "unapproved-audit-status",
                            entry_id,
                            "audit.status",
                            f"index.d only allows {sorted(accepted_statuses)}, found {status!r}",
                        )
                    )
                if audit.get("provenance_tier") not in prov_tiers:
                    problems.append(_problem("invalid-provenance", entry_id, "audit.provenance_tier", f"unknown {audit.get('provenance_tier')!r}"))
                if not isinstance(audit.get("unrefereed"), bool):
                    problems.append(_problem("invalid-unrefereed", entry_id, "audit.unrefereed", "must be boolean"))
                if not _is_valid_iso_date(audit.get("audited_at")):
                    problems.append(_problem("invalid-date", entry_id, "audit.audited_at", "expected YYYY-MM-DD"))
                if not _is_nonempty_str(audit.get("auditor")):
                    problems.append(_problem("missing-field", entry_id, "audit.auditor", "must be non-empty string"))
                if not _is_nonempty_str(audit.get("summary")):
                    problems.append(_problem("missing-field", entry_id, "audit.summary", "must be non-empty string"))
                caveats = audit.get("caveats")
                if not isinstance(caveats, list) or not all(_is_nonempty_str(c) for c in caveats):
                    problems.append(_problem("invalid-caveats", entry_id, "audit.caveats", "must be a list of non-empty strings"))
                elif status in {"VERIFIED_WITH_CAVEATS", "PARTIAL_TOOL_ONLY"} and not caveats:
                    problems.append(_problem("missing-caveats", entry_id, "audit.caveats", f"status {status} requires explicit caveats"))
                checked_map = _check_checklist(entry_id, audit.get("checklist"), checklist_keys, checklist_vals, problems)
                if status == "VERIFIED_SOUND" and any(v == "FAIL" for v in checked_map.values()):
                    problems.append(_problem("sound-with-fail", entry_id, "audit.checklist", "VERIFIED_SOUND cannot have FAIL checklist items"))

            # Acquisition checks
            acq = obj.get("acquisition")
            if not isinstance(acq, dict):
                problems.append(_problem("missing-acquisition", entry_id, "acquisition", "must be an object"))
            else:
                if acq.get("access") not in access_levels:
                    problems.append(_problem("invalid-access", entry_id, "acquisition.access", f"unknown {acq.get('access')!r}"))
                if acq.get("text_provenance") not in text_provs:
                    problems.append(_problem("invalid-text-prov", entry_id, "acquisition.text_provenance", f"unknown {acq.get('text_provenance')!r}"))
                if not _is_nonempty_str(acq.get("copyright_note")):
                    problems.append(_problem("missing-copyright-note", entry_id, "acquisition.copyright_note", "must be non-empty string"))
                sources = acq.get("sources")
                if not isinstance(sources, list) or not sources:
                    problems.append(_problem("invalid-sources", entry_id, "acquisition.sources", "must be a non-empty list"))
                else:
                    for idx, src in enumerate(sources):
                        if not isinstance(src, dict) or not _is_nonempty_str(src.get("kind")) or not _is_nonempty_str(src.get("url")):
                            problems.append(_problem("invalid-source-item", entry_id, f"acquisition.sources[{idx}]", "must contain non-empty kind and url"))

            # Lifecycle checks
            lc = obj.get("lifecycle")
            if not isinstance(lc, dict):
                problems.append(_problem("missing-lifecycle", entry_id, "lifecycle", "must be an object"))
            else:
                if not _is_nonempty_str(lc.get("latest_version")):
                    problems.append(_problem("missing-field", entry_id, "lifecycle.latest_version", "must be non-empty string"))
                if not _is_valid_iso_date(lc.get("last_checked_at")):
                    problems.append(_problem("invalid-date", entry_id, "lifecycle.last_checked_at", "expected YYYY-MM-DD"))
                if not isinstance(lc.get("watch_for_updates"), bool):
                    problems.append(_problem("invalid-watch", entry_id, "lifecycle.watch_for_updates", "must be boolean"))
                sup = lc.get("superseded_by", [])
                if not isinstance(sup, list):
                    problems.append(_problem("invalid-superseded", entry_id, "lifecycle.superseded_by", "must be list"))
                elif isinstance(audit, dict) and audit.get("status") == "SUPERSEDED" and not sup:
                    problems.append(_problem("missing-superseded-by", entry_id, "lifecycle.superseded_by", "SUPERSEDED status requires superseded_by target"))

            # L2 Digest check
            _check_digest_file(root, entry_id, obj.get("digest_path"), problems)

    # 2. Check for orphan digests
    digests_dir = lit_root / "digests"
    if digests_dir.is_dir():
        for md in sorted(digests_dir.glob("*.md")):
            if md.stem not in accepted_ids:
                problems.append(
                    _problem(
                        "orphan-digest",
                        md.stem,
                        "digests",
                        f"docs/literature/digests/{md.name} has no matching index.d/{md.stem}.json",
                    )
                )

    # 3. Validate docs/literature/rejected.d/*.json
    rejected_dir = lit_root / "rejected.d"
    if rejected_dir.is_dir():
        for shard in sorted(rejected_dir.glob("*.json")):
            rel = f"docs/literature/rejected.d/{shard.name}"
            text = _check_text_hygiene(shard, rel, problems)
            if text is None:
                continue
            try:
                obj = json.loads(text)
            except json.JSONDecodeError as exc:
                problems.append(_problem("invalid-json", rel, "shard", str(exc)))
                continue
            if not isinstance(obj, dict):
                problems.append(_problem("invalid-shard", rel, "shard", "expected JSON object"))
                continue
            if obj.get("schema_version") != SCHEMA_VERSION:
                problems.append(_problem("schema-version", rel, "schema_version", f"expected {SCHEMA_VERSION}"))
            raw_id = obj.get("id")
            if not _is_nonempty_str(raw_id) or not ID_RE.match(raw_id):
                problems.append(_problem("invalid-id", rel, "id", f"invalid canonical id {raw_id!r}"))
                continue
            entry_id = raw_id
            if shard.stem != entry_id:
                problems.append(_problem("filename-mismatch", entry_id, "id", f"filename {shard.name!r} != {entry_id}.json"))
            if entry_id in seen_ids:
                problems.append(_problem("cross-pool-duplicate-id", entry_id, "id", f"collides with {seen_ids[entry_id]}"))
            seen_ids[entry_id] = rel

            if obj.get("track") not in tracks:
                problems.append(_problem("invalid-track", entry_id, "track", f"unknown track {obj.get('track')!r}"))
            for req_str in ("title", "venue"):
                if not _is_nonempty_str(obj.get(req_str)):
                    problems.append(_problem("missing-field", entry_id, req_str, "must be non-empty string"))
            _check_identifiers(entry_id, obj.get("identifiers"), seen_ext_ids, problems)

            audit = obj.get("audit")
            if not isinstance(audit, dict):
                problems.append(_problem("missing-audit", entry_id, "audit", "rejected entry requires audit object"))
            else:
                if audit.get("status") not in rejected_statuses:
                    problems.append(_problem("invalid-rejected-status", entry_id, "audit.status", f"expected {sorted(rejected_statuses)}"))
                if audit.get("provenance_tier") not in prov_tiers:
                    problems.append(_problem("invalid-provenance", entry_id, "audit.provenance_tier", f"unknown {audit.get('provenance_tier')!r}"))
                if not _is_valid_iso_date(audit.get("audited_at")):
                    problems.append(_problem("invalid-date", entry_id, "audit.audited_at", "expected YYYY-MM-DD"))
                reasons = audit.get("rejection_reasons")
                if not isinstance(reasons, list) or not reasons or not all(_is_nonempty_str(r) for r in reasons):
                    problems.append(_problem("missing-rejection-reasons", entry_id, "audit.rejection_reasons", "must be non-empty list of strings"))
                rb = audit.get("related_barriers", [])
                if known_barriers is not None and isinstance(rb, list):
                    for b in rb:
                        if b not in known_barriers:
                            problems.append(_problem("unknown-barrier", entry_id, "audit.related_barriers", f"{b!r} not in route_barriers_2026.json"))
                checked_map = _check_checklist(entry_id, audit.get("checklist"), checklist_keys, checklist_vals, problems)
                if checked_map and not any(v == "FAIL" for v in checked_map.values()):
                    problems.append(_problem("rejected-without-fail", entry_id, "audit.checklist", "QUARANTINED_ERRONEOUS must have at least one FAIL item"))

    # 4. Validate state shards
    state_dir = lit_root / "state"
    for sub in ("watermarks.d", "query_ledger.d", "crawl_queue.d"):
        sub_dir = state_dir / sub
        if not sub_dir.is_dir():
            continue
        for jf in sorted(sub_dir.glob("*.json")):
            rel = f"docs/literature/state/{sub}/{jf.name}"
            text = _check_text_hygiene(jf, rel, problems)
            if text is None:
                continue
            try:
                obj = json.loads(text)
            except json.JSONDecodeError as exc:
                problems.append(_problem("invalid-json", rel, "state", str(exc)))
                continue
            if not isinstance(obj, dict) or obj.get("schema_version") != SCHEMA_VERSION:
                problems.append(_problem("schema-version", rel, "schema_version", f"expected {SCHEMA_VERSION}"))
                continue
            if sub == "watermarks.d":
                if "sources" in obj:
                    if not _is_nonempty_str(obj.get("batch_id")):
                        problems.append(_problem("invalid-watermark-shard", rel, "batch_id", "per-wave watermark shard requires non-empty batch_id"))
                    srcs = obj.get("sources")
                    if not isinstance(srcs, dict) or not srcs:
                        problems.append(_problem("invalid-watermark-shard", rel, "sources", "per-wave watermark shard requires non-empty sources mapping"))
                    else:
                        for src_name, ts in srcs.items():
                            if not _is_nonempty_str(src_name) or not _is_valid_iso_utc(ts):
                                problems.append(_problem("invalid-watermark-timestamp", rel, f"sources.{src_name}", f"expected ISO-8601 UTC timestamp, got {ts!r}"))
                else:
                    if not _is_nonempty_str(obj.get("source")):
                        problems.append(_problem("invalid-watermark-shard", rel, "source", "baseline watermark shard requires non-empty source"))
                    if not _is_valid_iso_utc(obj.get("last_synced_utc")):
                        problems.append(_problem("invalid-watermark-timestamp", rel, "last_synced_utc", f"expected ISO-8601 UTC timestamp, got {obj.get('last_synced_utc')!r}"))

    return problems


def main(argv: list[str] | None = None) -> int:
    _configure_utf8_stdio()
    parser = argparse.ArgumentParser(
        description="Deterministic offline integrity & pen-and-paper audit validator for docs/literature/."
    )
    parser.add_argument("--root", type=Path, default=REPO_ROOT, help="repository root to validate")
    args = parser.parse_args(argv)
    problems = check_literature(args.root)
    if problems:
        for p in problems:
            print(p)
        print(f"FAIL: {len(problems)} literature knowledge-base problem(s) found.")
        return 1
    print("PASS: literature knowledge base is consistent and all pen-and-paper audit gates succeeded.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
