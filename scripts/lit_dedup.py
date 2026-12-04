#!/usr/bin/env python3
"""Two-level offline deduplication and canonicalization engine for docs/literature/.

Prevents duplicate harvesting and duplicate pen-and-paper auditing across sessions:
  Level 1 (--check-query): checks docs/literature/state/query_ledger.d/*.json so
      exhausted search queries/date windows are not re-run unnecessarily.
  Level 2 (--candidates): scans ALL three pools simultaneously:
      - docs/literature/index.d/*.json      (accepted)
      - docs/literature/rejected.d/*.json   (quarantined / erroneous)
      - docs/literature/state/crawl_queue.d/*.json (queued / pending audit)
      matching via Tier-1 canonical identifiers (DOI, versionless arXiv ID,
      Zenodo Concept DOI, Zbl, MR, OpenAlex, S2, EuDML, Numdam, aiXiv, ISBN,
      GitHub owner/repo, canonical URL, text_sha256), Tier-2 multilingual
      author+year+title normalization, and Tier-3 character 3-gram cosine
      similarity (pure Python stdlib).
"""
from __future__ import annotations

import argparse
import datetime as dt
import json
import math
import re
import sys
import unicodedata
from collections import Counter
from pathlib import Path
from typing import Any
from urllib.parse import parse_qsl, urlencode, urlparse

REPO_ROOT = Path(__file__).resolve().parents[1]
LIT_REL = Path("docs") / "literature"

_LATEX_CMD_RE = re.compile(r"\\[A-Za-z]+|[{}$^_]")
_NON_ALNUM_RE = re.compile(r"[^a-z0-9\s]+")
_ARXIV_PREFIX_RE = re.compile(r"^(?:https?://(?:export\.)?arxiv\.org/(?:abs|pdf|e-print)/|arxiv:)", re.IGNORECASE)
_ARXIV_VER_RE = re.compile(r"(v\d+)(?:\.pdf)?$", re.IGNORECASE)
_DOI_PREFIX_RE = re.compile(r"^(?:https?://(?:dx\.)?doi\.org/|doi:)", re.IGNORECASE)
_GH_PREFIX_RE = re.compile(r"^https?://(?:www\.)?github\.com/", re.IGNORECASE)

TITLE_STOPWORDS = frozenset(
    {
        "a", "an", "and", "as", "at", "by", "for", "from", "in", "into", "is", "of",
        "on", "or", "over", "the", "to", "under", "with", "sur", "le", "la", "les",
        "des", "du", "et", "uber", "die", "der", "das", "und", "von",
    }
)
TRACKING_PARAMS = frozenset({"utm_source", "utm_medium", "utm_campaign", "utm_term", "utm_content", "ref", "download"})

EXT_ID_KEYS = (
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


def load_transliteration_map(root: Path = REPO_ROOT) -> dict[str, str]:
    tax_path = root / LIT_REL / "TAXONOMY.json"
    if not tax_path.is_file():
        return {}
    try:
        data = json.loads(tax_path.read_text(encoding="utf-8"))
        raw = data.get("author_transliteration_map", {})
        return {str(k).casefold(): str(v).casefold() for k, v in raw.items()}
    except (OSError, json.JSONDecodeError):
        return {}


def strip_accents(text: str) -> str:
    decomposed = unicodedata.normalize("NFKD", text)
    return "".join(ch for ch in decomposed if not unicodedata.combining(ch))


def normalize_doi(raw: object) -> str | None:
    if not isinstance(raw, str) or not raw.strip():
        return None
    cleaned = _DOI_PREFIX_RE.sub("", raw.strip()).strip().rstrip("/").lower()
    return cleaned or None


def split_arxiv_id(raw: object) -> tuple[str | None, str | None]:
    """Return ``(versionless_base, version_tag_or_None)`` for an arXiv ID or URL."""
    if not isinstance(raw, str) or not raw.strip():
        return None, None
    s = _ARXIV_PREFIX_RE.sub("", raw.strip()).strip()
    if s.lower().endswith(".pdf"):
        s = s[:-4]
    ver = None
    m = _ARXIV_VER_RE.search(s)
    if m:
        ver = m.group(1).lower()
        s = s[: m.start()]
    s = s.strip("/").lower()
    return (s or None), ver


def normalize_github(raw: object) -> str | None:
    if not isinstance(raw, str) or not raw.strip():
        return None
    s = _GH_PREFIX_RE.sub("", raw.strip()).strip().rstrip("/")
    if s.endswith(".git"):
        s = s[:-4]
    parts = [p for p in s.split("/") if p]
    if len(parts) >= 2:
        return f"{parts[0]}/{parts[1]}".lower()
    return None


def normalize_url(raw: object) -> str | None:
    if not isinstance(raw, str) or not raw.strip():
        return None
    try:
        parsed = urlparse(raw.strip())
    except ValueError:
        return None
    if not parsed.netloc:
        return None
    host = parsed.netloc.lower()
    if host.startswith("www."):
        host = host[4:]
    path = parsed.path.rstrip("/")
    kept_q = [(k, v) for k, v in parse_qsl(parsed.query, keep_blank_values=False) if k.lower() not in TRACKING_PARAMS]
    query = urlencode(sorted(kept_q))
    return f"{host}{path}" + (f"?{query}" if query else "")


def normalize_title(raw: object) -> str:
    if not isinstance(raw, str):
        return ""
    s = _LATEX_CMD_RE.sub(" ", raw)
    s = strip_accents(s).casefold()
    s = _NON_ALNUM_RE.sub(" ", s)
    tokens = [tok for tok in s.split() if tok and tok not in TITLE_STOPWORDS]
    return " ".join(tokens)


def normalize_author_surname(raw: object, translit_map: dict[str, str]) -> str:
    if not isinstance(raw, str) or not raw.strip():
        return ""
    s = raw.strip()
    low = s.casefold()
    if low in translit_map:
        return translit_map[low]
    folded = _NON_ALNUM_RE.sub(" ", strip_accents(low)).strip()
    if folded in translit_map:
        return translit_map[folded]
    # Handle "Surname, Given" vs "Given Surname"
    if "," in s:
        surname_raw = s.split(",", 1)[0].strip()
    else:
        parts = s.split()
        surname_raw = parts[-1] if parts else s
    s_low = surname_raw.casefold()
    if s_low in translit_map:
        return translit_map[s_low]
    s_folded = _NON_ALNUM_RE.sub("", strip_accents(s_low))
    return translit_map.get(s_folded, s_folded)


def trigram_counter(text: str) -> Counter[str]:
    padded = f"  {text}  "
    if len(padded) < 3:
        return Counter({padded: 1}) if padded.strip() else Counter()
    return Counter(padded[i : i + 3] for i in range(len(padded) - 2))


def trigram_cosine(a: str, b: str) -> float:
    if not a or not b:
        return 0.0
    if a == b:
        return 1.0
    ca, cb = trigram_counter(a), trigram_counter(b)
    dot = sum(v * cb[k] for k, v in ca.items() if k in cb)
    if dot == 0:
        return 0.0
    na = math.sqrt(sum(v * v for v in ca.values()))
    nb = math.sqrt(sum(v * v for v in cb.values()))
    return dot / (na * nb) if na and nb else 0.0


def extract_canonical_identifiers(record: dict[str, Any]) -> tuple[dict[str, str], str | None]:
    """Extract normalized identifier map and optional arXiv version tag."""
    ids_in = record.get("identifiers") if isinstance(record.get("identifiers"), dict) else {}
    out: dict[str, str] = {}
    arxiv_ver: str | None = None

    for key in EXT_ID_KEYS:
        val = ids_in.get(key)
        if val is None and key in record:
            val = record.get(key)
        if key == "arxiv_base" and val is None:
            val = ids_in.get("arxiv") or record.get("arxiv") or record.get("arxiv_id")
        if val is None:
            continue
        if key in {"doi", "zenodo_concept_doi"}:
            norm = normalize_doi(val)
        elif key == "arxiv_base":
            norm, arxiv_ver = split_arxiv_id(val)
        elif key == "github_repo":
            norm = normalize_github(val)
        else:
            norm = str(val).strip().lower() or None
        if norm:
            out[key] = norm

    # Collect URLs & sha256 from acquisition.sources or top-level url/text_sha256
    acq = record.get("acquisition") if isinstance(record.get("acquisition"), dict) else {}
    urls: list[str] = []
    if isinstance(record.get("url"), str):
        urls.append(record["url"])
    for src in acq.get("sources") or []:
        if isinstance(src, dict):
            if isinstance(src.get("url"), str):
                urls.append(src["url"])
            if isinstance(src.get("sha256"), str) and src["sha256"].strip():
                out["text_sha256"] = src["sha256"].strip().lower()
    if isinstance(record.get("text_sha256"), str) and record["text_sha256"].strip():
        out["text_sha256"] = record["text_sha256"].strip().lower()
    for u in urls:
        nu = normalize_url(u)
        if nu:
            out.setdefault("canonical_url", nu)
            break
    return out, arxiv_ver


_PURE_ARXIV_VER_RE = re.compile(r"^(?:arxiv:)?([a-z0-9./-]+?)v(\d+)$", re.IGNORECASE)
_EMBEDDED_ARXIV_VER_RE = re.compile(r"arxiv:([a-z0-9./-]+?)v(\d+)\b", re.IGNORECASE)
_ZENODO_VER_RE = re.compile(r"^zenodo:(\d+)$", re.IGNORECASE)


def _parse_pure_arxiv_version(raw: str) -> tuple[str, int] | None:
    m = _PURE_ARXIV_VER_RE.match(raw.strip())
    if not m:
        return None
    return m.group(1).lower(), int(m.group(2))


def _parse_embedded_arxiv_version(raw: str) -> tuple[str, int] | None:
    m = _EMBEDDED_ARXIV_VER_RE.search(raw.strip())
    if not m:
        return None
    return m.group(1).lower(), int(m.group(2))


def _validate_iso_date(raw: str | None, label: str) -> str | None:
    if raw is None:
        return None
    cleaned = raw.strip()
    if not cleaned:
        return None
    try:
        dt.date.fromisoformat(cleaned)
    except ValueError as exc:
        raise ValueError(f"invalid {label} {raw!r}: expected YYYY-MM-DD") from exc
    if len(cleaned) != 10:
        raise ValueError(f"invalid {label} {raw!r}: expected YYYY-MM-DD")
    return cleaned


def _compare_versions(
    key: str,
    val: str,
    cand_ver: str,
    existing_ver: str,
) -> tuple[str, str]:
    """Compare candidate vs existing version strings without downgrading or masking cross-source updates.

    Returns ``(decision, match_reason)`` where decision is one of:
      - ``EXACT_IDENTIFIER_DUPLICATE`` (same or older numeric revision of the same version scheme, or missing version)
      - ``VERSION_UPDATE_CANDIDATE`` (strictly newer numeric revision of the same version scheme)
      - ``VERSION_REVIEW_NEEDED`` (cross-source or unorderable version differences requiring manual check)
    """
    if not cand_ver or not existing_ver:
        return "EXACT_IDENTIFIER_DUPLICATE", f"{key}={val}"

    c_norm = cand_ver.strip().lower().removeprefix("commit:")
    e_norm = existing_ver.strip().lower().removeprefix("commit:")
    if c_norm == e_norm:
        return "EXACT_IDENTIFIER_DUPLICATE", f"{key}={val}"

    # Only auto-order when candidate version itself is a pure arXiv revision
    c_arxiv = _parse_pure_arxiv_version(cand_ver)
    e_arxiv = _parse_pure_arxiv_version(existing_ver)
    if c_arxiv is not None and e_arxiv is not None and c_arxiv[0] == e_arxiv[0]:
        if c_arxiv[1] > e_arxiv[1]:
            return "VERSION_UPDATE_CANDIDATE", f"{key}={val} (v{c_arxiv[1]} > existing v{e_arxiv[1]})"
        return "EXACT_IDENTIFIER_DUPLICATE", f"{key}={val} (v{c_arxiv[1]} <= existing v{e_arxiv[1]})"

    # If existing record is a published/composite version embedding the same arXiv base (e.g. Math.Comp.2018-arXiv:1511.02032v2),
    # an older/equal pure arXiv candidate is a duplicate; a strictly higher post-publication arXiv revision needs review.
    if c_arxiv is not None and e_arxiv is None:
        emb = _parse_embedded_arxiv_version(existing_ver)
        if emb is not None and emb[0] == c_arxiv[0] and c_arxiv[1] <= emb[1]:
            return "EXACT_IDENTIFIER_DUPLICATE", f"{key}={val} (v{c_arxiv[1]} <= existing embedded v{emb[1]})"

    # Ordered numeric comparison for Zenodo record IDs
    c_zen = _ZENODO_VER_RE.match(cand_ver.strip())
    e_zen = _ZENODO_VER_RE.match(existing_ver.strip())
    if c_zen and e_zen:
        c_num, e_num = int(c_zen.group(1)), int(e_zen.group(1))
        if c_num > e_num:
            return "VERSION_UPDATE_CANDIDATE", f"{key}={val} (zenodo:{c_num} > existing zenodo:{e_num})"
        return "EXACT_IDENTIFIER_DUPLICATE", f"{key}={val} (zenodo:{c_num} <= existing zenodo:{e_num})"

    return (
        "VERSION_REVIEW_NEEDED",
        f"{key}={val} (cross-source or unorderable version diff: candidate={cand_ver!r} vs existing={existing_ver!r})",
    )


def _window_contains(
    prior_from: str,
    prior_to: str,
    req_from: str | None,
    req_to: str | None,
) -> bool:
    """Return True iff closed/open interval [prior_from, prior_to] covers [req_from, req_to].

    Empty/None endpoints are treated as unbounded (-inf for start, +inf for end):
    a bounded historical window never covers an unbounded query side. Inverted
    intervals always return False.
    """
    if prior_from and prior_to and prior_from > prior_to:
        return False
    if req_from and req_to and req_from > req_to:
        return False
    lower_covered = (not prior_from) or (bool(req_from) and prior_from <= req_from)
    upper_covered = (not prior_to) or (bool(req_to) and prior_to >= req_to)
    return lower_covered and upper_covered


class DedupIndex:
    """In-memory multi-pool index built dynamically from all sharded JSON files."""

    def __init__(self, root: Path = REPO_ROOT) -> None:
        self.root = root.resolve()
        self.translit = load_transliteration_map(self.root)
        self.records: list[dict[str, Any]] = []
        self.ext_lookup: dict[tuple[str, str], dict[str, Any]] = {}
        self._load_all_pools()

    def _register(self, record: dict[str, Any], pool: str) -> None:
        ext_ids, _ = extract_canonical_identifiers(record)
        authors = record.get("authors") if isinstance(record.get("authors"), list) else []
        first_surname = normalize_author_surname(authors[0], self.translit) if authors else ""
        titles = [str(record.get("title") or "")] + [str(t) for t in (record.get("title_alt") or [])]
        norm_titles = [normalize_title(t) for t in titles if normalize_title(t)]
        entry = {
            "id": str(record.get("id") or ""),
            "pool": pool,
            "year": record.get("year") if isinstance(record.get("year"), int) else None,
            "first_surname": first_surname,
            "norm_titles": norm_titles,
            "latest_version": str((record.get("lifecycle") or {}).get("latest_version", "")),
            "ext_ids": ext_ids,
        }
        self.records.append(entry)
        for k, v in ext_ids.items():
            self.ext_lookup.setdefault((k, v), entry)

    def _load_all_pools(self) -> None:
        lit = self.root / LIT_REL
        for sub, pool in (("index.d", "accepted"), ("rejected.d", "rejected")):
            d = lit / sub
            if d.is_dir():
                for f in sorted(d.glob("*.json")):
                    try:
                        obj = json.loads(f.read_text(encoding="utf-8"))
                        if isinstance(obj, dict):
                            self._register(obj, pool)
                    except (OSError, json.JSONDecodeError):
                        continue

        qdir = lit / "state" / "crawl_queue.d"
        if qdir.is_dir():
            for f in sorted(qdir.glob("*.json")):
                try:
                    obj = json.loads(f.read_text(encoding="utf-8"))
                except (OSError, json.JSONDecodeError):
                    continue
                items = obj.get("candidates", []) if isinstance(obj, dict) else []
                for item in items:
                    if isinstance(item, dict) and item.get("status") != "processed":
                        self._register(item, "queued")

    def classify_candidate(self, cand: dict[str, Any]) -> dict[str, Any]:
        ext_ids, arxiv_ver = extract_canonical_identifiers(cand)
        # Tier 1: exact canonical identifier collision
        for k, v in ext_ids.items():
            hit = self.ext_lookup.get((k, v))
            if hit is not None:
                cand_ver = str(
                    cand.get("version")
                    or (f"arXiv:{ext_ids['arxiv_base']}{arxiv_ver}" if arxiv_ver else "")
                    or cand.get("pinned_commit")
                    or ""
                )
                decision, reason = _compare_versions(k, v, cand_ver, hit["latest_version"])
                return {
                    "decision": decision,
                    "matched_id": hit["id"],
                    "matched_pool": hit["pool"],
                    "match_reason": reason,
                    "similarity": 1.0,
                }

        # Tier 2 & 3: normalized author/year + title 3-gram cosine
        authors = cand.get("authors") if isinstance(cand.get("authors"), list) else []
        cand_surname = normalize_author_surname(authors[0], self.translit) if authors else ""
        cand_year = cand.get("year") if isinstance(cand.get("year"), int) else None
        cand_title = normalize_title(cand.get("title") or "")

        best_sim = 0.0
        best_hit: dict[str, Any] | None = None
        if cand_title:
            for existing in self.records:
                if cand_year is not None and existing["year"] is not None:
                    if abs(cand_year - existing["year"]) > 3:
                        continue
                author_compatible = (
                    not cand_surname
                    or not existing["first_surname"]
                    or cand_surname == existing["first_surname"]
                )
                for etitle in existing["norm_titles"]:
                    sim = trigram_cosine(cand_title, etitle)
                    if not author_compatible:
                        # Require stricter title match if first-author surname differs
                        sim *= 0.85
                    if sim > best_sim:
                        best_sim = sim
                        best_hit = existing

        if best_hit is not None and best_sim >= 0.88:
            return {
                "decision": "FUZZY_HIGH_DUPLICATE",
                "matched_id": best_hit["id"],
                "matched_pool": best_hit["pool"],
                "match_reason": f"title_trigram_cosine={best_sim:.3f}",
                "similarity": round(best_sim, 4),
            }
        if best_hit is not None and best_sim >= 0.70:
            return {
                "decision": "FUZZY_REVIEW_NEEDED",
                "matched_id": best_hit["id"],
                "matched_pool": best_hit["pool"],
                "match_reason": f"title_trigram_cosine={best_sim:.3f}",
                "similarity": round(best_sim, 4),
            }

        # Register into in-memory pool so duplicates within the same batch are also caught
        self._register(cand, "incoming_batch")
        return {
            "decision": "NEW_CANDIDATE",
            "matched_id": None,
            "matched_pool": None,
            "match_reason": "unique across accepted, rejected, queued, and batch",
            "similarity": round(best_sim, 4),
        }


def check_query_ledger(
    root: Path,
    source: str,
    query: str,
    date_from: str | None = None,
    date_to: str | None = None,
) -> dict[str, Any]:
    req_from = _validate_iso_date(date_from, "date_from")
    req_to = _validate_iso_date(date_to, "date_to")
    if req_from and req_to and req_from > req_to:
        raise ValueError(f"inverted date window: date_from ({req_from}) > date_to ({req_to})")

    q_dir = root.resolve() / LIT_REL / "state" / "query_ledger.d"
    norm_q = " ".join(query.casefold().split())
    overlaps: list[dict[str, Any]] = []
    if q_dir.is_dir():
        for jf in sorted(q_dir.glob("*.json")):
            try:
                batch = json.loads(jf.read_text(encoding="utf-8"))
            except (OSError, json.JSONDecodeError):
                continue
            for item in batch.get("queries", []):
                if not isinstance(item, dict):
                    continue
                if str(item.get("source", "")).casefold() != source.casefold():
                    continue
                if " ".join(str(item.get("query", "")).casefold().split()) != norm_q:
                    continue
                prior_from = str(item.get("date_from") or "").strip()
                prior_to = str(item.get("date_to") or "").strip()
                covered = bool(
                    item.get("exhausted")
                    and _window_contains(prior_from, prior_to, req_from, req_to)
                )
                overlaps.append(
                    {
                        "batch_id": batch.get("batch_id", jf.stem),
                        "date_from": prior_from,
                        "date_to": prior_to,
                        "exhausted": bool(item.get("exhausted")),
                        "fully_covers_requested_window": covered,
                    }
                )
    return {
        "source": source,
        "query": query,
        "already_covered": any(o["fully_covers_requested_window"] for o in overlaps),
        "prior_runs": overlaps,
    }


def main(argv: list[str] | None = None) -> int:
    _configure_utf8_stdio()
    parser = argparse.ArgumentParser(
        description="Offline two-level deduplication for literature queries and candidate batches."
    )
    parser.add_argument("--root", type=Path, default=REPO_ROOT, help="repository root")
    parser.add_argument("--candidates", type=Path, help="JSON file containing a list (or {candidates: [...]}) of raw items")
    parser.add_argument("--out-new", type=Path, help="optional path to write strictly new candidates JSON")
    parser.add_argument("--out-matches", type=Path, help="optional path to write duplicate/review match report JSON")
    parser.add_argument("--check-query", action="store_true", help="check query_ledger.d before running a search")
    parser.add_argument("--source", help="platform name for --check-query")
    parser.add_argument("--query", help="query string for --check-query")
    parser.add_argument("--date-from", help="optional YYYY-MM-DD start date for --check-query")
    parser.add_argument("--date-to", help="optional YYYY-MM-DD end date for --check-query")
    args = parser.parse_args(argv)

    root = args.root.resolve()
    if args.check_query:
        if not args.source or not args.query:
            print("ERROR: --check-query requires --source and --query", file=sys.stderr)
            return 2
        try:
            res = check_query_ledger(root, args.source, args.query, args.date_from, args.date_to)
        except ValueError as exc:
            print(f"ERROR: {exc}", file=sys.stderr)
            return 2
        print(json.dumps(res, ensure_ascii=False, indent=2))
        return 0

    if not args.candidates:
        print("ERROR: pass either --candidates <file.json> or --check-query", file=sys.stderr)
        return 2
    if not args.candidates.is_file():
        print(f"ERROR: candidates file not found: {args.candidates}", file=sys.stderr)
        return 2

    raw = json.loads(args.candidates.read_text(encoding="utf-8"))
    items = raw.get("candidates", []) if isinstance(raw, dict) else raw
    if not isinstance(items, list):
        print("ERROR: candidates JSON must be a list or an object with 'candidates' list", file=sys.stderr)
        return 2

    idx = DedupIndex(root)
    new_items: list[dict[str, Any]] = []
    matches: list[dict[str, Any]] = []
    summary_counts: Counter[str] = Counter()

    for i, item in enumerate(items):
        if not isinstance(item, dict):
            continue
        verdict = idx.classify_candidate(item)
        summary_counts[verdict["decision"]] += 1
        if verdict["decision"] == "NEW_CANDIDATE":
            new_items.append(item)
        else:
            matches.append({"candidate_index": i, "candidate_title": item.get("title"), **verdict})

    if args.out_new:
        args.out_new.parent.mkdir(parents=True, exist_ok=True)
        args.out_new.write_text(json.dumps(new_items, ensure_ascii=False, indent=2) + "\n", encoding="utf-8", newline="\n")
    if args.out_matches:
        args.out_matches.parent.mkdir(parents=True, exist_ok=True)
        args.out_matches.write_text(json.dumps(matches, ensure_ascii=False, indent=2) + "\n", encoding="utf-8", newline="\n")

    report = {
        "total_candidates": len(items),
        "counts": dict(sorted(summary_counts.items())),
        "new_count": len(new_items),
        "matches": matches,
    }
    print(json.dumps(report, ensure_ascii=False, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
