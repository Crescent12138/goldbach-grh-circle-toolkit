#!/usr/bin/env python3
"""Offline L1/L2 query CLI for the Goldbach Literature & Frontier Tool Knowledge Base.

Reads sharded entries from ``docs/literature/index.d/*.json`` (and optionally
``docs/literature/rejected.d/*.json`` when ``--include-rejected`` is passed)
without network access or third-party dependencies.
"""
from __future__ import annotations

import argparse
import datetime as dt
import json
import sys
from collections import Counter
from pathlib import Path
from typing import Any

REPO_ROOT = Path(__file__).resolve().parents[1]
LIT_REL = Path("docs") / "literature"
INDEX_DIR_REL = LIT_REL / "index.d"
REJECTED_DIR_REL = LIT_REL / "rejected.d"
WATERMARKS_DIR_REL = LIT_REL / "state" / "watermarks.d"


def _configure_utf8_stdio() -> None:
    for stream in (sys.stdout, sys.stderr):
        reconfigure = getattr(stream, "reconfigure", None)
        if callable(reconfigure):
            try:
                reconfigure(encoding="utf-8", errors="replace")
            except (OSError, ValueError):
                pass


def _load_json_shards(directory: Path, pool: str) -> list[dict[str, Any]]:
    entries: list[dict[str, Any]] = []
    if not directory.is_dir():
        return entries
    for shard in sorted(directory.glob("*.json")):
        if not shard.is_file():
            continue
        try:
            obj = json.loads(shard.read_text(encoding="utf-8"))
        except (OSError, UnicodeDecodeError, json.JSONDecodeError) as exc:
            print(f"warning: skipping unreadable literature shard {shard}: {exc}", file=sys.stderr)
            continue
        if not isinstance(obj, dict) or not isinstance(obj.get("id"), str):
            print(f"warning: skipping malformed literature shard {shard}", file=sys.stderr)
            continue
        record = dict(obj)
        record["_pool"] = pool
        entries.append(record)
    return entries


def load_entries(root: Path = REPO_ROOT, include_rejected: bool = False) -> list[dict[str, Any]]:
    root = root.resolve()
    rows = _load_json_shards(root / INDEX_DIR_REL, pool="accepted")
    if include_rejected:
        rows.extend(_load_json_shards(root / REJECTED_DIR_REL, pool="rejected"))
    return rows


def _parse_iso_date(raw: object) -> dt.date | None:
    if not isinstance(raw, str):
        return None
    try:
        return dt.date.fromisoformat(raw.strip()[:10])
    except ValueError:
        return None


def _parse_iso_utc(raw: object) -> dt.datetime | None:
    if not isinstance(raw, str) or not raw.strip():
        return None
    s = raw.strip()
    if s.endswith("Z"):
        s = s[:-1] + "+00:00"
    try:
        parsed = dt.datetime.fromisoformat(s)
    except ValueError:
        return None
    if parsed.tzinfo is None:
        return None
    return parsed.astimezone(dt.timezone.utc)


def filter_entries(
    entries: list[dict[str, Any]],
    *,
    entry_id: str | None = None,
    track: str | None = None,
    resource_type: str | None = None,
    domain: str | None = None,
    method: str | None = None,
    hypothesis: str | None = None,
    audit_statuses: set[str] | None = None,
    effective_only: bool = False,
    barrier: str | None = None,
    module: str | None = None,
    query: str | None = None,
    stale_days: int | None = None,
    as_of: dt.date | None = None,
) -> list[dict[str, Any]]:
    ref_date = as_of or dt.datetime.now(dt.timezone.utc).date()
    q_fold = query.casefold().strip() if query else ""
    out: list[dict[str, Any]] = []
    for row in entries:
        if entry_id is not None and row.get("id") != entry_id:
            continue
        if track is not None and row.get("track") != track:
            continue
        if resource_type is not None and row.get("resource_type") != resource_type:
            continue

        tax = row.get("taxonomy") if isinstance(row.get("taxonomy"), dict) else {}
        audit = row.get("audit") if isinstance(row.get("audit"), dict) else {}
        lifecycle = row.get("lifecycle") if isinstance(row.get("lifecycle"), dict) else {}

        if domain is not None and domain not in (tax.get("domains") or []):
            continue
        if method is not None and method not in (tax.get("methods") or []):
            continue
        if hypothesis is not None and hypothesis not in (tax.get("hypotheses") or []):
            continue
        if audit_statuses is not None and audit.get("status") not in audit_statuses:
            continue
        if effective_only and tax.get("constants_effective") is not True:
            continue

        row_barriers = list(tax.get("related_barriers") or []) + list(audit.get("related_barriers") or [])
        if barrier is not None and barrier not in row_barriers:
            continue
        if module is not None and module not in (tax.get("related_toolkit_modules") or []):
            continue

        if stale_days is not None:
            if not lifecycle.get("watch_for_updates"):
                continue
            checked = _parse_iso_date(lifecycle.get("last_checked_at"))
            if checked is not None and (ref_date - checked).days < stale_days:
                continue

        if q_fold:
            haystack = json.dumps(row, ensure_ascii=False).casefold()
            if q_fold not in haystack:
                continue
        out.append(row)
    return out


def format_brief(rows: list[dict[str, Any]]) -> str:
    lines: list[str] = []
    for row in rows:
        audit = row.get("audit") if isinstance(row.get("audit"), dict) else {}
        tax = row.get("taxonomy") if isinstance(row.get("taxonomy"), dict) else {}
        hyps = ",".join(tax.get("hypotheses") or ["-"])
        status = str(audit.get("status", "UNKNOWN"))
        if row.get("_pool") == "rejected":
            reasons = audit.get("rejection_reasons") or []
            takeaway = reasons[0] if reasons else "Quarantined"
            prefix = "[REJECTED] "
        else:
            takeaway = str(row.get("one_line_takeaway") or "")
            prefix = ""
        lines.append(
            f"{prefix}{row.get('id', '')} | {row.get('year', '')} | {row.get('track', '')} "
            f"| {status} | {hyps} | {row.get('title', '')} — {takeaway}"
        )
    lines.append(f"{len(rows)} hit(s)")
    return "\n".join(lines)


def compute_stats(root: Path = REPO_ROOT) -> dict[str, Any]:
    root = root.resolve()
    accepted = _load_json_shards(root / INDEX_DIR_REL, pool="accepted")
    rejected = _load_json_shards(root / REJECTED_DIR_REL, pool="rejected")
    by_track = Counter(str(r.get("track", "unknown")) for r in accepted)
    by_status = Counter(str((r.get("audit") or {}).get("status", "unknown")) for r in accepted)
    by_domain: Counter[str] = Counter()
    watch_count = 0
    for r in accepted:
        tax = r.get("taxonomy") or {}
        for dom in tax.get("domains") or []:
            by_domain[str(dom)] += 1
        if (r.get("lifecycle") or {}).get("watch_for_updates"):
            watch_count += 1

    watermarks: dict[str, str] = {}
    wm_parsed: dict[str, dt.datetime | None] = {}
    wm_dir = root / WATERMARKS_DIR_REL
    if wm_dir.is_dir():
        for wm_file in sorted(wm_dir.glob("*.json")):
            try:
                obj = json.loads(wm_file.read_text(encoding="utf-8"))
            except (OSError, json.JSONDecodeError):
                continue
            if not isinstance(obj, dict):
                continue
            updates: list[tuple[str, str]] = []
            if isinstance(obj.get("sources"), dict):
                for src, ts in obj["sources"].items():
                    if isinstance(src, str) and src and isinstance(ts, str):
                        updates.append((src, ts))
            elif isinstance(obj.get("source"), str) and obj.get("source"):
                updates.append((str(obj["source"]), str(obj.get("last_synced_utc", ""))))
            else:
                updates.append((wm_file.stem, str(obj.get("last_synced_utc", ""))))

            for src, ts in updates:
                cand_dt = _parse_iso_utc(ts)
                if src not in watermarks:
                    watermarks[src] = ts
                    wm_parsed[src] = cand_dt
                    continue
                cur_dt = wm_parsed[src]
                if cand_dt is not None and (cur_dt is None or cand_dt > cur_dt):
                    watermarks[src] = ts
                    wm_parsed[src] = cand_dt
                elif cand_dt is None and cur_dt is None and ts > watermarks[src]:
                    watermarks[src] = ts

    return {
        "accepted_total": len(accepted),
        "rejected_total": len(rejected),
        "watch_for_updates_total": watch_count,
        "by_track": dict(sorted(by_track.items())),
        "by_audit_status": dict(sorted(by_status.items())),
        "by_domain": dict(sorted(by_domain.items())),
        "watermarks": dict(sorted(watermarks.items())),
    }


def strip_internal_fields(rows: list[dict[str, Any]]) -> list[dict[str, Any]]:
    return [{k: v for k, v in row.items() if not k.startswith("_")} for row in rows]


def main(argv: list[str] | None = None) -> int:
    _configure_utf8_stdio()
    parser = argparse.ArgumentParser(
        description="Offline L1/L2 query CLI for docs/literature/ (zero external dependencies)."
    )
    parser.add_argument("--root", type=Path, default=REPO_ROOT, help="repository root")
    parser.add_argument("--id", dest="entry_id", help="exact canonical literature id")
    parser.add_argument("--show-digest", action="store_true", help="print L2 Markdown digest for --id")
    parser.add_argument("--track", choices=("classic", "frontier"), help="filter by track")
    parser.add_argument("--resource-type", help="filter by resource_type")
    parser.add_argument("--domain", help="filter by taxonomy.domains item")
    parser.add_argument("--method", help="filter by taxonomy.methods item")
    parser.add_argument("--hypothesis", help="filter by taxonomy.hypotheses item")
    parser.add_argument("--audit", help="comma-separated audit.status filter")
    parser.add_argument("--effective-only", action="store_true", help="only entries with constants_effective=true")
    parser.add_argument("--barrier", help="filter by route_barriers_2026 id")
    parser.add_argument("--module", help="filter by toolkit module catalog id")
    parser.add_argument("--query", default=None, help="case-insensitive substring match across entry fields")
    parser.add_argument(
        "--include-rejected",
        action="store_true",
        help="also search docs/literature/rejected.d/ quarantine ledger",
    )
    parser.add_argument(
        "--stale-days",
        type=int,
        default=None,
        help="list watch_for_updates entries not checked for at least N days",
    )
    parser.add_argument("--as-of", default=None, help="reference YYYY-MM-DD date for --stale-days")
    parser.add_argument("--brief", action="store_true", help="compact one-line-per-hit output")
    parser.add_argument("--stats", action="store_true", help="print live SSOT statistics JSON")
    args = parser.parse_args(argv)

    root = args.root.resolve()
    if args.stats:
        print(json.dumps(compute_stats(root), ensure_ascii=False, indent=2))
        return 0

    if args.show_digest:
        if not args.entry_id:
            print("ERROR: --show-digest requires --id <canonical_id>", file=sys.stderr)
            return 2
        rows = load_entries(root, include_rejected=False)
        hits = [r for r in rows if r.get("id") == args.entry_id]
        if not hits:
            print(f"ERROR: accepted entry {args.entry_id!r} not found in docs/literature/index.d/", file=sys.stderr)
            return 1
        digest_rel = hits[0].get("digest_path")
        if not isinstance(digest_rel, str) or not digest_rel:
            print(f"ERROR: entry {args.entry_id!r} has no digest_path", file=sys.stderr)
            return 1
        digest_file = (root / digest_rel).resolve()
        try:
            digest_file.relative_to(root)
        except ValueError:
            print(f"ERROR: digest_path escapes repository root: {digest_rel!r}", file=sys.stderr)
            return 1
        if not digest_file.is_file():
            print(f"ERROR: digest file missing: {digest_rel!r}", file=sys.stderr)
            return 1
        print(digest_file.read_text(encoding="utf-8"), end="")
        return 0

    as_of_date: dt.date | None = None
    if args.as_of:
        as_of_date = _parse_iso_date(args.as_of)
        if as_of_date is None:
            print(f"ERROR: invalid --as-of date {args.as_of!r}, expected YYYY-MM-DD", file=sys.stderr)
            return 2

    audit_set = {s.strip() for s in args.audit.split(",") if s.strip()} if args.audit else None
    rows = load_entries(root, include_rejected=args.include_rejected)
    matched = filter_entries(
        rows,
        entry_id=args.entry_id,
        track=args.track,
        resource_type=args.resource_type,
        domain=args.domain,
        method=args.method,
        hypothesis=args.hypothesis,
        audit_statuses=audit_set,
        effective_only=args.effective_only,
        barrier=args.barrier,
        module=args.module,
        query=args.query,
        stale_days=args.stale_days,
        as_of=as_of_date,
    )
    if args.brief:
        print(format_brief(matched))
    else:
        print(json.dumps(strip_internal_fields(matched), ensure_ascii=False, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
