#!/usr/bin/env python3
"""Explicit, copyright-respecting L3 full-text / source fetcher for docs/literature/.

By default runs in offline ``--plan-only`` mode and prints the ranked acquisition
plan for a curated canonical ID. Network download happens ONLY when ``--download``
is explicitly passed and only writes to an untracked cache directory (such as
``.cache/literature`` or a directory outside the repository root).
"""
from __future__ import annotations

import argparse
import hashlib
import json
import sys
import urllib.error
import urllib.request
from pathlib import Path
from typing import Any

SCRIPT_DIR = Path(__file__).resolve().parent
REPO_ROOT = SCRIPT_DIR.parent
if str(SCRIPT_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPT_DIR))

import lit_index  # noqa: E402

SOURCE_PRIORITY = {
    "ocr_mirror_md": 1,
    "latex_src": 2,
    "html_verified": 3,
    "oa_pdf": 4,
    "eudml_pdf": 5,
    "zenodo_pdf": 6,
    "aixiv_record": 7,
    "github_repo": 8,
    "publisher_doi": 9,
}
DOWNLOADABLE_KINDS = {"ocr_mirror_md", "latex_src", "html_verified", "oa_pdf", "eudml_pdf", "zenodo_pdf"}
SAFE_IN_REPO_OUT_PREFIXES = (".cache", "work")


def _configure_utf8_stdio() -> None:
    for stream in (sys.stdout, sys.stderr):
        reconfigure = getattr(stream, "reconfigure", None)
        if callable(reconfigure):
            try:
                reconfigure(encoding="utf-8", errors="replace")
            except (OSError, ValueError):
                pass


def is_safe_output_dir(out_dir: Path, repo_root: Path) -> bool:
    """Prevent accidental writes of downloaded PDFs/archives into tracked repo folders."""
    out_resolved = out_dir.resolve()
    root_resolved = repo_root.resolve()
    try:
        rel = out_resolved.relative_to(root_resolved)
    except ValueError:
        return True  # outside repository root
    return bool(rel.parts) and rel.parts[0] in SAFE_IN_REPO_OUT_PREFIXES


def select_best_source(entry: dict[str, Any], preferred_kind: str | None = None) -> dict[str, Any] | None:
    acq = entry.get("acquisition") if isinstance(entry.get("acquisition"), dict) else {}
    sources = [s for s in (acq.get("sources") or []) if isinstance(s, dict) and s.get("url")]
    if not sources:
        return None
    if preferred_kind:
        for src in sources:
            if src.get("kind") == preferred_kind:
                return src
        return None
    return sorted(sources, key=lambda s: SOURCE_PRIORITY.get(str(s.get("kind", "")), 99))[0]


def build_acquisition_plan(entry: dict[str, Any], preferred_kind: str | None = None) -> dict[str, Any]:
    acq = entry.get("acquisition") if isinstance(entry.get("acquisition"), dict) else {}
    best = select_best_source(entry, preferred_kind=preferred_kind)
    access = str(acq.get("access", "closed_bibliographic_only"))
    downloadable = bool(best and best.get("kind") in DOWNLOADABLE_KINDS and access != "closed_bibliographic_only")
    return {
        "id": entry.get("id"),
        "title": entry.get("title"),
        "venue": entry.get("venue"),
        "digest_path": entry.get("digest_path"),
        "access": access,
        "text_provenance": acq.get("text_provenance"),
        "copyright_note": acq.get("copyright_note"),
        "identifiers": entry.get("identifiers", {}),
        "selected_source": best,
        "downloadable": downloadable,
        "status": "READY_TO_FETCH" if downloadable else ("GIT_CLONE_OR_PINNED_REF" if best and best.get("kind") == "github_repo" else "BIBLIOGRAPHIC_ONLY"),
    }


def _sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def _infer_filename(entry_id: str, src: dict[str, Any]) -> str:
    kind = str(src.get("kind", "blob"))
    ext_map = {
        "ocr_mirror_md": ".md",
        "latex_src": ".tar.gz",
        "html_verified": ".html",
        "oa_pdf": ".pdf",
        "eudml_pdf": ".pdf",
        "zenodo_pdf": ".pdf",
    }
    return f"{entry_id}{ext_map.get(kind, '.bin')}"


def download_source(entry_id: str, src: dict[str, Any], out_dir: Path, timeout: int = 30) -> dict[str, Any]:
    url = str(src["url"])
    expected_sha = src.get("sha256")
    target_dir = out_dir / entry_id
    target_dir.mkdir(parents=True, exist_ok=True)
    dest = target_dir / _infer_filename(entry_id, src)

    req = urllib.request.Request(url, headers={"User-Agent": "goldbach-grh-circle-toolkit-lit-fetch/1.0"})
    with urllib.request.urlopen(req, timeout=timeout) as resp:
        data = resp.read()
    actual_sha = _sha256_bytes(data)
    if isinstance(expected_sha, str) and expected_sha.strip():
        if actual_sha.lower() != expected_sha.strip().lower():
            raise ValueError(
                f"SHA-256 mismatch for {entry_id}: expected {expected_sha.strip().lower()}, got {actual_sha}"
            )
    dest.write_bytes(data)
    manifest = {
        "id": entry_id,
        "kind": src.get("kind"),
        "url": url,
        "file": str(dest),
        "bytes": len(data),
        "sha256": actual_sha,
        "sha256_verified": bool(expected_sha),
    }
    (target_dir / "manifest.json").write_text(
        json.dumps(manifest, ensure_ascii=False, indent=2) + "\n",
        encoding="utf-8",
        newline="\n",
    )
    return manifest


def main(argv: list[str] | None = None) -> int:
    _configure_utf8_stdio()
    parser = argparse.ArgumentParser(
        description="Explicit, copyright-respecting L3 full-text / source acquisition helper."
    )
    parser.add_argument("--root", type=Path, default=REPO_ROOT, help="repository root")
    parser.add_argument("--id", required=True, dest="entry_id", help="canonical literature id in docs/literature/index.d/")
    parser.add_argument("--source-kind", default=None, help="explicit source kind override (e.g. latex_src, oa_pdf)")
    parser.add_argument(
        "--out",
        type=Path,
        default=REPO_ROOT / ".cache" / "literature",
        help="output cache directory (must be .cache/, work/, or outside repo root)",
    )
    parser.add_argument(
        "--download",
        action="store_true",
        help="actually fetch open-access L3 artifact over HTTP (omit for offline plan-only mode)",
    )
    parser.add_argument("--timeout", type=int, default=30, help="HTTP timeout in seconds")
    args = parser.parse_args(argv)

    root = args.root.resolve()
    entries = lit_index.load_entries(root, include_rejected=False)
    matches = [e for e in entries if e.get("id") == args.entry_id]
    if not matches:
        print(f"ERROR: entry {args.entry_id!r} not found in docs/literature/index.d/", file=sys.stderr)
        return 1

    plan = build_acquisition_plan(matches[0], preferred_kind=args.source_kind)
    if not args.download:
        print(json.dumps(plan, ensure_ascii=False, indent=2))
        return 0

    if not is_safe_output_dir(args.out, root):
        print(
            f"ERROR: refusing to download L3 artifacts into tracked repository path {args.out}; "
            "use .cache/literature, work/, or a path outside the repo.",
            file=sys.stderr,
        )
        return 2

    if not plan["downloadable"] or not plan["selected_source"]:
        print(json.dumps(plan, ensure_ascii=False, indent=2))
        return 0

    try:
        manifest = download_source(args.entry_id, plan["selected_source"], args.out.resolve(), timeout=args.timeout)
    except (urllib.error.URLError, OSError, ValueError) as exc:
        print(f"ERROR: failed to fetch {args.entry_id}: {exc}", file=sys.stderr)
        return 1

    print(json.dumps({**plan, "downloaded": manifest}, ensure_ascii=False, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
