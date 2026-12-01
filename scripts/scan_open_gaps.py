#!/usr/bin/env python3
"""Local gap & community-import closure scanner for goldbach-proofs checkouts.

Reads the upstream gap metadata (`gaps.json`, or `research/gaps.json` on newer
checkouts) and `lean/Conjectures/` in a local checkout to list unresolved named
(non-cut) gaps and inspect transitive community-module import counts.

Independently authored; reads upstream metadata format from `CGandGameEngineLearner/goldbach-proofs`.
"""
from __future__ import annotations

import argparse
import json
import re
from pathlib import Path

IMPORT_RE = re.compile(r"^\s*import\s+([A-Za-z0-9_.]+)", re.MULTILINE)

# Upstream moved the metadata file without keeping a root-level copy, so probe
# both layouts in order. Root first: it is what older checkouts and this tool's
# original docs assume.
GAPS_CANDIDATES = ("gaps.json", "research/gaps.json")


def module_to_path(lean_dir: Path, mod: str) -> Path:
    return lean_dir.joinpath(*mod.split(".")).with_suffix(".lean")


def community_closure(lean_dir: Path, root_mod: str, cache: dict[str, set[str]]) -> set[str]:
    if root_mod in cache:
        return cache[root_mod]
    p = module_to_path(lean_dir, root_mod)
    if not p.exists():
        cache[root_mod] = set()
        return set()
    seen: set[str] = set()
    stack = [root_mod]
    while stack:
        cur = stack.pop()
        cp = module_to_path(lean_dir, cur)
        if not cp.exists():
            continue
        for imp in IMPORT_RE.findall(cp.read_text(encoding="utf-8", errors="ignore")):
            if imp.startswith("Conjectures.") and imp not in seen:
                seen.add(imp)
                stack.append(imp)
    cache[root_mod] = seen
    return seen


def resolve_gaps_path(repo: Path, explicit: Path | None) -> Path:
    """Return the gap metadata path, or raise SystemExit listing what was tried.

    An explicit ``--gaps`` wins and is validated; otherwise the candidates are
    probed in order so that both the legacy and the current upstream layout work.
    """
    if explicit is not None:
        if explicit.is_file():
            return explicit
        raise SystemExit(f"--gaps {explicit}: no such file")
    tried = [repo / rel for rel in GAPS_CANDIDATES]
    for candidate in tried:
        if candidate.is_file():
            return candidate
    listed = "\n".join(f"  {path}" for path in tried)
    raise SystemExit(
        "gap metadata not found; tried:\n"
        f"{listed}\n"
        "Pass --gaps PATH to point at the metadata file explicitly."
    )


def main() -> int:
    ap = argparse.ArgumentParser(description="List unresolved non-cut gaps and inspect community closure sizes")
    ap.add_argument("--repo", required=True, type=Path, help="Path to local goldbach-proofs checkout")
    ap.add_argument("--include-cuts", action="store_true", help="Include L-goldbach-cut-* tasks")
    ap.add_argument("--check-module", default=None, help="Print transitive Conjectures.* import closure for one module")
    ap.add_argument(
        "--gaps",
        default=None,
        type=Path,
        help="Explicit gap metadata path (default: probe gaps.json then research/gaps.json)",
    )
    args = ap.parse_args()

    repo = args.repo.resolve()
    lean_dir = repo / "lean"

    if args.check_module:
        cl = sorted(community_closure(lean_dir, args.check_module, {}))
        print(f"{args.check_module}: {len(cl)} Conjectures.* transitive imports")
        for m in cl:
            print(" ", m)
        return 0

    gaps_path = resolve_gaps_path(repo, args.gaps)
    try:
        raw = json.loads(gaps_path.read_text(encoding="utf-8"))
    except (OSError, json.JSONDecodeError) as exc:
        raise SystemExit(f"cannot read gap metadata {gaps_path}: {exc}") from exc
    gaps = raw["gaps"] if isinstance(raw, dict) and "gaps" in raw else raw

    missing = []
    for g in gaps:
        gid = g.get("id", "")
        if not args.include_cuts and "-cut-" in gid:
            continue
        rel = g.get("file", "")
        if rel and not (repo / rel).exists():
            missing.append(g)

    print(f"Gap metadata: {gaps_path.relative_to(repo) if gaps_path.is_relative_to(repo) else gaps_path}")
    print(f"Total in {gaps_path.name}: {len(gaps)}, missing on local checkout: {len(missing)}")
    for g in missing:
        gid = g.get("id", "")
        imps = ",".join(g.get("imports", []))
        stmt = g.get("statement", "").replace("\n", " ")[:110]
        print(f"  {gid:52s} | {imps:20s} | {stmt}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
