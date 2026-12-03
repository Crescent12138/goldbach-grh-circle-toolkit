#!/usr/bin/env python3
"""Strip file headers and local toolkit imports so GoldbachCircleToolkit modules
can be pasted directly into goldbach-proofs single-file submissions while passing
the upstream static guard (`tools/goldbach.py::local_check_proof`).

Background (see Issue #2):
  `local_check_proof` stops scanning `import` lines at the very first non-import
  line (e.g. a leading `/- Copyright ... -/` header block) and also forbids whole
  words such as `Lean`, `extern`, `import`, etc. anywhere after the import header
  (in both code and comments).

Usage:
  # Check and export all 21 pure-Mathlib toolkit modules against upstream guard:
  python scripts/to_delivery_fragment.py --all --repo <goldbach-proofs> --drop-header --out /tmp/frag

  # Export one or more specific modules (without needing goldbach-proofs repo):
  python scripts/to_delivery_fragment.py --module PolynomialEnergyKit --out /tmp/frag
"""
from __future__ import annotations

import argparse
import json
import sys
from pathlib import Path


def discover_toolkit_modules(repo_root: Path | None = None) -> list[str]:
    """Discover all pure-Mathlib toolkit module names under ``lean/GoldbachCircleToolkit``.

    Uses ``docs/tool_catalog.json`` order when available and appends any newly added
    ``.lean`` files on disk in sorted order, eliminating manual list drift.
    """
    root = (repo_root or Path(__file__).resolve().parent.parent).resolve()
    kit_dir = root / "lean" / "GoldbachCircleToolkit"
    disk_modules = sorted(p.stem for p in kit_dir.glob("*.lean") if p.is_file()) if kit_dir.is_dir() else []
    disk_set = set(disk_modules)

    ordered: list[str] = []
    catalog_path = root / "docs" / "tool_catalog.json"
    if catalog_path.is_file():
        failure: str | None = None
        catalog_order: list[str] = []
        try:
            data = json.loads(catalog_path.read_text(encoding="utf-8"))
            if not isinstance(data, dict) or not isinstance(data.get("entries"), list):
                failure = "expected a JSON object with an 'entries' list"
            else:
                entries_to_scan = list(data["entries"])
                shard_dir = root / "docs" / "catalog.d"
                if shard_dir.is_dir():
                    for sp in sorted(shard_dir.glob("*.json")):
                        if not sp.is_file():
                            continue
                        try:
                            shard_obj = json.loads(sp.read_text(encoding="utf-8"))
                        except (OSError, json.JSONDecodeError) as exc:
                            print(
                                f"warning: skipping malformed catalog shard {sp}: {exc}",
                                file=sys.stderr,
                            )
                            continue
                        if not isinstance(shard_obj, dict) or "entries" in shard_obj:
                            print(
                                f"warning: skipping malformed catalog shard {sp}: expected a single entry object",
                                file=sys.stderr,
                            )
                            continue
                        entries_to_scan.append(shard_obj)
                for entry in entries_to_scan:
                    if not isinstance(entry, dict):
                        failure = "catalog entry is not a JSON object"
                        break
                    if entry.get("kind") != "lean":
                        continue
                    path_val = str(entry.get("path", "")).replace("\\", "/")
                    if (
                        path_val.startswith("lean/GoldbachCircleToolkit/")
                        and path_val.endswith(".lean")
                    ):
                        stem = Path(path_val).stem
                        if stem in disk_set and stem not in catalog_order:
                            catalog_order.append(stem)
        except (OSError, json.JSONDecodeError) as exc:
            failure = f"{type(exc).__name__}: {exc}"
        if failure is None:
            ordered = catalog_order
        else:
            print(
                f"warning: {catalog_path} exists but cannot be used ({failure}); "
                "falling back to sorted disk order",
                file=sys.stderr,
            )

    for stem in disk_modules:
        if stem not in ordered:
            ordered.append(stem)
    return ordered


TOOLKIT_MODULES = discover_toolkit_modules()


def to_delivery_fragment(text: str, drop_header: bool = True, drop_local_imports: bool = True) -> str:
    """Return an LF-only delivery fragment suitable for pasting into a submission file."""
    text = text.lstrip("\ufeff")
    lines = text.replace("\r\n", "\n").replace("\r", "\n").splitlines()
    import_indices: list[int] = []
    imports: list[str] = []
    comment_depth = 0
    for i, line in enumerate(lines):
        stripped = line.strip()
        if comment_depth or stripped.startswith("/-"):
            comment_depth += stripped.count("/-") - stripped.count("-/")
            continue
        if not stripped or stripped.startswith("--"):
            continue
        parts = stripped.split(maxsplit=1)
        if len(parts) != 2 or parts[0] != "import":
            break
        import_indices.append(i)
        if not drop_local_imports or not parts[1].startswith("GoldbachCircleToolkit."):
            imports.append(line.lstrip())

    if not imports:
        imports.append("import Mathlib")

    first_import = import_indices[0] if import_indices else 0
    body_start = import_indices[-1] + 1 if import_indices else 0
    import_positions = set(import_indices)
    header_start = first_import if drop_header else 0
    header = "\n".join(
        lines[i] for i in range(header_start, body_start) if i not in import_positions
    ).strip("\n")
    body = "\n".join(lines[body_start:]).rstrip("\n")
    out = "\n".join(imports)
    if header:
        out += "\n\n" + header
    if body:
        out += ("\n" if import_indices else "\n\n") + body
    return out + "\n"


def main() -> int:
    repo_here = Path(__file__).resolve().parent.parent
    kit_dir = repo_here / "lean" / "GoldbachCircleToolkit"

    ap = argparse.ArgumentParser(
        description="Convert GoldbachCircleToolkit modules into local_check_proof-clean delivery fragments."
    )
    ap.add_argument("--all", action="store_true", help="Process all pure-Mathlib toolkit modules under lean/GoldbachCircleToolkit/")
    ap.add_argument("--module", action="append", default=[], help="Specific module name(s), e.g. PolynomialEnergyKit")
    ap.add_argument("--drop-header", action="store_true", default=True, help="Drop leading copyright/doc header before first import (default: True)")
    ap.add_argument("--keep-header", action="store_true", help="Preserve the leading copyright/doc header after the imports")
    ap.add_argument("--keep-local-imports", action="store_true", help="Keep `import GoldbachCircleToolkit.*` lines")
    ap.add_argument("--out", type=Path, default=None, help="Optional output directory to write fragment .lean files")
    ap.add_argument("--repo", type=Path, default=None, help="Optional goldbach-proofs repo root to run upstream local_check_proof")
    args = ap.parse_args()

    targets: list[str] = []
    if args.all:
        targets.extend(TOOLKIT_MODULES)
    for m in args.module:
        name = m[:-5] if m.endswith(".lean") else m
        if name not in targets:
            targets.append(name)
    if not targets:
        ap.error("Pass --all or at least one --module <Name>.")

    guard_fn = None
    repo_root = None
    if args.repo is not None:
        repo_root = args.repo.resolve()
        tools_dir = repo_root / "tools"
        if not (tools_dir / "goldbach.py").exists():
            print(f"ERROR: tools/goldbach.py not found under {repo_root}", file=sys.stderr)
            return 2
        sys.path.insert(0, str(tools_dir))
        import goldbach  # type: ignore
        guard_fn = goldbach.local_check_proof

    if args.out is not None:
        args.out.mkdir(parents=True, exist_ok=True)

    passed = 0
    failed = 0
    dummy_gap = {"id": "L-delivery-fragment-check", "imports": []}

    for name in targets:
        src = kit_dir / f"{name}.lean"
        if not src.exists():
            print(f"[MISS] {src}", file=sys.stderr)
            failed += 1
            continue
        frag = to_delivery_fragment(
            src.read_text(encoding="utf-8"),
            drop_header=not args.keep_header,
            drop_local_imports=not args.keep_local_imports,
        )
        frag_bytes = frag.encode("utf-8")
        if args.out is not None:
            (args.out / f"{name}.lean").write_bytes(frag_bytes)

        if guard_fn is not None and repo_root is not None:
            try:
                guard_fn(frag_bytes, dummy_gap, repo_root)
                print(f"[PASS] {name}.lean ({len(frag.splitlines())} lines)")
                passed += 1
            except SystemExit as e:
                print(f"[FAIL] {name}.lean: {e}", file=sys.stderr)
                failed += 1
        else:
            print(f"[OK]   {name}.lean ({len(frag.splitlines())} lines)")
            passed += 1

    print(f"\nSummary: {passed}/{passed + failed} passed")
    return 0 if failed == 0 else 1


if __name__ == "__main__":
    raise SystemExit(main())
