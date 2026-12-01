#!/usr/bin/env python3
"""Convert a toolkit module into a goldbach-proofs delivery fragment.

Why this exists
---------------
The submission guard (`tools/goldbach.py::local_check_proof`, run by `submit`)
reads the whole file, code and comments alike, and applies three hard rules:

1. the imports must be the first non-blank lines of the file; the import scan
   stops at the first other line and everything after it is treated as body;
2. the word `import` may not appear anywhere after the import block, comments
   included;
3. a forbidden-token list applies to every line (see `_GUARD_FORBIDDEN`):
   `@[ext]`, double quotes, `Lean`, `extern`, `sorry`, `attribute`, `%`, ...
   are rejected in code *and* comments.

Every module in this repository starts with an Apache header block, and those
headers mention `Lean` and friends, so a copied module is refused 0/16 as-is.
Dropping the header block alone makes 15/16 pass; the last module uses `@[ext]`.

This script performs the mechanical part (drop the leading header, keep the
import block, optionally strip comments from the body) and then, when `--repo`
points at a `goldbach-proofs` checkout, runs the very same upstream
`local_check_proof` on the fragment so the result is checked exactly as the
platform will check it.

Attribution belongs in the `submit` message (and in ATTRIBUTION.md), not in the
delivery file: the guard rejects the words a copyright line would need.

Usage
-----
    python scripts/to_delivery_fragment.py \\
        lean/GoldbachCircleToolkit/FareySobolevKit.lean \\
        --repo "$REPO" --out-dir ./out/delivery

    python scripts/to_delivery_fragment.py --all \\
        --repo "$REPO" --out-dir ./out/delivery --allow-imports auto

A fragment that imports `GoldbachCircleToolkit.*` is only usable when the target
gap lists those modules in `imports`.  For a normal delivery, merge the module
closure into one self-contained file first (`scripts/assemble_module.py`) and
convert that file; the merged file imports only Mathlib.
"""
from __future__ import annotations

import argparse
import re
import sys
from pathlib import Path

IMPORT_LINE = re.compile(r"^import ([A-Za-z][A-Za-z0-9_]*(?:\.[A-Za-z][A-Za-z0-9_]*)*)[ \t]*$")


def split_header(text: str) -> tuple[list[str], str]:
    """Return (import lines, body) with the leading comment header removed."""
    lines = text.split("\n")
    i, n = 0, len(lines)
    while i < n:
        stripped = lines[i].strip()
        if stripped == "" or stripped.startswith("--"):
            i += 1
            continue
        if stripped.startswith("/-"):
            depth = 0
            while i < n:
                depth += lines[i].count("/-")
                depth -= lines[i].count("-/")
                i += 1
                if depth <= 0:
                    break
            continue
        break

    imports: list[str] = []
    while i < n:
        stripped = lines[i].strip()
        if stripped == "":
            i += 1
            continue
        if not IMPORT_LINE.match(lines[i]):
            break
        imports.append(stripped)
        i += 1
    return imports, "\n".join(lines[i:])


def strip_comments(body: str) -> str:
    """Remove line and nested block comments, preserving line structure."""
    out: list[str] = []
    i, n = 0, len(body)
    while i < n:
        ch = body[i]
        if ch == '"':
            out.append(ch)
            i += 1
            while i < n:
                cur = body[i]
                out.append(cur)
                i += 1
                if cur == "\\" and i < n:
                    out.append(body[i])
                    i += 1
                elif cur == '"':
                    break
            continue
        if body.startswith("--", i):
            end = body.find("\n", i)
            if end < 0:
                break
            out.append("\n")
            i = end + 1
            continue
        if body.startswith("/-", i):
            depth = 0
            j = i
            while j < n:
                if body.startswith("/-", j):
                    depth += 1
                    j += 2
                    continue
                if body.startswith("-/", j):
                    depth -= 1
                    j += 2
                    if depth == 0:
                        break
                    continue
                if body[j] == "\n":
                    out.append("\n")
                j += 1
            i = j
            continue
        out.append(ch)
        i += 1
    return "".join(out)


def repository_root() -> Path:
    return Path(__file__).resolve().parents[1]


def default_files(root: Path) -> list[Path]:
    files = sorted((root / "lean" / "GoldbachCircleToolkit").glob("*.lean"))
    examples = root / "lean" / "Examples.lean"
    if examples.is_file():
        files.append(examples)
    return files


def convert(path: Path, out_dir: Path, keep_comments: bool) -> tuple[list[str], str, Path]:
    text = path.read_bytes().decode("utf-8")
    imports, body = split_header(text)
    if not keep_comments:
        body = strip_comments(body)
    body = "\n".join(line.rstrip() for line in body.split("\n")).strip("\n")
    fragment = "\n".join(imports) + ("\n\n" if imports else "") + body + "\n"
    out_dir.mkdir(parents=True, exist_ok=True)
    out_path = out_dir / (path.stem + ".delivery.lean")
    out_path.write_text(fragment, encoding="utf-8")
    return imports, fragment, out_path


def check_with_upstream(repo: Path, fragment: str, module: str, allow_imports: list[str]) -> str:
    sys.path.insert(0, str(repo / "tools"))
    try:
        import goldbach  # type: ignore  # upstream CGandGameEngineLearner/goldbach-proofs tool
    except Exception as exc:  # pragma: no cover - depends on the local checkout
        return f"SKIP (cannot import upstream guard: {exc})"
    gap = {"module": module, "imports": allow_imports}
    try:
        goldbach.local_check_proof(fragment.encode("utf-8"), gap, repo)
    except SystemExit as exc:
        return f"FAIL: {exc}"
    return "PASS"


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("files", nargs="*", type=Path, help="source .lean files")
    parser.add_argument("--all", action="store_true", help="convert every module under lean/GoldbachCircleToolkit and lean/Examples.lean")
    parser.add_argument("--repo", type=Path, help="path to a goldbach-proofs checkout (enables the upstream guard)")
    parser.add_argument("--out-dir", type=Path, default=Path("out/delivery"))
    parser.add_argument("--keep-comments", action="store_true", help="keep body comments (the guard still checks them)")
    parser.add_argument("--allow-imports", default="", help="comma-separated imports accepted by the guard, or 'auto' to reuse the file's own imports")
    parser.add_argument("--module-prefix", default="Conjectures.Goldbach.", help="module namespace reported to the guard")
    args = parser.parse_args()

    files = args.files
    if args.all or not files:
        files = default_files(repository_root())
    if not files:
        print("no input files", file=sys.stderr)
        return 2

    failures = 0
    for path in files:
        imports, fragment, out_path = convert(path, args.out_dir, args.keep_comments)
        if args.allow_imports == "auto":
            allowed = [re.match(r"^import (.+)$", line).group(1) for line in imports]
        else:
            allowed = [item.strip() for item in args.allow_imports.split(",") if item.strip()]
        if args.repo is not None:
            status = check_with_upstream(args.repo.resolve(), fragment, args.module_prefix + path.stem, allowed)
        else:
            status = "CONVERTED (no --repo, guard not run)"
        if status.startswith("FAIL"):
            failures += 1
        print(f"{status:60s} {path} -> {out_path} ({len(fragment.encode()):,d} bytes)")
    return 1 if failures else 0


if __name__ == "__main__":
    raise SystemExit(main())
