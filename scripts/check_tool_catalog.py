#!/usr/bin/env python3
"""Offline consistency checker for the repository tool catalog (docs/tool_catalog.json).

The catalog declares agent-facing Lean modules, CLIs, experiments, and documents
(schema_version 1). This checker validates the declarations against the repository
without importing, executing, or otherwise starting any indexed tool:

* schema_version is the integer 1 and entries is a non-empty list;
* entry ids are unique non-empty strings;
* every path (and references item) is a repo-relative file that exists and stays
  inside the repository root;
* kind is lean/cli/experiment/document and stage/summary are non-empty strings;
* cli/experiment argv contains a Python script token equal to the entry path;
* a lean entry's import equals the module name derived from its path;
* a lean entry's imports equals the source file's direct imports, in order, with
  the file header comments ignored.

Usage:
    python scripts/check_tool_catalog.py [--root PATH]

Exit code 0 when the catalog is consistent, 1 when problems are found.
"""
from __future__ import annotations

import argparse
import json
import re
from pathlib import Path, PurePosixPath

REPO_ROOT = Path(__file__).resolve().parents[1]
CATALOG_RELPATH = "docs/tool_catalog.json"
CATALOG_SHARDS_DIR = "docs/catalog.d"
SCHEMA_VERSION = 1
KINDS = ("lean", "cli", "experiment", "document")
_WINDOWS_DRIVE_RE = re.compile(r"^[A-Za-z]:")


def _is_nonempty_str(value: object) -> bool:
    return isinstance(value, str) and bool(value.strip())


def _problem(rule: str, entry_id: str, field: str, reason: str) -> str:
    return f"[{rule}] ID={entry_id} field={field}: {reason}"


def _posix_path(raw: str) -> PurePosixPath:
    return PurePosixPath(raw.replace("\\", "/"))


def _repo_file(root: Path, value: object, entry_id: str, field: str, problems: list[str]) -> Path | None:
    """Resolve a repo-relative catalog path, recording a problem when it is invalid."""
    if not _is_nonempty_str(value):
        problems.append(_problem("invalid-path", entry_id, field, "must be a non-empty string"))
        return None
    raw = value.strip()
    rel = _posix_path(raw)
    if rel.is_absolute() or raw.startswith(("/", "\\")) or _WINDOWS_DRIVE_RE.match(raw):
        problems.append(_problem("path-escape", entry_id, field, f"{raw!r} must be a repo-relative path"))
        return None
    if ".." in rel.parts:
        problems.append(_problem("path-escape", entry_id, field, f"{raw!r} must not contain '..' segments"))
        return None
    root = root.resolve()
    try:
        target = (root / rel).resolve()
        target.relative_to(root)
    except (OSError, ValueError):
        problems.append(_problem("path-escape", entry_id, field, f"{raw!r} resolves outside the repository root"))
        return None
    if target.is_dir():
        problems.append(_problem("missing-path", entry_id, field, f"{raw!r} is a directory, not a file"))
        return None
    if not target.is_file():
        problems.append(_problem("missing-path", entry_id, field, f"{raw!r} does not exist in the repository"))
        return None
    return target


def module_name_from_path(raw: str) -> str | None:
    """Derive a Lean module name from a ``lean/.../*.lean`` repo-relative path."""
    rel = _posix_path(raw)
    if rel.suffix != ".lean" or len(rel.parts) < 2 or rel.parts[0] != "lean":
        return None
    return ".".join(rel.with_suffix("").parts[1:])


def strip_lean_comments_and_strings(source: str) -> str:
    """Blank out Lean 4 comments and string literals, preserving line breaks.

    Handles nested ``/- ... -/`` block comments, ``--`` line comments, and basic
    double-quoted string/char-escape handling, so comment text never parses as an
    import while line numbers still line up with the original file.
    """
    out: list[str] = []
    i, n = 0, len(source)
    depth = 0
    in_string = False
    while i < n:
        ch = source[i]
        nxt = source[i + 1] if i + 1 < n else ""
        if depth > 0:
            if ch == "/" and nxt == "-":
                depth += 1
                i += 2
            elif ch == "-" and nxt == "/":
                depth -= 1
                i += 2
            else:
                if ch == "\n":
                    out.append("\n")
                i += 1
        elif in_string:
            if ch == "\\" and i + 1 < n:
                i += 2
            elif ch == '"':
                in_string = False
                i += 1
            else:
                if ch == "\n":
                    out.append("\n")
                i += 1
        else:
            if ch == "/" and nxt == "-":
                depth = 1
                i += 2
            elif ch == "-" and nxt == "-":
                while i < n and source[i] != "\n":
                    i += 1
            elif ch == '"':
                in_string = True
                i += 1
            else:
                out.append(ch)
                i += 1
    return "".join(out)


def parse_lean_imports(source: str) -> list[str]:
    """Return the direct imports declared at the top of a Lean source file, in order."""
    imports: list[str] = []
    for line in strip_lean_comments_and_strings(source).splitlines():
        tokens = line.split()
        if not tokens:
            continue
        if tokens[0] == "prelude":
            continue
        if tokens[0] != "import":
            break
        imports.extend(tokens[1:])
    return imports


def _check_lean_entry(entry: dict, entry_id: str, target: Path, problems: list[str]) -> None:
    raw_path = entry["path"].strip()
    module = module_name_from_path(raw_path)
    declared = entry.get("import")
    if module is None:
        problems.append(_problem("invalid-lean-path", entry_id, "path", f"{raw_path!r} must look like lean/<Module>.lean"))
    elif not _is_nonempty_str(declared):
        problems.append(_problem("invalid-import", entry_id, "import", "must be the Lean module name derived from path"))
    elif declared != module:
        problems.append(
            _problem("import-mismatch", entry_id, "import", f"expected {module!r} derived from path, found {declared!r}")
        )

    expected = entry.get("imports")
    if not isinstance(expected, list) or not all(_is_nonempty_str(item) for item in expected):
        problems.append(_problem("invalid-imports", entry_id, "imports", "must be a list of module names"))
        return
    if len(set(expected)) != len(expected):
        problems.append(_problem("duplicate-import", entry_id, "imports", "must not list the same module twice"))
    try:
        source = target.read_text(encoding="utf-8")
    except (OSError, UnicodeDecodeError) as exc:
        problems.append(_problem("unreadable-source", entry_id, "path", f"cannot read {raw_path!r}: {exc}"))
        return
    actual = parse_lean_imports(source)
    for name in actual:
        if name not in expected:
            problems.append(
                _problem("missing-import", entry_id, "imports", f"source imports {name!r} but the catalog does not list it")
            )
    for name in expected:
        if name not in actual:
            problems.append(
                _problem("stale-import", entry_id, "imports", f"catalog lists {name!r} but the source does not import it")
            )
    if actual != expected and set(actual) == set(expected) and len(actual) == len(expected):
        problems.append(
            _problem("import-order", entry_id, "imports", f"catalog order {expected!r} differs from source order {actual!r}")
        )


def _check_script_entry(entry: dict, entry_id: str, problems: list[str]) -> None:
    argv = entry.get("argv")
    if not isinstance(argv, list) or not argv or not all(_is_nonempty_str(token) for token in argv):
        problems.append(_problem("invalid-argv", entry_id, "argv", "must be a non-empty list of strings"))
        return
    script = next((token for token in argv if token.endswith(".py")), None)
    if script is None:
        problems.append(_problem("invalid-argv", entry_id, "argv", "must contain a Python script token ending in '.py'"))
        return
    raw_path = entry.get("path")
    if _is_nonempty_str(raw_path) and script != raw_path.strip():
        problems.append(
            _problem("argv-mismatch", entry_id, "argv", f"script token {script!r} does not match path {raw_path!r}")
        )


def _check_entry(root: Path, source_label: str, entry: object, seen: dict[str, str], problems: list[str]) -> None:
    if not isinstance(entry, dict):
        problems.append(_problem("invalid-entry", source_label, "entries", "entry must be a JSON object"))
        return
    raw_id = entry.get("id")
    entry_id = raw_id.strip() if _is_nonempty_str(raw_id) else source_label
    if not _is_nonempty_str(raw_id):
        problems.append(_problem("invalid-id", entry_id, "id", "must be a non-empty string"))
    elif raw_id in seen:
        problems.append(_problem("duplicate-id", entry_id, "id", f"id already declared by entry {seen[raw_id]}"))
    else:
        seen[raw_id] = source_label

    kind = entry.get("kind")
    if kind not in KINDS:
        problems.append(_problem("invalid-kind", entry_id, "kind", f"must be one of: {', '.join(KINDS)}; found {kind!r}"))
    for field in ("stage", "summary"):
        if not _is_nonempty_str(entry.get(field)):
            problems.append(_problem("invalid-field", entry_id, field, "must be a non-empty string"))

    target = _repo_file(root, entry.get("path"), entry_id, "path", problems)
    references = entry.get("references")
    if references is not None:
        if not isinstance(references, list):
            problems.append(_problem("invalid-field", entry_id, "references", "must be a list of repo-relative paths"))
        else:
            for ref_index, reference in enumerate(references):
                _repo_file(root, reference, entry_id, f"references[{ref_index}]", problems)

    if kind == "lean" and target is not None:
        _check_lean_entry(entry, entry_id, target, problems)
    elif kind in ("cli", "experiment"):
        _check_script_entry(entry, entry_id, problems)


def check_catalog(root: Path | str) -> list[str]:
    """Validate the tool catalog under ``root`` and return one formatted problem per inconsistency.

    Reads ``<root>/docs/tool_catalog.json`` only; indexed tools are never imported or run.
    """
    root = Path(root)
    try:
        payload = json.loads((root / CATALOG_RELPATH).read_text(encoding="utf-8"))
    except FileNotFoundError:
        return [_problem("missing-catalog", "<catalog>", "catalog", f"{CATALOG_RELPATH!r} was not found under {str(root)!r}")]
    except (OSError, UnicodeDecodeError) as exc:
        return [_problem("unreadable-catalog", "<catalog>", "catalog", f"cannot read {CATALOG_RELPATH!r}: {exc}")]
    except json.JSONDecodeError as exc:
        return [_problem("invalid-json", "<catalog>", "catalog", f"{CATALOG_RELPATH!r} is not valid JSON: {exc}")]

    if not isinstance(payload, dict):
        return [_problem("invalid-catalog", "<catalog>", "catalog", "top-level JSON value must be an object")]
    version = payload.get("schema_version")
    if type(version) is not int or version != SCHEMA_VERSION:
        problems = [
            _problem("schema-version", "<catalog>", "schema_version", f"expected integer {SCHEMA_VERSION}, found {version!r}")
        ]
    else:
        problems = []
    entries = payload.get("entries")
    if not isinstance(entries, list) or not entries:
        problems.append(_problem("invalid-entries", "<catalog>", "entries", "must be a non-empty list"))
        return problems

    seen: dict[str, str] = {}
    for index, entry in enumerate(entries):
        _check_entry(root, f"#{index}", entry, seen, problems)

    shard_dir = root / CATALOG_SHARDS_DIR
    if shard_dir.is_dir():
        for shard_path in sorted(shard_dir.glob("*.json")):
            if not shard_path.is_file():
                continue
            rel_shard = f"{CATALOG_SHARDS_DIR}/{shard_path.name}"
            try:
                shard_obj = json.loads(shard_path.read_text(encoding="utf-8"))
            except (OSError, UnicodeDecodeError) as exc:
                problems.append(_problem("unreadable-shard", rel_shard, "shard", f"cannot read {rel_shard!r}: {exc}"))
                continue
            except json.JSONDecodeError as exc:
                problems.append(_problem("invalid-json", rel_shard, "shard", f"{rel_shard!r} is not valid JSON: {exc}"))
                continue
            if not isinstance(shard_obj, dict) or "entries" in shard_obj:
                problems.append(
                    _problem(
                        "invalid-shard",
                        rel_shard,
                        "shard",
                        "each docs/catalog.d/<id>.json file must be a single catalog entry object",
                    )
                )
                continue
            raw_id = shard_obj.get("id")
            if _is_nonempty_str(raw_id) and raw_id.strip() != shard_path.stem:
                problems.append(
                    _problem(
                        "shard-filename-mismatch",
                        raw_id.strip(),
                        "id",
                        f"shard filename {shard_path.name!r} must match entry id {raw_id.strip()!r}.json",
                    )
                )
            _check_entry(root, rel_shard, shard_obj, seen, problems)

    # Reverse completeness check (#164): ensure every file in tracked catalog scopes
    # (`scripts/*.py`, `docs/tooling/*.md`, `lean/GoldbachCircleToolkit/*.lean`,
    # `lean/TwistedPrimeSumGRH/*.lean` excluding `Examples.lean`) is registered.
    registered_paths: set[str] = set()
    for entry in entries:
        if isinstance(entry, dict) and _is_nonempty_str(entry.get("path")):
            registered_paths.add(str(_posix_path(entry["path"].strip())))
    if shard_dir.is_dir():
        for shard_path in sorted(shard_dir.glob("*.json")):
            if not shard_path.is_file():
                continue
            try:
                shard_obj = json.loads(shard_path.read_text(encoding="utf-8"))
            except (OSError, UnicodeDecodeError, json.JSONDecodeError):
                continue
            if isinstance(shard_obj, dict) and _is_nonempty_str(shard_obj.get("path")):
                registered_paths.add(str(_posix_path(shard_obj["path"].strip())))

    tracked_scopes = (
        ("scripts", "*.py", {"__init__.py"}),
        ("docs/tooling", "*.md", set()),
        ("lean/GoldbachCircleToolkit", "*.lean", {"Examples.lean"}),
        ("lean/TwistedPrimeSumGRH", "*.lean", {"Examples.lean"}),
    )
    for sub_dir, pattern, excluded_names in tracked_scopes:
        scope_path = root / sub_dir
        if not scope_path.is_dir():
            continue
        for disk_file in sorted(scope_path.glob(pattern)):
            if not disk_file.is_file() or disk_file.name in excluded_names:
                continue
            rel_posix = disk_file.relative_to(root).as_posix()
            if rel_posix not in registered_paths:
                problems.append(
                    _problem(
                        "unregistered-path",
                        "<catalog>",
                        "path",
                        f"{rel_posix!r} exists on disk but is missing a catalog entry in {CATALOG_RELPATH} or {CATALOG_SHARDS_DIR}/",
                    )
                )
    return problems


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Offline consistency checker for docs/tool_catalog.json (schema_version 1).")
    parser.add_argument("--root", type=Path, default=REPO_ROOT, help="repository root to check (default: this repository)")
    args = parser.parse_args(argv)
    problems = check_catalog(args.root)
    if problems:
        for problem in problems:
            print(problem)
        print(f"FAIL: {len(problems)} tool catalog problem(s) found.")
        return 1
    print(f"PASS: tool catalog is consistent (schema_version {SCHEMA_VERSION}).")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
