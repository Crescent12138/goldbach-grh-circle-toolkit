#!/usr/bin/env python3
"""Plan the dependency-respecting export order of delivery fragments for a Lean module.

Issue #20: a caller picks one local pure-Mathlib module from the offline tool catalog
and receives the module ids in the order in which their delivery fragments must be
exported and assembled (see ``scripts/to_delivery_fragment.py`` and
``scripts/assemble_module.py``).

The dependency graph is read from ``docs/tool_catalog.json``: every entry with
``kind == "lean"`` is a node, and each local module named in its ``imports`` list is a
dependency edge. ``Mathlib`` (and any ``Mathlib.*`` import) is the external library and
never appears in the plan.

Usage:
  python scripts/plan_fragments.py --module FejerSamplingKit
  # ["FareySobolevKit", "FejerSamplingKit"]

The plan is printed as a single JSON array on stdout, dependencies first and the
requested target last, with every shared ancestor exactly once. Diagnostics go to
stderr only and any error exits non-zero. This tool prints a plan; it does not touch
any file.
"""
from __future__ import annotations

import argparse
import json
import sys
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[1]
DEFAULT_CATALOG = REPO_ROOT / "docs" / "tool_catalog.json"

# Imports that refer to the external Mathlib library rather than to a local fragment.
EXTERNAL_LIBRARY_IMPORTS = ("Mathlib",)

MSG_UNKNOWN_TARGET = "unknown target module"


class PlanError(ValueError):
    """Raised when the catalog cannot produce a valid fragment plan."""


def _is_external_library(import_name: str) -> bool:
    """Return True for ``Mathlib`` and its submodules, which are never local fragments."""
    return any(import_name == lib or import_name.startswith(lib + ".") for lib in EXTERNAL_LIBRARY_IMPORTS)


def _index_lean_entries(catalog: dict) -> tuple[dict[str, dict], dict[str, str]]:
    """Index ``kind == "lean"`` entries by catalog id and by Lean module import name."""
    if not isinstance(catalog, dict):
        raise PlanError("malformed catalog: expected a JSON object")
    entries = catalog.get("entries")
    if not isinstance(entries, list):
        raise PlanError("malformed catalog: expected an 'entries' list")
    by_id: dict[str, dict] = {}
    by_import: dict[str, str] = {}
    for entry in entries:
        if not isinstance(entry, dict) or entry.get("kind") != "lean":
            continue
        entry_id = entry.get("id")
        if not isinstance(entry_id, str) or not entry_id:
            raise PlanError(f"malformed catalog: lean entry without a valid 'id': {entry!r}")
        if entry_id in by_id:
            raise PlanError(f"malformed catalog: duplicate lean entry id {entry_id!r}")
        by_id[entry_id] = entry
        import_name = entry.get("import")
        if isinstance(import_name, str) and import_name:
            previous = by_import.get(import_name)
            if previous is not None and previous != entry_id:
                raise PlanError(
                    f"malformed catalog: module {import_name!r} is claimed by both {previous!r} and {entry_id!r}"
                )
            by_import[import_name] = entry_id
    return by_id, by_import


def _dependency_error(target: str, entry_id: str, import_name: str, local_roots: set[str]) -> str:
    """Explain why a non-Mathlib import cannot be resolved to a local catalog fragment."""
    if import_name.split(".", 1)[0] in local_roots:
        return (
            f"cannot plan {target!r}: catalog entry {entry_id!r} imports local module {import_name!r}, "
            f"which has no kind='lean' catalog entry (missing local dependency)"
        )
    return (
        f"cannot plan {target!r}: catalog entry {entry_id!r} imports external module {import_name!r}, "
        f"which is not a local catalog module (external community dependencies cannot be planned as fragments)"
    )


def plan_fragments(catalog: dict, module_id: str) -> list[str]:
    """Return catalog ids in dependency-first fragment export order for ``module_id``.

    The requested target is always the last element and every shared ancestor occurs
    exactly once. Raises ``PlanError`` (a ``ValueError``) when the target is unknown,
    when a required import is not a local ``kind == "lean"`` catalog module, or when
    the reachable local dependency graph contains a cycle.
    """
    by_id, by_import = _index_lean_entries(catalog)
    if module_id not in by_id:
        raise PlanError(f"{MSG_UNKNOWN_TARGET} {module_id!r}: no kind='lean' entry with that id in the catalog")

    local_roots = {import_name.split(".", 1)[0] for import_name in by_import}
    order: list[str] = []
    status: dict[str, int] = {}  # 1 = on the DFS stack, 2 = finished
    stack: list[str] = []

    def visit(entry_id: str) -> None:
        state = status.get(entry_id, 0)
        if state == 2:
            return
        if state == 1:
            cycle = stack[stack.index(entry_id):] + [entry_id]
            raise PlanError(f"dependency cycle detected while planning {module_id!r}: " + " -> ".join(cycle))
        status[entry_id] = 1
        stack.append(entry_id)
        imports = by_id[entry_id].get("imports", [])
        if not isinstance(imports, list):
            raise PlanError(f"malformed catalog: entry {entry_id!r} has a non-list 'imports' field")
        for import_name in imports:
            if not isinstance(import_name, str) or not import_name:
                raise PlanError(f"malformed catalog: entry {entry_id!r} has an invalid import {import_name!r}")
            if _is_external_library(import_name):
                continue
            dependency = by_import.get(import_name)
            if dependency is None:
                raise PlanError(_dependency_error(module_id, entry_id, import_name, local_roots))
            visit(dependency)
        stack.pop()
        status[entry_id] = 2
        order.append(entry_id)

    visit(module_id)
    return order


def load_catalog(path: Path | str = DEFAULT_CATALOG) -> dict:
    """Load a tool catalog JSON document, merging sibling catalog.d/*.json shards when present."""
    cat_path = Path(path)
    data = json.loads(cat_path.read_text(encoding="utf-8"))
    if isinstance(data, dict) and isinstance(data.get("entries"), list):
        shard_dir = cat_path.parent / "catalog.d"
        if shard_dir.is_dir() and cat_path.name == "tool_catalog.json":
            merged = list(data["entries"])
            for sp in sorted(shard_dir.glob("*.json")):
                if not sp.is_file():
                    continue
                try:
                    obj = json.loads(sp.read_text(encoding="utf-8"))
                except (OSError, json.JSONDecodeError) as exc:
                    print(f"warning: skipping malformed catalog shard {sp}: {exc}", file=sys.stderr)
                    continue
                if not isinstance(obj, dict) or "entries" in obj or not isinstance(obj.get("id"), str) or not obj.get("id"):
                    print(
                        f"warning: skipping malformed catalog shard {sp}: expected a single entry object with 'id'",
                        file=sys.stderr,
                    )
                    continue
                merged.append(obj)
            data = dict(data, entries=merged)
    return data


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Plan the dependency-first fragment export order for a local pure-Mathlib Lean module.",
    )
    parser.add_argument(
        "--module",
        required=True,
        metavar="CATALOG_ID",
        help="catalog id of the target kind='lean' module (for example FejerSamplingKit)",
    )
    parser.add_argument(
        "--catalog",
        type=Path,
        default=DEFAULT_CATALOG,
        help="tool catalog JSON file (default: docs/tool_catalog.json at the repository root)",
    )
    args = parser.parse_args(argv)

    try:
        catalog = load_catalog(args.catalog)
    except (OSError, ValueError) as exc:
        print(f"error: cannot load catalog {args.catalog}: {exc}", file=sys.stderr)
        return 1

    try:
        plan = plan_fragments(catalog, args.module)
    except PlanError as exc:
        print(f"error: {exc}", file=sys.stderr)
        return 1

    print(json.dumps(plan))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
