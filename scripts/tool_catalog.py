"""Query the repository's offline agent tool catalog (monolith + docs/catalog.d/*.json). Output is a JSON array."""
from __future__ import annotations

import argparse
import json
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[1]


def load_merged_entries(root: Path = REPO_ROOT) -> list[dict]:
    """Load catalog entries from docs/tool_catalog.json plus sorted docs/catalog.d/*.json shards."""
    entries: list[dict] = []
    monolith = root / "docs" / "tool_catalog.json"
    if monolith.is_file():
        entries.extend(json.loads(monolith.read_text(encoding="utf-8"))["entries"])
    shard_dir = root / "docs" / "catalog.d"
    if shard_dir.is_dir():
        for shard_path in sorted(shard_dir.glob("*.json")):
            if shard_path.is_file():
                entries.append(json.loads(shard_path.read_text(encoding="utf-8")))
    return entries


def main(argv: list[str] | None = None) -> None:
    pre = argparse.ArgumentParser(add_help=False)
    pre.add_argument("--root", type=Path, default=REPO_ROOT)
    known, _ = pre.parse_known_args(argv)
    entries = load_merged_entries(known.root.resolve())

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", type=Path, default=REPO_ROOT, help="repository root (default: this repository)")
    for field in ("kind", "stage"):
        parser.add_argument("--" + field, choices=sorted({row[field] for row in entries}))
    parser.add_argument("--id", help="exact, case-sensitive catalog id")
    parser.add_argument("--query", default="", help="case-insensitive substring across record fields")
    args = parser.parse_args(argv)
    filters = {"kind": args.kind, "stage": args.stage, "id": args.id}
    matches = [
        row for row in entries
        if all(value is None or row[field] == value for field, value in filters.items())
        and args.query.casefold() in json.dumps(row, ensure_ascii=False).casefold()
    ]
    print(json.dumps(matches, indent=2))


if __name__ == "__main__":
    main()
