#!/usr/bin/env python3
"""Create and verify deterministic git-bundle cold backups with SHA-256 manifests.

Produces:
  1. `<out>/toolkit-YYYYMMDD-<shortsha>.bundle` containing `--all` refs, verified via
     `git bundle verify`;
  2. `<out>/toolkit-YYYYMMDD-<shortsha>.bundle.manifest.json` recording `head_sha`,
     `bundle_size_bytes`, `bundle_sha256`, `tracked_files_count`, and a deterministic
     Merkle/list digest `tracked_files_sha256` across every `git ls-files` blob.

Usage:
  python scripts/create_backup_bundle.py --out ./backups
  python scripts/create_backup_bundle.py --verify-manifest ./backups/toolkit-....manifest.json
"""
from __future__ import annotations

import argparse
import hashlib
import json
import subprocess
import sys
import time
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[1]


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        while True:
            chunk = f.read(1024 * 1024)
            if not chunk:
                break
            h.update(chunk)
    return h.hexdigest()


def compute_tracked_tree_digest(repo_root: Path) -> tuple[int, str]:
    raw = subprocess.check_output(
        ["git", "-C", str(repo_root), "ls-files", "-z"],
        stderr=subprocess.PIPE,
    )
    rels = sorted(p.decode("utf-8") for p in raw.split(b"\x00") if p)
    acc = hashlib.sha256()
    count = 0
    for rel in rels:
        p = repo_root / rel
        if not p.is_file():
            continue
        blob_sha = sha256_file(p)
        acc.update(f"{blob_sha}  {rel}\n".encode("utf-8"))
        count += 1
    return count, acc.hexdigest()


def create_bundle(repo_root: Path, out_dir: Path) -> Path:
    out_dir.mkdir(parents=True, exist_ok=True)
    head_sha = subprocess.check_output(
        ["git", "-C", str(repo_root), "rev-parse", "HEAD"],
        text=True,
        encoding="utf-8",
    ).strip()
    short_sha = head_sha[:10]
    date_tag = time.strftime("%Y%m%d", time.gmtime())
    bundle_name = f"toolkit-{date_tag}-{short_sha}.bundle"
    bundle_path = out_dir / bundle_name

    subprocess.run(
        ["git", "-C", str(repo_root), "bundle", "create", str(bundle_path), "--all"],
        check=True,
        capture_output=True,
        text=True,
    )
    subprocess.run(
        ["git", "-C", str(repo_root), "bundle", "verify", str(bundle_path)],
        check=True,
        capture_output=True,
        text=True,
    )

    tracked_count, tracked_digest = compute_tracked_tree_digest(repo_root)
    manifest = {
        "schema_version": 1,
        "created_utc": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()),
        "head_sha": head_sha,
        "bundle_filename": bundle_name,
        "bundle_size_bytes": bundle_path.stat().st_size,
        "bundle_sha256": sha256_file(bundle_path),
        "tracked_files_count": tracked_count,
        "tracked_files_sha256": tracked_digest,
        "restore_command": f"git clone {bundle_name} toolkit-restored",
    }
    manifest_path = out_dir / f"{bundle_name}.manifest.json"
    manifest_path.write_bytes((json.dumps(manifest, indent=2, ensure_ascii=False) + "\n").encode("utf-8"))
    return manifest_path


def verify_manifest(manifest_path: Path) -> tuple[int, str]:
    if not manifest_path.is_file():
        return 1, f"Manifest not found: {manifest_path}"
    data = json.loads(manifest_path.read_text(encoding="utf-8"))
    bundle_path = manifest_path.parent / str(data["bundle_filename"])
    if not bundle_path.is_file():
        return 1, f"Bundle file missing: {bundle_path}"
    actual_size = bundle_path.stat().st_size
    if actual_size != int(data["bundle_size_bytes"]):
        return 1, f"Bundle size mismatch: expected {data['bundle_size_bytes']}, got {actual_size}"
    actual_sha = sha256_file(bundle_path)
    if actual_sha != data["bundle_sha256"]:
        return 1, f"Bundle SHA-256 mismatch: expected {data['bundle_sha256']}, got {actual_sha}"
    return 0, f"PASS: Verified backup bundle {bundle_path.name} ({actual_size} bytes, head={data['head_sha'][:10]})"


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description="Create or verify deterministic git-bundle cold backups.")
    ap.add_argument("--root", type=Path, default=REPO_ROOT, help="Git repository root")
    ap.add_argument("--out", type=Path, default=None, help="Output directory outside the repo tree for bundle + manifest")
    ap.add_argument("--verify-manifest", type=Path, default=None, help="Verify an existing .manifest.json + .bundle pair")
    args = ap.parse_args(argv)

    if bool(args.out) == bool(args.verify_manifest):
        ap.error("Specify exactly one of --out <dir> or --verify-manifest <manifest.json>")

    if args.verify_manifest:
        rc, msg = verify_manifest(args.verify_manifest.resolve())
        stream = sys.stdout if rc == 0 else sys.stderr
        print(msg, file=stream)
        return rc

    assert args.out is not None
    repo_root = args.root.resolve()
    out_dir = args.out.resolve()
    try:
        out_dir.relative_to(repo_root)
        if not str(out_dir.relative_to(repo_root).as_posix()).startswith("work/"):
            print(
                "ERROR: --out must point outside the repository (or under gitignored work/) "
                "so backup bundles are never committed.",
                file=sys.stderr,
            )
            return 2
    except ValueError:
        pass

    manifest_path = create_bundle(repo_root, out_dir)
    rc, msg = verify_manifest(manifest_path)
    print(msg)
    print(f"Manifest: {manifest_path}")
    return rc


if __name__ == "__main__":
    raise SystemExit(main())
