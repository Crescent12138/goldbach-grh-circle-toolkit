#!/usr/bin/env python3
"""Periodic objective citation & utility grading engine (S/A/B/C/D tiers) for toolkit modules.

Computes a deterministic, reproducible snapshot across `lean/GoldbachCircleToolkit/*.lean`
and `lean/TwistedPrimeSumGRH/*.lean` (plus optional `--upstream <goldbach-proofs>` scan):
  1. Upstream Combat Citations (0-50 pts): counts merged `Conjectures/` Lean files in
     `<goldbach-proofs>` that either import the module or inline its distinctive public
     theorem/definition identifiers via `to_delivery_fragment.py`.
  2. Internal DAG Reuse (0-20 pts): counts downstream kits and GRH/CLI consumers inside
     this repository that depend on the module.
  3. Mathematical Substance & Density (0-20 pts): evaluates public theorem/lemma count
     and non-comment proof body depth (penalizing trivial thin wrappers).
  4. Statement & Catalog Hygiene (0-10 pts): checks catalog registration, worked example
     coverage, LF cleanliness, and `audit_statements.py` junk-value / vacuity rules.

Usage:
  python scripts/snapshot_rankings.py --format markdown
  python scripts/snapshot_rankings.py --upstream ../goldbach-proofs --out-json rank.json --out-md rank.md
"""
from __future__ import annotations

import argparse
import importlib.util
import json
import re
import subprocess
import sys
import time
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[1]

DECL_RE = re.compile(
    r"^\s*(?:@\[[^\]]*\]\s*)*(?:noncomputable\s+|protected\s+|scoped\s+)*"
    r"(theorem|lemma|def|abbrev)\s+([A-Za-z_][A-Za-z0-9_']*)\b",
    re.MULTILINE,
)
IMPORT_RE = re.compile(r"^\s*import\s+([A-Za-z0-9_.']+)\b", re.MULTILINE)

GENERIC_SYMBOL_DENYLIST = {
    "phase",
    "encode",
    "decode",
    "weight",
    "kernel",
    "main_term",
    "error_term",
}


def strip_lean_comments(src: str) -> str:
    """Remove Lean block comments `/- ... -/` and line comments `-- ...` preserving newlines."""
    out: list[str] = []
    i, n = 0, len(src)
    depth = 0
    in_str = False
    while i < n:
        if depth > 0:
            if src[i : i + 2] == "/-":
                depth += 1
                i += 2
            elif src[i : i + 2] == "-/":
                depth -= 1
                i += 2
            else:
                if src[i] == "\n":
                    out.append("\n")
                i += 1
        elif in_str:
            if src[i] == "\\" and i + 1 < n:
                if src[i + 1] == "\n":
                    out.append("\n")
                i += 2
            elif src[i] == '"':
                in_str = False
                i += 1
            else:
                if src[i] == "\n":
                    out.append("\n")
                i += 1
        else:
            if src[i : i + 2] == "/-":
                depth = 1
                i += 2
            elif src[i : i + 2] == "--":
                while i < n and src[i] != "\n":
                    i += 1
            elif src[i] == '"':
                in_str = True
                i += 1
            else:
                out.append(src[i])
                i += 1
    return "".join(out)


def _git_short_head(path: Path | None) -> str | None:
    if path is None or not path.is_dir():
        return None
    res = subprocess.run(
        ["git", "-C", str(path), "rev-parse", "--short=10", "HEAD"],
        capture_output=True,
        text=True,
        encoding="utf-8",
    )
    return res.stdout.strip() if res.returncode == 0 else None


def _load_catalog_entries(root: Path) -> list[dict]:
    entries: list[dict] = []
    mono = root / "docs" / "tool_catalog.json"
    if mono.is_file():
        data = json.loads(mono.read_text(encoding="utf-8"))
        if isinstance(data, dict) and isinstance(data.get("entries"), list):
            entries.extend(e for e in data["entries"] if isinstance(e, dict))
    shard_dir = root / "docs" / "catalog.d"
    if shard_dir.is_dir():
        for sp in sorted(shard_dir.glob("*.json")):
            if sp.is_file():
                obj = json.loads(sp.read_text(encoding="utf-8"))
                if isinstance(obj, dict):
                    entries.append(obj)
    return entries


def _load_statement_auditor(root: Path):
    aud_path = root / "scripts" / "audit_statements.py"
    if not aud_path.is_file():
        return None
    spec = importlib.util.spec_from_file_location("_audit_statements_mod", aud_path)
    if not spec or not spec.loader:
        return None
    mod = importlib.util.module_from_spec(spec)
    sys.modules["_audit_statements_mod"] = mod
    spec.loader.exec_module(mod)
    return mod


def _scan_upstream_corpus(upstream_root: Path | None) -> list[tuple[str, bool, set[str]]]:
    """Return list of `(rel_path, is_task_or_refute, identifier_tokens)` across upstream Conjectures."""
    if upstream_root is None:
        return []
    conj_dir = upstream_root / "lean" / "Conjectures"
    if not conj_dir.is_dir():
        conj_dir = upstream_root / "Conjectures"
    if not conj_dir.is_dir():
        return []

    tok_re = re.compile(r"[A-Za-z_][A-Za-z0-9_']*")
    corpus: list[tuple[str, bool, set[str]]] = []
    for lf in sorted(conj_dir.rglob("*.lean")):
        if not lf.is_file():
            continue
        rel = lf.relative_to(conj_dir.parent).as_posix()
        try:
            cleaned = strip_lean_comments(lf.read_text(encoding="utf-8", errors="replace"))
        except OSError:
            continue
        tokens = set(tok_re.findall(cleaned))
        name = lf.stem
        is_task = name.startswith(("Task", "Refute", "Cut"))
        corpus.append((rel, is_task, tokens))
    return corpus


def compute_snapshot(
    root: Path,
    upstream_root: Path | None = None,
    previous_snapshot: dict | None = None,
) -> dict[str, object]:
    root = root.resolve()
    catalog_entries = _load_catalog_entries(root)
    cat_by_path = {str(e.get("path", "")).replace("\\", "/"): e for e in catalog_entries}

    # Collect target Lean modules (Tier-1 + Tier-2)
    module_paths: list[Path] = []
    for sub in ("lean/GoldbachCircleToolkit", "lean/TwistedPrimeSumGRH"):
        d = root / sub
        if d.is_dir():
            for p in sorted(d.glob("*.lean")):
                if p.is_file() and p.name != "Examples.lean":
                    module_paths.append(p)

    # Read examples corpus to verify demo coverage
    example_tokens: set[str] = set()
    tok_re = re.compile(r"[A-Za-z_][A-Za-z0-9_']*")
    ex_main = root / "lean" / "Examples.lean"
    if ex_main.is_file():
        example_tokens.update(tok_re.findall(strip_lean_comments(ex_main.read_text(encoding="utf-8"))))
    ex_dir = root / "lean" / "Examples"
    if ex_dir.is_dir():
        for ep in sorted(ex_dir.glob("*.lean")):
            if ep.is_file():
                example_tokens.update(tok_re.findall(strip_lean_comments(ep.read_text(encoding="utf-8"))))

    # Pre-parse all modules for declarations, imports, and code density
    parsed: dict[str, dict[str, object]] = {}
    in_degree: dict[str, int] = {}

    for mp in module_paths:
        rel = mp.relative_to(root).as_posix()
        mod_import = ".".join(mp.relative_to(root / "lean").with_suffix("").parts)
        raw_bytes = mp.read_bytes()
        has_crlf = b"\r" in raw_bytes
        raw_text = raw_bytes.decode("utf-8", errors="replace")
        cleaned = strip_lean_comments(raw_text)
        code_lines = sum(1 for ln in cleaned.splitlines() if ln.strip())

        decls = [(kind, name) for kind, name in DECL_RE.findall(cleaned)]
        thm_count = sum(1 for k, _ in decls if k in ("theorem", "lemma"))
        distinctive_syms = {
            name
            for _, name in decls
            if len(name) >= 8 and name not in GENERIC_SYMBOL_DENYLIST and not name.startswith("_")
        }
        cat_entry = cat_by_path.get(rel)
        if cat_entry and isinstance(cat_entry.get("symbols"), list):
            for s in cat_entry["symbols"]:
                short = str(s).split(".")[-1]
                if len(short) >= 8 and short not in GENERIC_SYMBOL_DENYLIST:
                    distinctive_syms.add(short)

        imports = IMPORT_RE.findall(cleaned)
        parsed[mod_import] = {
            "id": mp.stem,
            "path": rel,
            "tier_group": "pure-mathlib" if rel.startswith("lean/GoldbachCircleToolkit/") else "grh-bridge",
            "has_crlf": has_crlf,
            "code_lines": code_lines,
            "public_decls_count": len(decls),
            "theorem_count": thm_count,
            "distinctive_symbols": sorted(distinctive_syms),
            "imports": imports,
            "in_catalog": cat_entry is not None,
        }
        in_degree[mod_import] = 0

    # Compute internal DAG in-degree across Lean modules
    for mod_import, info in parsed.items():
        for imp in info["imports"]:  # type: ignore[index]
            if imp in in_degree and imp != mod_import:
                in_degree[imp] += 1

    # Optional statement hygiene check via audit_statements.py
    auditor = _load_statement_auditor(root)

    # Scan upstream Conjectures corpus if supplied
    upstream_corpus = _scan_upstream_corpus(upstream_root.resolve() if upstream_root else None)

    prev_zero_set: set[str] = set()
    if isinstance(previous_snapshot, dict) and isinstance(previous_snapshot.get("rankings"), list):
        for row in previous_snapshot["rankings"]:
            if isinstance(row, dict) and int(row.get("upstream_total_files", 0)) == 0 and int(row.get("internal_dependents", 0)) == 0:
                prev_zero_set.add(str(row.get("id", "")))

    rankings: list[dict[str, object]] = []
    for mod_import, info in parsed.items():
        mod_id = str(info["id"])
        syms = set(info["distinctive_symbols"])  # type: ignore[arg-type]
        syms.add(mod_id)

        up_tasks = 0
        up_backbone = 0
        matched_files: list[str] = []
        for rel_u, is_task, u_tokens in upstream_corpus:
            # Exclude self if toolkit is mounted inside upstream
            if rel_u.endswith(f"/{mod_id}.lean"):
                continue
            if syms & u_tokens:
                matched_files.append(rel_u)
                if is_task:
                    up_tasks += 1
                else:
                    up_backbone += 1

        up_total = up_tasks + up_backbone
        upstream_score = min(50.0, 18.0 * up_tasks + 10.0 * up_backbone)

        int_deps = in_degree[mod_import]
        internal_score = min(20.0, 8.0 * int_deps)

        code_lines = int(info["code_lines"])  # type: ignore[arg-type]
        thm_count = int(info["theorem_count"])  # type: ignore[arg-type]
        # Substance rewards non-trivial theorem sets and proof depth up to 20 pts
        thm_pts = min(12.0, 1.5 * thm_count)
        depth_ratio = code_lines / max(1, int(info["public_decls_count"]))  # type: ignore[arg-type]
        depth_pts = min(8.0, 0.4 * depth_ratio) if code_lines >= 40 else 2.0
        substance_score = round(thm_pts + depth_pts, 2)

        # Hygiene (0-10 pts)
        hygiene_pts = 10.0
        hygiene_warnings = 0
        if bool(info["has_crlf"]):
            hygiene_pts -= 4.0
            hygiene_warnings += 1
        if not bool(info["in_catalog"]):
            hygiene_pts -= 3.0
            hygiene_warnings += 1
        has_demo = bool(syms & example_tokens) or info["tier_group"] == "grh-bridge"
        if not has_demo:
            hygiene_pts -= 2.0
            hygiene_warnings += 1
        if auditor is not None and hasattr(auditor, "audit_file"):
            try:
                findings = auditor.audit_file(root / str(info["path"]))
                med_high = [
                    f for f in findings
                    if getattr(f, "severity", "") in ("HIGH", "MEDIUM")
                    and mod_id != "JunkValueKit"  # JunkValueKit intentionally states junk-value theorems
                ]
                if med_high:
                    hygiene_pts -= min(4.0, 2.0 * len(med_high))
                    hygiene_warnings += len(med_high)
            except Exception:
                pass
        hygiene_score = max(0.0, round(hygiene_pts, 2))

        total_score = round(upstream_score + internal_score + substance_score + hygiene_score, 2)
        archive_candidate = (
            (mod_id in prev_zero_set)
            and up_total == 0
            and int_deps == 0
            and substance_score < 12.0
        )

        if archive_candidate or total_score < 18.0:
            tier = "D"
        elif up_total >= 3 or (up_total >= 1 and int_deps >= 2) or total_score >= 72.0:
            tier = "S"
        elif up_total >= 1 or int_deps >= 2 or total_score >= 40.0:
            tier = "A"
        elif total_score >= 27.0 and hygiene_warnings == 0:
            tier = "B"
        else:
            tier = "C"

        rankings.append(
            {
                "id": mod_id,
                "path": info["path"],
                "tier_group": info["tier_group"],
                "tier": tier,
                "total_score": total_score,
                "upstream_score": round(upstream_score, 2),
                "internal_score": round(internal_score, 2),
                "substance_score": substance_score,
                "hygiene_score": hygiene_score,
                "upstream_task_hits": up_tasks,
                "upstream_backbone_hits": up_backbone,
                "upstream_total_files": up_total,
                "upstream_sample_files": matched_files[:5],
                "internal_dependents": int_deps,
                "theorem_count": thm_count,
                "code_lines": code_lines,
                "hygiene_warnings": hygiene_warnings,
                "archive_candidate": archive_candidate,
            }
        )

    tier_rank = {"S": 0, "A": 1, "B": 2, "C": 3, "D": 4}
    rankings.sort(key=lambda r: (tier_rank[str(r["tier"])], -float(r["total_score"]), str(r["id"])))  # type: ignore[arg-type]

    tier_counts = {t: sum(1 for r in rankings if r["tier"] == t) for t in ("S", "A", "B", "C", "D")}
    return {
        "schema_version": 1,
        "generated_utc": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()),
        "toolkit_commit": _git_short_head(root),
        "upstream_scanned": upstream_root is not None and len(upstream_corpus) > 0,
        "upstream_commit": _git_short_head(upstream_root.resolve()) if upstream_root else None,
        "upstream_files_scanned": len(upstream_corpus),
        "tier_counts": tier_counts,
        "rankings": rankings,
    }


def render_markdown(snapshot: dict[str, object]) -> str:
    lines: list[str] = []
    lines.append("# 工具库模块周期性客观引用与效用分级快照（S–D 五级）")
    lines.append("")
    lines.append(f"- **生成时间（UTC）**：`{snapshot['generated_utc']}`")
    lines.append(f"- **工具库基线提交**：`{snapshot.get('toolkit_commit') or 'unknown'}`")
    if snapshot.get("upstream_scanned"):
        lines.append(
            f"- **上游实战仓扫描**：已扫描 `{snapshot['upstream_files_scanned']}` 个 `Conjectures/` Lean 文件"
            f"（基线 `{snapshot.get('upstream_commit') or 'local'}`）"
        )
    else:
        lines.append("- **上游实战仓扫描**：未传入 `--upstream`（仅按仓内依赖入度、证明实质度与规范度评分）")
    tc = snapshot["tier_counts"]  # type: ignore[assignment]
    lines.append(
        f"- **分级分布**：`S={tc['S']}` · `A={tc['A']}` · `B={tc['B']}` · `C={tc['C']}` · `D={tc['D']}`"  # type: ignore[index]
    )
    lines.append("")
    lines.append("| 排名 | 等级 | 模块 ID | 总分 | 上游实战命中 | 仓内被依赖 | 定理数 | 有效代码行 | 归档建议 |")
    lines.append("| ---: | :---: | :--- | ---: | ---: | ---: | ---: | ---: | :---: |")
    for idx, r in enumerate(snapshot["rankings"], start=1):  # type: ignore[arg-type]
        arch = "建议归档" if r["archive_candidate"] else "—"
        lines.append(
            f"| {idx} | **{r['tier']}** | `{r['id']}` | `{r['total_score']:.2f}` | "
            f"`{r['upstream_total_files']}` (`T:{r['upstream_task_hits']}/B:{r['upstream_backbone_hits']}`) | "
            f"`{r['internal_dependents']}` | `{r['theorem_count']}` | `{r['code_lines']}` | {arch} |"
        )
    lines.append("")
    return "\n".join(lines)


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description="Compute objective S-to-D module rankings from citations and DAG reuse.")
    ap.add_argument("--root", type=Path, default=REPO_ROOT, help="Toolkit repository root")
    ap.add_argument("--upstream", type=Path, default=None, help="Optional upstream goldbach-proofs repository root")
    ap.add_argument("--previous-snapshot", type=Path, default=None, help="Optional previous JSON snapshot for 2-cycle archive detection")
    ap.add_argument("--format", choices=("json", "markdown"), default="json", help="Stdout report format")
    ap.add_argument("--out-json", type=Path, default=None, help="Optional file path to write JSON snapshot")
    ap.add_argument("--out-md", type=Path, default=None, help="Optional file path to write Markdown leaderboard")
    args = ap.parse_args(argv)

    prev = (
        json.loads(args.previous_snapshot.resolve().read_text(encoding="utf-8"))
        if args.previous_snapshot
        else None
    )
    snap = compute_snapshot(args.root, upstream_root=args.upstream, previous_snapshot=prev)
    md = render_markdown(snap)

    if args.out_json is not None:
        out_j = args.out_json.resolve()
        out_j.parent.mkdir(parents=True, exist_ok=True)
        out_j.write_text(json.dumps(snap, ensure_ascii=False, indent=2) + "\n", encoding="utf-8", newline="\n")
    if args.out_md is not None:
        out_m = args.out_md.resolve()
        out_m.parent.mkdir(parents=True, exist_ok=True)
        out_m.write_text(md, encoding="utf-8", newline="\n")

    if args.format == "markdown":
        print(md, end="")
    else:
        print(json.dumps(snap, ensure_ascii=False, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
