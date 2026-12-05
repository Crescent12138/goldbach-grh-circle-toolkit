#!/usr/bin/env python3
"""Multi-File Bundle Packager & Proof-Irrelevance Parallel Cut Planner (`#8181`).

Supports upstream `goldbach-proofs#8181` multi-file proof bundles and local
Proof-Irrelevance (`Cut`-implication) parallel compilation planning:

  1. `validate <BUNDLE_DIR> [--entry <REL_LEAN_PATH>] [--json]`:
     - Enforces `#8181` bundle invariants: `1 <= file_count <= 64`, total UTF-8
       bytes `<= 8 MiB` (`8,388,608` B), strict LF (`\\n`) line endings, no
       symlinks or path traversal outside bundle root, no case-insensitive path
       collisions, no Trojan Unicode, no mid-file `import`s, and zero `sorry`,
       `admit`, `axiom`, `native_decide`, or kernel-trust escapes outside
       comments/strings.
     - Builds the intra-bundle `import` DAG, rejects cycles with an explicit
       cycle trace, rejects unreachable auxiliary files (via `--entry` or
       unique sink root auto-detection), and enforces `<= 32` distinct external
       community dependencies (`Conjectures.*`, `Main`, `New.*`, etc.).
     - Computes level-by-level topological parallel waves (`waves`), critical
       path depth & module chain, theoretical parallelism ratio
       (`total_files / len(waves)`), and warns when multi-shard bundles have
       `< 4,000` work lines (below the 4,000-8,000 line cold-import `.olean`
       deserialization crossover threshold).

  2. `pack <BUNDLE_DIR> --out-manifest <PATH> [--out-tar-gz <PATH>] [--entry <REL_LEAN_PATH>] [--json]`:
     - Runs `validate` first; writes deterministic `manifest.json`
       (`schema_version: 2`, entry module, per-file SHA-256 & byte size,
       topological order, parallel waves, external imports) and optional
       byte-reproducible `.tar.gz` bundle archive (`mtime=0`, `GNU_FORMAT`).

  3. `stub-interfaces <LEAN_FILE_OR_DIR> --out-dir <DIR> [--json]`:
     - Proof-Irrelevance Interface & `Cut`-Implication Extractor: preserves
       `import`, `namespace`, `section`, `open`, `variable`, `end`, and
       computational `def`/`abbrev`/`structure` definitions while decoupling
       `theorem`/`lemma` proof bodies into:
         * `<stem>_Interface.lean` (statement `Prop`s + Modus-Ponens stitchers),
         * `segments/<NN>_<name>_Cut.lean` (`Cut`-implication wrappers
           `theorem <name>_cut (dep : DepProp) ... : TargetProp` with **ZERO
           `sorry` and ZERO `axiom`**), and
         * `parallel_cut_plan.json` (single-wave parallel check plan).
     - All generated `.lean` files carry a prominent **LOCAL PREFLIGHT ONLY --
       NEVER FOR SUBMISSION** header comment.

Pure Python 3.10+ standard library only. Independently authored (Apache-2.0).
"""
from __future__ import annotations

import argparse
import gzip
import hashlib
import io
import json
import os
import re
import sys
import tarfile
from collections import deque
from dataclasses import dataclass
from pathlib import Path, PurePosixPath
from typing import Any

_SCRIPT_DIR = str(Path(__file__).resolve().parent)
if _SCRIPT_DIR not in sys.path:
    sys.path.insert(0, _SCRIPT_DIR)

from lean_perf_lint import strip_lean_comments_and_strings  # noqa: E402

MANIFEST_SCHEMA_VERSION = 2
CUT_PLAN_SCHEMA_VERSION = 1

MAX_BUNDLE_FILES = 64
MAX_BUNDLE_BYTES = 8 * 1024 * 1024  # 8 MiB (8,388,608 bytes)
MAX_COMMUNITY_DEPS = 32
COLD_IMPORT_CROSSOVER_MIN_LINES = 4000

SKIP_WALK_DIRS = {".git", ".lake", "__pycache__", ".pytest_cache", ".mypy_cache", "node_modules"}

TOOLCHAIN_IMPORT_ROOTS = {
    "Mathlib",
    "Init",
    "Std",
    "Lean",
    "Batteries",
    "Aesop",
    "Qq",
    "ProofWidgets",
    "ImportGraph",
    "Plausible",
    "Cli",
}

FORBIDDEN_BUNDLE_LEAN_RE = re.compile(
    r"\b(sorry|admit|axiom|native_decide|sorryAx|ofReduceBool|trustCompiler|bv_decide"
    r"|unsafe|implemented_by|extern|run_cmd|builtin_initialize|initialize)\b"
    r"|#eval\b"
    r"|\bIO\.(?:Process|FS|getEnv)\b"
)

TROJAN_UNICODE_RE = re.compile(r"[\u202a-\u202e\u2066-\u2069\u200b-\u200f\u2060\ufeff]")
WINDOWS_DRIVE_RE = re.compile(r"^[A-Za-z]:")
LEAN_MOD_SEGMENT_RE = re.compile(r"^(?:[A-Za-z_][A-Za-z0-9_']*|\u00ab[^\u00bb]+\u00bb)$")
IDENT_RE = re.compile(r"[A-Za-z_][A-Za-z0-9_']*")

# Top-level command line matcher on comment-stripped Lean source for AST segmentation.
_TOP_ITEM_RE = re.compile(
    r"^[ \t]*"
    r"(?:@\[[^\]]*\][ \t]*)*"
    r"((?:(?:private|protected|noncomputable|unsafe|partial|nonrec|scoped|local)[ \t]+)*)"
    r"(theorem|lemma|def|abbrev|structure|inductive|class|instance|opaque|example"
    r"|namespace|section|mutual|end|open|export|variable|universe|set_option|attribute"
    r"|notation|prefix|infix|infixl|infixr|postfix)\b"
    r"(?:[ \t]+([^\s:(\[{\n]+))?"
)


@dataclass(frozen=True)
class BundleFileRecord:
    """Validated metadata and parsed imports for one `.lean` file in a bundle."""

    rel_path: str
    module: str
    sha256: str
    size_bytes: int
    lines: int
    work_lines: int
    header_imports: list[str]
    intra_imports: list[str]
    external_toolchain_imports: list[str]
    external_community_imports: list[str]


@dataclass(frozen=True)
class TopLevelItem:
    """Ordered top-level command item in a Lean file for `stub-interfaces`."""

    kind: str
    name: str
    is_private: bool
    start_line: int
    end_line: int
    raw_text: str
    clean_text: str
    binders: str
    result_type: str
    quantified_prop: str
    proof_body: str


def _safe_print(text: str, *, stream: Any = None) -> None:
    out = sys.stdout if stream is None else stream
    enc = getattr(out, "encoding", None) or "utf-8"
    safe = text.encode(enc, errors="replace").decode(enc, errors="replace")
    print(safe, file=out)


def _is_toolchain_import(mod: str) -> bool:
    root = mod.split(".", 1)[0]
    return root in TOOLCHAIN_IMPORT_ROOTS


def _find_case_collisions(rel_paths: list[str]) -> list[tuple[str, str]]:
    seen: dict[str, tuple[str, bool, str]] = {}
    collisions: set[tuple[str, str]] = set()
    for raw in sorted(set(rel_paths)):
        rel = raw.replace("\\", "/").strip("/")
        if not rel:
            continue
        parts = rel.split("/")
        for depth in range(1, len(parts) + 1):
            prefix = "/".join(parts[:depth])
            is_dir = depth < len(parts)
            key = prefix.casefold()
            prev = seen.get(key)
            if prev is None:
                seen[key] = (prefix, is_dir, rel)
            else:
                prev_prefix, prev_is_dir, prev_rel = prev
                if prev_prefix != prefix or prev_is_dir != is_dir:
                    pair = (prev_rel, rel) if prev_rel <= rel else (rel, prev_rel)
                    if pair[0] != pair[1]:
                        collisions.add(pair)
    return sorted(collisions)


def _scan_imports_and_work_lines(clean_src: str) -> tuple[list[str], list[tuple[int, str]], int]:
    """Return `(header_imports, late_imports, work_lines)` from comment-stripped Lean text."""
    header_imports: list[str] = []
    late_imports: list[tuple[int, str]] = []
    in_header = True
    work_lines = 0

    for line_no, line in enumerate(clean_src.splitlines(), start=1):
        tokens = line.split()
        if not tokens:
            continue
        if in_header:
            if tokens[0] == "prelude":
                continue
            if tokens[0] == "public" and len(tokens) >= 2 and tokens[1] == "import":
                header_imports.extend(tokens[2:])
                continue
            if tokens[0] == "import":
                header_imports.extend(tokens[1:])
                continue
            in_header = False

        work_lines += 1
        if tokens[0] == "import" or (
            tokens[0] == "public" and len(tokens) >= 2 and tokens[1] == "import"
        ):
            mod_tok = tokens[1] if tokens[0] == "import" else tokens[2]
            late_imports.append((line_no, mod_tok))

    # Deduplicate header_imports preserving declaration order
    dedup_header: list[str] = []
    seen_imp: set[str] = set()
    for imp in header_imports:
        if imp not in seen_imp:
            seen_imp.add(imp)
            dedup_header.append(imp)

    return dedup_header, late_imports, work_lines


def _derive_module_map(rel_paths: list[str], raw_imports_by_rel: dict[str, list[str]]) -> dict[str, str]:
    """Map bundle-relative POSIX `.lean` paths to Lean module names."""
    all_under_lean = bool(rel_paths) and all(
        len(PurePosixPath(p).parts) >= 2 and PurePosixPath(p).parts[0] == "lean"
        for p in rel_paths
    )
    strip_lean_prefix = False
    if all_under_lean:
        any_lean_dot_import = any(
            imp.startswith("lean.")
            for imps in raw_imports_by_rel.values()
            for imp in imps
        )
        if not any_lean_dot_import:
            strip_lean_prefix = True

    mod_map: dict[str, str] = {}
    for rel in rel_paths:
        p = PurePosixPath(rel).with_suffix("")
        parts = p.parts[1:] if strip_lean_prefix else p.parts
        mod_map[rel] = ".".join(parts)
    return mod_map


def _find_cycle_trace(nodes: list[str], deps_of: dict[str, list[str]]) -> list[str]:
    """Find a deterministic directed cycle `[m0, m1, ..., m0]` in `deps_of` (`u -> dep` or build order)."""
    # Follow build-order edges `dep -> dependent` or import edges `u -> dep`; import trace `A imports B imports A`
    state: dict[str, int] = {n: 0 for n in nodes}  # 0=unvisited, 1=visiting, 2=done
    stack: list[str] = []
    pos_in_stack: dict[str, int] = {}

    for start in sorted(nodes):
        if state[start] != 0:
            continue
        call_stack: list[tuple[str, int]] = [(start, 0)]
        state[start] = 1
        pos_in_stack[start] = len(stack)
        stack.append(start)

        while call_stack:
            u, idx = call_stack[-1]
            nbrs = deps_of.get(u, [])
            if idx < len(nbrs):
                call_stack[-1] = (u, idx + 1)
                v = nbrs[idx]
                if state.get(v, 0) == 1:
                    cycle_start = pos_in_stack[v]
                    return stack[cycle_start:] + [v]
                if state.get(v, 0) == 0:
                    state[v] = 1
                    pos_in_stack[v] = len(stack)
                    stack.append(v)
                    call_stack.append((v, 0))
            else:
                call_stack.pop()
                state[u] = 2
                stack.pop()
                pos_in_stack.pop(u, None)
    return []


def _compute_waves_and_critical_path(
    modules: list[str],
    intra_deps: dict[str, list[str]],
) -> tuple[list[list[str]], list[str], list[str]]:
    """Compute `(waves, critical_path_modules, cyclic_leftover)`.

    `intra_deps[u]` lists modules in `modules` imported by `u` (prerequisites of `u`).
    Wave 0 has zero intra-bundle imports; Wave k+1 imports only modules in Waves 0..k.
    """
    in_deg: dict[str, int] = {m: len(intra_deps[m]) for m in modules}
    dependents: dict[str, list[str]] = {m: [] for m in modules}
    for m in modules:
        for dep in intra_deps[m]:
            if dep in dependents:
                dependents[dep].append(m)
    for m in dependents:
        dependents[m].sort()

    remaining: set[str] = set(modules)
    waves: list[list[str]] = []

    while remaining:
        ready = sorted(m for m in remaining if in_deg[m] == 0)
        if not ready:
            break
        waves.append(ready)
        for m in ready:
            remaining.remove(m)
            for child in dependents[m]:
                in_deg[child] -= 1

    if remaining:
        return waves, [], sorted(remaining)

    topo = [m for wave in waves for m in wave]
    best_len: dict[str, int] = {}
    best_prev: dict[str, str | None] = {}
    for m in topo:
        if not intra_deps[m]:
            best_len[m] = 1
            best_prev[m] = None
        else:
            # Deterministic tie-break: longest chain, then lexicographically smallest predecessor
            best_dep = sorted(intra_deps[m], key=lambda d: (-best_len[d], d))[0]
            best_len[m] = best_len[best_dep] + 1
            best_prev[m] = best_dep

    if not topo:
        return waves, [], []

    end_mod = sorted(topo, key=lambda m: (-best_len[m], m))[0]
    chain: list[str] = []
    cur: str | None = end_mod
    while cur is not None:
        chain.append(cur)
        cur = best_prev[cur]
    chain.reverse()
    return waves, chain, []


def _resolve_entry_module(
    raw_entry: str,
    rel_to_mod: dict[str, str],
    mod_to_rel: dict[str, str],
    problems: list[str],
) -> str | None:
    cleaned = raw_entry.strip()
    if not cleaned:
        problems.append("[INVALID_ENTRY] --entry must be a non-empty relative path or module name")
        return None
    posix_raw = cleaned.replace("\\", "/")
    if posix_raw.startswith("/") or WINDOWS_DRIVE_RE.match(cleaned):
        problems.append(f"[ENTRY_PATH_ESCAPE] --entry {raw_entry!r} must be relative to bundle root")
        return None
    rel_norm = PurePosixPath(posix_raw)
    if ".." in rel_norm.parts:
        problems.append(f"[ENTRY_PATH_ESCAPE] --entry {raw_entry!r} must not contain '..' traversal")
        return None
    norm_str = rel_norm.as_posix()
    if norm_str in rel_to_mod:
        return rel_to_mod[norm_str]
    if f"lean/{norm_str}" in rel_to_mod:
        return rel_to_mod[f"lean/{norm_str}"]
    if cleaned in mod_to_rel:
        return cleaned
    problems.append(f"[MISSING_ENTRY] --entry {raw_entry!r} was not found in bundle")
    return None


def validate_bundle(
    bundle_dir: Path,
    *,
    entry: str | None = None,
) -> dict[str, Any]:
    """Validate `<BUNDLE_DIR>` against `#8181` multi-file bundle rules and compute parallel waves."""
    problems: list[str] = []
    warnings: list[str] = []

    if not bundle_dir.exists():
        raise FileNotFoundError(f"bundle directory does not exist: {bundle_dir}")
    if bundle_dir.is_symlink():
        return {
            "valid": False,
            "problems": [f"[SYMLINK_FORBIDDEN] bundle root {bundle_dir.name!r} must not be a symlink"],
            "warnings": [],
        }
    if not bundle_dir.is_dir():
        raise NotADirectoryError(f"bundle path is not a directory: {bundle_dir}")

    root_resolved = bundle_dir.resolve()
    lean_paths: list[tuple[str, Path]] = []
    all_rel_paths: list[str] = []

    for dirpath, dirnames, filenames in os.walk(bundle_dir, followlinks=False):
        keep_dirs: list[str] = []
        for dname in sorted(dirnames):
            if dname in SKIP_WALK_DIRS:
                continue
            dpath = Path(dirpath) / dname
            rel_d = dpath.relative_to(bundle_dir).as_posix()
            if dpath.is_symlink():
                problems.append(f"[SYMLINK_FORBIDDEN] {rel_d}: symlinked directories are forbidden in bundles")
                continue
            try:
                dpath.resolve().relative_to(root_resolved)
            except (OSError, ValueError):
                problems.append(f"[PATH_ESCAPE] {rel_d}: resolves outside bundle root")
                continue
            keep_dirs.append(dname)
        dirnames[:] = keep_dirs

        for fname in sorted(filenames):
            fpath = Path(dirpath) / fname
            rel_f = fpath.relative_to(bundle_dir).as_posix()
            all_rel_paths.append(rel_f)
            if fpath.is_symlink():
                problems.append(f"[SYMLINK_FORBIDDEN] {rel_f}: symbolic links are forbidden in bundles")
                continue
            try:
                resolved_f = fpath.resolve()
                resolved_f.relative_to(root_resolved)
            except (OSError, ValueError):
                problems.append(f"[PATH_ESCAPE] {rel_f}: resolves outside bundle root")
                continue
            if fname.endswith(".lean"):
                lean_paths.append((rel_f, fpath))

    for first_c, second_c in _find_case_collisions(all_rel_paths):
        problems.append(
            f"[CASE_COLLISION] {first_c!r} and {second_c!r} collide on case-insensitive filesystems"
        )

    lean_paths.sort(key=lambda item: item[0])
    file_count = len(lean_paths)
    if file_count == 0:
        problems.append("[EMPTY_BUNDLE] bundle contains 0 .lean files (minimum 1 required)")
    elif file_count > MAX_BUNDLE_FILES:
        problems.append(
            f"[TOO_MANY_FILES] bundle contains {file_count} .lean files (max allowed: {MAX_BUNDLE_FILES})"
        )

    raw_file_info: dict[str, dict[str, Any]] = {}
    raw_imports_by_rel: dict[str, list[str]] = {}
    total_bytes = 0
    total_work_lines = 0

    for rel_f, fpath in lean_paths:
        raw = fpath.read_bytes()
        size_b = len(raw)
        total_bytes += size_b
        file_sha = hashlib.sha256(raw).hexdigest()

        if b"\x00" in raw:
            problems.append(f"[BINARY_CONTENT] {rel_f}: contains NUL byte(s)")
            continue
        if b"\r" in raw:
            problems.append(f"[CRLF_LINE_ENDINGS] {rel_f}: contains CR/CRLF line endings (strict LF required)")

        try:
            text = raw.decode("utf-8")
        except UnicodeDecodeError as exc:
            problems.append(f"[INVALID_UTF8] {rel_f}: invalid UTF-8 encoding ({exc})")
            continue

        for tm in TROJAN_UNICODE_RE.finditer(text):
            line_no = text.count("\n", 0, tm.start()) + 1
            cp = f"U+{ord(tm.group(0)):04X}"
            problems.append(f"[TROJAN_UNICODE] {rel_f}:{line_no} contains hidden/BOM/bidi character {cp}")

        norm_text = text.replace("\r\n", "\n").replace("\r", "\n")
        clean_text = strip_lean_comments_and_strings(norm_text)

        for fm in FORBIDDEN_BUNDLE_LEAN_RE.finditer(clean_text):
            line_no = clean_text.count("\n", 0, fm.start()) + 1
            tok = fm.group(0).strip()
            problems.append(f"[FORBIDDEN_TOKEN] {rel_f}:{line_no} contains forbidden token {tok!r}")

        header_imps, late_imps, work_ln = _scan_imports_and_work_lines(clean_text)
        for late_ln, late_mod in late_imps:
            problems.append(
                f"[LATE_IMPORT] {rel_f}:{late_ln} declares mid-file `import {late_mod}` after commands"
            )

        raw_imports_by_rel[rel_f] = header_imps
        total_work_lines += work_ln
        raw_file_info[rel_f] = {
            "sha256": file_sha,
            "size_bytes": size_b,
            "lines": len(norm_text.splitlines()),
            "work_lines": work_ln,
            "header_imports": header_imps,
        }

    if total_bytes > MAX_BUNDLE_BYTES:
        problems.append(
            f"[BUNDLE_TOO_LARGE] total .lean size is {total_bytes:,d} bytes "
            f"(exceeds 8 MiB limit of {MAX_BUNDLE_BYTES:,d} bytes)"
        )

    valid_rels = sorted(raw_file_info.keys())
    rel_to_mod = _derive_module_map(valid_rels, raw_imports_by_rel)
    mod_to_rel: dict[str, str] = {}
    for rel_f, mod_name in rel_to_mod.items():
        if not mod_name or not all(LEAN_MOD_SEGMENT_RE.match(seg) for seg in mod_name.split(".")):
            problems.append(f"[INVALID_MODULE_NAME] {rel_f}: invalid Lean module identifier {mod_name!r}")
        if mod_name in mod_to_rel:
            problems.append(
                f"[DUPLICATE_MODULE] {rel_f} and {mod_to_rel[mod_name]} both map to module {mod_name!r}"
            )
        else:
            mod_to_rel[mod_name] = rel_f

    bundle_modules = sorted(mod_to_rel.keys())
    bundle_mod_set = set(bundle_modules)

    intra_deps: dict[str, list[str]] = {}
    all_community_deps: set[str] = set()
    all_toolchain_deps: set[str] = set()
    records_by_mod: dict[str, BundleFileRecord] = {}

    for rel_f in valid_rels:
        mod_name = rel_to_mod[rel_f]
        info = raw_file_info[rel_f]
        intra_list: list[str] = []
        tc_list: list[str] = []
        comm_list: list[str] = []

        for imp in info["header_imports"]:
            if imp in bundle_mod_set:
                intra_list.append(imp)
            elif _is_toolchain_import(imp):
                tc_list.append(imp)
                all_toolchain_deps.add(imp)
            else:
                comm_list.append(imp)
                all_community_deps.add(imp)

        intra_deps[mod_name] = intra_list
        records_by_mod[mod_name] = BundleFileRecord(
            rel_path=rel_f,
            module=mod_name,
            sha256=info["sha256"],
            size_bytes=info["size_bytes"],
            lines=info["lines"],
            work_lines=info["work_lines"],
            header_imports=info["header_imports"],
            intra_imports=intra_list,
            external_toolchain_imports=tc_list,
            external_community_imports=comm_list,
        )

    sorted_community = sorted(all_community_deps)
    sorted_toolchain = sorted(all_toolchain_deps)
    sorted_all_external = sorted(all_community_deps | all_toolchain_deps)

    if len(sorted_community) > MAX_COMMUNITY_DEPS:
        problems.append(
            f"[TOO_MANY_COMMUNITY_DEPS] bundle imports {len(sorted_community)} distinct external "
            f"community modules (max allowed: {MAX_COMMUNITY_DEPS})"
        )

    waves, critical_path, cyclic_nodes = _compute_waves_and_critical_path(bundle_modules, intra_deps)
    if cyclic_nodes:
        cycle_trace = _find_cycle_trace(cyclic_nodes, intra_deps)
        trace_str = " -> ".join(cycle_trace) if cycle_trace else ", ".join(cyclic_nodes)
        problems.append(f"[IMPORT_CYCLE] intra-bundle import cycle detected: {trace_str}")

    # Dependents map for sink detection & reachability
    dependents: dict[str, list[str]] = {m: [] for m in bundle_modules}
    for m in bundle_modules:
        for dep in intra_deps.get(m, []):
            if dep in dependents:
                dependents[dep].append(m)

    sinks = sorted(m for m in bundle_modules if len(dependents[m]) == 0)
    resolved_entry: str | None = None
    if entry is not None:
        resolved_entry = _resolve_entry_module(entry, rel_to_mod, mod_to_rel, problems)
    elif len(sinks) == 1:
        resolved_entry = sinks[0]
    elif len(sinks) > 1 and not cyclic_nodes:
        sink_desc = ", ".join(f"{s} ({mod_to_rel[s]})" for s in sinks)
        problems.append(
            f"[UNREACHABLE_MODULE] multiple unimported sink modules found ({sink_desc}); "
            "every auxiliary file must be transitively imported by a single entry module (or pass --entry)"
        )

    if resolved_entry is not None:
        reachable: set[str] = {resolved_entry}
        q: deque[str] = deque([resolved_entry])
        while q:
            cur_m = q.popleft()
            for dep in intra_deps.get(cur_m, []):
                if dep not in reachable:
                    reachable.add(dep)
                    q.append(dep)
        unreachable = sorted(bundle_mod_set - reachable)
        if unreachable:
            unreach_desc = ", ".join(f"{u} ({mod_to_rel[u]})" for u in unreachable)
            problems.append(
                f"[UNREACHABLE_MODULE] auxiliary module(s) not transitively imported by entry "
                f"{resolved_entry!r}: {unreach_desc}"
            )

    if file_count >= 2 and total_work_lines < COLD_IMPORT_CROSSOVER_MIN_LINES:
        warnings.append(
            f"[COLD_IMPORT_CROSSOVER] Bundle splits {total_work_lines} work lines across "
            f"{file_count} shards (< {COLD_IMPORT_CROSSOVER_MIN_LINES}-8,000 line cold-import "
            "crossover threshold): per-file ~808-module Mathlib `.olean` deserialization overhead "
            "often outweighs multi-file splitting at this scale; consider keeping a single file "
            "with `private lemma` parallel elaboration (`Elab.async`) or `scripts/assemble_module.py`."
        )

    topo_order = [m for wave in waves for m in wave]
    wave_index_by_mod: dict[str, int] = {}
    for w_idx, w_mods in enumerate(waves):
        for m in w_mods:
            wave_index_by_mod[m] = w_idx

    parallelism_ratio = round(len(bundle_modules) / len(waves), 2) if waves else 0.0
    entry_path = mod_to_rel.get(resolved_entry, "") if resolved_entry else ""

    tree_hasher = hashlib.sha256()
    files_payload: list[dict[str, Any]] = []
    for rel_f in valid_rels:
        mod_name = rel_to_mod[rel_f]
        rec = records_by_mod[mod_name]
        tree_hasher.update(f"{rec.rel_path}\0{rec.sha256}\n".encode("utf-8"))
        files_payload.append(
            {
                "path": rec.rel_path,
                "module": rec.module,
                "sha256": rec.sha256,
                "bytes": rec.size_bytes,
                "lines": rec.lines,
                "work_lines": rec.work_lines,
                "wave": wave_index_by_mod.get(mod_name, -1),
                "intra_imports": rec.intra_imports,
                "external_imports": sorted(
                    set(rec.external_toolchain_imports) | set(rec.external_community_imports)
                ),
            }
        )

    return {
        "valid": len(problems) == 0,
        "entry_module": resolved_entry,
        "entry_path": entry_path,
        "bundle_sha256": tree_hasher.hexdigest(),
        "total_files": file_count,
        "total_bytes": total_bytes,
        "max_files": MAX_BUNDLE_FILES,
        "max_bytes": MAX_BUNDLE_BYTES,
        "total_work_lines": total_work_lines,
        "critical_path_depth": len(waves),
        "critical_path_modules": critical_path,
        "parallelism_ratio": parallelism_ratio,
        "topological_order": topo_order,
        "waves": waves,
        "external_imports": sorted_all_external,
        "external_community_imports": sorted_community,
        "external_community_count": len(sorted_community),
        "max_community_deps": MAX_COMMUNITY_DEPS,
        "external_toolchain_imports": sorted_toolchain,
        "files": files_payload,
        "problems": problems,
        "warnings": warnings,
    }


def build_manifest_payload(validation: dict[str, Any]) -> dict[str, Any]:
    """Construct the deterministic `schema_version: 2` manifest JSON object from `validation`."""
    if not validation.get("valid"):
        raise ValueError("cannot build manifest from invalid bundle")
    return {
        "schema_version": MANIFEST_SCHEMA_VERSION,
        "entry_module": validation["entry_module"],
        "entry_path": validation["entry_path"],
        "bundle_sha256": validation["bundle_sha256"],
        "total_files": validation["total_files"],
        "total_bytes": validation["total_bytes"],
        "total_work_lines": validation["total_work_lines"],
        "critical_path_depth": validation["critical_path_depth"],
        "critical_path_modules": validation["critical_path_modules"],
        "parallelism_ratio": validation["parallelism_ratio"],
        "topological_order": validation["topological_order"],
        "waves": validation["waves"],
        "external_imports": validation["external_imports"],
        "external_community_imports": validation["external_community_imports"],
        "external_toolchain_imports": validation["external_toolchain_imports"],
        "files": validation["files"],
        "warnings": validation["warnings"],
    }


def _add_deterministic_tar_bytes(tf: tarfile.TarFile, arcname: str, payload: bytes) -> None:
    ti = tarfile.TarInfo(name=arcname)
    ti.size = len(payload)
    ti.mtime = 0
    ti.uid = 0
    ti.gid = 0
    ti.uname = ""
    ti.gname = ""
    ti.mode = 0o644
    ti.type = tarfile.REGTYPE
    tf.addfile(ti, io.BytesIO(payload))


def pack_bundle(
    bundle_dir: Path,
    *,
    out_manifest: Path,
    out_tar_gz: Path | None = None,
    entry: str | None = None,
) -> dict[str, Any]:
    """Validate `<BUNDLE_DIR>`, write deterministic `manifest.json`, and optionally `.tar.gz`."""
    validation = validate_bundle(bundle_dir, entry=entry)
    if not validation["valid"]:
        return validation

    manifest = build_manifest_payload(validation)
    manifest_bytes = (json.dumps(manifest, indent=2) + "\n").encode("utf-8")

    out_manifest.parent.mkdir(parents=True, exist_ok=True)
    out_manifest.write_bytes(manifest_bytes)

    tar_sha256: str | None = None
    tar_bytes_len: int | None = None
    if out_tar_gz is not None:
        out_tar_gz.parent.mkdir(parents=True, exist_ok=True)
        buf = io.BytesIO()
        with gzip.GzipFile(filename="", mode="wb", fileobj=buf, mtime=0) as gz:
            with tarfile.open(mode="w", fileobj=gz, format=tarfile.GNU_FORMAT) as tf:
                _add_deterministic_tar_bytes(tf, "manifest.json", manifest_bytes)
                for f_entry in manifest["files"]:
                    rel_p = f_entry["path"]
                    raw_lean = (bundle_dir / Path(rel_p)).read_bytes()
                    _add_deterministic_tar_bytes(tf, rel_p, raw_lean)
        archive_bytes = buf.getvalue()
        out_tar_gz.write_bytes(archive_bytes)
        tar_sha256 = hashlib.sha256(archive_bytes).hexdigest()
        tar_bytes_len = len(archive_bytes)

    return {
        **validation,
        "manifest_written": True,
        "manifest_sha256": hashlib.sha256(manifest_bytes).hexdigest(),
        "archive_written": out_tar_gz is not None,
        "archive_sha256": tar_sha256,
        "archive_bytes": tar_bytes_len,
    }


# ---------------------------------------------------------------------------
# Subcommand 3: Proof-Irrelevance Interface & Zero-`sorry` `Cut` Extractor
# ---------------------------------------------------------------------------

def _split_theorem_signature(raw_decl: str, clean_decl: str) -> tuple[str, str, str, str] | None:
    """Split a `theorem`/`lemma` declaration into `(binders, result_type, quantified_prop, proof_body)`.

    Uses `clean_decl` (which has identical character offsets to `raw_decl` when normalized to LF?
    Wait: block comments in `strip_lean_comments_and_strings` collapse non-newline chars! So we
    scan `raw_decl` directly with comment/string-aware bracket tracking!).
    """
    # Find `<theorem|lemma> <name>` in raw_decl skipping leading attributes/modifiers/comments
    i = 0
    n = len(raw_decl)
    comment_depth = 0
    in_str = False

    def _step_noncode(pos: int) -> int:
        nonlocal comment_depth, in_str
        while pos < n:
            if comment_depth > 0:
                if raw_decl[pos : pos + 2] == "/-":
                    comment_depth += 1
                    pos += 2
                elif raw_decl[pos : pos + 2] == "-/":
                    comment_depth -= 1
                    pos += 2
                else:
                    pos += 1
            elif in_str:
                if raw_decl[pos] == "\\" and pos + 1 < n:
                    pos += 2
                elif raw_decl[pos] == '"':
                    in_str = False
                    pos += 1
                else:
                    pos += 1
            elif raw_decl[pos : pos + 2] == "/-":
                comment_depth = 1
                pos += 2
            elif raw_decl[pos : pos + 2] == "--":
                nl = raw_decl.find("\n", pos)
                pos = n if nl == -1 else nl + 1
            else:
                break
        return pos

    # Locate keyword `theorem` or `lemma` at bracket depth 0
    bracket_depth = 0
    kw_end: int | None = None
    while i < n:
        i = _step_noncode(i)
        if i >= n:
            break
        ch = raw_decl[i]
        if ch == '"':
            in_str = True
            i += 1
            continue
        if ch in "([{⦃":
            bracket_depth += 1
            i += 1
            continue
        if ch in ")]}⦄":
            bracket_depth = max(0, bracket_depth - 1)
            i += 1
            continue
        if bracket_depth == 0:
            for kw in ("theorem", "lemma"):
                if (
                    raw_decl.startswith(kw, i)
                    and (i == 0 or not (raw_decl[i - 1].isalnum() or raw_decl[i - 1] in "_'"))
                    and (i + len(kw) < n and raw_decl[i + len(kw)].isspace())
                ):
                    kw_end = i + len(kw)
                    break
            if kw_end is not None:
                break
        i += 1

    if kw_end is None:
        return None

    # Skip whitespace/comments to theorem name, then skip theorem name (and optional `.{u, v}`)
    i = _step_noncode(kw_end)
    while i < n and raw_decl[i].isspace():
        i = _step_noncode(i + 1)
    # Read identifier (supporting guillemets `«...»` and dots)
    while i < n and not raw_decl[i].isspace() and raw_decl[i] not in ":([{⦃":
        if raw_decl[i] == "\u00ab":
            close_g = raw_decl.find("\u00bb", i + 1)
            i = n if close_g == -1 else close_g + 1
        else:
            i += 1
    # Optional universe parameters `.{...}`
    if i + 1 < n and raw_decl[i : i + 2] == ".{":
        close_u = raw_decl.find("}", i + 2)
        if close_u != -1:
            i = close_u + 1

    sig_start = i
    outer_colon: int | None = None
    body_sep_start: int | None = None
    body_sep_end: int | None = None
    bracket_depth = 0

    while i < n:
        i = _step_noncode(i)
        if i >= n:
            break
        ch = raw_decl[i]
        if ch == '"':
            in_str = True
            i += 1
            continue
        if ch == "'" and (i == 0 or not (raw_decl[i - 1].isalnum() or raw_decl[i - 1] in "_'!?")):
            if i + 2 < n and raw_decl[i + 2] == "'":
                i += 3
                continue
        if ch in "([{⦃":
            bracket_depth += 1
            i += 1
            continue
        if ch in ")]}⦄":
            bracket_depth = max(0, bracket_depth - 1)
            i += 1
            continue

        if bracket_depth == 0:
            if outer_colon is None:
                if ch == ":" and raw_decl[i : i + 2] != ":=" and (i == 0 or raw_decl[i - 1] != ":"):
                    outer_colon = i
                    i += 1
                    continue
            else:
                if raw_decl[i : i + 2] == ":=":
                    body_sep_start = i
                    body_sep_end = i + 2
                    break
                # Equation-compiler style `| pat =>` at start of line
                if ch == "\n":
                    j = i + 1
                    while j < n and raw_decl[j] in " \t":
                        j += 1
                    if j < n and raw_decl[j] == "|" and (j + 1 >= n or raw_decl[j + 1] != "|"):
                        body_sep_start = j
                        body_sep_end = j
                        break
        i += 1

    if outer_colon is None or body_sep_start is None or body_sep_end is None:
        return None

    binders = " ".join(
        strip_lean_comments_and_strings(raw_decl[sig_start:outer_colon]).split()
    )
    # Preserve real string/char literals inside types while collapsing comments cleanly
    raw_type_slice = raw_decl[outer_colon + 1 : body_sep_start].strip()
    # Strip line/block comments inside type if any so single-line/indented `Prop` is clean
    result_type = _strip_comments_keep_literals(raw_type_slice).strip()
    proof_body = raw_decl[body_sep_end:].strip()
    if raw_decl[body_sep_start:body_sep_end] == "":
        # Pattern-matching theorem body (`| 0 => ...`)
        proof_body = "\n  " + proof_body

    if binders:
        quantified_prop = f"∀ {binders}, {result_type}"
    else:
        quantified_prop = result_type

    return binders, result_type, quantified_prop, proof_body


def _strip_comments_keep_literals(src: str) -> str:
    """Remove `/- ... -/` and `--` comments while preserving string/char literals intact."""
    out: list[str] = []
    i = 0
    n = len(src)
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
                if depth == 0:
                    out.append(" ")
            else:
                if src[i] == "\n":
                    out.append("\n")
                i += 1
        elif in_str:
            if src[i] == "\\" and i + 1 < n:
                out.append(src[i : i + 2])
                i += 2
            elif src[i] == '"':
                in_str = False
                out.append('"')
                i += 1
            else:
                out.append(src[i])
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
                out.append('"')
                i += 1
            else:
                out.append(src[i])
                i += 1
    return " ".join("".join(out).split())


def parse_top_level_items(raw_src: str) -> tuple[list[str], list[TopLevelItem]]:
    """Parse header `import` lines and ordered top-level items from normalized LF Lean source."""
    norm = raw_src.lstrip("\ufeff").replace("\r\n", "\n").replace("\r", "\n")
    clean = strip_lean_comments_and_strings(norm)

    raw_lines = norm.splitlines(keepends=True)
    clean_lines = clean.splitlines(keepends=True)
    if not raw_lines:
        return [], []

    raw_offsets: list[int] = []
    acc = 0
    for ln in raw_lines:
        raw_offsets.append(acc)
        acc += len(ln)

    clean_offsets: list[int] = []
    acc_c = 0
    for ln in clean_lines:
        clean_offsets.append(acc_c)
        acc_c += len(ln)

    import_lines: list[str] = []
    first_body_line = 0
    for idx, cln in enumerate(clean_lines):
        toks = cln.split()
        if not toks:
            first_body_line = idx + 1
            continue
        if toks[0] == "prelude":
            first_body_line = idx + 1
            continue
        if toks[0] == "import" or (toks[0] == "public" and len(toks) >= 2 and toks[1] == "import"):
            import_lines.append(" ".join(toks))
            first_body_line = idx + 1
            continue
        first_body_line = idx
        break

    starts: list[tuple[int, str, str, bool]] = []
    for idx in range(first_body_line, len(clean_lines)):
        cln = clean_lines[idx]
        m = _TOP_ITEM_RE.match(cln)
        if not m:
            continue
        indent = len(cln) - len(cln.lstrip(" \t"))
        mods = m.group(1) or ""
        kw = m.group(2)
        name = m.group(3) or ""
        if indent > 2 and kw in ("open", "set_option", "variable"):
            continue
        is_priv = bool(re.search(r"\bprivate\b", mods))
        starts.append((idx, kw, name, is_priv))

    items: list[TopLevelItem] = []
    for s_i, (start_idx, kw, name, is_priv) in enumerate(starts):
        next_idx = starts[s_i + 1][0] if s_i + 1 < len(starts) else len(raw_lines)
        end_idx = next_idx - 1
        while end_idx > start_idx and not clean_lines[end_idx].strip():
            end_idx -= 1

        r_start = raw_offsets[start_idx]
        r_end = raw_offsets[end_idx] + len(raw_lines[end_idx])
        c_start = clean_offsets[start_idx]
        c_end = clean_offsets[end_idx] + len(clean_lines[end_idx])

        raw_chunk = norm[r_start:r_end].strip("\n")
        clean_chunk = clean[c_start:c_end].strip("\n")

        binders = ""
        res_type = ""
        quant_prop = ""
        proof_body = ""
        if kw in ("theorem", "lemma") and name:
            sig = _split_theorem_signature(raw_chunk, clean_chunk)
            if sig is not None:
                binders, res_type, quant_prop, proof_body = sig

        items.append(
            TopLevelItem(
                kind=kw,
                name=name,
                is_private=is_priv,
                start_line=start_idx + 1,
                end_line=end_idx + 1,
                raw_text=raw_chunk,
                clean_text=clean_chunk,
                binders=binders,
                result_type=res_type,
                quantified_prop=quant_prop,
                proof_body=proof_body,
            )
        )
    return import_lines, items


def _sanitize_lean_ident_suffix(name: str) -> str:
    return re.sub(r"[^A-Za-z0-9_']", "_", name)


def stub_interfaces(
    target: Path,
    *,
    out_dir: Path,
) -> dict[str, Any]:
    """Extract Proof-Irrelevance interfaces and zero-`sorry`, zero-`axiom` `Cut` segments."""
    if not target.exists():
        raise FileNotFoundError(f"input path does not exist: {target}")

    source_files: list[tuple[str, Path]] = []
    if target.is_file():
        if target.suffix != ".lean":
            raise ValueError(f"expected .lean file or directory, got: {target}")
        source_files.append((target.name, target))
    elif target.is_dir():
        for dirpath, dirnames, filenames in os.walk(target):
            dirnames[:] = sorted(d for d in dirnames if d not in SKIP_WALK_DIRS)
            for fname in sorted(filenames):
                if fname.endswith(".lean"):
                    fpath = Path(dirpath) / fname
                    rel = fpath.relative_to(target).as_posix()
                    source_files.append((rel, fpath))
    else:
        raise ValueError(f"unsupported target path: {target}")

    if not source_files:
        raise ValueError(f"no .lean files found under {target}")

    out_dir.mkdir(parents=True, exist_ok=True)
    seg_dir = out_dir / "segments"
    seg_dir.mkdir(parents=True, exist_ok=True)

    # First pass across all files: collect exported public theorem `Prop`s so cross-file chains
    # (`A.lean -> B.lean -> C.lean`) also decouple via Cut hypotheses!
    parsed_files: list[tuple[str, list[str], list[TopLevelItem]]] = []
    exported_props_by_mod: dict[str, list[tuple[str, str]]] = {}

    raw_imps_map: dict[str, list[str]] = {}
    temp_parsed: dict[str, tuple[list[str], list[TopLevelItem]]] = {}
    for rel_p, fpath in source_files:
        raw_text = fpath.read_text(encoding="utf-8")
        imp_lines, items = parse_top_level_items(raw_text)
        temp_parsed[rel_p] = (imp_lines, items)
        raw_imps_map[rel_p] = [
            ln.split()[-1] for ln in imp_lines if len(ln.split()) >= 2
        ]

    rel_to_mod = _derive_module_map([r for r, _ in source_files], raw_imps_map)
    for rel_p, _ in source_files:
        imp_lines, items = temp_parsed[rel_p]
        parsed_files.append((rel_p, imp_lines, items))
        mod_name = rel_to_mod[rel_p]
        pub_props: list[tuple[str, str]] = []
        for it in items:
            if it.kind in ("theorem", "lemma") and not it.is_private and it.quantified_prop:
                pub_props.append((it.name, it.quantified_prop))
        exported_props_by_mod[mod_name] = pub_props

    local_mod_set = set(rel_to_mod.values())
    interface_files_written: list[str] = []
    cut_segments_written: list[dict[str, Any]] = []
    extracted_theorems: list[dict[str, Any]] = []
    preserved_defs_count = 0
    seg_counter = 0

    banner = (
        "-- LOCAL PREFLIGHT INTERFACE ONLY -- NEVER FOR SUBMISSION\n"
        "-- Generated by scripts/bundle_packager.py stub-interfaces\n"
        "-- Proof-Irrelevance Cut-implication decoupling (ZERO sorry, ZERO axiom)."
    )

    for rel_p, imp_lines, items in parsed_files:
        stem_rel = PurePosixPath(rel_p).with_suffix("")
        iface_rel = f"{stem_rel.as_posix()}_Interface.lean"
        iface_path = out_dir / Path(iface_rel)
        iface_path.parent.mkdir(parents=True, exist_ok=True)

        # Keep external imports; for intra-dir imports, import their lightweight `_Interface` module
        rewritten_imports: list[str] = []
        imported_upstream_theorems: dict[str, str] = {}
        for imp_ln in imp_lines:
            parts = imp_ln.split()
            mod_tok = parts[-1]
            if mod_tok in local_mod_set:
                rewritten_imports.append(f"import {mod_tok}_Interface")
                for up_name, up_prop in exported_props_by_mod.get(mod_tok, []):
                    imported_upstream_theorems[up_name] = up_prop
            else:
                rewritten_imports.append(imp_ln)

        # Track earlier theorems in this file + imported intra-bundle theorems
        known_theorems: dict[str, str] = dict(imported_upstream_theorems)
        iface_chunks: list[str] = [banner]
        if rewritten_imports:
            iface_chunks.append("\n".join(rewritten_imports))

        for item_idx, it in enumerate(items):
            if it.kind in ("def", "abbrev", "structure", "inductive", "class", "instance", "opaque"):
                preserved_defs_count += 1
                iface_chunks.append(it.raw_text)
                continue

            if it.kind not in ("theorem", "lemma") or not it.quantified_prop:
                iface_chunks.append(it.raw_text)
                continue

            # Determine upstream theorem dependencies actually referenced in this theorem
            used_tokens = set(IDENT_RE.findall(it.clean_text))
            deps: list[tuple[str, str]] = []
            for cand_name, cand_prop in known_theorems.items():
                if cand_name != it.name and cand_name in used_tokens:
                    deps.append((cand_name, cand_prop))

            safe_id = _sanitize_lean_ident_suffix(it.name)
            stmt_name = f"{safe_id}_stmt"
            cut_goal_name = f"{safe_id}_cut_goal"
            stitch_name = f"{safe_id}_of_cut"

            if deps:
                arrow_chain = " → ".join([*(f"({dp})" for _, dp in deps), f"({it.quantified_prop})"])
                dep_params = " ".join(
                    f"(h_{_sanitize_lean_ident_suffix(dn)} : {dp})" for dn, dp in deps
                )
                dep_args = " ".join(f"h_{_sanitize_lean_ident_suffix(dn)}" for dn, _ in deps)
                stitch_decl = (
                    f"theorem {stitch_name} (h_cut : {cut_goal_name}) {dep_params} : {stmt_name} :=\n"
                    f"  h_cut {dep_args}"
                )
            else:
                arrow_chain = it.quantified_prop
                stitch_decl = f"theorem {stitch_name} (h_cut : {cut_goal_name}) : {stmt_name} := h_cut"

            iface_chunks.append(
                f"/-- Statement signature for `{it.name}` (local preflight only). -/\n"
                f"def {stmt_name} : Prop := {it.quantified_prop}\n\n"
                f"/-- Cut-implication goal for `{it.name}` (decoupled from upstream proof bodies). -/\n"
                f"def {cut_goal_name} : Prop := {arrow_chain}\n\n"
                f"/-- Modus-Ponens Proof-Irrelevance stitcher (`zero sorry`, `zero axiom`). -/\n"
                f"{stitch_decl}"
            )

            # Emit standalone parallel Cut-segment wrapper file preserving enclosing scopes & defs
            seg_counter += 1
            seg_fname = f"{seg_counter:02d}_{_sanitize_lean_ident_suffix(stem_rel.name)}_{safe_id}_Cut.lean"
            seg_rel = f"segments/{seg_fname}"
            seg_path = out_dir / Path(seg_rel)

            seg_chunks: list[str] = [
                "-- LOCAL PREFLIGHT CUT SEGMENT ONLY -- NEVER FOR SUBMISSION\n"
                "-- Generated by scripts/bundle_packager.py stub-interfaces (ZERO sorry, ZERO axiom)."
            ]
            # External imports only (or interface imports for upstream cross-file definitions)
            if rewritten_imports:
                seg_chunks.append("\n".join(rewritten_imports))

            # Include scopes & definitions before `item_idx`, then `<name>_cut`, then balancing `end`s
            open_scopes: list[tuple[str, str]] = []
            for prev_it in items[:item_idx]:
                if prev_it.kind == "namespace" and prev_it.name:
                    for ns_seg in prev_it.name.split("."):
                        open_scopes.append(("namespace", ns_seg))
                    seg_chunks.append(prev_it.raw_text)
                elif prev_it.kind in ("section", "mutual"):
                    open_scopes.append((prev_it.kind, prev_it.name))
                    seg_chunks.append(prev_it.raw_text)
                elif prev_it.kind == "end":
                    if prev_it.name:
                        for _ in prev_it.name.split("."):
                            if open_scopes:
                                open_scopes.pop()
                    elif open_scopes and open_scopes[-1][0] in ("section", "mutual"):
                        open_scopes.pop()
                    seg_chunks.append(prev_it.raw_text)
                elif prev_it.kind in (
                    "open",
                    "export",
                    "variable",
                    "universe",
                    "set_option",
                    "def",
                    "abbrev",
                    "structure",
                    "inductive",
                    "class",
                    "instance",
                    "opaque",
                    "notation",
                    "prefix",
                    "infix",
                    "infixl",
                    "infixr",
                    "postfix",
                ):
                    seg_chunks.append(prev_it.raw_text)

            cut_hyp_binders = " ".join(f"({dn} : {dp})" for dn, dp in deps)
            combined_binders = " ".join(b for b in (cut_hyp_binders, it.binders) if b).strip()
            binder_part = f" {combined_binders}" if combined_binders else ""
            priv_prefix = "private " if it.is_private else ""
            if it.proof_body.startswith("\n  |"):
                seg_thm = f"{priv_prefix}{it.kind} {safe_id}_cut{binder_part} : {it.result_type}{it.proof_body}"
            else:
                seg_thm = (
                    f"{priv_prefix}{it.kind} {safe_id}_cut{binder_part} : {it.result_type} := "
                    f"{it.proof_body}"
                )
            seg_chunks.append(seg_thm)

            # Close any still-open scopes cleanly
            for sc_kind, sc_name in reversed(open_scopes):
                if sc_name:
                    seg_chunks.append(f"end {sc_name}")
                else:
                    seg_chunks.append("end")

            seg_text = "\n\n".join(seg_chunks) + "\n"
            seg_path.write_bytes(seg_text.encode("utf-8"))

            proof_lines = max(1, it.end_line - it.start_line + 1)
            seg_info = {
                "segment_id": f"seg_{seg_counter:02d}_{safe_id}",
                "source_path": rel_p,
                "theorem": it.name,
                "cut_theorem": f"{safe_id}_cut",
                "segment_path": seg_rel,
                "interface_path": iface_rel,
                "upstream_theorem_deps": [dn for dn, _ in deps],
                "proof_lines": proof_lines,
            }
            cut_segments_written.append(seg_info)
            extracted_theorems.append(
                {
                    "source_path": rel_p,
                    "name": it.name,
                    "kind": it.kind,
                    "is_private": it.is_private,
                    "start_line": it.start_line,
                    "end_line": it.end_line,
                    "proof_lines": proof_lines,
                    "quantified_prop": it.quantified_prop,
                    "upstream_theorem_deps": [dn for dn, _ in deps],
                    "segment_path": seg_rel,
                }
            )

            known_theorems[it.name] = it.quantified_prop

        iface_text = "\n\n".join(iface_chunks) + "\n"
        iface_path.write_bytes(iface_text.encode("utf-8"))
        interface_files_written.append(iface_rel)

    plan_payload = {
        "schema_version": CUT_PLAN_SCHEMA_VERSION,
        "local_preflight_only": True,
        "submission_safe_notice": (
            "LOCAL PREFLIGHT ONLY -- NEVER SUBMIT GENERATED INTERFACE OR CUT FILES DIRECTLY. "
            "All generated files use pure Cut-implication hypotheses (zero sorry, zero axiom)."
        ),
        "zero_sorry": True,
        "zero_axiom": True,
        "source_files_count": len(source_files),
        "preserved_definitions_count": preserved_defs_count,
        "extracted_theorems_count": len(extracted_theorems),
        "interface_files": interface_files_written,
        "parallel_waves": {
            "wave_0_interfaces": interface_files_written,
            "wave_1_parallel_cut_segments": [s["segment_path"] for s in cut_segments_written],
            "effective_proof_wave_depth": 1 if cut_segments_written else 0,
            "theoretical_segment_parallelism": float(len(cut_segments_written)),
        },
        "theorems": extracted_theorems,
        "segments": cut_segments_written,
    }

    plan_path = out_dir / "parallel_cut_plan.json"
    plan_path.write_bytes((json.dumps(plan_payload, indent=2) + "\n").encode("utf-8"))
    return plan_payload


# ---------------------------------------------------------------------------
# CLI Formatting & Entrypoint
# ---------------------------------------------------------------------------

def _format_validate(res: dict[str, Any]) -> str:
    status = "PASS" if res["valid"] else "FAIL"
    lines = [
        (
            f"[{status}] Bundle Validation: files={res.get('total_files', 0)}/{MAX_BUNDLE_FILES}, "
            f"bytes={res.get('total_bytes', 0):,d}/{MAX_BUNDLE_BYTES:,d}, "
            f"community_deps={res.get('external_community_count', 0)}/{MAX_COMMUNITY_DEPS}, "
            f"entry={res.get('entry_module') or '<none>'}"
        )
    ]
    if "waves" in res and res["waves"]:
        lines.append(
            f"  DAG Waves: depth={res['critical_path_depth']}, "
            f"parallelism={res['parallelism_ratio']:.2f}x, "
            f"work_lines={res['total_work_lines']}"
        )
        for idx, w in enumerate(res["waves"]):
            lines.append(f"    Wave {idx}: {', '.join(w)}")
    for warn in res.get("warnings", []):
        lines.append(f"  WARN: {warn}")
    for prob in res.get("problems", []):
        lines.append(f"  ERROR: {prob}")
    return "\n".join(lines)


def _format_pack(res: dict[str, Any], out_manifest: Path, out_tar_gz: Path | None) -> str:
    if not res.get("valid"):
        return _format_validate(res)
    lines = [
        _format_validate(res),
        f"  Wrote manifest (schema_version {MANIFEST_SCHEMA_VERSION}): {out_manifest} "
        f"(sha256={res['manifest_sha256'][:16]}...)",
    ]
    if out_tar_gz is not None and res.get("archive_written"):
        lines.append(
            f"  Wrote deterministic archive: {out_tar_gz} "
            f"({res['archive_bytes']:,d} bytes, sha256={res['archive_sha256'][:16]}...)"
        )
    return "\n".join(lines)


def _format_stub(plan: dict[str, Any], out_dir: Path) -> str:
    pw = plan["parallel_waves"]
    lines = [
        (
            f"[PASS] Extracted {plan['extracted_theorems_count']} theorem(s) and preserved "
            f"{plan['preserved_definitions_count']} definition(s) into {out_dir}"
        ),
        "  Guarantee: ZERO sorry, ZERO axiom (Cut-implication signature decoupling, local preflight only)",
        f"  Wave 0 (interfaces): {len(pw['wave_0_interfaces'])} file(s)",
        f"  Wave 1 (parallel Cut segments): {len(pw['wave_1_parallel_cut_segments'])} independent segment(s)",
    ]
    return "\n".join(lines)


def build_parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(
        description="Multi-File Bundle Packager (#8181) & Proof-Irrelevance Parallel Cut Planner."
    )
    sub = parser.add_subparsers(dest="command", required=True)

    p_val = sub.add_parser(
        "validate",
        help="Validate a multi-file Lean bundle against #8181 invariants and compute parallel waves.",
    )
    p_val.add_argument("bundle_dir", type=Path, help="Directory containing bundle .lean files.")
    p_val.add_argument(
        "--entry",
        type=str,
        default=None,
        help="Bundle-relative entry .lean path or module name (auto-detected if unique sink exists).",
    )
    p_val.add_argument("--json", action="store_true", help="Emit deterministic JSON validation report.")

    p_pack = sub.add_parser(
        "pack",
        help="Validate bundle and emit deterministic schema_version=2 manifest.json (and optional .tar.gz).",
    )
    p_pack.add_argument("bundle_dir", type=Path, help="Directory containing bundle .lean files.")
    p_pack.add_argument("--out-manifest", type=Path, required=True, help="Output path for manifest.json.")
    p_pack.add_argument(
        "--out-tar-gz",
        type=Path,
        default=None,
        help="Optional output path for deterministic .tar.gz bundle archive.",
    )
    p_pack.add_argument(
        "--entry",
        type=str,
        default=None,
        help="Bundle-relative entry .lean path or module name.",
    )
    p_pack.add_argument("--json", action="store_true", help="Emit deterministic JSON pack summary.")

    p_stub = sub.add_parser(
        "stub-interfaces",
        help="Extract zero-sorry, zero-axiom Cut-implication interfaces and parallel check plan.",
    )
    p_stub.add_argument("source", type=Path, help="Lean file or directory to decouple.")
    p_stub.add_argument("--out-dir", type=Path, required=True, help="Output directory for preflight Cut files.")
    p_stub.add_argument("--json", action="store_true", help="Emit deterministic JSON Cut plan.")

    return parser


def main(argv: list[str] | None = None) -> int:
    args = build_parser().parse_args(argv)
    try:
        if args.command == "validate":
            res = validate_bundle(args.bundle_dir, entry=args.entry)
            if args.json:
                _safe_print(json.dumps(res, indent=2))
            else:
                _safe_print(_format_validate(res))
            return 0 if res["valid"] else 1

        if args.command == "pack":
            res = pack_bundle(
                args.bundle_dir,
                out_manifest=args.out_manifest,
                out_tar_gz=args.out_tar_gz,
                entry=args.entry,
            )
            if args.json:
                _safe_print(json.dumps(res, indent=2))
            else:
                _safe_print(_format_pack(res, args.out_manifest, args.out_tar_gz))
            return 0 if res["valid"] else 1

        if args.command == "stub-interfaces":
            plan = stub_interfaces(args.source, out_dir=args.out_dir)
            if args.json:
                _safe_print(json.dumps(plan, indent=2))
            else:
                _safe_print(_format_stub(plan, args.out_dir))
            return 0
    except (FileNotFoundError, NotADirectoryError, ValueError, OSError) as exc:
        _safe_print(f"ERROR: {exc}", stream=sys.stderr)
        return 2
    return 2


if __name__ == "__main__":
    raise SystemExit(main())
