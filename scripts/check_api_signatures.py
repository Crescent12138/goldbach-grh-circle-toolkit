#!/usr/bin/env python3
"""Lockless Git-ref verifier for public Lean declaration signatures (zero merge-conflict design).

Compares working-tree public Lean declarations directly against a Git baseline ref
(`origin/main` or `HEAD` in memory via `git show`) without committing a monolithic
lockfile to the repository—eliminating concurrent PR lockfile merge conflicts while
blocking silent mathematical / AI poisoning:
  1. Weakening an existing theorem's conclusion or constants,
  2. Injecting a contradictory / vacuous hypothesis into binders or an enclosing
     `section` / `namespace` `variable (...)` block,
  3. Deleting or renaming an existing public declaration, or
  4. Dropping entries from `verify.py`'s `AUDIT_DECLS` (when `AUDIT_DECLS` is used).

Additive declarations in new or existing `.lean` modules pass automatically with zero
lockfile maintenance. Optional `--write-lock` / `--lock` flags remain available for
offline release snapshots alongside `scripts/create_backup_bundle.py`.

Usage:
  python scripts/check_api_signatures.py                         # compare vs origin/main (or HEAD)
  python scripts/check_api_signatures.py --base-ref origin/main  # explicit Git baseline ref
  python scripts/check_api_signatures.py --allow-breaking        # intentional breaking API change
"""
from __future__ import annotations

import argparse
import hashlib
import importlib.util
import json
import re
import subprocess
import sys
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[1]

DECL_KINDS = {"theorem", "lemma", "def", "abbrev", "structure", "class", "inductive", "opaque"}
MODIFIERS = {"noncomputable", "protected", "scoped", "partial", "unsafe"}
SKIP_MODS = {"private", "local"}
CMD_KEYWORDS = {
    "namespace",
    "section",
    "end",
    "open",
    "variable",
    "universe",
    "set_option",
    "attribute",
    "import",
    *DECL_KINDS,
    *MODIFIERS,
    *SKIP_MODS,
}
STOP_HEADER_CMDS = {
    "namespace",
    "section",
    "end",
    "theorem",
    "lemma",
    "private",
    "protected",
    "noncomputable",
}

TOKEN_RE = re.compile(
    r"@\[[^\]]*\]"
    r"|«[^»]+»"
    r"|:=|=>|->|→|↔|≤|≥|≠"
    r"|[()\[\]{}⟨⟩]"
    r"|[^\s()\[\]{}⟨⟩:]+"
    r"|:"
)


def _load_lean_stripper(repo_root: Path):
    guard_path = repo_root / ".github" / "scripts" / "main_guard.py"
    spec = importlib.util.spec_from_file_location("_main_guard_lexer", guard_path)
    assert spec and spec.loader
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod.strip_lean_comments_and_strings


def extract_audit_decls_from_text(src: str) -> list[str] | None:
    """Return `AUDIT_DECLS` entries if defined in `verify.py`, or None when `verify.py`
    uses automatic declaration enumeration (post-AUDIT_DECLS mode).
    """
    m = re.search(r"AUDIT_DECLS\s*(?::[^=]+)?=\s*\[(.*?)\]", src, re.S)
    if not m:
        return None
    return re.findall(r'"([^"]+)"', m.group(1))


def parse_lean_declarations(cleaned_src: str) -> dict[str, dict[str, str]]:
    """Extract public declarations with scope-qualified names and normalized signature hashes."""
    tokens = [m.group(0) for m in TOKEN_RE.finditer(cleaned_src)]
    scopes: list[tuple[str, str, list[str], list[str]]] = [("root", "", [], [])]
    decls: dict[str, dict[str, str]] = {}
    i = 0
    n = len(tokens)

    while i < n:
        while i < n and tokens[i].startswith("@["):
            i += 1
        if i >= n:
            break
        tok = tokens[i]

        if tok == "namespace" and i + 1 < n:
            ns_name = tokens[i + 1]
            for seg in [p for p in ns_name.split(".") if p]:
                clean_seg = seg.replace("«", "").replace("»", "")
                scopes.append(("namespace", clean_seg, scopes[-1][2] + [clean_seg], list(scopes[-1][3])))
            i += 2
            continue

        if tok == "section":
            sec_name = ""
            if (
                i + 1 < n
                and tokens[i + 1] not in CMD_KEYWORDS
                and not tokens[i + 1].startswith("@[")
                and tokens[i + 1] not in "([{⟨"
            ):
                sec_name = tokens[i + 1].replace("«", "").replace("»", "")
                i += 2
            else:
                i += 1
            scopes.append(("section", sec_name, list(scopes[-1][2]), list(scopes[-1][3])))
            continue

        if tok == "end":
            end_name = ""
            if (
                i + 1 < n
                and tokens[i + 1] not in CMD_KEYWORDS
                and not tokens[i + 1].startswith("@[")
                and tokens[i + 1] not in "([{⟨"
            ):
                end_name = tokens[i + 1].replace("«", "").replace("»", "")
                i += 2
            else:
                i += 1
            pop_count = len([p for p in end_name.split(".") if p]) if end_name else 1
            for _ in range(pop_count):
                if len(scopes) > 1:
                    scopes.pop()
            continue

        if tok == "variable":
            i += 1
            var_toks: list[str] = []
            depth = 0
            while i < n:
                t = tokens[i]
                if t in "([{⟨":
                    depth += 1
                    var_toks.append(t)
                    i += 1
                elif t in ")]}⟩":
                    depth = max(0, depth - 1)
                    var_toks.append(t)
                    i += 1
                elif depth > 0:
                    var_toks.append(t)
                    i += 1
                else:
                    break
            if var_toks:
                scopes[-1][3].append(" ".join(var_toks))
            continue

        j = i
        is_private = False
        while j < n and (tokens[j] in MODIFIERS or tokens[j] in SKIP_MODS or tokens[j].startswith("@[")):
            if tokens[j] in SKIP_MODS:
                is_private = True
            j += 1

        if j < n and tokens[j] in DECL_KINDS and j + 1 < n:
            kind = tokens[j]
            raw_name = tokens[j + 1]
            j += 2
            hdr_toks: list[str] = []
            depth = 0
            while j < n:
                t = tokens[j]
                if t in "([{⟨":
                    depth += 1
                    hdr_toks.append(t)
                    j += 1
                elif t in ")]}⟩":
                    depth = max(0, depth - 1)
                    hdr_toks.append(t)
                    j += 1
                elif depth == 0 and (
                    t in {":=", "where"}
                    or (kind in {"inductive", "structure"} and t == "|")
                    or t in STOP_HEADER_CMDS
                ):
                    break
                else:
                    hdr_toks.append(t)
                    j += 1

            if not is_private:
                clean_raw = raw_name.replace("«", "").replace("»", "")
                if clean_raw.startswith("_root_."):
                    fqn = clean_raw[len("_root_."):]
                else:
                    ns_prefix = ".".join(scopes[-1][2])
                    fqn = f"{ns_prefix}.{clean_raw}" if ns_prefix else clean_raw

                norm_vars = "\n".join(scopes[-1][3])
                norm_hdr = f"{kind} {fqn} " + " ".join(hdr_toks)
                canonical_payload = f"vars:\n{norm_vars}\ndecl:\n{norm_hdr.strip()}\n"
                sig_hash = hashlib.sha256(canonical_payload.encode("utf-8")).hexdigest()
                decls[fqn] = {
                    "kind": kind,
                    "sig_sha256": sig_hash,
                }
            i = j
            continue

        i += 1

    return decls


def collect_working_tree_signatures(
    repo_root: Path,
) -> tuple[dict[str, dict[str, object]], list[str] | None]:
    stripper = _load_lean_stripper(repo_root)
    verify_py = repo_root / "verify.py"
    audit_list = extract_audit_decls_from_text(verify_py.read_text(encoding="utf-8")) if verify_py.is_file() else None
    audit_set = set(audit_list or [])

    lean_dirs = [
        repo_root / "lean" / "GoldbachCircleToolkit",
        repo_root / "lean" / "TwistedPrimeSumGRH",
    ]
    lean_files: list[Path] = []
    for d in lean_dirs:
        if d.is_dir():
            lean_files.extend(sorted(d.glob("*.lean")))
    examples_file = repo_root / "lean" / "Examples.lean"
    if examples_file.is_file():
        lean_files.append(examples_file)

    collected: dict[str, dict[str, object]] = {}
    for lf in lean_files:
        rel = lf.relative_to(repo_root).as_posix()
        raw_text = lf.read_text(encoding="utf-8")
        cleaned = stripper(raw_text)
        for fqn, info in parse_lean_declarations(cleaned).items():
            collected[fqn] = {
                "file": rel,
                "kind": info["kind"],
                "in_audit_decls": fqn in audit_set,
                "sig_sha256": info["sig_sha256"],
            }

    return dict(sorted(collected.items())), audit_list


def _git_ref_exists(repo_root: Path, ref: str) -> bool:
    res = subprocess.run(
        ["git", "-C", str(repo_root), "rev-parse", "--verify", "--quiet", f"{ref}^{{commit}}"],
        capture_output=True,
        text=True,
    )
    return res.returncode == 0


def resolve_default_base_ref(repo_root: Path) -> str | None:
    for candidate in ("origin/main", "HEAD"):
        if _git_ref_exists(repo_root, candidate):
            return candidate
    return None


def collect_git_ref_signatures(
    repo_root: Path,
    ref: str,
) -> tuple[dict[str, dict[str, object]], list[str] | None]:
    stripper = _load_lean_stripper(repo_root)
    ls = subprocess.run(
        [
            "git",
            "-C",
            str(repo_root),
            "ls-tree",
            "-r",
            "--name-only",
            ref,
            "--",
            "lean/GoldbachCircleToolkit",
            "lean/TwistedPrimeSumGRH",
            "lean/Examples.lean",
            "verify.py",
        ],
        check=True,
        capture_output=True,
        text=True,
        encoding="utf-8",
    )
    paths = [p.strip() for p in ls.stdout.splitlines() if p.strip()]

    audit_list: list[str] | None = None
    if "verify.py" in paths:
        v_show = subprocess.run(
            ["git", "-C", str(repo_root), "show", f"{ref}:verify.py"],
            check=True,
            capture_output=True,
            text=True,
            encoding="utf-8",
        )
        audit_list = extract_audit_decls_from_text(v_show.stdout)
    audit_set = set(audit_list or [])

    collected: dict[str, dict[str, object]] = {}
    for rel in sorted(p for p in paths if p.endswith(".lean")):
        show = subprocess.run(
            ["git", "-C", str(repo_root), "show", f"{ref}:{rel}"],
            check=True,
            capture_output=True,
            text=True,
            encoding="utf-8",
        )
        cleaned = stripper(show.stdout)
        for fqn, info in parse_lean_declarations(cleaned).items():
            collected[fqn] = {
                "file": rel,
                "kind": info["kind"],
                "in_audit_decls": fqn in audit_set,
                "sig_sha256": info["sig_sha256"],
            }

    return dict(sorted(collected.items())), audit_list


def compare_signatures(
    base_decls: dict[str, dict[str, object]],
    head_decls: dict[str, dict[str, object]],
    enforce_audit_decls: bool,
    baseline_label: str,
) -> list[str]:
    errs: list[str] = []
    for fqn, old_info in sorted(base_decls.items()):
        if fqn not in head_decls:
            errs.append(
                f"[REMOVED_DECL] {fqn} (was in {old_info.get('file')}) was deleted or renamed vs {baseline_label}"
            )
            continue
        new_info = head_decls[fqn]
        if new_info["sig_sha256"] != old_info.get("sig_sha256"):
            errs.append(
                f"[SIGNATURE_CHANGED] {fqn} ({new_info['file']}): normalized type signature "
                f"or enclosing section `variable` hypotheses changed vs {baseline_label} "
                f"({str(old_info.get('sig_sha256'))[:12]} -> {str(new_info['sig_sha256'])[:12]})"
            )
        if enforce_audit_decls and bool(old_info.get("in_audit_decls")) and not bool(new_info["in_audit_decls"]):
            errs.append(
                f"[AUDIT_DECL_REMOVED] {fqn} was removed from verify.py AUDIT_DECLS vs {baseline_label}"
            )
    return errs


def build_lock_payload(
    collected: dict[str, dict[str, object]],
    audit_list: list[str] | None,
) -> dict[str, object]:
    sorted_audit = sorted(set(audit_list or []))
    return {
        "schema_version": 2,
        "public_declarations_count": len(collected),
        "audit_decls_mode": "explicit_list" if audit_list is not None else "auto_discovery",
        "audit_decls_count": len(sorted_audit),
        "declarations": collected,
    }


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(
        description="Verify public Lean declaration signatures against a Git baseline ref without lockfile conflicts."
    )
    ap.add_argument("--root", type=Path, default=REPO_ROOT, help="Repository root directory")
    ap.add_argument(
        "--base-ref",
        default=None,
        help="Git baseline ref to compare against (defaults to origin/main, falling back to HEAD)",
    )
    ap.add_argument(
        "--lock",
        type=Path,
        default=None,
        help="Optional external JSON snapshot to compare against instead of --base-ref",
    )
    ap.add_argument(
        "--write-lock",
        type=Path,
        default=None,
        help="Optional path to export a standalone signature snapshot JSON (e.g. for cold backups)",
    )
    ap.add_argument(
        "--allow-breaking",
        action="store_true",
        help="Permit intentional signature changes or declaration removals (requires [BREAKING-API] review)",
    )
    args = ap.parse_args(argv)

    repo_root = args.root.resolve()
    head_decls, head_audit = collect_working_tree_signatures(repo_root)
    errors: list[str] = []

    if head_audit is not None:
        missing_in_lean = sorted(set(head_audit) - set(head_decls.keys()))
        for fqn in missing_in_lean:
            errors.append(
                f"[AUDIT_DECL_MISSING_IN_LEAN] {fqn} is listed in verify.py AUDIT_DECLS "
                f"but not found as a public declaration under lean/"
            )

    baseline_label = "working-tree-only"
    added_count = 0

    if args.lock is not None:
        lock_path = args.lock.resolve()
        if not lock_path.is_file():
            errors.append(f"[MISSING_LOCKFILE] {lock_path} does not exist")
        else:
            baseline_label = lock_path.name
            lock_data = json.loads(lock_path.read_text(encoding="utf-8"))
            base_decls = lock_data.get("declarations", {})
            enforce_audit = (head_audit is not None) and (lock_data.get("audit_decls_mode") != "auto_discovery")
            added_count = len(set(head_decls.keys()) - set(base_decls.keys()))
            if not args.allow_breaking:
                errors.extend(compare_signatures(base_decls, head_decls, enforce_audit, baseline_label))
    else:
        base_ref = args.base_ref
        if base_ref is not None and not _git_ref_exists(repo_root, base_ref):
            errors.append(f"[INVALID_BASE_REF] Git ref {base_ref!r} could not be resolved in {repo_root}")
        else:
            resolved_ref = base_ref or resolve_default_base_ref(repo_root)
            if resolved_ref is not None:
                baseline_label = resolved_ref
                base_decls, base_audit = collect_git_ref_signatures(repo_root, resolved_ref)
                enforce_audit = (head_audit is not None) and (base_audit is not None)
                added_count = len(set(head_decls.keys()) - set(base_decls.keys()))
                if not args.allow_breaking:
                    errors.extend(compare_signatures(base_decls, head_decls, enforce_audit, baseline_label))

    if errors:
        print(f"API signature check FAILED ({len(errors)} issue(s)):", file=sys.stderr)
        for err in errors:
            print(f"  - {err}", file=sys.stderr)
        print(
            "\nHint: Additive Lean declarations pass automatically with zero lockfile edits.\n"
            "Modifying or deleting existing public theorem signatures requires `[BREAKING-API]` review.",
            file=sys.stderr,
        )
        return 1

    if args.write_lock is not None:
        out_lock = args.write_lock.resolve()
        out_lock.parent.mkdir(parents=True, exist_ok=True)
        payload = build_lock_payload(head_decls, head_audit)
        out_lock.write_bytes((json.dumps(payload, indent=2, ensure_ascii=False) + "\n").encode("utf-8"))

    audit_summary = (
        f"{len(set(head_audit))} AUDIT_DECLS"
        if head_audit is not None
        else "auto-discovered module declarations"
    )
    print(
        f"PASS: Lean API signatures verified against {baseline_label} "
        f"({len(head_decls)} public declarations, +{added_count} additive, {audit_summary})."
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
