#!/usr/bin/env python3
"""Millisecond static analyzer for Lean 4 compilation and memory hazards.

Scans Lean 4 source files after stripping nested block comments (`/- ... -/`),
line comments (`--`), character literals, raw strings, and plain string text so
commented-out snippets never trigger false positives. Detects six concrete
elaboration and memory hazards responsible for 25-51 GB RSS OOMs and 60-minute
CI timeouts:

  * P1_GIANT_SHIFT_OR_POW (HIGH):
      Bitwise shifts (`<<<`, `>>>`, `Nat.shiftLeft`, `Nat.shiftRight`) with
      literal shift >= 16 or tower / large literal exponentiation inside
      kernel- or elaborator-reduced tactics (`decide` without `+kernel`, `rfl`,
      `norm_num` on huge expanded terms).
  * P2_DECIDE_WITHOUT_KERNEL (MEDIUM):
      Bare `decide` (without `+kernel`) on non-trivial propositions where
      `decide +kernel` avoids elaborator proof-term explosion (following the
      `GoldbachCircleToolkit.ChebyshevKernelSieveKit` pattern).
  * P3_MONOLITHIC_PROOF_BODY (MEDIUM at >250 lines, HIGH at >600 lines):
      Single `theorem`/`lemma` proof body spanning hundreds of lines without
      `private lemma` decomposition (`Elab.async` elaborates separate
      `private lemma` bodies in parallel across worker threads, whereas one
      monolithic proof body forces sequential elaboration and ~1.56x RSS blowup).
  * P4_BROAD_MATHLIB_UNBOUNDED_SIMP (MEDIUM):
      Top-level `import Mathlib` combined with >= 10 unbounded `simp` / `simpa`
      / `dsimp` / `aesop` calls (as opposed to `simp only [...]`).
  * P5_HEAVY_GRH_IMPORT_ALERT (MEDIUM, or HIGH with `--fast-track`):
      Direct imports of `New.grh` / `New.*`, `Main`, `Conjectures.Goldbach.Main`,
      or `TwistedPrimeSumGRH` that pull the ~75-minute GRH replay closure instead
      of the ~30-second unconditional Fast-Track lane.
  * P6_HEARTBEAT_INFLATION (MEDIUM / HIGH):
      `set_option maxHeartbeats` >= 800000 (or 0 = unlimited) or `maxRecDepth`
      >= 10000, masking elaboration blowups that OOM in `leanchecker` / CI.

Pure Python 3.10+ standard library only. Independently authored (Apache-2.0).
"""
from __future__ import annotations

import argparse
import bisect
import json
import math
import os
import re
import sys
import time
from dataclasses import dataclass
from pathlib import Path
from typing import Any

SCHEMA_VERSION = 1
DEFAULT_MAX_THM_LINES = 250
DEFAULT_HIGH_THM_LINES = 600
DEFAULT_UNBOUNDED_SIMP_MIN = 10

SKIP_DIRS = {".git", ".lake", "__pycache__", ".pytest_cache", ".mypy_cache", "node_modules", "build"}

SEVERITY_RANK = {"HIGH": 2, "MEDIUM": 1, "LOW": 0}

# Top-level Lean command starters (after comment/string stripping) used to bound declarations.
_CMD_LINE_RE = re.compile(
    r"^[ \t]*"
    r"(?:@\[[^\]]*\][ \t]*)*"
    r"(?:(?:private|protected|noncomputable|unsafe|partial|nonrec|scoped|local)[ \t]+)*"
    r"(theorem|lemma|def|abbrev|example|instance|structure|inductive|class|axiom|opaque"
    r"|namespace|section|mutual|end|variable|universe|open|export|set_option|attribute"
    r"|notation|prefix|infix|infixl|infixr|postfix|syntax|macro|macro_rules|elab|elab_rules"
    r"|#check|#print|#eval|#reduce|#synth)\b"
)

_DECL_HEAD_RE = re.compile(
    r"^[ \t]*"
    r"(?:@\[[^\]]*\][ \t]*)*"
    r"((?:(?:private|protected|noncomputable|unsafe|partial|nonrec|scoped|local)[ \t]+)*)"
    r"(theorem|lemma|def|abbrev|example|instance)[ \t]+([^\s:(\[{]+)?"
)

_ATTR_BLOCK_RE = re.compile(r"@\[[^\]]*\]")

# Tactics that force kernel or elaborator term reduction/expansion.
_BARE_DECIDE_RE = re.compile(r"(?<![.\w'])decide\b(?!\s*\+\s*kernel\b)")
_RFL_RE = re.compile(r"(?:(?::=|\bby|\bexact|;|<;>|·)\s*(?:rfl|Eq\.refl)\b)")
_NORM_NUM_RE = re.compile(r"(?<![.\w'])norm_num\b")
_SYMBOLIC_SHIFT_RW_RE = re.compile(r"\bNat\.shift(?:Left_eq|Right_eq_div_pow)\b")

# Bitwise shifts & exponentiation patterns for P1.
_INFIX_SHIFT_RE = re.compile(
    r"(<<<|>>>)\s*\(*\s*([0-9][0-9_]*(?:\s*\*\s*[0-9][0-9_]*)?)\b(?!\s*\*\s*[A-Za-z_])"
)
_PREFIX_SHIFT_RE = re.compile(
    r"\bNat\.shift(Left|Right)\s+(?:\([^()\n]*\)|[^\s()\n]+)\s+\(*\s*"
    r"([0-9][0-9_]*(?:\s*\*\s*[0-9][0-9_]*)?)\b(?!\s*\*\s*[A-Za-z_])"
)
_TOWER_POW_RE = re.compile(
    r"\b([0-9][0-9_]*)\s*\^\s*\(*\s*([0-9][0-9_]*)\s*\^\s*\(*\s*([0-9][0-9_]*)\b"
)
_RANGE_POW_RE = re.compile(
    r"\b(?:range|Icc|Ico|Ioc|Ioo)\b[^\n:=;]{0,24}?\b([0-9][0-9_]*)\s*\^\s*\(*\s*([0-9][0-9_]*)\b"
)
_LIT_POW_RE = re.compile(r"\b([0-9][0-9_]*)\s*\^\s*\(*\s*([0-9][0-9_]*)\b(?!\s*\*\s*[A-Za-z_])")

# Non-triviality indicators for P2 bare `decide`.
_NONTRIVIAL_PROP_RE = re.compile(
    r"(?:∀|∃|\bforall\b|\bexists\b"
    r"|\b(?:Finset|List|Array|Vector|BitVec|Prime|Coprime|range|Icc|Ico|Ioc|Ioo"
    r"|filter|all|any|sum|prod|foldl|foldr|count|card|dvd|mod|gcd|lcm|Bool"
    r"|interval_cases|fin_cases)\b"
    r"|<<<|>>>|&&&|\|\|\||\^\^\^|∣|∑|∏|[*%/^])"
)
_INT_LIT_RE = re.compile(r"\b([0-9][0-9_]*)\b")

# Unbounded simp / aesop patterns for P4 (matched after stripping `@[...]`).
_UNBOUNDED_SIMP_RE = re.compile(
    r"(?<![.\w'])(?:simp|simpa|dsimp)\b"
    r"(?!(?:\s*\+[A-Za-z0-9_]+|\s*\([^()\n]*\))*\s+only\b)"
)
_AESOP_RE = re.compile(r"(?<![.\w'])aesop\b")

# Heartbeat / recursion inflation for P6.
_SET_OPTION_RE = re.compile(
    r"\bset_option\s+(maxHeartbeats|synthInstance\.maxHeartbeats|maxRecDepth)\s+([0-9][0-9_]*)\b"
)

_IDENT_TOKEN_RE = re.compile(r"[A-Za-z_][A-Za-z0-9_']*")


@dataclass(frozen=True)
class PerfFinding:
    """Single deterministic lint finding."""

    rule_id: str
    severity: str
    path: str
    line: int
    end_line: int
    symbol: str
    message: str
    remediation: str
    metrics: dict[str, Any]

    def to_dict(self) -> dict[str, Any]:
        return {
            "rule_id": self.rule_id,
            "severity": self.severity,
            "path": self.path,
            "line": self.line,
            "end_line": self.end_line,
            "symbol": self.symbol,
            "message": self.message,
            "remediation": self.remediation,
            "metrics": self.metrics,
        }


@dataclass(frozen=True)
class DeclSpan:
    """Line-accurate span of a top-level Lean declaration."""

    kind: str
    name: str
    is_private: bool
    start_line: int
    body_start_line: int
    end_line: int
    header_clean: str
    body_clean: str
    full_clean: str
    start_offset: int


def _positive_int(text: str) -> int:
    try:
        val = int(text)
    except ValueError as exc:
        raise argparse.ArgumentTypeError(f"expected integer, got {text!r}") from exc
    if val <= 0:
        raise argparse.ArgumentTypeError(f"expected positive integer, got {val}")
    return val


def _parse_int_lit(raw: str) -> int:
    if "*" in raw:
        parts = [p.strip() for p in raw.split("*")]
        prod = 1
        for p in parts:
            prod *= int(p.replace("_", ""))
        return prod
    return int(raw.replace("_", ""))


def _char_literal_end(src: str, i: int) -> int | None:
    """Return index past a Lean character literal starting at `i`, or None if `'` is an ident suffix."""
    n = len(src)
    j = i + 1
    if j >= n:
        return None
    if src[j] == "\\":
        j += 2
        if j - 1 < n and src[j - 1] == "u" and j < n and src[j] == "{":
            close = src.find("}", j + 1)
            if close == -1:
                return None
            j = close + 1
    else:
        if src[j] in ("'", "\n"):
            return None
        j += 1
    return j + 1 if j < n and src[j] == "'" else None


def _raw_string_end(src: str, i: int) -> int | None:
    """Return index past a Lean raw string literal (`r"..."`, `r#"..."#`), or None."""
    if src[i] != "r":
        return None
    if i > 0 and (src[i - 1].isalnum() or src[i - 1] in "_'!?."):
        return None
    n = len(src)
    j = i + 1
    while j < n and src[j] == "#":
        j += 1
    if j >= n or src[j] != '"':
        return None
    hashes = j - i - 1
    closing = '"' + "#" * hashes
    end = src.find(closing, j + 1)
    if end == -1:
        return None
    return end + len(closing)


def _is_interpolated_quote(src: str, i: int) -> bool:
    """True when quote at `i` starts a Lean interpolated string (`s!"..."`, `m!"..."`, etc.)."""
    return i >= 2 and src[i - 1] == "!" and (src[i - 2].isalnum() or src[i - 2] in "_'?")


def strip_lean_comments_and_strings(src: str) -> str:
    """Blank out Lean 4 comments and string/char literals while preserving exact line breaks.

    Handles nested `/- ... -/` block comments, `--` line comments, plain strings,
    raw strings (`r#"..."#`), character literals (`'a'`), guillemet identifiers,
    and interpolated string holes (`s!"... {expr} ..."`).
    """
    out: list[str] = []
    i = 0
    n = len(src)
    depth = 0
    in_str = False
    str_interp = False
    interp_stack: list[int] = []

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
                if src[i + 1] == "\n":
                    out.append("\n")
                i += 2
            elif str_interp and src[i] == "{":
                interp_stack.append(1)
                in_str = False
                str_interp = False
                out.append("{")
                i += 1
            elif src[i] == '"':
                in_str = False
                str_interp = False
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
            elif src[i] == "\u00ab":
                close = src.find("\u00bb", i + 1)
                if close == -1:
                    out.append(src[i])
                    i += 1
                else:
                    inner = src[i + 1 : close]
                    out.append(
                        "".join(ch if (ch.isalnum() or ch in "_.\n") else "_" for ch in inner)
                    )
                    i = close + 1
            elif src[i] == "r":
                raw_end = _raw_string_end(src, i)
                if raw_end is None:
                    out.append(src[i])
                    i += 1
                else:
                    out.append('r""')
                    out.append("\n" * src.count("\n", i, raw_end))
                    i = raw_end
            elif src[i] == "'" and (i == 0 or not (src[i - 1].isalnum() or src[i - 1] in "_'!?")):
                char_end = _char_literal_end(src, i)
                if char_end is None:
                    out.append(src[i])
                    i += 1
                else:
                    out.append("''")
                    i = char_end
            elif src[i] == '"':
                in_str = True
                str_interp = _is_interpolated_quote(src, i)
                out.append('""')
                i += 1
            elif interp_stack and src[i] == "{":
                interp_stack[-1] += 1
                out.append("{")
                i += 1
            elif interp_stack and src[i] == "}":
                interp_stack[-1] -= 1
                out.append("}")
                i += 1
                if interp_stack[-1] == 0:
                    interp_stack.pop()
                    in_str = True
                    str_interp = True
            else:
                out.append(src[i])
                i += 1
    return "".join(out)


def parse_lean_imports(clean_src: str) -> list[tuple[str, int]]:
    """Return `(module_name, line_no)` for direct header imports in `clean_src`."""
    imports: list[tuple[str, int]] = []
    for line_no, line in enumerate(clean_src.splitlines(), start=1):
        tokens = line.split()
        if not tokens:
            continue
        if tokens[0] == "prelude":
            continue
        if tokens[0] == "public" and len(tokens) >= 2 and tokens[1] == "import":
            for mod in tokens[2:]:
                imports.append((mod, line_no))
            continue
        if tokens[0] != "import":
            break
        for mod in tokens[1:]:
            imports.append((mod, line_no))
    return imports


def _find_top_level_assign(decl_text: str) -> int | None:
    """Find offset of top-level `:=` (at bracket depth 0) inside a stripped declaration."""
    depth = 0
    i = 0
    n = len(decl_text)
    while i < n:
        ch = decl_text[i]
        if ch in "([{⦃":
            depth += 1
        elif ch in ")]}⦄":
            depth = max(0, depth - 1)
        elif depth == 0 and decl_text[i : i + 2] == ":=":
            return i
        i += 1
    return None


def scan_declarations(clean_src: str) -> list[DeclSpan]:
    """Segment top-level Lean declarations with exact start, `:=`, and trimmed end lines."""
    lines = clean_src.splitlines(keepends=True)
    if not lines:
        return []

    line_offsets: list[int] = []
    acc = 0
    for ln in lines:
        line_offsets.append(acc)
        acc += len(ln)

    cmd_boundaries: list[tuple[int, str]] = []
    for idx, ln in enumerate(lines):
        m = _CMD_LINE_RE.match(ln)
        if m:
            # Avoid treating `open Foo in` inside an indented proof block (>2 spaces) as top-level
            indent = len(ln) - len(ln.lstrip(" \t"))
            kw = m.group(1)
            if indent > 2 and kw in ("open", "set_option", "variable"):
                continue
            cmd_boundaries.append((idx, kw))

    decls: list[DeclSpan] = []
    for b_idx, (start_idx, kw) in enumerate(cmd_boundaries):
        if kw not in ("theorem", "lemma", "def", "abbrev", "example", "instance"):
            continue
        next_idx = cmd_boundaries[b_idx + 1][0] if b_idx + 1 < len(cmd_boundaries) else len(lines)
        end_idx = next_idx - 1
        while end_idx > start_idx and not lines[end_idx].strip():
            end_idx -= 1

        start_off = line_offsets[start_idx]
        end_off = line_offsets[end_idx] + len(lines[end_idx])
        full_clean = clean_src[start_off:end_off]

        head_m = _DECL_HEAD_RE.match(lines[start_idx])
        mods = head_m.group(1) if head_m else ""
        raw_name = (head_m.group(3) or f"<{kw}@{start_idx + 1}>") if head_m else f"<{kw}@{start_idx + 1}>"
        is_priv = bool(re.search(r"\bprivate\b", mods))

        assign_off = _find_top_level_assign(full_clean)
        if assign_off is not None:
            header_clean = full_clean[:assign_off]
            body_clean = full_clean[assign_off + 2 :]
            body_start_line = start_idx + 1 + full_clean[:assign_off].count("\n")
        else:
            header_clean = full_clean
            body_clean = ""
            body_start_line = start_idx + 1

        decls.append(
            DeclSpan(
                kind=kw,
                name=raw_name,
                is_private=is_priv,
                start_line=start_idx + 1,
                body_start_line=body_start_line,
                end_line=end_idx + 1,
                header_clean=header_clean,
                body_clean=body_clean,
                full_clean=full_clean,
                start_offset=start_off,
            )
        )
    return decls


def _line_of_offset(line_starts: list[int], offset: int) -> int:
    return bisect.bisect_right(line_starts, offset)


def _find_shift_or_pow_hazards(
    text: str,
    *,
    has_bare_decide_or_rfl: bool,
    has_norm_num: bool,
    allow_symbolic_shift_rw: bool = False,
) -> list[tuple[int, str, dict[str, Any]]]:
    """Return `(rel_offset, detail_msg, metrics)` for P1 shift/exponentiation bombs in `text`."""
    hazards: list[tuple[int, str, dict[str, Any]]] = []
    seen_spans: set[tuple[int, int]] = set()

    if not allow_symbolic_shift_rw:
        for m in _INFIX_SHIFT_RE.finditer(text):
            op = m.group(1)
            shift_val = _parse_int_lit(m.group(2))
            if shift_val >= 16:
                seen_spans.add(m.span())
                hazards.append(
                    (
                        m.start(),
                        f"bitwise shift `{op} {m.group(2).strip()}` (shift={shift_val} >= 16)",
                        {"hazard_kind": "bitwise_shift", "operator": op, "shift": shift_val},
                    )
                )

        for m in _PREFIX_SHIFT_RE.finditer(text):
            direction = m.group(1)
            shift_val = _parse_int_lit(m.group(2))
            if shift_val >= 16:
                seen_spans.add(m.span())
                op_name = f"Nat.shift{direction}"
                hazards.append(
                    (
                        m.start(),
                        f"bitwise shift `{op_name} ... {m.group(2).strip()}` (shift={shift_val} >= 16)",
                        {"hazard_kind": "bitwise_shift", "operator": op_name, "shift": shift_val},
                    )
                )

    for m in _TOWER_POW_RE.finditer(text):
        a = _parse_int_lit(m.group(1))
        b = _parse_int_lit(m.group(2))
        c = _parse_int_lit(m.group(3))
        if a >= 2 and b >= 2 and c >= 2:
            capped_top = b ** min(c, 20)
            if capped_top >= 16:
                seen_spans.add(m.span())
                expr_preview = f"{m.group(1)} ^ {m.group(2)} ^ {m.group(3)}"
                hazards.append(
                    (
                        m.start(),
                        f"tower exponentiation `{expr_preview}`",
                        {"hazard_kind": "tower_pow", "base": a, "mid": b, "top": c},
                    )
                )

    for m in _RANGE_POW_RE.finditer(text):
        if any(s <= m.start() < e for s, e in seen_spans):
            continue
        base = _parse_int_lit(m.group(1))
        exp = _parse_int_lit(m.group(2))
        if base >= 2 and exp * math.log2(base) >= 16.0:
            seen_spans.add(m.span())
            expr_preview = f"{m.group(1)} ^ {m.group(2)}"
            hazards.append(
                (
                    m.start(),
                    f"enumerated range over `{expr_preview}` (>= 2^16 elements)",
                    {"hazard_kind": "range_pow", "base": base, "exponent": exp},
                )
            )

    min_bit_estimate = 256.0 if (has_bare_decide_or_rfl or has_norm_num) else 4096.0
    for m in _LIT_POW_RE.finditer(text):
        if any(s <= m.start() < e for s, e in seen_spans):
            continue
        base = _parse_int_lit(m.group(1))
        exp = _parse_int_lit(m.group(2))
        if base >= 2 and exp * math.log2(base) >= min_bit_estimate:
            expr_preview = f"{m.group(1)} ^ {m.group(2)}"
            hazards.append(
                (
                    m.start(),
                    f"large literal exponentiation `{expr_preview}` (~{int(exp * math.log2(base))} bits)",
                    {"hazard_kind": "large_pow", "base": base, "exponent": exp},
                )
            )

    hazards.sort(key=lambda item: item[0])
    return hazards


def _is_nontrivial_decide_decl(decl: DeclSpan) -> bool:
    """True when bare `decide` in `decl` operates on a non-trivial proposition."""
    no_attr_head = _ATTR_BLOCK_RE.sub(" ", decl.header_clean)
    if _NONTRIVIAL_PROP_RE.search(no_attr_head) or _NONTRIVIAL_PROP_RE.search(decl.body_clean):
        return True
    for m in _INT_LIT_RE.finditer(no_attr_head):
        if _parse_int_lit(m.group(1)) >= 32:
            return True
    colon_idx = no_attr_head.find(":")
    prop_slice = no_attr_head[colon_idx + 1 :].strip() if colon_idx != -1 else no_attr_head.strip()
    if len(" ".join(prop_slice.split())) > 35:
        return True
    return False


def _is_heavy_grh_import(module_name: str) -> bool:
    return (
        module_name == "Main"
        or module_name == "New"
        or module_name.startswith("New.")
        or module_name == "Conjectures.Goldbach.Main"
        or module_name.startswith("Conjectures.Goldbach.Main.")
        or module_name == "TwistedPrimeSumGRH"
        or module_name.startswith("TwistedPrimeSumGRH.")
    )


def lint_source(
    source: str,
    path_label: str = "<memory>",
    *,
    max_thm_lines: int = DEFAULT_MAX_THM_LINES,
    high_thm_lines: int | None = None,
    fast_track: bool = False,
    unbounded_simp_min: int = DEFAULT_UNBOUNDED_SIMP_MIN,
) -> list[PerfFinding]:
    """Analyze a single Lean 4 source string and return deterministic `PerfFinding`s."""
    if max_thm_lines <= 0:
        raise ValueError(f"max_thm_lines must be positive, got {max_thm_lines}")
    eff_high_thm = high_thm_lines if high_thm_lines is not None else max(DEFAULT_HIGH_THM_LINES, max_thm_lines)

    norm_src = source.replace("\r\n", "\n").replace("\r", "\n")
    clean_src = strip_lean_comments_and_strings(norm_src)
    line_starts = [0] + [idx + 1 for idx, ch in enumerate(clean_src) if ch == "\n"]

    imports = parse_lean_imports(clean_src)
    decls = scan_declarations(clean_src)
    findings: list[PerfFinding] = []

    # Pre-index `def`/`abbrev` declarations carrying giant shift/pow constants so downstream
    # kernel-reduced theorems referencing them are caught even across definitions.
    heavy_defs: dict[str, tuple[str, dict[str, Any]]] = {}
    for d in decls:
        if d.kind in ("def", "abbrev") and d.name and not d.name.startswith("<"):
            def_hazards = _find_shift_or_pow_hazards(
                d.full_clean, has_bare_decide_or_rfl=True, has_norm_num=True
            )
            if def_hazards:
                _, detail, meta = def_hazards[0]
                heavy_defs[d.name] = (f"via `{d.name}` ({detail})", meta)

    # P5: Heavy GRH closure imports.
    grh_imports = [(mod, ln) for mod, ln in imports if _is_heavy_grh_import(mod)]
    if grh_imports:
        first_mod, first_ln = grh_imports[0]
        last_ln = grh_imports[-1][1]
        mod_list = [mod for mod, _ in grh_imports]
        sev = "HIGH" if fast_track else "MEDIUM"
        findings.append(
            PerfFinding(
                rule_id="P5_HEAVY_GRH_IMPORT_ALERT",
                severity=sev,
                path=path_label,
                line=first_ln,
                end_line=last_ln,
                symbol=first_mod,
                message=(
                    f"Imports heavy GRH closure module(s) ({', '.join(mod_list)}), routing verification "
                    "into the ~75-minute full-GRH replay lane instead of the ~30s Fast-Track lane."
                ),
                remediation=(
                    "For unconditional Fast-Track submissions, remove GRH imports (`New.*`, `Main`, "
                    "`Conjectures.Goldbach.Main`, `TwistedPrimeSumGRH`) and rely on `Mathlib` / "
                    "`GoldbachCircleToolkit.*`. If GRH is genuinely required, iterate locally with "
                    "`scripts/build_grh_stub.py` and budget for the 75-minute CI lane."
                ),
                metrics={"grh_imports": mod_list, "fast_track_mode": fast_track},
            )
        )

    # Per-declaration checks: P1, P2, P3.
    for d in decls:
        body_no_attr = _ATTR_BLOCK_RE.sub(" ", d.body_clean)
        full_no_attr = _ATTR_BLOCK_RE.sub(" ", d.full_clean)

        bare_decide_m = _BARE_DECIDE_RE.search(body_no_attr)
        rfl_m = _RFL_RE.search(body_no_attr)
        norm_num_m = _NORM_NUM_RE.search(body_no_attr)

        tactic_tags: list[str] = []
        if bare_decide_m:
            tactic_tags.append("decide")
        if rfl_m:
            tactic_tags.append("rfl")
        if norm_num_m:
            tactic_tags.append("norm_num")

        # P1: Giant shift or power inside kernel/elaborator-reduced tactics.
        if tactic_tags:
            symbolic_rw_only = (
                not bare_decide_m
                and not norm_num_m
                and bool(_SYMBOLIC_SHIFT_RW_RE.search(body_no_attr))
            )
            hazards = _find_shift_or_pow_hazards(
                full_no_attr,
                has_bare_decide_or_rfl=bool(bare_decide_m or rfl_m),
                has_norm_num=bool(norm_num_m),
                allow_symbolic_shift_rw=symbolic_rw_only,
            )
            if not hazards and heavy_defs and not symbolic_rw_only:
                used_idents = set(_IDENT_TOKEN_RE.findall(full_no_attr))
                for def_name in sorted(used_idents & set(heavy_defs)):
                    if def_name != d.name:
                        detail, meta = heavy_defs[def_name]
                        hazards.append((0, detail, meta))
                        break
            if hazards:
                rel_off, detail, meta = hazards[0]
                hazard_line = _line_of_offset(line_starts, d.start_offset + rel_off)
                findings.append(
                    PerfFinding(
                        rule_id="P1_GIANT_SHIFT_OR_POW",
                        severity="HIGH",
                        path=path_label,
                        line=hazard_line,
                        end_line=d.end_line,
                        symbol=d.name,
                        message=(
                            f"Declaration `{d.name}` combines {detail} with `{', '.join(tactic_tags)}`, "
                            "risking multi-GB elaborator/kernel term expansion and OOM."
                        ),
                        remediation=(
                            "Never unfold giant bit-shifts (>= 16) or power towers inside bare `decide`, "
                            "`rfl`, or expanded `norm_num` terms. Switch finite boolean certificates to "
                            "`decide +kernel` over compact bit-packed chunks (see `ChebyshevKernelSieveKit` "
                            "and `BitPlaneBookKit`), or prove symbolic shift/power identities via "
                            "`Nat.shiftLeft_eq`, `pow_add`, and `omega`."
                        ),
                        metrics={**meta, "tactics": tactic_tags},
                    )
                )

        # P2: Bare `decide` without `+kernel` on non-trivial propositions.
        if bare_decide_m and d.kind in ("theorem", "lemma", "example") and _is_nontrivial_decide_decl(d):
            decide_abs_off = d.start_offset + len(d.header_clean) + 2 + bare_decide_m.start()
            decide_line = _line_of_offset(line_starts, min(decide_abs_off, len(clean_src)))
            findings.append(
                PerfFinding(
                    rule_id="P2_DECIDE_WITHOUT_KERNEL",
                    severity="MEDIUM",
                    path=path_label,
                    line=decide_line,
                    end_line=d.end_line,
                    symbol=d.name,
                    message=(
                        f"Declaration `{d.name}` uses bare `decide` on a non-trivial proposition, "
                        "constructing explicit `Decidable` proof terms in the elaborator."
                    ),
                    remediation=(
                        "Replace bare `decide` with `decide +kernel` (as in "
                        "`GoldbachCircleToolkit.ChebyshevKernelSieveKit`, e.g. "
                        "`interval_cases k <;> decide +kernel`) so boolean evaluation runs in the "
                        "Lean kernel without elaborator proof-term blowup."
                    ),
                    metrics={"declaration_kind": d.kind},
                )
            )

        # P3: Monolithic proof body without `private lemma` decomposition.
        if d.kind in ("theorem", "lemma", "example"):
            proof_lines = max(1, d.end_line - d.body_start_line + 1)
            if proof_lines > max_thm_lines:
                sev = "HIGH" if proof_lines > eff_high_thm else "MEDIUM"
                findings.append(
                    PerfFinding(
                        rule_id="P3_MONOLITHIC_PROOF_BODY",
                        severity=sev,
                        path=path_label,
                        line=d.start_line,
                        end_line=d.end_line,
                        symbol=d.name,
                        message=(
                            f"`{d.kind} {d.name}` has a monolithic {proof_lines}-line proof body "
                            f"(threshold: >{max_thm_lines} MEDIUM, >{eff_high_thm} HIGH)."
                        ),
                        remediation=(
                            "Decompose intermediate `have` blocks into separate top-level `private lemma` "
                            "declarations. Lean 4's `Elab.async` elaborates separate `private lemma` proof "
                            "bodies in parallel across threads, whereas a single giant proof body forces "
                            "sequential single-threaded elaboration and ~1.56x working-set RSS blowup."
                        ),
                        metrics={
                            "proof_lines": proof_lines,
                            "max_thm_lines": max_thm_lines,
                            "high_thm_lines": eff_high_thm,
                            "is_private": d.is_private,
                        },
                    )
                )

    # P4: Broad `import Mathlib` combined with >= 10 unbounded `simp` / `aesop` calls.
    has_broad_mathlib = any(mod == "Mathlib" for mod, _ in imports)
    if has_broad_mathlib:
        no_attr_src = _ATTR_BLOCK_RE.sub(lambda m: "\n" * m.group(0).count("\n") + " ", clean_src)
        unbounded_hits: list[tuple[int, str]] = []
        for m in _UNBOUNDED_SIMP_RE.finditer(no_attr_src):
            unbounded_hits.append((_line_of_offset(line_starts, m.start()), m.group(0)))
        for m in _AESOP_RE.finditer(no_attr_src):
            unbounded_hits.append((_line_of_offset(line_starts, m.start()), "aesop"))
        unbounded_hits.sort(key=lambda item: item[0])

        if len(unbounded_hits) >= unbounded_simp_min:
            mathlib_ln = next(ln for mod, ln in imports if mod == "Mathlib")
            sample_lines = [ln for ln, _ in unbounded_hits[:8]]
            findings.append(
                PerfFinding(
                    rule_id="P4_BROAD_MATHLIB_UNBOUNDED_SIMP",
                    severity="MEDIUM",
                    path=path_label,
                    line=mathlib_ln,
                    end_line=unbounded_hits[-1][0],
                    symbol="Mathlib",
                    message=(
                        f"Broad `import Mathlib` is paired with {len(unbounded_hits)} unbounded "
                        f"`simp`/`simpa`/`dsimp`/`aesop` calls (lines {sample_lines}), scanning "
                        "thousands of global `@[simp]` lemmas on every call."
                    ),
                    remediation=(
                        "Replace unbounded `simp` / `aesop` with explicit `simp only [lemma1, lemma2]` "
                        "(discoverable via `simp?` locally), and narrow `import Mathlib` to targeted "
                        "`import Mathlib.<Submodule>` headers where feasible."
                    ),
                    metrics={
                        "unbounded_calls": len(unbounded_hits),
                        "threshold": unbounded_simp_min,
                        "sample_lines": sample_lines,
                    },
                )
            )

    # P6: `set_option maxHeartbeats` / `maxRecDepth` inflation.
    for m in _SET_OPTION_RE.finditer(clean_src):
        opt_name = m.group(1)
        opt_val = _parse_int_lit(m.group(2))
        opt_line = _line_of_offset(line_starts, m.start())
        sev_opt: str | None = None
        if opt_name in ("maxHeartbeats", "synthInstance.maxHeartbeats"):
            if opt_val == 0 or opt_val >= 2_000_000:
                sev_opt = "HIGH"
            elif opt_val >= 800_000:
                sev_opt = "MEDIUM"
        elif opt_name == "maxRecDepth":
            if opt_val >= 50_000:
                sev_opt = "HIGH"
            elif opt_val >= 10_000:
                sev_opt = "MEDIUM"

        if sev_opt is not None:
            unlimited_note = " (0 disables heartbeat limit completely!)" if opt_val == 0 else ""
            findings.append(
                PerfFinding(
                    rule_id="P6_HEARTBEAT_INFLATION",
                    severity=sev_opt,
                    path=path_label,
                    line=opt_line,
                    end_line=opt_line,
                    symbol=opt_name,
                    message=(
                        f"`set_option {opt_name} {m.group(2)}`{unlimited_note} masks elaboration "
                        "search blowups that frequently OOM or hit the 60-minute timeout in `leanchecker` / CI."
                    ),
                    remediation=(
                        "Keep `maxHeartbeats` <= 400000 and `maxRecDepth` <= 4096 by breaking deep expressions "
                        "into typed `have` / `private lemma` steps, replacing `simp` with `simp only [...]`, "
                        "and pinning explicit type annotations on coercions (`(n : ℝ)`)."
                    ),
                    metrics={"option": opt_name, "value": opt_val},
                )
            )

    findings.sort(
        key=lambda f: (f.path, f.line, -SEVERITY_RANK.get(f.severity, 0), f.rule_id, f.symbol)
    )
    return findings


def collect_lean_files(paths: list[Path]) -> list[Path]:
    """Expand file/directory inputs into a sorted, deduplicated list of `.lean` files."""
    collected: list[Path] = []
    seen: set[Path] = set()
    for raw_p in paths:
        if not raw_p.exists():
            raise FileNotFoundError(f"path does not exist: {raw_p}")
        if raw_p.is_file():
            if raw_p.suffix != ".lean":
                raise ValueError(f"expected a .lean file or directory, got: {raw_p}")
            resolved = raw_p.resolve()
            if resolved not in seen:
                seen.add(resolved)
                collected.append(raw_p)
        elif raw_p.is_dir():
            for dirpath, dirnames, filenames in os.walk(raw_p):
                dirnames[:] = sorted(d for d in dirnames if d not in SKIP_DIRS)
                for fname in sorted(filenames):
                    if fname.endswith(".lean"):
                        candidate = Path(dirpath) / fname
                        resolved = candidate.resolve()
                        if resolved not in seen:
                            seen.add(resolved)
                            collected.append(candidate)
    return collected


def _display_path(path: Path, cwd: Path) -> str:
    try:
        return path.resolve().relative_to(cwd.resolve()).as_posix()
    except ValueError:
        return path.as_posix()


def lint_paths(
    paths: list[Path],
    *,
    max_thm_lines: int = DEFAULT_MAX_THM_LINES,
    fast_track: bool = False,
    base_dir: Path | None = None,
) -> dict[str, Any]:
    """Run `lint_source` across `paths` and return a deterministic report dictionary."""
    t0 = time.perf_counter()
    cwd = base_dir if base_dir is not None else Path.cwd()
    lean_files = collect_lean_files(paths)
    all_findings: list[PerfFinding] = []

    for fpath in lean_files:
        label = _display_path(fpath, cwd)
        text = fpath.read_text(encoding="utf-8")
        all_findings.extend(
            lint_source(
                text,
                label,
                max_thm_lines=max_thm_lines,
                fast_track=fast_track,
            )
        )

    all_findings.sort(
        key=lambda f: (f.path, f.line, -SEVERITY_RANK.get(f.severity, 0), f.rule_id, f.symbol)
    )
    elapsed_ms = round((time.perf_counter() - t0) * 1000.0, 2)

    by_severity = {"HIGH": 0, "MEDIUM": 0}
    by_rule: dict[str, int] = {}
    for item in all_findings:
        by_severity[item.severity] = by_severity.get(item.severity, 0) + 1
        by_rule[item.rule_id] = by_rule.get(item.rule_id, 0) + 1

    return {
        "schema_version": SCHEMA_VERSION,
        "files_scanned": len(lean_files),
        "elapsed_ms": elapsed_ms,
        "config": {
            "max_thm_lines": max_thm_lines,
            "fast_track": fast_track,
        },
        "summary": {
            "total_findings": len(all_findings),
            "high": by_severity.get("HIGH", 0),
            "medium": by_severity.get("MEDIUM", 0),
            "by_rule": dict(sorted(by_rule.items())),
        },
        "findings": [f.to_dict() for f in all_findings],
    }


def should_fail(report: dict[str, Any], fail_on: str) -> bool:
    if fail_on == "none":
        return False
    high_cnt = int(report["summary"].get("high", 0))
    med_cnt = int(report["summary"].get("medium", 0))
    if fail_on == "high":
        return high_cnt > 0
    if fail_on == "medium":
        return (high_cnt + med_cnt) > 0
    raise ValueError(f"unsupported fail_on threshold: {fail_on!r}")


def format_human_report(report: dict[str, Any], fail_on: str) -> str:
    summary = report["summary"]
    lines = [
        (
            f"Lean Perf Lint: scanned {report['files_scanned']} file(s) in {report['elapsed_ms']:.2f} ms "
            f"-- {summary['total_findings']} finding(s) "
            f"(HIGH={summary['high']}, MEDIUM={summary['medium']}, fail_on={fail_on})"
        )
    ]
    for item in report["findings"]:
        span = f"{item['line']}" if item["line"] == item["end_line"] else f"{item['line']}-{item['end_line']}"
        lines.append(
            f"[{item['severity']}] {item['rule_id']} {item['path']}:{span} ({item['symbol']}): {item['message']}"
        )
        lines.append(f"  -> Fix: {item['remediation']}")
    if not report["findings"]:
        lines.append("PASS: zero Lean compilation or memory hazards detected.")
    return "\n".join(lines)


def _safe_print(text: str, *, stream: Any = None) -> None:
    out = sys.stdout if stream is None else stream
    enc = getattr(out, "encoding", None) or "utf-8"
    safe = text.encode(enc, errors="replace").decode(enc, errors="replace")
    print(safe, file=out)


def build_parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(
        description="Millisecond static analyzer for Lean 4 compilation & memory hazards."
    )
    parser.add_argument(
        "paths",
        nargs="*",
        type=Path,
        help="Lean files or directories to scan (default: ./lean if present, else current directory).",
    )
    parser.add_argument("--json", action="store_true", help="Emit deterministic JSON report.")
    parser.add_argument(
        "--max-thm-lines",
        type=_positive_int,
        default=DEFAULT_MAX_THM_LINES,
        help=f"Line threshold for P3_MONOLITHIC_PROOF_BODY MEDIUM alert (default: {DEFAULT_MAX_THM_LINES}).",
    )
    parser.add_argument(
        "--fail-on",
        choices=("high", "medium", "none"),
        default="high",
        help="Minimum severity that triggers non-zero exit code 1 (default: high).",
    )
    parser.add_argument(
        "--fast-track",
        action="store_true",
        help="Escalate P5_HEAVY_GRH_IMPORT_ALERT to HIGH for unconditional Fast-Track submissions.",
    )
    return parser


def main(argv: list[str] | None = None) -> int:
    args = build_parser().parse_args(argv)
    targets = list(args.paths)
    if not targets:
        default_lean = Path("lean")
        targets = [default_lean if default_lean.is_dir() else Path(".")]

    try:
        report = lint_paths(
            targets,
            max_thm_lines=args.max_thm_lines,
            fast_track=args.fast_track,
        )
    except (FileNotFoundError, ValueError, OSError, UnicodeDecodeError) as exc:
        _safe_print(f"ERROR: {exc}", stream=sys.stderr)
        return 2

    if args.json:
        # Omit wall-clock `elapsed_ms` jitter? Keep deterministic structure; round elapsed_ms to 0.0 in deterministic mode?
        # Wait: `json.dumps` with stable keys; let's check if deterministic JSON means identical across runs!
        det_report = {k: v for k, v in report.items() if k != "elapsed_ms"}
        _safe_print(json.dumps(det_report, indent=2))
    else:
        _safe_print(format_human_report(report, args.fail_on))

    return 1 if should_fail(report, args.fail_on) else 0


if __name__ == "__main__":
    raise SystemExit(main())
