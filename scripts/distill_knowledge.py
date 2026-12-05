#!/usr/bin/env python3
"""Automated Secondary Knowledge Distillation, L0-L3 Taxonomy & Upstream Lemma Miner.

Implements three deterministic, zero-LLM capabilities for `goldbach-proofs-resources`:

1. **Hierarchical L0-L3 × 6-Domain Toolkit Taxonomy & Value Router (`distill`)**:
   Classifies every verified Lean module (`lean/GoldbachCircleToolkit/*.lean` and
   `lean/TwistedPrimeSumGRH/*.lean`) into:
     - `L0_HYGIENE_GUARD`: Soundness, junk-value & formal guard primitives
     - `L1_GENERAL_MATHLIB`: 100% Goldbach-agnostic general Lean 4 mathematics
       (reusable across arbitrary Lean 4 spectral, optimization, combinatorics,
       and real-analysis repositories)
     - `L2_NUMBER_THEORY_CIRCLE_SIEVE`: Multiplicative number theory, Farey/circle
       method, sieve weights, Buchstab & parity barriers
     - `L3_CONDITIONAL_GRH_FRONTIER`: Conditional GRH explicit bounds & major-arc bridges
   Computes a composite `0-100` Value Score in `docs/knowledge_distillation_index.json`
   while emitting a count-free SSOT Markdown navigation guide (`docs/TOOLKIT_TAXONOMY_AND_DISTILLATION.md`).

2. **Secondary Distillation & Signal-to-Noise Grading on Research Attempts (`distill`)**:
   Audits `docs/attempts/*.md` and `research_handoff/reports/*.md` alongside their
   companion `.lean` / `.py` artifacts, scoring each record (`0-100`) into `GOLD`,
   `SILVER`, `BRONZE`, or `NEEDS_FORMAL_ANCHOR` (low signal-to-noise; rewrite or
   supplement with `sorry`-free reductions / quantitative bounds recommended).

3. **Offline Upstream Re-Proved Pure-Mathlib Lemma Miner (`mine-upstream`)**:
   Scans merged non-cut modules under `Conjectures/**/*.lean` by default (excluding
   `Conjectures/Cuts/*` unless `--include-cuts` is explicitly passed for local maintainer
   triage), extracts declaration types cleanly across both `:= by ...` and term-mode
   `:= term` proofs while preserving type-internal `let ... := ...` bindings, clusters
   by alpha-canonicalized AST type signature, and emits spoiler-free candidate summaries
   recording the exact upstream commit SHA and CLI parameters.

Independently authored for `goldbach-proofs-resources/goldbach-grh-circle-toolkit` (Apache-2.0).
"""
from __future__ import annotations

import argparse
import json
import re
import sys
import time
from collections import Counter
from pathlib import Path
from typing import Any

SCRIPT_DIR = Path(__file__).resolve().parent
REPO_ROOT = SCRIPT_DIR.parent
for _p in (str(REPO_ROOT), str(SCRIPT_DIR)):
    if _p not in sys.path:
        sys.path.insert(0, _p)

import audit_statements as A  # noqa: E402
import ci_pr_gate as G  # noqa: E402
import lemma_index as L  # noqa: E402
import snapshot_rankings as SR  # noqa: E402


def _configure_utf8_stdio() -> None:
    for stream in (sys.stdout, sys.stderr):
        reconfigure = getattr(stream, "reconfigure", None)
        if callable(reconfigure):
            try:
                reconfigure(encoding="utf-8", errors="replace")
            except (OSError, ValueError):
                pass

# ---------------------------------------------------------------------------
# 0. Term-Mode & `let`-Safe Declaration Statement Extractor
# ---------------------------------------------------------------------------

_DISTILL_SCOPE_RE = re.compile(
    r"(?m)^[ \t]*(?:noncomputable[ \t]+|private[ \t]+|public[ \t]+)?(namespace|section|mutual|end)\b(?:[ \t]+([^\s-]+))?"
)
_DISTILL_DECL_RE = re.compile(
    r"(?m)^[ \t]*((?:@\[[^\]]*\]\s*|(?:private|protected|noncomputable|unsafe|nonrec|partial|scoped|local)\b\s*)*)"
    r"\b(theorem|lemma|def|abbrev|structure|inductive|class|opaque|instance)[ \t]+([^\s:(\[{]+)"
)
_ATTR_STRIP_RE = re.compile(r"@\[[^\]]*\]")
_PRIVATE_WORD_RE = re.compile(r"\bprivate\b")
_LET_WORD_RE = re.compile(r"\b(?:let|have)\b")
_IN_WORD_RE = re.compile(r"\bin\b")
_WHERE_LINE_RE = re.compile(r"^[ \t]*where\b")


def _skip_lean_literal(segment: str, pos: int) -> int:
    """If `segment[pos]` starts a Lean double-quoted string literal or character literal,
    return the index immediately after the closing quote; otherwise return `pos`.
    """
    n = len(segment)
    ch = segment[pos]
    if ch == '"':
        if pos > 0 and segment[pos - 1] == "'" and pos + 1 < n and segment[pos + 1] == "'":
            return pos
        j = pos + 1
        while j < n:
            if segment[j] == "\\":
                j += 2
            elif segment[j] == '"':
                return j + 1
            else:
                j += 1
        return n
    if ch == "'" and (pos == 0 or not (segment[pos - 1].isalnum() or segment[pos - 1] in "_'₀₁₂₃₄₅₆₇₈₉")):
        if pos + 3 < n and segment[pos + 1] == "\\" and segment[pos + 3] == "'":
            return pos + 4
        if pos + 2 < n and segment[pos + 1] not in ("'", "\n") and segment[pos + 2] == "'":
            return pos + 3
    return pos


def extract_decl_statement(segment: str) -> str | None:
    """Extract the binder + return-type signature from `segment` (the text starting
    immediately after the theorem/lemma identifier and bounded before the next top-level
    declaration or scope command).

    Handles tactic proofs (`:= by ...`), term proofs (`:= mul_self_nonneg a`), type-internal
    `let x := v; ...` / `let x := v in ...` bindings, and string/character literals containing
    `:=` or unmatched brackets (`"x := y"`, `"("`, `'('`).
    """
    n = len(segment)
    depth = 0
    type_colon = -1
    i = 0
    while i < n:
        lit_end = _skip_lean_literal(segment, i)
        if lit_end > i:
            i = lit_end
            continue
        ch = segment[i]
        if ch in "([{⦃⟨":
            depth += 1
        elif ch in ")]}⦄⟩":
            depth = max(0, depth - 1)
        elif depth == 0 and ch == ":" and not segment.startswith(":=", i):
            type_colon = i
            break
        elif depth == 0 and segment.startswith(":=", i):
            # Theorem without explicit `: type` annotation
            return None
        i += 1

    if type_colon < 0:
        return None

    # Scan from `type_colon + 1` to find the proof-introducing depth-0 `:=` (or `where`),
    # skipping string/character literals and the `:=` of any depth-0 `let` / `have` binding.
    depth = 0
    in_let_binding = False
    let_saw_assign = False
    k = type_colon + 1
    while k < n:
        lit_end = _skip_lean_literal(segment, k)
        if lit_end > k:
            k = lit_end
            continue
        ch = segment[k]
        if ch in "([{⦃⟨":
            depth += 1
            k += 1
            continue
        if ch in ")]}⦄⟩":
            depth = max(0, depth - 1)
            k += 1
            continue

        if depth == 0:
            if ch == "\n":
                if in_let_binding and let_saw_assign:
                    in_let_binding = False
                    let_saw_assign = False
                if _WHERE_LINE_RE.match(segment[k + 1:]):
                    return " ".join(segment[:k].split())
                k += 1
                continue

            if not in_let_binding:
                m_let = _LET_WORD_RE.match(segment, k)
                if m_let and (k == 0 or not (segment[k - 1].isalnum() or segment[k - 1] in "_'")):
                    in_let_binding = True
                    let_saw_assign = False
                    k = m_let.end()
                    continue
                if segment.startswith(":=", k):
                    return " ".join(segment[:k].split())
            else:
                if not let_saw_assign and segment.startswith(":=", k):
                    let_saw_assign = True
                    k += 2
                    continue
                if let_saw_assign:
                    if ch == ";":
                        in_let_binding = False
                        let_saw_assign = False
                        k += 1
                        continue
                    m_in = _IN_WORD_RE.match(segment, k)
                    if m_in and not (segment[k - 1].isalnum() or segment[k - 1] in "_'"):
                        in_let_binding = False
                        let_saw_assign = False
                        k = m_in.end()
                        continue
        k += 1

    return " ".join(segment.split()) or None


def scan_module_clean_statements(mod_name: str, raw_src: str) -> tuple[list[dict[str, Any]], set[str]]:
    """Scope-accurate, term-proof-safe replacement for `L.scan_module` used by distillation
    and upstream lemma mining.
    """
    clean = L.blank_comments(raw_src)
    events: list[tuple[Any, ...]] = [
        (m.start(), m.end(), "scope", m.group(1), m.group(2) or "")
        for m in _DISTILL_SCOPE_RE.finditer(clean)
    ]
    events += [
        (m.start(), m.end(), "decl", m)
        for m in _DISTILL_DECL_RE.finditer(clean)
    ]
    events.sort(key=lambda e: e[0])

    stack: list[tuple[str, str]] = []
    decls: list[dict[str, Any]] = []
    local_defs: set[str] = set()
    line_starts = [0] + [idx + 1 for idx, ch in enumerate(clean) if ch == "\n"]

    def line_of(pos: int) -> int:
        lo, hi = 0, len(line_starts) - 1
        while lo < hi:
            mid = (lo + hi + 1) // 2
            if line_starts[mid] <= pos:
                lo = mid
            else:
                hi = mid - 1
        return lo + 1

    for idx, ev in enumerate(events):
        if ev[2] == "scope":
            kw, arg = ev[3], ev[4]
            if kw == "namespace" and arg:
                for seg in arg.split("."):
                    stack.append(("ns", seg))
            elif kw == "section":
                if arg:
                    for seg in arg.split("."):
                        stack.append(("sec", seg))
                else:
                    stack.append(("sec", ""))
            elif kw == "mutual":
                stack.append(("mutual", ""))
            elif kw == "end":
                if not arg:
                    if stack and stack[-1][0] in ("sec", "mutual") and stack[-1][1] == "":
                        stack.pop()
                else:
                    for seg in reversed(arg.split(".")):
                        if stack and stack[-1][1] == seg:
                            stack.pop()
            continue

        m = ev[3]
        mods, kind, name = m.group(1), m.group(2), m.group(3)
        short = name.split(".")[-1]
        if kind not in ("theorem", "lemma"):
            if kind != "instance":
                local_defs.add(short)
            continue

        bound = events[idx + 1][0] if idx + 1 < len(events) else len(clean)
        stmt = extract_decl_statement(clean[m.end():bound])
        if not stmt:
            continue

        mods_no_attrs = _ATTR_STRIP_RE.sub(" ", mods)
        is_priv = bool(_PRIVATE_WORD_RE.search(mods_no_attrs))
        if name.startswith("_root_."):
            full = name[len("_root_."):]
        else:
            full = ".".join([a for k, a in stack if k == "ns"] + [name])

        decls.append(
            {
                "name": full,
                "private": is_priv,
                "line": line_of(m.start()),
                "statement": stmt,
            }
        )
    return decls, local_defs


# ---------------------------------------------------------------------------
# 1. L0-L3 Layer & 6-Domain Deterministic Taxonomy Rules
# ---------------------------------------------------------------------------

LAYER_L0 = "L0_HYGIENE_GUARD"
LAYER_L1 = "L1_GENERAL_MATHLIB"
LAYER_L2 = "L2_NUMBER_THEORY_CIRCLE_SIEVE"
LAYER_L3 = "L3_CONDITIONAL_GRH_FRONTIER"

LAYER_LABELS_ZH = {
    LAYER_L0: "L0 · 形式化卫生与退化值守卫层",
    LAYER_L1: "L1 · 全 Lean 社区通用纯 Mathlib 数学层（零哥猜耦合）",
    LAYER_L2: "L2 · 解析数论、圆法与筛法核心工具层",
    LAYER_L3: "L3 · GRH 条件显式界与前沿规约层",
}

DOMAINS_ZH = {
    "spectral_convex_combinatorics": "算子谱论、凸对偶与极值组合",
    "real_harmonic_summation": "实分析、分部求和与振荡积分",
    "fourier_circle_farey": "傅里叶采样、Farey 剖分与圆法",
    "sieve_buchstab_parity": "筛法二次型、Buchstab 与奇偶障碍",
    "exponential_sums_dispersion": "指数和、散度方法与同余方差",
    "primes_dirichlet_grh": "素数分布、Dirichlet 特征矩与 GRH",
    "hygiene_certificates_infra": "退化值防御与形式化算术证书",
}

EXPLICIT_TAXONOMY: dict[str, tuple[str, str, str]] = {
    "JunkValueKit": (
        LAYER_L0,
        "hygiene_certificates_infra",
        "需要防御非可积积分=0、发散级数=0、自然数截断减法等 Mathlib 退化值陷阱时优先参考",
    ),
    "FiniteBlockAnchorKit": (
        LAYER_L2,
        "hygiene_certificates_infra",
        "需要对有限区间大素数锚点构造确定性 Lucas 原根素性证书时调用",
    ),
    "PositiveSpectralExcessKit": (
        LAYER_L1,
        "spectral_convex_combinatorics",
        "自伴算子摄动、Rayleigh 商下界与正谱余量估计的通用内积空间引理",
    ),
    "WeightedCovarianceKit": (
        LAYER_L1,
        "spectral_convex_combinatorics",
        "未知平移下加权协方差二阶能量下界与对偶极值不等式（通用内积空间）",
    ),
    "LinearProgramPackingDualityKit": (
        LAYER_L1,
        "spectral_convex_combinatorics",
        "有限维线性规划弱对偶、严格分离无环流判据、单位方体投影宽度与最大流最小割",
    ),
    "IncidenceCollinearityKit": (
        LAYER_L1,
        "spectral_convex_combinatorics",
        "无三点共线点集界、Kővári–Sós–Turán 二部图极值界与 Sidon 集加性能量界",
    ),
    "FiniteCoverageKit": (
        LAYER_L1,
        "spectral_convex_combinatorics",
        "利用一阶矩与二阶矩（Paley–Zygmund / Cauchy–Schwarz）控制有限集覆盖基数下界",
    ),
    "GreedyHittingSet": (
        LAYER_L1,
        "spectral_convex_combinatorics",
        "有限超图贪心命中集（Hitting Set）对数近似上界与迭代消去引理",
    ),
    "CenteredBilinearReflectionKit": (
        LAYER_L1,
        "spectral_convex_combinatorics",
        "中心化双线性型反射对称分解与正交消去恒等式",
    ),
    "FiniteCosetSpectralKit": (
        LAYER_L1,
        "spectral_convex_combinatorics",
        "有限阿贝尔群陪集投影、卷积范数与有限傅里叶谱分解不等式",
    ),
    "PolynomialEnergyKit": (
        LAYER_L1,
        "spectral_convex_combinatorics",
        "多项式值集加性能量、碰撞计数与高阶矩 Cauchy–Schwarz 归约",
    ),
    "MixedRadixRepresentationKit": (
        LAYER_L1,
        "spectral_convex_combinatorics",
        "混合基数（Mixed-Radix）双射编码、数位分解与有限积空间枚举恒等式",
    ),
    "PartialSummationKit": (
        LAYER_L1,
        "real_harmonic_summation",
        "离散窗口 Abel 分部求和恒等式与单调权函数差商控制（通用实/复序列）",
    ),
    "AnalyticTricksKit": (
        LAYER_L1,
        "real_harmonic_summation",
        "常用解析放缩技巧：对数/幂次凹凸界、指示函数平滑主控与二进拆分不等式",
    ),
    "OscillatoryIntegralSmoothingKit": (
        LAYER_L1,
        "real_harmonic_summation",
        "光滑截断窗函数下振荡积分的分部积分降阶与边界项消去",
    ),
    "WindowCorrectionKit": (
        LAYER_L1,
        "real_harmonic_summation",
        "有限求和滑动窗口边界修正项与加权均值稳定性估计",
    ),
    "FejerSamplingKit": (
        LAYER_L1,
        "fourier_circle_farey",
        "Fejér 核非负性、三角多项式等距采样恒等式与带限信号 L¹/L² 控制",
    ),
}

NUMBER_THEORY_TOKENS = {
    "Nat.Prime", "vonMangoldt", "moebius", "liouville", "totient",
    "DirichletCharacter", "ZMod", "farey", "LFunction", "riemannZeta",
}


def classify_lean_module(mod_id: str, rel_path: str, raw_src: str, catalog_summary: str) -> dict[str, Any]:
    """Deterministically assign `(layer, domain, general_lean_reusable, guidance)`."""
    if rel_path.startswith("lean/TwistedPrimeSumGRH/"):
        return {
            "layer": LAYER_L3,
            "domain": "primes_dirichlet_grh",
            "general_lean_reusable": False,
            "guidance": catalog_summary or "依赖上游 GRH 显式零点假设的扭曲素数和与主弧积分规约模块",
        }

    if mod_id in EXPLICIT_TAXONOMY:
        layer, domain, guidance = EXPLICIT_TAXONOMY[mod_id]
        return {
            "layer": layer,
            "domain": domain,
            "general_lean_reusable": (layer == LAYER_L1),
            "guidance": guidance,
        }

    clean = A.strip_comments(raw_src)
    has_nt = any(tok in clean for tok in NUMBER_THEORY_TOKENS)
    lower_id = mod_id.lower()

    if any(k in lower_id for k in ("sieve", "buchstab", "parity", "ramare", "trim", "depth")):
        domain = "sieve_buchstab_parity"
    elif any(k in lower_id for k in ("farey", "circle", "fejer", "plancherel", "mellin")):
        domain = "fourier_circle_farey"
    elif any(k in lower_id for k in ("kloosterman", "weil", "weyl", "gauss", "quadratic", "variance", "residue", "moment", "vinogradov", "padic", "packet")):
        domain = "exponential_sums_dispersion"
    elif any(k in lower_id for k in ("chebyshev", "mertens", "linnik", "dirichlet", "divisor", "prime", "rankin")):
        domain = "primes_dirichlet_grh"
    elif any(k in lower_id for k in ("spectral", "covar", "packing", "incidence", "hitting", "coverage")):
        domain = "spectral_convex_combinatorics"
    else:
        domain = "real_harmonic_summation"

    layer = LAYER_L2 if has_nt else LAYER_L1
    guidance = catalog_summary or (
        "通用纯 Mathlib 形式化引理模块（可直接跨项目导入）"
        if layer == LAYER_L1
        else "解析数论 / 圆法 / 筛法可复用纯 Mathlib 组件"
    )
    return {
        "layer": layer,
        "domain": domain,
        "general_lean_reusable": (layer == LAYER_L1),
        "guidance": guidance,
    }


# ---------------------------------------------------------------------------
# 2. Secondary Distillation of `docs/attempts/` & `research_handoff/reports/`
# ---------------------------------------------------------------------------

GRADE_LOW_SIGNAL = "NEEDS_FORMAL_ANCHOR"

TASK_ID_RE = re.compile(r"\bL-goldbach-[a-z0-9-]+\b")
CUT_HEX_RE = re.compile(r"\b(?:Cut|Task|Refute)[0-9a-f]{8,24}\b")
QUANT_DEFICIT_RE = re.compile(
    r"(?:赤字|余量|缺口|倒挂|壁垒|下界|上界|deficit|margin|barrier|threshold)"
    r"[^\n]{0,80}?[-+−]?\d+\.\d+"
    r"|\b\d+\s*/\s*\d+\b[^\n]{0,40}?(?:<|>|≤|≥|≈|≠)",
    re.I,
)
KIT_REF_RE = re.compile(r"\b[A-Z][A-Za-z0-9]+Kit\b|\bGreedyHittingSet\b|\bTwistedPrimeSumGRH\b")
MD_REL_LINK_RE = re.compile(r"!?\[[^\]]*\]\(\s*([^)\s]+?)(?:\s+(?:\"[^\"]*\"|'[^']*'))?\s*\)")


def _extract_shard_table_fields(shard_text: str) -> tuple[str, str]:
    """Extract `(topic_cell, status_cell)` from a `docs/attempts/index.d/*.md` table card."""
    for raw_ln in shard_text.splitlines():
        ln = raw_ln.strip()
        if not ln.startswith("|") or not ln.endswith("|"):
            continue
        cells = [c.strip() for c in ln.strip("|").split("|")]
        if len(cells) < 3:
            continue
        if all(set(c) <= {":", "-", " "} for c in cells if c):
            continue
        if cells[0] in ("日期", "Date", "date"):
            continue
        return cells[1], cells[2]
    return "", ""


def discover_attempt_documents(root: Path) -> list[tuple[Path, Path | None]]:
    """Discover all attempt writeups under `docs/attempts/` paired with optional `index.d/*.md` shards.

    Supports:
    - Legacy & sharded top-level writeups `docs/attempts/YYYY-MM-DD-<slug>.md`
      paired with `docs/attempts/index.d/YYYY-MM-DD-<slug>.md` (zero double-counting);
    - Subdirectory writeups `docs/attempts/<slug>/README.md` when no top-level `<slug>.md` exists;
    - Shard-only cards `docs/attempts/index.d/<slug>.md` that have no separate `.md` body.
    """
    root = root.resolve()
    attempts_dir = root / "docs" / "attempts"
    if not attempts_dir.is_dir():
        return []

    index_dir = attempts_dir / "index.d"
    shard_for_doc: dict[Path, Path] = {}
    extra_docs: list[Path] = []

    if index_dir.is_dir():
        for shard_md in sorted(index_dir.glob("*.md")):
            if not shard_md.is_file() or shard_md.name.upper() == "README.MD":
                continue
            shard_text = shard_md.read_text(encoding="utf-8", errors="replace")
            linked_md: Path | None = None
            for m in MD_REL_LINK_RE.finditer(shard_text):
                target = m.group(1).split("#", 1)[0].strip()
                if not target or target.lower().startswith(("http://", "https://", "mailto:")) or target.startswith("/"):
                    continue
                cand = (shard_md.parent / target).resolve()
                try:
                    cand_rel = cand.relative_to(attempts_dir.resolve())
                except ValueError:
                    continue
                if (
                    cand.is_file()
                    and cand.suffix.lower() == ".md"
                    and cand_rel.parts[0] != "index.d"
                    and cand != (attempts_dir / "README.md").resolve()
                ):
                    linked_md = cand
                    break

            same_stem_md = (attempts_dir / f"{shard_md.stem}.md").resolve()
            subdir_readme = (attempts_dir / shard_md.stem / "README.md").resolve()
            if linked_md is not None:
                primary = linked_md
            elif same_stem_md.is_file():
                primary = same_stem_md
            elif subdir_readme.is_file():
                primary = subdir_readme
            else:
                primary = shard_md.resolve()

            shard_for_doc[primary] = shard_md.resolve()
            extra_docs.append(primary)

    candidates: list[Path] = []
    for md in sorted(attempts_dir.glob("*.md")):
        if md.is_file() and md.name.upper() != "README.MD":
            candidates.append(md.resolve())

    for sub_readme in sorted(attempts_dir.glob("*/README.md")):
        if not sub_readme.is_file() or sub_readme.parent.name == "index.d":
            continue
        top_md = (attempts_dir / f"{sub_readme.parent.name}.md").resolve()
        if not top_md.is_file():
            candidates.append(sub_readme.resolve())

    candidates.extend(extra_docs)

    seen: set[Path] = set()
    ordered: list[tuple[Path, Path | None]] = []
    for doc in sorted(candidates, key=lambda p: p.relative_to(root).as_posix()):
        if doc in seen:
            continue
        seen.add(doc)
        ordered.append((doc, shard_for_doc.get(doc)))
    return ordered


def resolve_repo_commit(snap: dict[str, Any], root: Path) -> str | None:
    """Resolve toolkit commit SHA across `snapshot_rankings` v2 (`toolkit_commit`) and v1 (`repo_commit`)."""
    for key in ("toolkit_commit", "repo_commit"):
        val = snap.get(key)
        if isinstance(val, str) and val.strip():
            return val.strip()

    latest_json = root / "docs" / "rankings" / "latest.json"
    if latest_json.is_file():
        try:
            cached = json.loads(latest_json.read_text(encoding="utf-8"))
        except (OSError, UnicodeDecodeError, json.JSONDecodeError):
            cached = None
        if isinstance(cached, dict):
            for key in ("toolkit_commit", "repo_commit"):
                val = cached.get(key)
                if isinstance(val, str) and val.strip():
                    return val.strip()
    return None


def distill_attempt_document(
    md_path: Path,
    root: Path,
    *,
    index_shard: Path | None = None,
) -> dict[str, Any]:
    """Score & distill a research attempt / handoff Markdown file into a structured Barrier Card."""
    root = root.resolve()
    md_path = md_path.resolve()
    rel = md_path.relative_to(root).as_posix()
    text = md_path.read_text(encoding="utf-8", errors="replace")

    if index_shard is None:
        attempts_dir = (root / "docs" / "attempts").resolve()
        if md_path.parent == attempts_dir:
            auto_shard = attempts_dir / "index.d" / md_path.name
            if auto_shard.is_file():
                index_shard = auto_shard.resolve()
        elif md_path.name.upper() == "README.MD" and md_path.parent.parent == attempts_dir:
            auto_shard = attempts_dir / "index.d" / f"{md_path.parent.name}.md"
            if auto_shard.is_file():
                index_shard = auto_shard.resolve()

    shard_text = ""
    shard_rel: str | None = None
    if index_shard is not None and index_shard.is_file():
        index_shard = index_shard.resolve()
        shard_rel = index_shard.relative_to(root).as_posix()
        if index_shard != md_path:
            shard_text = index_shard.read_text(encoding="utf-8", errors="replace")

    combined_text = f"{text}\n{shard_text}" if shard_text else text
    topic_cell, status_cell = _extract_shard_table_fields(shard_text or (text if md_path.parent.name == "index.d" else ""))

    lines = [ln.strip() for ln in text.splitlines() if ln.strip()]
    fallback_title = topic_cell or (md_path.parent.name if md_path.name.upper() == "README.MD" else md_path.stem)
    title = next((ln.lstrip("# ").strip() for ln in lines if ln.startswith("#")), fallback_title)

    task_ids = sorted(set(TASK_ID_RE.findall(combined_text)))
    cut_refs = sorted(set(CUT_HEX_RE.findall(combined_text)))
    kit_refs = sorted(set(KIT_REF_RE.findall(combined_text)))
    quant_matches = QUANT_DEFICIT_RE.findall(combined_text)

    if md_path.name.upper() == "README.MD":
        companion_dir = md_path.parent
    elif md_path.parent.name == "index.d":
        companion_dir = md_path.parent.parent / md_path.stem
    else:
        companion_dir = md_path.with_suffix("")
    sorry_free_lean_files: list[str] = []
    sorry_lean_files: list[str] = []
    sorry_free_decl_count = 0
    companion_scripts: list[str] = []

    if companion_dir.is_dir():
        for lf in sorted(companion_dir.rglob("*.lean")):
            l_rel = lf.relative_to(root).as_posix()
            l_raw = lf.read_text(encoding="utf-8", errors="replace")
            l_clean = A.strip_comments(l_raw)
            has_sorry = bool(re.search(r"\b(?:sorry|admit|sorryAx)\b", l_clean))
            decls, _ = scan_module_clean_statements(lf.stem, l_raw)
            if has_sorry:
                sorry_lean_files.append(l_rel)
            else:
                sorry_free_lean_files.append(l_rel)
                sorry_free_decl_count += len(decls)
        for pf in sorted(companion_dir.rglob("*.py")):
            companion_scripts.append(pf.relative_to(root).as_posix())

    if any(w in combined_text for w in ("坏切题", "常数倒挂", "statement_seems_false", "假命题", "恒假")):
        outcome = "REFUTED_CONSTANT_DEFICIT"
        action_guide = "避开正面强攻：题面常数超过主弧渐近真值或前提恒假（坏切题），优先复核数值反例与切题边界"
    elif any(w in combined_text for w in ("等价完整父题", "超 RH", "真但不可证", "missing_lemma", "不可达", "负结果")):
        outcome = "HARD_EQUIVALENCE_BARRIER"
        action_guide = "谨慎评估难度：子题撞上已核实负结果、等价完整父题或深层奇偶障碍，仅在具备新解析输入时介入"
    elif sorry_free_decl_count > 0:
        outcome = "SORRY_FREE_COMPANION_LEAN"
        action_guide = "附带静态无 sorry 归约源码（离线扫描未运行 Lean 内核类型检查，复用前须先在本地编译并核对公理）"
    elif quant_matches:
        outcome = "QUANTITATIVE_BARRIER_NOTE"
        action_guide = "提供定量常数边界测算，选型前先核对其阈值约束是否满足当前目标参数"
    else:
        outcome = "UNVERIFIED_NARRATIVE_LOG"
        action_guide = "低信噪比记录：建议优先补充无 sorry 形式化归约或定量常数界后再纳入主检索上下文"

    takeaway = ""
    in_concl = False
    for ln in lines:
        if re.match(r"^#{1,3}\s*(?:0\.?\s*)?(?:核心结论|结论|一句话|Summary|Conclusion|Key Findings)", ln, re.I):
            in_concl = True
            continue
        if in_concl and ln.startswith("#"):
            break
        if in_concl and re.match(r"^(?:\d+\.|[-*])\s+", ln):
            cleaned_b = re.sub(r"^(?:\d+\.|[-*])\s+", "", ln).replace("**", "").strip()
            if len(cleaned_b) >= 15:
                takeaway = cleaned_b[:180]
                break
    if not takeaway:
        for ln in lines[1:12]:
            if not ln.startswith((">", "#", "|", "```")) and len(ln) >= 15:
                takeaway = ln.replace("**", "")[:180]
                break
    if not takeaway and status_cell:
        cleaned_status = status_cell.replace("**", "").strip()
        if topic_cell:
            cleaned_topic = topic_cell.replace("**", "").strip()
            takeaway = f"{cleaned_topic} — {cleaned_status}"[:180]
        else:
            takeaway = cleaned_status[:180]

    if sorry_free_decl_count >= 3:
        ev_score = 35
    elif sorry_free_decl_count >= 1:
        ev_score = 28
    elif len(companion_scripts) >= 2:
        ev_score = 24
    elif len(companion_scripts) == 1:
        ev_score = 16
    elif sorry_lean_files:
        ev_score = 6
    else:
        ev_score = 0

    q_score = min(30, len(quant_matches) * 8 + (10 if outcome in ("REFUTED_CONSTANT_DEFICIT", "HARD_EQUIVALENCE_BARRIER") else 0))
    r_score = (8 if task_ids or cut_refs else 0) + min(12, len(kit_refs) * 6 + (6 if sorry_free_lean_files else 0))
    has_structured_concl = bool(takeaway)
    sorry_penalty = 8 if (sorry_lean_files and not sorry_free_lean_files) else 0
    s_score = max(0, (15 if has_structured_concl else 5) - sorry_penalty)

    total_score = min(100, ev_score + q_score + r_score + s_score)
    if total_score >= 80:
        grade = "GOLD"
    elif total_score >= 60:
        grade = "SILVER"
    elif total_score >= 40:
        grade = "BRONZE"
    else:
        grade = GRADE_LOW_SIGNAL

    return {
        "path": rel,
        "index_shard": shard_rel,
        "title": title,
        "task_ids": task_ids,
        "cut_refs": cut_refs,
        "outcome": outcome,
        "value_score": total_score,
        "grade": grade,
        "retain": grade != GRADE_LOW_SIGNAL,
        "sorry_free_lean_files": sorry_free_lean_files,
        "sorry_lean_files": sorry_lean_files,
        "sorry_free_decl_count": sorry_free_decl_count,
        "lean_kernel_verified": False,
        "companion_scripts_count": len(companion_scripts),
        "referenced_kits": kit_refs,
        "takeaway": takeaway,
        "action_guidance": action_guide,
    }


def build_distillation_index(
    root: Path,
    upstream_root: Path | None = None,
    *,
    snapshot: dict[str, Any] | None = None,
) -> dict[str, Any]:
    root = root.resolve()
    snap = snapshot if snapshot is not None else SR.compute_snapshot(root, upstream_root=upstream_root)
    repo_commit = resolve_repo_commit(snap, root)
    catalog_entries = SR._load_catalog_entries(root)
    cat_by_path = {str(e.get("path", "")).replace("\\", "/"): e for e in catalog_entries}

    enriched_modules: list[dict[str, Any]] = []
    layer_counts: Counter[str] = Counter()
    domain_counts: Counter[str] = Counter()

    for m in snap["rankings"]:  # type: ignore[index]
        rel = str(m["path"])
        mod_id = str(m["id"])
        mod_import = ".".join(Path(rel).relative_to("lean").with_suffix("").parts)
        raw_src = (root / rel).read_text(encoding="utf-8", errors="replace")
        cat_entry = cat_by_path.get(rel, {})
        summary = str(cat_entry.get("summary") or "")
        tax = classify_lean_module(mod_id, rel, raw_src, summary)

        decls, _ = scan_module_clean_statements(mod_import, raw_src)
        pub_names = [d["name"] for d in decls if not d["private"]]
        headline = list(cat_entry.get("symbols") or cat_entry.get("theorems") or pub_names[:3])[:3]

        pub_cnt = max(int(m["public_theorem_count"]), 1)
        unb_cnt = int(m["distinct_unbounded_theorems"])
        generality_ratio = round(min(1.0, unb_cnt / pub_cnt), 2)

        base_score = float(m["total_score"])
        l1_bonus = 8.0 if tax["general_lean_reusable"] else 0.0
        hygiene_ok = (int(m["audit_high"]) == 0)
        value_score = round(min(100.0, base_score + l1_bonus + (10.0 * generality_ratio) + (4.0 if hygiene_ok else -15.0)), 1)

        layer_counts[tax["layer"]] += 1
        domain_counts[tax["domain"]] += 1

        enriched_modules.append(
            {
                "id": mod_id,
                "import": mod_import,
                "path": rel,
                "layer": tax["layer"],
                "domain": tax["domain"],
                "general_lean_reusable": tax["general_lean_reusable"],
                "ranking_tier": m["tier"],
                "ranking_score": base_score,
                "value_score": value_score,
                "generality_ratio": generality_ratio,
                "public_theorems": m["public_theorem_count"],
                "distinct_unbounded_theorems": unb_cnt,
                "verified_upstream_total": m["upstream_total_files"],
                "internal_dependents": m["internal_dependents"],
                "canonical_theorems": headline,
                "when_to_use": tax["guidance"],
            }
        )

    enriched_modules.sort(key=lambda x: (-float(x["value_score"]), x["layer"], x["id"]))

    attempt_cards: list[dict[str, Any]] = []
    for md, shard_md in discover_attempt_documents(root):
        attempt_cards.append(distill_attempt_document(md, root, index_shard=shard_md))
    reports_dir = root / "research_handoff" / "reports"
    if reports_dir.is_dir():
        for md in sorted(reports_dir.glob("*.md")):
            if md.name.upper() == "README.MD":
                continue
            attempt_cards.append(distill_attempt_document(md, root))

    attempt_cards.sort(key=lambda c: (-int(c["value_score"]), c["path"]))
    grade_counts = Counter(c["grade"] for c in attempt_cards)
    sharded_attempts = sum(1 for c in attempt_cards if c.get("index_shard"))

    return {
        "schema": "goldbach_knowledge_distillation.v1",
        "repo_commit": repo_commit,
        "toolkit_commit": repo_commit,
        "upstream_commit": snap.get("upstream_commit"),
        "generation_mode": "with_upstream" if upstream_root is not None else "repo_only_reproducible",
        "summary": {
            "total_lean_modules": len(enriched_modules),
            "general_lean_l1_modules": sum(1 for x in enriched_modules if x["general_lean_reusable"]),
            "layers": dict(sorted(layer_counts.items())),
            "domains": dict(sorted(domain_counts.items())),
            "attempt_records_scanned": len(attempt_cards),
            "attempt_index_shards_linked": sharded_attempts,
            "attempt_grades": dict(sorted(grade_counts.items())),
            "needs_formal_anchor_count": grade_counts.get(GRADE_LOW_SIGNAL, 0),
        },
        "organization_repo_taxonomy": [
            {
                "repo": "goldbach-proofs-resources/goldbach-grh-circle-toolkit",
                "role": "核心形式化数学库（L0-L3）+ 零推理确定性验证门禁 + 障碍蒸馏卡片库",
                "audience": "全 Lean 4 社区研究者 & 哥猜证明 Agent",
            },
            {
                "repo": "goldbach-proofs-resources/goldbach-desk-index",
                "role": "上游研究台离线快照、陈述哈希对齐、题库状态差分与白名单索引仓",
                "audience": "选题调度器 & 批量扫库流水线",
            },
        ],
        "modules": enriched_modules,
        "distilled_barrier_cards": attempt_cards,
    }


def render_distillation_markdown(data: dict[str, Any]) -> str:
    """Render an SSOT-compliant Markdown navigation guide WITHOUT hardcoded total module /
    declaration / example counts in prose, section headers, or table columns (all exact
    numeric counts and scores live in `docs/knowledge_distillation_index.json`).
    """
    lines = [
        "# 工具总库四层分类导航与内部知识二次蒸馏总览",
        "",
        "> 本导览由 `python scripts/distill_knowledge.py distill --root .` 基于纯确定性规则生成（零大模型推理）。",
        "> 遵循仓库单一事实源（SSOT，`CONTRIBUTING.md` §4.1）约定，本文档不写死模块总数或逐模块声明计数，所有定量指标、价值分与上游复用统计统一存放于机器可读索引 [`knowledge_distillation_index.json`](./knowledge_distillation_index.json)。",
        "",
        "## 一、组织级仓库定位与四层架构定义",
        "",
        "| 组织仓库 | 职责边界 | 目标受众 |",
        "| :--- | :--- | :--- |",
    ]
    for r in data["organization_repo_taxonomy"]:
        lines.append(f"| `{r['repo']}` | {r['role']} | {r['audience']} |")

    lines += [
        "",
        "- **`L0_HYGIENE_GUARD`**：形式化卫生、Mathlib 退化值陷阱防御与守卫原语；",
        "- **`L1_GENERAL_MATHLIB`**：零哥猜耦合的全 Lean 4 社区通用纯 Mathlib 数学模块（谱论、凸对偶、极值组合、实分析与傅里叶采样）；",
        "- **`L2_NUMBER_THEORY_CIRCLE_SIEVE`**：解析数论、Farey/圆法、筛法二次型与算术证书模块；",
        "- **`L3_CONDITIONAL_GRH_FRONTIER`**：依赖上游 GRH 闭包的条件显式界与主弧桥接模块。",
        "",
        "---",
        "",
        "## 二、`L0–L3` 四层形式化模块选型引导表",
        "",
    ]

    for layer_key in (LAYER_L1, LAYER_L2, LAYER_L0, LAYER_L3):
        mods = [m for m in data["modules"] if m["layer"] == layer_key]
        if not mods:
            continue
        lines += [
            f"### {LAYER_LABELS_ZH[layer_key]}",
            "",
            "| 模块 (`import`) | 领域 | 档位 | 代表符号 | 选型引导（何时调用） |",
            "| :--- | :--- | :---: | :--- | :--- |",
        ]
        for m in mods:
            dom_zh = DOMAINS_ZH.get(m["domain"], m["domain"])
            guide = str(m["when_to_use"]).replace("|", "\\|")
            syms = ", ".join(f"`{s.split('.')[-1]}`" for s in m["canonical_theorems"][:2]) or "—"
            lines.append(
                f"| [`{m['id']}`](../{m['path']}) | {dom_zh} | `{m['ranking_tier']}` | {syms} | {guide} |"
            )
        lines.append("")

    lines += [
        "---",
        "",
        "## 三、内部探索与障碍记录二次蒸馏卡",
        "",
        "> 分级标准：`GOLD` / `SILVER` / `BRONZE` 为具备无 `sorry` 归约产物、复现脚本或定量常数赤字测算的高信噪比卡片；`NEEDS_FORMAL_ANCHOR` 表示低信噪比记录（建议优先重写或补充无 `sorry` 归约/定量边界）。",
        "",
        "| 蒸馏等级 | 记录文件 | 关联任务 / 切题 | 障碍类型 | 一句话结论与行动引导 |",
        "| :---: | :--- | :--- | :--- | :--- |",
    ]
    for c in data["distilled_barrier_cards"]:
        t_str = ", ".join(c["task_ids"][:2] or c["cut_refs"][:2]) or "通用专题"
        summary_line = (f"{c['takeaway']} → **{c['action_guidance']}**" if c["takeaway"] else c["action_guidance"]).replace("|", "\\|")
        doc_label = Path(c["path"]).parent.name if Path(c["path"]).name.upper() == "README.MD" else Path(c["path"]).name
        file_cell = f"[`{doc_label}`](../{c['path']})"
        if c.get("index_shard") and c["index_shard"] != c["path"]:
            file_cell += f" · [`index.d`](../{c['index_shard']})"
        lines.append(
            f"| **`{c['grade']}`** | {file_cell} | "
            f"`{t_str}` | `{c['outcome']}` | {summary_line} |"
        )

    lines.append("")
    return "\n".join(lines)


# ---------------------------------------------------------------------------
# 3. Offline Upstream Re-Proved Pure-Mathlib Lemma Miner (`mine-upstream`)
# ---------------------------------------------------------------------------

UPSTREAM_FORBIDDEN_DEPS = (
    "RiemannHypothesis",
    "DirichletL",
    "GeneralizedRiemannHypothesis",
    "Conjectures.",
    "ResearchSupport",
    "Main.",
    "New.",
)


def mine_upstream_reproved_lemmas(
    toolkit_root: Path,
    upstream_root: Path,
    *,
    min_files: int = 4,
    top_k: int = 25,
    include_cuts: bool = False,
) -> dict[str, Any]:
    """Scan upstream `Conjectures/**/*.lean` to discover pure-Mathlib helper lemmas
    independently re-proved across `>= min_files` distinct community modules and not
    yet present in `GoldbachCircleToolkit`.

    Confidentiality safeguard (`CONTRIBUTING.md` §7 / `ATTRIBUTION.md` §4):
    By default (`include_cuts=False`), files under `Conjectures/Cuts/` are skipped so
    only accepted non-cut backbone modules are scanned; pass `include_cuts=True` only
    for local maintainer triage on an already-verified upstream checkout.

    Deduplication metric:
    - `reproved_in_distinct_files` (`reproved_in_files` alias): exact count of DISTINCT
      upstream `.lean` files containing at least one helper with that alpha-canonical
      signature (multiple copies inside the same file count once here).
    - `total_occurrences`: total matching declarations across all scanned files.
    """
    toolkit_root = toolkit_root.resolve()
    upstream_root = upstream_root.resolve()
    conj_dir = upstream_root / "lean" / "Conjectures"
    lean_base = upstream_root / "lean"
    if not conj_dir.is_dir():
        conj_dir = upstream_root / "Conjectures"
        lean_base = upstream_root
    if not conj_dir.is_dir():
        raise FileNotFoundError(f"Conjectures directory not found under {upstream_root}")

    upstream_commit = L.git_commit(upstream_root) or L.git_commit(lean_base.parent)

    existing_toolkit_canons: set[str] = set()
    for sub in ("lean/GoldbachCircleToolkit", "lean/TwistedPrimeSumGRH"):
        d = toolkit_root / sub
        if not d.is_dir():
            continue
        for lf in sorted(d.glob("*.lean")):
            mod_name = ".".join(lf.relative_to(toolkit_root / "lean").with_suffix("").parts)
            decls, _ = scan_module_clean_statements(mod_name, lf.read_text(encoding="utf-8", errors="replace"))
            for decl in decls:
                if not decl["private"]:
                    existing_toolkit_canons.add(G.alpha_canonical_type(decl["statement"], L))

    t0 = time.perf_counter()
    clusters: dict[str, dict[str, Any]] = {}
    all_candidates = sorted(p for p in conj_dir.rglob("*.lean") if p.is_file())
    lean_files: list[Path] = []
    for p in all_candidates:
        rel_p = p.relative_to(lean_base).as_posix()
        if not include_cuts and rel_p.startswith("Conjectures/Cuts/"):
            continue
        lean_files.append(p)

    for lf in lean_files:
        rel = lf.relative_to(lean_base).as_posix()
        stem = lf.stem
        u_mod = ".".join(lf.relative_to(lean_base).with_suffix("").parts)
        try:
            raw = lf.read_text(encoding="utf-8", errors="replace")
        except OSError:
            continue

        decls, local_defs = scan_module_clean_statements(u_mod, raw)
        for decl in decls:
            short_name = decl["name"].split(".")[-1]
            if short_name == stem or short_name.startswith(("Cut", "Task", "Refute", "cut_", "frozen_")):
                continue
            stmt = decl["statement"]
            if len(stmt) < 20 or len(stmt) > 650:
                continue
            if any(tok in stmt for tok in UPSTREAM_FORBIDDEN_DEPS):
                continue

            used_ids = set(L.used_names(stmt))
            if used_ids & local_defs:
                continue

            if L.bounded_ranges(stmt):
                continue
            if G.detect_structural_tautology(stmt, A, L) is not None:
                continue
            findings = A.scan_statement(stmt)
            if any(f["rule"] in ("V1", "V2", "J13") or f["severity"] == A.HIGH for f in findings):
                continue

            canon = G.alpha_canonical_type(stmt, L)
            if len(canon) < 16 or canon in existing_toolkit_canons:
                continue
            math_tokens = [
                t for t in canon.split()
                if not t.startswith("_v") and t not in ("->", ":", "=", "≤", "≥", "<", ">", "+", "-", "*", "/")
            ]
            if len(math_tokens) < 2:
                continue

            bucket = clusters.get(canon)
            if bucket is None:
                clusters[canon] = {
                    "canonical_signature": canon,
                    "representative_name": short_name,
                    "representative_statement": stmt,
                    "files": {rel},
                    "total_occurrences": 1,
                    "names": Counter({short_name: 1}),
                }
            else:
                bucket["files"].add(rel)
                bucket["total_occurrences"] += 1
                bucket["names"][short_name] += 1
                if len(stmt) < len(bucket["representative_statement"]) and not short_name.startswith("h_"):
                    bucket["representative_statement"] = stmt
                    bucket["representative_name"] = short_name

    ranked: list[dict[str, Any]] = []
    for canon, b in clusters.items():
        file_cnt = len(b["files"])
        if file_cnt < min_files:
            continue
        richness = min(2.0, max(0.6, len(set(canon.split())) / 12.0))
        priority_score = round(file_cnt * richness, 2)
        common_names = [f"{n} ({c})" for n, c in b["names"].most_common(4)]
        ranked.append(
            {
                "reproved_in_distinct_files": file_cnt,
                "reproved_in_files": file_cnt,
                "total_occurrences": b["total_occurrences"],
                "priority_score": priority_score,
                "representative_name": b["representative_name"],
                "common_names": common_names,
                "representative_statement": b["representative_statement"],
                "canonical_signature": canon,
            }
        )

    ranked.sort(
        key=lambda x: (
            -float(x["priority_score"]),
            -int(x["reproved_in_distinct_files"]),
            x["representative_name"],
        )
    )
    elapsed_s = round(time.perf_counter() - t0, 2)
    return {
        "schema": "goldbach_upstream_reproved_lemmas.v2",
        "upstream_commit": upstream_commit,
        "toolkit_commit": L.git_commit(toolkit_root),
        "include_cuts": include_cuts,
        "scanned_files": len(lean_files),
        "elapsed_seconds": elapsed_s,
        "min_files_threshold": min_files,
        "top_k": top_k,
        "total_clusters_above_threshold": len(ranked),
        "top_candidates": ranked[:top_k],
    }


def render_mined_markdown(report: dict[str, Any], *, include_signatures: bool = False) -> str:
    """Render a spoiler-free Markdown summary of mined candidate clusters (omitting
    `Conjectures/Cuts/Task*` file:line locations and omitting raw signatures by default).
    """
    u_sha = report.get("upstream_commit") or "unknown"
    t_sha = report.get("toolkit_commit") or "unknown"
    scope_desc = "含 `Conjectures/Cuts/`（仅限本地已验收快照排查）" if report.get("include_cuts") else "仅限非切题主干模块（默认跳过 `Conjectures/Cuts/`）"
    lines = [
        "# 上游 `goldbach-proofs` 高频重复手证纯 Mathlib 引理挖掘摘要",
        "",
        f"- **复现元信息**：`upstream_commit={u_sha}` · `toolkit_commit={t_sha}` · `--min-files {report['min_files_threshold']}` · `--top {report.get('top_k', len(report['top_candidates']))}` · 范围：{scope_desc}",
        f"- **扫描文件数**：`{report['scanned_files']}`（耗时 `{report['elapsed_seconds']}s`，零大模型调用）",
        "- **口径说明**：「跨不同文件数」对同一文件内的多次出现做去重（每个 `.lean` 文件至多计 `1` 次）；「总出现次数」统计全部匹配声明数。为避免任务剧透，默认摘要不输出任务文件路径行号与原始题面片段。",
        f"- **命中高频可沉淀簇数**：`{report['total_clusters_above_threshold']}`",
        "",
    ]
    if include_signatures:
        lines += [
            "| 排名 | 跨不同文件数 | 总出现次数 | 优先级分 | 代表引理名 | 常见命名分布 | 代表类型签名 |",
            "| :---: | ---: | ---: | ---: | :--- | :--- | :--- |",
        ]
    else:
        lines += [
            "| 排名 | 跨不同文件数 | 总出现次数 | 优先级分 | 代表引理名 | 常见命名分布 |",
            "| :---: | ---: | ---: | ---: | :--- | :--- |",
        ]

    for idx, c in enumerate(report["top_candidates"], 1):
        names_str = ", ".join(c["common_names"]).replace("|", "\\|")
        if include_signatures:
            stmt_short = c["representative_statement"].replace("|", "\\|")
            if len(stmt_short) > 140:
                stmt_short = stmt_short[:137] + "..."
            lines.append(
                f"| `{idx}` | **`{c['reproved_in_distinct_files']}`** | `{c['total_occurrences']}` | `{c['priority_score']}` | "
                f"`{c['representative_name']}` | {names_str} | `{stmt_short}` |"
            )
        else:
            lines.append(
                f"| `{idx}` | **`{c['reproved_in_distinct_files']}`** | `{c['total_occurrences']}` | `{c['priority_score']}` | "
                f"`{c['representative_name']}` | {names_str} |"
            )
    lines.append("")
    return "\n".join(lines)


# ---------------------------------------------------------------------------
# CLI
# ---------------------------------------------------------------------------

def build_parser() -> argparse.ArgumentParser:
    ap = argparse.ArgumentParser(
        description="Deterministic Secondary Knowledge Distillation, L0-L3 Taxonomy & Upstream Lemma Miner"
    )
    sub = ap.add_subparsers(dest="command", required=True)

    p_dist = sub.add_parser("distill", help="Build L0-L3 toolkit taxonomy, value scores, and distilled barrier cards")
    p_dist.add_argument("--root", type=Path, default=REPO_ROOT, help="Toolkit repository root")
    p_dist.add_argument("--upstream", type=Path, default=None, help="Optional upstream goldbach-proofs checkout for live reuse counts")
    p_dist.add_argument("--json-out", type=Path, default=None, help="Output JSON path")
    p_dist.add_argument("--md-out", type=Path, default=None, help="Output Markdown guide path")

    p_mine = sub.add_parser("mine-upstream", help="Mine frequently re-proved pure-Mathlib lemmas across upstream Conjectures/")
    p_mine.add_argument("--root", type=Path, default=REPO_ROOT, help="Toolkit repository root")
    p_mine.add_argument("--upstream", type=Path, required=True, help="Upstream goldbach-proofs checkout")
    p_mine.add_argument("--min-files", type=int, default=4, help="Minimum distinct upstream files (default: 4)")
    p_mine.add_argument("--top", type=int, default=25, help="Number of top clusters to emit (default: 25)")
    p_mine.add_argument(
        "--include-cuts",
        action="store_true",
        help="Also scan Conjectures/Cuts/ (disabled by default to avoid cut spoiler leakage; local verified checkouts only)",
    )
    p_mine.add_argument(
        "--include-signatures",
        action="store_true",
        help="Include truncated type signatures in Markdown output (for local inspection only)",
    )
    p_mine.add_argument("--json-out", type=Path, default=None, help="Output JSON path")
    p_mine.add_argument("--md-out", type=Path, default=None, help="Output Markdown path")

    return ap


def main(argv: list[str] | None = None) -> int:
    _configure_utf8_stdio()
    args = build_parser().parse_args(argv)
    if args.command == "distill":
        data = build_distillation_index(args.root, upstream_root=args.upstream)
        md = render_distillation_markdown(data)
        if args.json_out:
            args.json_out.parent.mkdir(parents=True, exist_ok=True)
            args.json_out.write_text(json.dumps(data, indent=2, ensure_ascii=False) + "\n", encoding="utf-8", newline="\n")
        if args.md_out:
            args.md_out.parent.mkdir(parents=True, exist_ok=True)
            args.md_out.write_text(md, encoding="utf-8", newline="\n")
        s = data["summary"]
        print(
            f"Distilled {s['total_lean_modules']} Lean modules "
            f"(L1 general={s['general_lean_l1_modules']}) and "
            f"{s['attempt_records_scanned']} attempt records "
            f"(grades={s['attempt_grades']})."
        )
        return 0

    if args.command == "mine-upstream":
        rep = mine_upstream_reproved_lemmas(
            args.root,
            args.upstream,
            min_files=args.min_files,
            top_k=args.top,
            include_cuts=args.include_cuts,
        )
        md = render_mined_markdown(rep, include_signatures=args.include_signatures)
        if args.json_out:
            args.json_out.parent.mkdir(parents=True, exist_ok=True)
            args.json_out.write_text(json.dumps(rep, indent=2, ensure_ascii=False) + "\n", encoding="utf-8", newline="\n")
        if args.md_out:
            args.md_out.parent.mkdir(parents=True, exist_ok=True)
            args.md_out.write_text(md, encoding="utf-8", newline="\n")
        print(
            f"Scanned {rep['scanned_files']} upstream files in {rep['elapsed_seconds']}s: "
            f"found {rep['total_clusters_above_threshold']} pure-Mathlib lemma clusters (min_files={rep['min_files_threshold']})."
        )
        return 0

    return 2


if __name__ == "__main__":
    raise SystemExit(main())
