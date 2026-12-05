#!/usr/bin/env python3
"""Deterministic Unified Catalog Indexer & Dead-End Ledger Builder (`build_catalog_index.py`).

Generates `docs/CATALOG_INDEX.md` (or machine-readable JSON via `--json`) from:
  1. `docs/tool_catalog.json` + all drop-in shards `docs/catalog.d/*.json`;
  2. `docs/literature/index.d/*.json` (plus legacy `docs/literature/index.json` if present);
  3. `docs/attempts/index.d/*.md` + `docs/attempts/*.md` + `docs/attempts/<slug>/README.md`;
  4. On-disk `.lean` module line counts, public symbol declarations, and transitive
     `GoldbachCircleToolkit.*` / `TwistedPrimeSumGRH.*` import depth & closure weight.

Normalizes all ad-hoc `stage` variants into 8 Canonical Battlespace Categories and
surfaces a top-level **Known Dead-Ends & Refuted Premises** ledger so proving agents
avoid cyber-invisibility, heavy accidental closures, and known false cuts.

Usage:
    python3 scripts/build_catalog_index.py [--root PATH] [--out docs/CATALOG_INDEX.md] [--check] [--json]
"""
from __future__ import annotations

import argparse
import json
import re
import sys
from collections import Counter
from pathlib import Path, PurePosixPath
from typing import Any

SCRIPT_DIR = Path(__file__).resolve().parent
REPO_ROOT = SCRIPT_DIR.parent
DEFAULT_OUT_REL = Path("docs") / "CATALOG_INDEX.md"

# ---------------------------------------------------------------------------
# 1. Eight Canonical Battlespace Categories & Stage Normalization Table
# ---------------------------------------------------------------------------

CANONICAL_CATEGORIES: tuple[tuple[str, str, str], ...] = (
    (
        "major_arcs_dirichlet_l",
        "Major Arcs, Dirichlet L-Functions & Explicit Formulas",
        "主弧、Dirichlet L 函数与显式公式",
    ),
    (
        "zeta_zeros_contours",
        "Zeta Zeros, Pair Correlation & Analytic Contours",
        "Zeta 零点密度、对关联与解析围道",
    ),
    (
        "minor_arcs_kuznetsov_expsums",
        "Minor Arcs, Bessel/Kuznetsov & Exponential Sums",
        "劣弧、Bessel/DI/Kuznetsov 与指数和",
    ),
    (
        "sieves_buchstab_primes",
        "Sieves, Buchstab Switching & Prime Counting",
        "筛法、陈氏切换与素数计数",
    ),
    (
        "polynomial_combinatorics_finite",
        "Polynomial Energy, Additive Combinatorics & Finite Kits",
        "多项式能量、加性组合与有限集工具",
    ),
    (
        "explicit_bounds_certs_guards",
        "Explicit Bounds, Certificates & Junk-Value Guards",
        "显式数值界、证书与病态命题守卫",
    ),
    (
        "automation_clis_infra",
        "Automation CLIs, Bundling & Verification Infrastructure",
        "自动化脚本、多文件打包与核验基建",
    ),
    (
        "literature_dead_ends",
        "Literature Digests & Negative-Result Dead-End Ledger",
        "文献精要与已证伪死胡同账本",
    ),
)

CATEGORY_INDEX: dict[str, int] = {slug: idx for idx, (slug, _, _) in enumerate(CANONICAL_CATEGORIES)}
CATEGORY_META: dict[str, tuple[int, str, str]] = {
    slug: (idx + 1, en, zh) for idx, (slug, en, zh) in enumerate(CANONICAL_CATEGORIES)
}

# Base normalization mapping from every raw catalog `stage` variant to a canonical category slug.
STAGE_NORMALIZATION_MAP: dict[str, str] = {
    # Category 1: Major Arcs, Dirichlet L-Functions & Explicit Formulas
    "major-arc": "major_arcs_dirichlet_l",
    "major-arcs": "major_arcs_dirichlet_l",
    "major_arc": "major_arcs_dirichlet_l",
    "major_arcs": "major_arcs_dirichlet_l",
    "dirichlet-l": "major_arcs_dirichlet_l",
    "explicit-formula": "major_arcs_dirichlet_l",
    # Category 2: Zeta Zeros, Pair Correlation & Analytic Contours
    "zeta": "zeta_zeros_contours",
    "zeta-zeros": "zeta_zeros_contours",
    "pair-correlation": "zeta_zeros_contours",
    "contour": "zeta_zeros_contours",
    "contours": "zeta_zeros_contours",
    # Category 3: Minor Arcs, Bessel/Kuznetsov & Exponential Sums
    "minor-arc": "minor_arcs_kuznetsov_expsums",
    "minor-arcs": "minor_arcs_kuznetsov_expsums",
    "minor_arc": "minor_arcs_kuznetsov_expsums",
    "harmonic": "minor_arcs_kuznetsov_expsums",
    "residue": "minor_arcs_kuznetsov_expsums",
    "exponential-sums": "minor_arcs_kuznetsov_expsums",
    "kuznetsov": "minor_arcs_kuznetsov_expsums",
    "dispersion": "minor_arcs_kuznetsov_expsums",
    # Category 4: Sieves, Buchstab Switching & Prime Counting
    "sieve": "sieves_buchstab_primes",
    "sieve-linnik": "sieves_buchstab_primes",
    "sieves": "sieves_buchstab_primes",
    "buchstab": "sieves_buchstab_primes",
    "prime-counting": "sieves_buchstab_primes",
    # Category 5: Polynomial Energy, Additive Combinatorics & Finite Kits
    "polynomial": "polynomial_combinatorics_finite",
    "polynomial-energy": "polynomial_combinatorics_finite",
    "combinatorics": "polynomial_combinatorics_finite",
    "additive-combinatorics": "polynomial_combinatorics_finite",
    "finite": "polynomial_combinatorics_finite",
    # Category 6: Explicit Bounds, Certificates & Junk-Value Guards
    "explicit-bounds": "explicit_bounds_certs_guards",
    "certificates": "explicit_bounds_certs_guards",
    "guards": "explicit_bounds_certs_guards",
    "junk-values": "explicit_bounds_certs_guards",
    # Category 7: Automation CLIs, Bundling & Verification Infrastructure
    "verify": "automation_clis_infra",
    "assemble": "automation_clis_infra",
    "iterate": "automation_clis_infra",
    "discover": "automation_clis_infra",
    "orient": "automation_clis_infra",
    "prove": "automation_clis_infra",
    "tooling": "automation_clis_infra",
    "infra": "automation_clis_infra",
    # Category 8: Literature Digests & Negative-Result Dead-End Ledger
    "literature": "literature_dead_ends",
    "dead-ends": "literature_dead_ends",
    "attempts": "literature_dead_ends",
    "barriers": "literature_dead_ends",
}

# Deterministic ID-level refinements for entries whose historical `stage` predates the 8 categories.
ENTRY_CATEGORY_OVERRIDES: dict[str, str] = {
    # Category 1: Major Arcs, Dirichlet L-Functions & Explicit Formulas
    "TwistedPrimeSumGRH": "major_arcs_dirichlet_l",
    "MajorArcGRH": "major_arcs_dirichlet_l",
    "MajorArcDesk": "major_arcs_dirichlet_l",
    "MajorArcSingular": "major_arcs_dirichlet_l",
    "DirichletCharacterCountingKit": "major_arcs_dirichlet_l",
    "DirichletLRealNonvanishingKit": "major_arcs_dirichlet_l",
    "DirichletLRightHalfPlaneKit": "major_arcs_dirichlet_l",
    "DirichletLogDerivAveragingKit": "major_arcs_dirichlet_l",
    "DirichletMomentParityReductionKit": "major_arcs_dirichlet_l",
    "DirichletSeriesAbelTailKit": "major_arcs_dirichlet_l",
    "PlancherelMellinPrimeKit": "major_arcs_dirichlet_l",
    "RegularizedLSeriesMellinKit": "major_arcs_dirichlet_l",
    "TWISTED_PRIME_SUMS": "major_arcs_dirichlet_l",
    "MAJOR_ARCS_GRH": "major_arcs_dirichlet_l",
    "GRH_EXPLICIT_BOUNDS": "major_arcs_dirichlet_l",
    "MOD105_STEP_ENERGY_VERIFIED": "major_arcs_dirichlet_l",
    # Category 2: Zeta Zeros, Pair Correlation & Analytic Contours
    "AnalyticDiskDivisorLogDerivKit": "zeta_zeros_contours",
    "DigammaRealBoundsKit": "zeta_zeros_contours",
    "GoldstonMontgomery1987Kit": "zeta_zeros_contours",
    "HardyLittlewoodPairCorrelationKit": "zeta_zeros_contours",
    "RectangularResidueContourKit": "zeta_zeros_contours",
    # Category 3: Minor Arcs, Bessel/Kuznetsov & Exponential Sums
    "FejerSpectralEnvelopeKit": "minor_arcs_kuznetsov_expsums",
    "FejerSpectralTransferKit": "minor_arcs_kuznetsov_expsums",
    "ReflectedGcdStepKit": "minor_arcs_kuznetsov_expsums",
    # Category 4: Sieves, Buchstab Switching & Prime Counting
    "ApBlockSieveTrimKit": "sieves_buchstab_primes",
    "ArithmeticProgressionLogSumKit": "sieves_buchstab_primes",
    "BuchstabLevelKit": "sieves_buchstab_primes",
    "DepthConservationKit": "sieves_buchstab_primes",
    "ExplicitChebyshevMertensKit": "sieves_buchstab_primes",
    "PartialSummationKit": "sieves_buchstab_primes",
    "TotientReciprocalTailKit": "sieves_buchstab_primes",
    "WindowCorrectionKit": "sieves_buchstab_primes",
    "MERTENS_PEER_LEARNING": "sieves_buchstab_primes",
    # Category 5: Polynomial Energy, Additive Combinatorics & Finite Kits
    "BinomialDescFactorialRatioKit": "polynomial_combinatorics_finite",
    "ChebyshevOperatorKit": "polynomial_combinatorics_finite",
    "ChebyshevPositiveApproximationKit": "polynomial_combinatorics_finite",
    "ChebyshevPositiveScalarKit": "polynomial_combinatorics_finite",
    "E4IntegralCollisionKit": "polynomial_combinatorics_finite",
    "FiniteCosetSpectralKit": "polynomial_combinatorics_finite",
    "FiniteCoverageKit": "polynomial_combinatorics_finite",
    "FiniteCoveringPigeonholeKit": "polynomial_combinatorics_finite",
    "FiniteFilterCardKit": "polynomial_combinatorics_finite",
    "FiniteIntervalMatchingKit": "polynomial_combinatorics_finite",
    "FiniteLayerCakeKit": "polynomial_combinatorics_finite",
    "FiniteQuadraticFibersKit": "polynomial_combinatorics_finite",
    "GeneralQuadraticTripleCollisionKit": "polynomial_combinatorics_finite",
    "GreedyHittingSet": "polynomial_combinatorics_finite",
    "LinearProgramPackingDualityKit": "polynomial_combinatorics_finite",
    "MixedRadixRepresentationKit": "polynomial_combinatorics_finite",
    "MonicQuadraticSpacingKit": "polynomial_combinatorics_finite",
    "PadicOrbitIndexKit": "polynomial_combinatorics_finite",
    "PositiveSpectralExcessKit": "polynomial_combinatorics_finite",
    "QuarticSquareMod12Kit": "polynomial_combinatorics_finite",
    "ResidueCapacityMatchingKit": "polynomial_combinatorics_finite",
    "ResidueCrossMomentKit": "polynomial_combinatorics_finite",
    "ResidueSecondMomentKit": "polynomial_combinatorics_finite",
    "WeightedCovarianceKit": "polynomial_combinatorics_finite",
    "determinant_residue_fibers": "polynomial_combinatorics_finite",
    # Category 6: Explicit Bounds, Certificates & Junk-Value Guards
    "BinaryChunkNatPackingKit": "explicit_bounds_certs_guards",
    "BitPlaneBookKit": "explicit_bounds_certs_guards",
    "JunkValueKit": "explicit_bounds_certs_guards",
    "PackedConv32Kit": "explicit_bounds_certs_guards",
    "audit_statements": "explicit_bounds_certs_guards",
    "desk_capacity": "explicit_bounds_certs_guards",
    "lucas_anchor_certificates": "explicit_bounds_certs_guards",
    "olean_budget": "explicit_bounds_certs_guards",
    "JUNK_VALUES": "explicit_bounds_certs_guards",
    "LUCAS_ANCHOR_CERTS_GUIDE": "explicit_bounds_certs_guards",
    "TASK_VERDICT_CHECKLIST": "explicit_bounds_certs_guards",
    # Category 8: Literature Digests & Negative-Result Dead-End Ledger
    "FAILED_ROUTE_LESSONS": "literature_dead_ends",
    "LITERATURE_LIBRARY_GUIDE": "literature_dead_ends",
    "PARITY_BARRIERS_AND_2026_ROUTES": "literature_dead_ends",
    "ReflectedParityLiterature": "literature_dead_ends",
    "check_literature": "literature_dead_ends",
    "import_route_ledger": "literature_dead_ends",
    "lit_dedup": "literature_dead_ends",
    "lit_fetch": "literature_dead_ends",
    "lit_index": "literature_dead_ends",
    "route_barriers": "literature_dead_ends",
}


def _configure_utf8_stdio() -> None:
    for stream in (sys.stdout, sys.stderr):
        reconfigure = getattr(stream, "reconfigure", None)
        if callable(reconfigure):
            try:
                reconfigure(encoding="utf-8", errors="replace")
            except (OSError, ValueError):
                pass


def normalize_stage_to_category(stage: str, *, kind: str = "", entry_id: str = "", path: str = "") -> str:
    """Deterministically normalize a raw `stage` + entry metadata into one of the 8 canonical categories."""
    if entry_id in ENTRY_CATEGORY_OVERRIDES:
        return ENTRY_CATEGORY_OVERRIDES[entry_id]

    if kind == "lean":
        if entry_id.startswith(("Zeta", "Montgomery")) or "PairCorrelation" in entry_id or "Contour" in entry_id:
            return "zeta_zeros_contours"
        if entry_id.startswith(("DirichletL", "MajorArc", "TwistedPrimeSum")) or path.startswith("lean/TwistedPrimeSumGRH/"):
            return "major_arcs_dirichlet_l"

    stage_key = stage.strip().lower().replace(" ", "-")
    mapped = STAGE_NORMALIZATION_MAP.get(stage_key)
    if mapped is not None:
        if kind in ("cli", "document") and mapped == "explicit_bounds_certs_guards":
            return mapped
        return mapped

    if kind in ("cli", "document"):
        return "automation_clis_infra"
    return "explicit_bounds_certs_guards"


# ---------------------------------------------------------------------------
# 2. Lean Source Comment/String Stripping, Imports, Symbols & Weight Tiers
# ---------------------------------------------------------------------------

_PUBLIC_DECL_RE = re.compile(
    r"(?m)^[ \t]*((?:@\[[^\]]*\]\s*|(?:protected|noncomputable|nonrec|scoped)\b\s*)*)"
    r"\b(theorem|lemma|def|abbrev|structure|class)[ \t]+([A-Za-z_][A-Za-z0-9_'.]*)"
)
_PRIVATE_RE = re.compile(r"(?m)^[ \t]*(?:@\[[^\]]*\]\s*)*private\b")


def strip_lean_comments_and_strings(source: str) -> str:
    """Blank out Lean 4 block/line comments and string literals while keeping line breaks."""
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
                if nxt == "\n":
                    out.append("\n")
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


def parse_lean_imports(cleaned_source: str) -> list[str]:
    """Return direct imports declared in a stripped Lean header, preserving order."""
    imports: list[str] = []
    for line in cleaned_source.splitlines():
        tokens = line.split()
        if not tokens:
            continue
        if tokens[0] == "prelude":
            continue
        if tokens[0] != "import":
            break
        imports.extend(tokens[1:])
    return imports


def extract_public_symbols(cleaned_source: str, limit: int = 5) -> list[str]:
    """Extract up to `limit` distinct public declaration short names from stripped Lean source."""
    private_lines = {m.start() for m in _PRIVATE_RE.finditer(cleaned_source)}
    seen: set[str] = set()
    symbols: list[str] = []
    for m in _PUBLIC_DECL_RE.finditer(cleaned_source):
        line_start = cleaned_source.rfind("\n", 0, m.start()) + 1
        if any(line_start <= p <= m.start() for p in private_lines):
            continue
        short = m.group(3).split(".")[-1]
        if short not in seen:
            seen.add(short)
            symbols.append(short)
            if len(symbols) >= limit:
                break
    return symbols


def classify_weight_tier(closure_lines: int) -> str:
    """Classify compilation weight tier from total local toolkit closure line count."""
    if closure_lines < 250:
        return "Light (<250L)"
    if closure_lines <= 800:
        return "Medium (250-800L)"
    return "Heavy (>800L)"


# ---------------------------------------------------------------------------
# 3. Sharded Catalog, Literature, and Dead-End Attempt Loaders
# ---------------------------------------------------------------------------

REQUIRED_CATALOG_FIELDS = ("id", "kind", "stage", "summary", "path")
TASK_ID_RE = re.compile(r"\bL-goldbach-[a-z0-9-]+\b")
MD_REL_LINK_RE = re.compile(r"!?\[[^\]]*\]\(\s*([^)\s]+?)(?:\s+(?:\"[^\"]*\"|'[^']*'))?\s*\)")


def load_catalog_entries(root: Path) -> list[dict[str, Any]]:
    """Load merged entries from `docs/tool_catalog.json` and sorted `docs/catalog.d/*.json`."""
    entries: list[dict[str, Any]] = []
    monolith = root / "docs" / "tool_catalog.json"
    if monolith.is_file():
        payload = json.loads(monolith.read_text(encoding="utf-8"))
        if isinstance(payload, dict) and isinstance(payload.get("entries"), list):
            for item in payload["entries"]:
                if isinstance(item, dict) and all(isinstance(item.get(k), str) and item.get(k) for k in REQUIRED_CATALOG_FIELDS):
                    entries.append(dict(item))

    shard_dir = root / "docs" / "catalog.d"
    if shard_dir.is_dir():
        for sp in sorted(shard_dir.glob("*.json")):
            if not sp.is_file():
                continue
            try:
                obj = json.loads(sp.read_text(encoding="utf-8"))
            except (OSError, UnicodeDecodeError, json.JSONDecodeError):
                continue
            if not isinstance(obj, dict) or "entries" in obj:
                continue
            if all(isinstance(obj.get(k), str) and obj.get(k) for k in REQUIRED_CATALOG_FIELDS):
                entries.append(dict(obj))
    return entries


def load_literature_entries(root: Path) -> list[dict[str, Any]]:
    """Load literature entries from `docs/literature/index.d/*.json` plus legacy `index.json` if present."""
    by_id: dict[str, dict[str, Any]] = {}
    lit_dir = root / "docs" / "literature"

    legacy = lit_dir / "index.json"
    if legacy.is_file():
        try:
            payload = json.loads(legacy.read_text(encoding="utf-8"))
        except (OSError, UnicodeDecodeError, json.JSONDecodeError):
            payload = None
        items: list[Any] = []
        if isinstance(payload, list):
            items = payload
        elif isinstance(payload, dict) and isinstance(payload.get("entries"), list):
            items = payload["entries"]
        for obj in items:
            if isinstance(obj, dict) and isinstance(obj.get("id"), str) and obj["id"].strip():
                by_id[obj["id"].strip()] = dict(obj)

    index_d = lit_dir / "index.d"
    if index_d.is_dir():
        for sp in sorted(index_d.glob("*.json")):
            if not sp.is_file():
                continue
            try:
                obj = json.loads(sp.read_text(encoding="utf-8"))
            except (OSError, UnicodeDecodeError, json.JSONDecodeError):
                continue
            if isinstance(obj, dict) and isinstance(obj.get("id"), str) and obj["id"].strip():
                rec = dict(obj)
                rec["_shard_path"] = sp.relative_to(root).as_posix()
                by_id[obj["id"].strip()] = rec

    return [by_id[k] for k in sorted(by_id)]


def _parse_shard_row(shard_text: str) -> tuple[str, str, str]:
    """Return `(date_cell, topic_cell, status_cell)` from a `docs/attempts/index.d/*.md` table."""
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
        return cells[0], cells[1], cells[2]
    return "", "", ""


def load_dead_end_attempts(root: Path) -> list[dict[str, Any]]:
    """Discover and summarize all recorded attempts & refuted routes in `docs/attempts/`."""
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

            same_stem = (attempts_dir / f"{shard_md.stem}.md").resolve()
            sub_readme = (attempts_dir / shard_md.stem / "README.md").resolve()
            if linked_md is not None:
                primary = linked_md
            elif same_stem.is_file():
                primary = same_stem
            elif sub_readme.is_file():
                primary = sub_readme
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
        if not (attempts_dir / f"{sub_readme.parent.name}.md").is_file():
            candidates.append(sub_readme.resolve())
    candidates.extend(extra_docs)

    seen: set[Path] = set()
    records: list[dict[str, Any]] = []
    for doc in sorted(candidates, key=lambda p: p.relative_to(root).as_posix()):
        if doc in seen:
            continue
        seen.add(doc)
        rel_path = doc.relative_to(root).as_posix()
        text = doc.read_text(encoding="utf-8", errors="replace")
        shard_path = shard_for_doc.get(doc)
        shard_rel = shard_path.relative_to(root).as_posix() if shard_path is not None else None
        shard_text = (
            shard_path.read_text(encoding="utf-8", errors="replace")
            if shard_path is not None and shard_path != doc
            else (text if doc.parent.name == "index.d" else "")
        )
        combined = f"{text}\n{shard_text}" if shard_text else text
        date_cell, topic_cell, status_cell = _parse_shard_row(shard_text)

        slug = doc.parent.name if doc.name.upper() == "README.MD" else doc.stem
        date_prefix = date_cell or (slug[:10] if re.match(r"^\d{4}-\d{2}-\d{2}", slug) else "")
        lines = [ln.strip() for ln in text.splitlines() if ln.strip()]
        h1 = next((ln.lstrip("# ").strip() for ln in lines if ln.startswith("#")), topic_cell or slug)
        task_ids = sorted(set(TASK_ID_RE.findall(combined)))

        # Extract explicit negative-result bullets if present, plus conclusion takeaway
        neg_bullets: list[str] = []
        for ln in lines:
            if ln.startswith(("#", ">", "|")):
                continue
            if re.search(r"负结果\s*[A-Z0-9：:]|这是一条坏切题|恒假|常数倒挂|不可定理化|常数不可达", ln):
                cleaned = re.sub(r"^(?:\d+\.|[-*]+)\s*", "", ln).replace("**", "").strip()
                if len(cleaned) >= 16 and not cleaned.endswith("见") and cleaned != h1.replace("**", "").strip():
                    neg_bullets.append(cleaned[:180])
                    if len(neg_bullets) >= 2:
                        break

        takeaway = ""
        if neg_bullets:
            takeaway = "; ".join(neg_bullets)[:220]
        else:
            in_concl = False
            for ln in lines:
                if re.match(r"^#{1,3}\s*(?:0\.?\s*)?(?:核心结论|结论|一句话|Summary|Conclusion)", ln, re.I):
                    in_concl = True
                    continue
                if in_concl and ln.startswith("#"):
                    break
                if in_concl and re.match(r"^(?:\d+\.|[-*])\s+", ln):
                    cleaned = re.sub(r"^(?:\d+\.|[-*])\s+", "", ln).replace("**", "").strip()
                    if len(cleaned) >= 12:
                        takeaway = cleaned[:200]
                        break
            if not takeaway and topic_cell and status_cell:
                takeaway = f"{topic_cell.replace('**', '')} — {status_cell.replace('**', '')}"[:200]
            if not takeaway:
                takeaway = h1.replace("**", "")[:200]

        if any(w in combined for w in ("恒假", "坏切题", "常数倒挂", "statement_seems_false", "假命题", "排除")):
            verdict = "Refuted Premise / Bad Cut"
            priority = 0
        elif any(w in combined for w in ("不可达", "不可定理化", "赤字", "负结果", "blocked", "证否")):
            verdict = "Exponent / Constant Deficit"
            priority = 1
        elif any(w in combined for w in ("等价完整父题", "超 RH", "真但不可证")):
            verdict = "Beyond-GRH / Parity Barrier"
            priority = 2
        elif any(w in combined for w in ("MiB", "容量测算", "字节成本")):
            verdict = "Byte / Certificate Capacity"
            priority = 3
        else:
            verdict = "Conditional Reduction / Open Gap"
            priority = 4

        records.append(
            {
                "slug": slug,
                "date": date_prefix,
                "path": rel_path,
                "index_shard": shard_rel,
                "title": h1,
                "task_ids": task_ids,
                "verdict": verdict,
                "priority": priority,
                "summary": takeaway,
            }
        )

    records.sort(key=lambda r: (int(r["priority"]), str(r["path"])))
    return records


# ---------------------------------------------------------------------------
# 4. Full Index Builder & Markdown Renderer
# ---------------------------------------------------------------------------

def rel_link_from_docs(repo_rel_path: str) -> str:
    """Convert a repo-relative POSIX path into a valid relative Markdown link from `docs/CATALOG_INDEX.md`."""
    rel = PurePosixPath(repo_rel_path.replace("\\", "/"))
    if rel.parts and rel.parts[0] == "docs":
        tail = "/".join(rel.parts[1:])
        return f"./{tail}" if tail else "."
    return f"../{rel.as_posix()}"


def _escape_md_cell(text: str) -> str:
    return " ".join(text.splitlines()).replace("|", "\\|").strip()


def build_catalog_index_data(root: Path) -> dict[str, Any]:
    """Deterministically build the unified catalog index structure from `root`."""
    root = root.resolve()
    raw_entries = load_catalog_entries(root)

    # First pass: inspect all Lean modules on disk for line counts, direct imports, and public symbols
    lean_info_by_mod: dict[str, dict[str, Any]] = {}
    for entry in raw_entries:
        if entry.get("kind") != "lean":
            continue
        rel_path = str(entry["path"]).replace("\\", "/").strip()
        disk_path = root / rel_path
        mod_import = str(entry.get("import") or "").strip()
        if not mod_import and rel_path.startswith("lean/") and rel_path.endswith(".lean"):
            mod_import = ".".join(PurePosixPath(rel_path).with_suffix("").parts[1:])

        raw_src = disk_path.read_text(encoding="utf-8", errors="replace") if disk_path.is_file() else ""
        cleaned = strip_lean_comments_and_strings(raw_src)
        line_count = len(raw_src.splitlines())
        direct_imports = parse_lean_imports(cleaned) if raw_src else [str(x) for x in (entry.get("imports") or [])]

        curated_syms = [str(s) for s in (entry.get("symbols") or []) if isinstance(s, str) and s.strip()]
        scanned_syms = extract_public_symbols(cleaned, limit=5) if cleaned else []
        merged_syms: list[str] = []
        for sym in [*curated_syms, *scanned_syms]:
            short = sym.split(".")[-1]
            if short and short not in merged_syms:
                merged_syms.append(sym if len(sym) <= 44 else short)
            if len(merged_syms) >= 5:
                break

        lean_info_by_mod[mod_import] = {
            "id": entry["id"],
            "path": rel_path,
            "import": mod_import,
            "line_count": line_count,
            "direct_imports": direct_imports,
            "symbols": merged_syms,
        }

    # Second pass: compute transitive local kit closure, import depth, closure lines, and axiom tier
    def _is_local_kit(imp: str) -> bool:
        return imp.startswith(("GoldbachCircleToolkit.", "TwistedPrimeSumGRH."))

    closure_cache: dict[str, set[str]] = {}
    depth_cache: dict[str, int] = {}

    def _compute_closure(mod: str, stack: frozenset[str] = frozenset()) -> set[str]:
        if mod in closure_cache:
            return closure_cache[mod]
        info = lean_info_by_mod.get(mod)
        if info is None:
            return set()
        acc: set[str] = set()
        for imp in info["direct_imports"]:
            if not _is_local_kit(imp) or imp == mod or imp in stack:
                continue
            acc.add(imp)
            acc |= _compute_closure(imp, stack | {mod})
        closure_cache[mod] = acc
        return acc

    def _compute_depth(mod: str, stack: frozenset[str] = frozenset()) -> int:
        if mod in depth_cache:
            return depth_cache[mod]
        info = lean_info_by_mod.get(mod)
        if info is None:
            return 0
        local_deps = [
            imp for imp in info["direct_imports"]
            if _is_local_kit(imp) and imp != mod and imp not in stack and imp in lean_info_by_mod
        ]
        d = 0 if not local_deps else 1 + max(_compute_depth(dep, stack | {mod}) for dep in local_deps)
        depth_cache[mod] = d
        return d

    for mod, info in lean_info_by_mod.items():
        trans = sorted(_compute_closure(mod))
        depth = _compute_depth(mod)
        closure_lines = int(info["line_count"]) + sum(
            int(lean_info_by_mod[dep]["line_count"]) for dep in trans if dep in lean_info_by_mod
        )
        all_imps = list(info["direct_imports"]) + [
            imp
            for dep in trans
            if dep in lean_info_by_mod
            for imp in lean_info_by_mod[dep]["direct_imports"]
        ]
        is_grh = (
            mod.startswith("TwistedPrimeSumGRH.")
            or str(info["path"]).startswith("lean/TwistedPrimeSumGRH/")
            or any(imp.startswith(("TwistedPrimeSumGRH.", "Conjectures.", "Main", "New.", "ResearchSupport.")) for imp in all_imps)
        )
        info["transitive_local_kits"] = trans
        info["transitive_local_count"] = len(trans)
        info["import_depth"] = depth
        info["closure_lines"] = closure_lines
        info["axiom_tier"] = "GRH-Conditional" if is_grh else "Pure-Mathlib"
        info["weight_tier"] = classify_weight_tier(closure_lines)

    # Enrich & categorize all catalog entries
    stage_counts: Counter[str] = Counter()
    stage_to_categories: dict[str, set[str]] = {}
    enriched_entries: list[dict[str, Any]] = []

    for entry in raw_entries:
        entry_id = str(entry["id"]).strip()
        kind = str(entry["kind"]).strip()
        raw_stage = str(entry["stage"]).strip()
        rel_path = str(entry["path"]).replace("\\", "/").strip()
        summary = str(entry["summary"]).strip()
        cat_slug = normalize_stage_to_category(raw_stage, kind=kind, entry_id=entry_id, path=rel_path)

        stage_counts[raw_stage] += 1
        stage_to_categories.setdefault(raw_stage, set()).add(cat_slug)

        item: dict[str, Any] = {
            "id": entry_id,
            "kind": kind,
            "raw_stage": raw_stage,
            "category": cat_slug,
            "path": rel_path,
            "link_from_docs": rel_link_from_docs(rel_path),
            "exists_on_disk": (root / rel_path).exists(),
            "summary": summary,
        }
        if kind == "lean":
            mod_import = str(entry.get("import") or "").strip()
            if not mod_import and rel_path.startswith("lean/") and rel_path.endswith(".lean"):
                mod_import = ".".join(PurePosixPath(rel_path).with_suffix("").parts[1:])
            l_info = lean_info_by_mod.get(mod_import, {})
            item.update(
                {
                    "import": mod_import,
                    "axiom_tier": l_info.get("axiom_tier", "Pure-Mathlib"),
                    "weight_tier": l_info.get("weight_tier", "Light (<250L)"),
                    "line_count": l_info.get("line_count", 0),
                    "closure_lines": l_info.get("closure_lines", 0),
                    "transitive_local_kits": l_info.get("transitive_local_kits", []),
                    "transitive_local_count": l_info.get("transitive_local_count", 0),
                    "import_depth": l_info.get("import_depth", 0),
                    "symbols": l_info.get("symbols", []),
                }
            )
        elif kind in ("cli", "experiment"):
            item["argv"] = [str(tok) for tok in (entry.get("argv") or [])]

        enriched_entries.append(item)

    kind_order = {"lean": 0, "cli": 1, "experiment": 2, "document": 3}
    enriched_entries.sort(
        key=lambda e: (CATEGORY_INDEX[e["category"]], kind_order.get(e["kind"], 9), e["id"].casefold(), e["id"])
    )

    literature_rows = load_literature_entries(root)
    dead_ends = load_dead_end_attempts(root)

    categories_payload: list[dict[str, Any]] = []
    for slug, title_en, title_zh in CANONICAL_CATEGORIES:
        cat_items = [e for e in enriched_entries if e["category"] == slug]
        categories_payload.append(
            {
                "slug": slug,
                "index": CATEGORY_META[slug][0],
                "title_en": title_en,
                "title_zh": title_zh,
                "lean_count": sum(1 for e in cat_items if e["kind"] == "lean"),
                "cli_count": sum(1 for e in cat_items if e["kind"] == "cli"),
                "experiment_count": sum(1 for e in cat_items if e["kind"] == "experiment"),
                "document_count": sum(1 for e in cat_items if e["kind"] == "document"),
                "entries": cat_items,
            }
        )

    lean_entries = [e for e in enriched_entries if e["kind"] == "lean"]
    return {
        "schema": "goldbach_catalog_index.v1",
        "counts": {
            "total_catalog_entries": len(enriched_entries),
            "lean_modules": len(lean_entries),
            "pure_mathlib_lean_modules": sum(1 for e in lean_entries if e.get("axiom_tier") == "Pure-Mathlib"),
            "grh_conditional_lean_modules": sum(1 for e in lean_entries if e.get("axiom_tier") == "GRH-Conditional"),
            "cli_tools": sum(1 for e in enriched_entries if e["kind"] == "cli"),
            "experiments": sum(1 for e in enriched_entries if e["kind"] == "experiment"),
            "documents": sum(1 for e in enriched_entries if e["kind"] == "document"),
            "literature_digests": len(literature_rows),
            "dead_end_attempts": len(dead_ends),
            "raw_stage_variants": len(stage_counts),
            "canonical_categories": len(CANONICAL_CATEGORIES),
        },
        "stage_normalization": [
            {
                "raw_stage": st,
                "count": stage_counts[st],
                "default_category": STAGE_NORMALIZATION_MAP.get(st.lower(), "automation_clis_infra"),
                "routed_categories": sorted(stage_to_categories[st], key=lambda s: CATEGORY_INDEX[s]),
            }
            for st in sorted(stage_counts)
        ],
        "dead_ends": dead_ends,
        "categories": categories_payload,
        "literature": literature_rows,
    }


def _link_if_exists(root: Path, label: str, repo_rel_path: str) -> str:
    if (root / repo_rel_path).exists():
        return f"[{label}]({rel_link_from_docs(repo_rel_path)})"
    return label


def render_catalog_index_markdown(data: dict[str, Any], root: Path) -> str:
    """Render `docs/CATALOG_INDEX.md` with verified relative links (`../lean/...`, `./...`)."""
    root = root.resolve()
    c = data["counts"]
    lines: list[str] = [
        "# Unified Battlespace Catalog Index & Dead-End Ledger (`CATALOG_INDEX.md`)",
        "",
        f"> **Auto-Generated Agent Navigation Index** — built deterministically by {_link_if_exists(root, '`scripts/build_catalog_index.py`', 'scripts/build_catalog_index.py')} (`--check` verified, zero LLM calls).",
        "> Regenerate after catalog/literature/attempt updates: `python3 scripts/build_catalog_index.py` (verify byte-for-byte freshness with `python3 scripts/build_catalog_index.py --check`).",
        f"> **Why this file exists**: {_link_if_exists(root, '`README.md`', 'README.md')}, {_link_if_exists(root, '`docs/tool_catalog.json`', 'docs/tool_catalog.json')}, {_link_if_exists(root, '`ATTRIBUTION.md`', 'ATTRIBUTION.md')}, and {_link_if_exists(root, '`lean/Examples.lean`', 'lean/Examples.lean')} are frozen against feature-PR appends to eliminate merge conflicts ({_link_if_exists(root, '`DROPIN_SHARDING.md`', 'docs/tooling/DROPIN_SHARDING.md')}). Grep or read **this file** first so drop-in Lean kits, literature digests, and negative-result dead-ends are never cyber-invisible.",
        "",
        "## Quick Telemetry & Agent Pre-Flight Rules",
        "",
        f"- **Indexed Arsenal**: `{c['lean_modules']}` Lean 4.36.0 modules (`{c['pure_mathlib_lean_modules']}` `Pure-Mathlib` + `{c['grh_conditional_lean_modules']}` `GRH-Conditional`), `{c['cli_tools']}` CLIs, `{c['experiments']}` exact/numerical experiments, `{c['documents']}` guides/skills, `{c['literature_digests']}` audited literature digests, and `{c['dead_end_attempts']}` recorded attempt/dead-end writeups.",
        f"- **Stage Normalization**: Normalizes `{c['raw_stage_variants']}` historical `stage` strings across `docs/tool_catalog.json` + `docs/catalog.d/*.json` into **8 Canonical Battlespace Categories**.",
        f"- **Fast-Track Import Budget Rule**: Check each Lean kit's **Weight Tier** (`Light (<250L)` / `Medium (250-800L)` / `Heavy (>800L)` computed over its full transitive local closure) before importing. Never pull `GRH-Conditional` (`TwistedPrimeSumGRH` / upstream `Main`) or unnecessary `Heavy (>800L)` closures into a 30s Fast-Track pure-Mathlib subgoal; verify `.olean` budgets with {_link_if_exists(root, '`scripts/olean_budget.py`', 'scripts/olean_budget.py')}.",
        f"- **0-Token Sanity Gate**: Run `python3 scripts/audit_statements.py file <target.lean>` before spending tokens proving a potentially vacuous (`V1`–`V3`) or junk-value (`J1`–`J13`) statement (see {_link_if_exists(root, '`skills/goldbach-toolkit/SKILL.md`', 'skills/goldbach-toolkit/SKILL.md')} and {_link_if_exists(root, '`docs/JUNK_VALUES.md`', 'docs/JUNK_VALUES.md')}).",
        "",
        "## Battlespace Category Directory",
        "",
        "| # | Canonical Battlespace Category | 中文域界 | Lean Kits | CLIs & Exps | Docs |",
        "| :---: | :--- | :--- | ---: | ---: | ---: |",
    ]

    for cat in data["categories"]:
        idx = cat["index"]
        anchor = f"#cat-{idx}"
        lines.append(
            f"| `{idx}` | [{cat['title_en']}]({anchor}) | {cat['title_zh']} | "
            f"`{cat['lean_count']}` | `{cat['cli_count'] + cat['experiment_count']}` | `{cat['document_count']}` |"
        )

    # Prominent Top Section: Known Dead-Ends & Refuted Premises
    lines += [
        "",
        "---",
        "",
        "## Known Dead-Ends & Refuted Premises (Read Before Proving)",
        "",
        f"> **STOP & CHECK BEFORE PROVING**: Every row below documents a formally audited false cut, refuted intermediate premise (such as `MainTermPositive` being identically false in `rtb-inverse-window-geometry`), constant/exponent deficit, beyond-GRH equivalence, or single-file byte-capacity wall in {_link_if_exists(root, '`docs/attempts/`', 'docs/attempts/README.md')} and {_link_if_exists(root, '`docs/attempts/index.d/`', 'docs/attempts/index.d/README.md')}.",
        "",
        "| Obstruction Verdict | Task ID / Topic | Refuted Premise, Deficit & Quantitative Takeaway | Writeup & Shard |",
        "| :--- | :--- | :--- | :--- |",
    ]

    for att in data["dead_ends"]:
        task_label = ", ".join(f"`{tid}`" for tid in att["task_ids"][:2])
        if not task_label:
            task_label = _escape_md_cell(att["title"])[:64]
        summary_cell = _escape_md_cell(att["summary"])
        doc_link = rel_link_from_docs(att["path"])
        doc_name = PurePosixPath(att["path"]).parent.name if PurePosixPath(att["path"]).name.upper() == "README.MD" else PurePosixPath(att["path"]).name
        link_cell = f"[`{doc_name}`]({doc_link})" if (root / att["path"]).exists() else f"`{doc_name}`"
        if att.get("index_shard") and att["index_shard"] != att["path"] and (root / att["index_shard"]).exists():
            shard_link = rel_link_from_docs(att["index_shard"])
            link_cell += f" · [`card`]({shard_link})"
        lines.append(f"| **`{att['verdict']}`** | {task_label} | {summary_cell} | {link_cell} |")

    # Stage Normalization Reference Table
    lines += [
        "",
        "<details>",
        "<summary><strong>Stage String Normalization Table (raw catalog <code>stage</code> → 8 Canonical Categories)</strong></summary>",
        "",
        "| Raw `stage` | Entries | Default Canonical Category | Routed Categories (with Domain Refinement) |",
        "| :--- | ---: | :--- | :--- |",
    ]
    for row in data["stage_normalization"]:
        def_idx, def_en, _ = CATEGORY_META[row["default_category"]]
        routed_str = ", ".join(f"`#{CATEGORY_META[s][0]} {CATEGORY_META[s][1].split(',')[0]}`" for s in row["routed_categories"])
        lines.append(f"| `{row['raw_stage']}` | `{row['count']}` | `#{def_idx}` {def_en} | {routed_str} |")
    lines += ["", "</details>", ""]

    # Render each of the 8 Canonical Battlespace Categories
    for cat in data["categories"]:
        idx = cat["index"]
        slug = cat["slug"]
        lines += [
            "---",
            "",
            f"<a id=\"cat-{idx}\"></a>",
            "",
            f"## {idx}. {cat['title_en']} (`{cat['title_zh']}`)",
            "",
        ]

        lean_items = [e for e in cat["entries"] if e["kind"] == "lean"]
        other_items = [e for e in cat["entries"] if e["kind"] != "lean"]

        if lean_items:
            lines += [
                "### Verified Lean Modules",
                "",
                "| Module & Source | `import` Path | Axiom Tier | Import Weight & Local Closure | Key Exported Symbols | Summary |",
                "| :--- | :--- | :---: | :--- | :--- | :--- |",
            ]
            for m in lean_items:
                link_cell = (
                    f"[`{m['id']}`]({m['link_from_docs']})"
                    if m["exists_on_disk"]
                    else f"`{m['id']}`"
                )
                own_l = m["line_count"]
                clos_l = m["closure_lines"]
                dep_cnt = m["transitive_local_count"]
                depth = m["import_depth"]
                if dep_cnt == 0:
                    weight_cell = f"`{m['weight_tier']}` · {own_l}L · 0 local kits"
                else:
                    weight_cell = (
                        f"`{m['weight_tier']}` · {own_l}L ({clos_l}L closure, {dep_cnt} kit{'s' if dep_cnt != 1 else ''}, d={depth})"
                    )
                syms = ", ".join(f"`{_escape_md_cell(s)}`" for s in m["symbols"][:4]) or "—"
                summary_cell = _escape_md_cell(m["summary"])
                lines.append(
                    f"| {link_cell} | `import {m['import']}` | `{m['axiom_tier']}` | {weight_cell} | {syms} | {summary_cell} |"
                )
            lines.append("")

        if other_items:
            lines += [
                "### CLIs, Experiments & Reference Guides",
                "",
                "| ID & File | Kind | Raw Stage | Invocation / Summary |",
                "| :--- | :---: | :---: | :--- |",
            ]
            for e in other_items:
                link_cell = (
                    f"[`{e['id']}`]({e['link_from_docs']})"
                    if e["exists_on_disk"]
                    else f"`{e['id']}`"
                )
                summary_cell = _escape_md_cell(e["summary"])
                if e.get("argv"):
                    argv_str = " ".join(e["argv"])
                    summary_cell = f"`{_escape_md_cell(argv_str)}` — {summary_cell}"
                lines.append(f"| {link_cell} | `{e['kind']}` | `{e['raw_stage']}` | {summary_cell} |")
            lines.append("")

        if slug == "literature_dead_ends" and data["literature"]:
            lines += [
                f"### Audited Literature & Frontier Digests (`docs/literature/index.d/`, `{len(data['literature'])}` Shards)",
                "",
                "> Query programmatically with `python3 scripts/lit_index.py --query <term>` or `--barrier <B-id>` / `--module <KitName>`.",
                "",
                "| Entry ID & Digest | Year & Authors | Audit & Hypotheses | Linked Kits / Barriers | One-Line Takeaway & Applicability Caveat |",
                "| :--- | :--- | :---: | :--- | :--- |",
            ]
            for lit in data["literature"]:
                lit_id = str(lit.get("id", "")).strip()
                digest_rel = str(lit.get("digest_path") or "").replace("\\", "/").strip()
                shard_rel = str(lit.get("_shard_path") or f"docs/literature/index.d/{lit_id}.json").replace("\\", "/")
                if digest_rel and (root / digest_rel).is_file():
                    id_cell = f"[`{lit_id}`]({rel_link_from_docs(digest_rel)})"
                elif (root / shard_rel).is_file():
                    id_cell = f"[`{lit_id}`]({rel_link_from_docs(shard_rel)})"
                else:
                    id_cell = f"`{lit_id}`"

                year = str(lit.get("year") or "—")
                authors_raw = lit.get("authors") or []
                if isinstance(authors_raw, list) and authors_raw:
                    authors_short = ", ".join(str(a).split(",")[0] for a in authors_raw[:2])
                    if len(authors_raw) > 2:
                        authors_short += " et al."
                else:
                    authors_short = "—"
                author_cell = _escape_md_cell(f"{year} · {authors_short}")

                audit_obj = lit.get("audit") if isinstance(lit.get("audit"), dict) else {}
                tax_obj = lit.get("taxonomy") if isinstance(lit.get("taxonomy"), dict) else {}
                audit_status = str(audit_obj.get("status") or "UNAUDITED")
                hyps = ",".join(str(h) for h in (tax_obj.get("hypotheses") or [])[:2]) or "—"
                audit_cell = f"`{audit_status}` (`{_escape_md_cell(hyps)}`)"

                rel_mods = [str(m) for m in (tax_obj.get("related_toolkit_modules") or [])[:2]]
                rel_bars = [str(b).split("-")[0] for b in (tax_obj.get("related_barriers") or [])[:2]]
                links_tokens = [f"`{_escape_md_cell(tok)}`" for tok in [*rel_mods, *rel_bars] if tok]
                links_cell = ", ".join(links_tokens) or "—"

                takeaway = _escape_md_cell(str(lit.get("one_line_takeaway") or lit.get("title") or ""))[:220]
                lines.append(f"| {id_cell} | {author_cell} | {audit_cell} | {links_cell} | {takeaway} |")
            lines.append("")

    return "\n".join(lines).rstrip() + "\n"


# ---------------------------------------------------------------------------
# 5. CLI Entrypoint
# ---------------------------------------------------------------------------

def _resolve_out_path(root: Path, out_arg: Path | None) -> Path:
    if out_arg is None:
        return root / DEFAULT_OUT_REL
    if out_arg.is_absolute():
        return out_arg
    # When --out is default-like `docs/CATALOG_INDEX.md` and --root points to a repo, anchor under --root
    cwd_cand = Path.cwd() / out_arg
    root_cand = root / out_arg
    if root != REPO_ROOT.resolve() and (root_cand.parent.exists() or out_arg == DEFAULT_OUT_REL):
        return root_cand
    return cwd_cand


def build_parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(
        description="Build or check the deterministic unified battlespace catalog index (docs/CATALOG_INDEX.md)."
    )
    parser.add_argument(
        "--root",
        type=Path,
        default=REPO_ROOT,
        help="Repository root directory (default: repository root containing scripts/)",
    )
    parser.add_argument(
        "--out",
        type=Path,
        default=None,
        help="Markdown index path to write or check (default: <root>/docs/CATALOG_INDEX.md)",
    )
    parser.add_argument(
        "--check",
        action="store_true",
        help="Verify that --out exists with LF line endings and matches generated output byte-for-byte",
    )
    parser.add_argument(
        "--json",
        action="store_true",
        dest="emit_json",
        help="Emit the structured catalog index JSON payload to stdout",
    )
    return parser


def main(argv: list[str] | None = None) -> int:
    _configure_utf8_stdio()
    args = build_parser().parse_args(argv)
    root = args.root.resolve()
    if not root.is_dir():
        print(f"ERROR: repository root does not exist: {root}", file=sys.stderr)
        return 2

    out_path = _resolve_out_path(root, args.out)
    data = build_catalog_index_data(root)
    expected_md = render_catalog_index_markdown(data, root)
    expected_bytes = expected_md.encode("utf-8")

    if args.check:
        if not out_path.is_file():
            print(
                f"FAIL: catalog index missing at {out_path}. Run `python scripts/build_catalog_index.py`.",
                file=sys.stderr,
            )
            return 1
        actual_bytes = out_path.read_bytes()
        if b"\r" in actual_bytes:
            print(
                f"FAIL: {out_path} contains CRLF line endings; expected strict LF.",
                file=sys.stderr,
            )
            return 1
        if actual_bytes != expected_bytes:
            print(
                f"FAIL: {out_path} is out of date with repository state. "
                "Regenerate with `python scripts/build_catalog_index.py`.",
                file=sys.stderr,
            )
            return 1
        if args.emit_json:
            print(json.dumps(data, indent=2, ensure_ascii=False))
        else:
            c = data["counts"]
            print(
                f"PASS: {out_path.name} is byte-for-byte up-to-date "
                f"(lean={c['lean_modules']}, cli={c['cli_tools']}, exp={c['experiments']}, "
                f"doc={c['documents']}, lit={c['literature_digests']}, dead_ends={c['dead_end_attempts']})."
            )
        return 0

    if args.emit_json:
        if args.out is not None:
            out_path.parent.mkdir(parents=True, exist_ok=True)
            out_path.write_text(expected_md, encoding="utf-8", newline="\n")
        print(json.dumps(data, indent=2, ensure_ascii=False))
        return 0

    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_text(expected_md, encoding="utf-8", newline="\n")
    c = data["counts"]
    print(
        f"Wrote {out_path} "
        f"(categories={c['canonical_categories']}, lean={c['lean_modules']}, "
        f"cli={c['cli_tools']}, exp={c['experiments']}, doc={c['documents']}, "
        f"lit={c['literature_digests']}, dead_ends={c['dead_end_attempts']})."
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
