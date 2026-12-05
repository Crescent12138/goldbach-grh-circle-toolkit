#!/usr/bin/env python3
"""Offline .olean 512 MiB fsize budget estimator, binary size checker, and audit snippet CLI.

Authoritative verification environments (e.g. isolated replay / Jenkins workers) enforce a
512 MiB per-artifact `fsize` / `.olean` ceiling in addition to the 2 MiB `.lean` source limit.
Large proof tables that fit cleanly under 2 MiB in source form can exceed 512 MiB in `.olean`
image size if sparse high bit-planes are interleaved across fixed-width lanes.

Three offline stdlib subcommands:
  * check   -- inspect a compiled `.olean` file against the 512 MiB cap;
  * budget  -- estimate `.olean` footprint under raw vs 3-bit transposed (`record`),
               raw-tail (`recordRaw`), and 1-bit bit-plane layouts from per-page bit-widths;
  * snippet -- print a ready-to-run Lean 4.36.0 literal-byte environment audit snippet.
"""
from __future__ import annotations

import argparse
import json
import math
import re
import sys
from pathlib import Path

MIB = 1024 * 1024
DEFAULT_CAP_BYTES = 512 * MIB  # 536,870,912 bytes
DEFAULT_PAGE_BITS = 262_144
DEFAULT_CHUNK_BITS = 4_096
DEFAULT_BASE_MIB = 40.0
DEFAULT_SLOT_BITS = 8

_IDENT_RE = re.compile(r"^[A-Za-z_][A-Za-z0-9_'.]*$")


def _positive_int(text: str) -> int:
    try:
        value = int(text)
    except ValueError as exc:
        raise argparse.ArgumentTypeError(f"expected integer, got {text!r}") from exc
    if value <= 0:
        raise argparse.ArgumentTypeError(f"expected positive integer, got {value}")
    return value


def _nonneg_int(text: str) -> int:
    try:
        value = int(text)
    except ValueError as exc:
        raise argparse.ArgumentTypeError(f"expected integer, got {text!r}") from exc
    if value < 0:
        raise argparse.ArgumentTypeError(f"expected non-negative integer, got {value}")
    return value


def _finite_float(text: str, *, positive: bool = False, nonneg: bool = False) -> float:
    try:
        value = float(text)
    except ValueError as exc:
        raise argparse.ArgumentTypeError(f"expected finite float, got {text!r}") from exc
    if not math.isfinite(value):
        raise argparse.ArgumentTypeError(f"non-finite float rejected: {text!r}")
    if positive and value <= 0.0:
        raise argparse.ArgumentTypeError(f"expected > 0, got {value}")
    if nonneg and value < 0.0:
        raise argparse.ArgumentTypeError(f"expected >= 0, got {value}")
    return value


def _parse_widths(text: str) -> list[int]:
    parts = [p.strip() for p in text.split(",") if p.strip()]
    if not parts:
        raise ValueError("--widths must be a non-empty comma-separated list of non-negative integers")
    widths: list[int] = []
    for p in parts:
        w = int(p)
        if w < 0:
            raise ValueError(f"bit-width cannot be negative: {w}")
        widths.append(w)
    return widths


def check_olean(olean_path: Path, cap_bytes: int = DEFAULT_CAP_BYTES, warn_ratio: float = 0.85) -> dict:
    """Measure an `.olean` file against `cap_bytes` and classify pass / warn / fail."""
    if cap_bytes <= 0:
        raise ValueError(f"cap_bytes must be positive, got {cap_bytes}")
    if not math.isfinite(warn_ratio) or not (0.0 < warn_ratio <= 1.0):
        raise ValueError(f"warn_ratio must be in (0, 1], got {warn_ratio}")
    if not olean_path.exists():
        raise FileNotFoundError(f".olean artifact not found: {olean_path}")
    if not olean_path.is_file():
        raise IsADirectoryError(f".olean path is not a regular file: {olean_path}")

    size_bytes = olean_path.stat().st_size
    ratio = size_bytes / cap_bytes
    headroom_bytes = cap_bytes - size_bytes
    within_cap = size_bytes <= cap_bytes
    status = "FAIL" if not within_cap else ("WARN" if ratio >= warn_ratio else "PASS")
    return {
        "mode": "check",
        "path": str(olean_path),
        "size_bytes": size_bytes,
        "size_mib": round(size_bytes / MIB, 2),
        "cap_bytes": cap_bytes,
        "cap_mib": round(cap_bytes / MIB, 2),
        "headroom_bytes": headroom_bytes,
        "headroom_mib": round(headroom_bytes / MIB, 2),
        "utilization_pct": round(ratio * 100.0, 2),
        "within_cap": within_cap,
        "status": status,
    }


def estimate_budget(
    *,
    lanes: int,
    residues: int,
    widths: list[int],
    page_bits: int = DEFAULT_PAGE_BITS,
    chunk_bits: int = DEFAULT_CHUNK_BITS,
    slot_bits: int | None = None,
    base_mib: float = DEFAULT_BASE_MIB,
    cap_bytes: int = DEFAULT_CAP_BYTES,
    tail_fill: float | None = None,
) -> dict:
    """Estimate compiled `.olean` size (in bytes / MiB) under four packing layouts.

    Models raw literal payload bytes (`bits / 8` for GMP/Lean serialized natural words),
    per-page AST/tree framing overhead scaled from `chunk_bits`, and constant environment/proof
    overhead `base_mib`. Zero bit-planes collapse to empty/tiny leaves in transposed layouts,
    and `transposed_raw_tail` further omits 3-bit tuple framing on partial last pages.
    """
    if lanes <= 0 or residues <= 0 or page_bits <= 0 or chunk_bits <= 0 or cap_bytes <= 0:
        raise ValueError("lanes, residues, page_bits, chunk_bits, and cap_bytes must be positive")
    if not widths:
        raise ValueError("widths cannot be empty")
    if not math.isfinite(base_mib) or base_mib < 0.0:
        raise ValueError(f"base_mib must be finite and >= 0, got {base_mib}")

    max_w = max(widths)
    eff_slot = slot_bits if slot_bits is not None else max(DEFAULT_SLOT_BITS, max_w)
    if eff_slot <= 0:
        raise ValueError("slot_bits must be positive")
    if any(w < 0 or w > eff_slot for w in widths):
        raise ValueError(f"all widths must lie in [0, {eff_slot}]")

    total_logical_bits = lanes * residues * eff_slot
    if len(widths) == 1:
        num_pages = max(1, math.ceil(total_logical_bits / page_bits))
        page_widths = [widths[0]] * num_pages
        rem_bits = total_logical_bits % page_bits
        auto_fill = (rem_bits / page_bits) if rem_bits else 1.0
    else:
        page_widths = list(widths)
        num_pages = len(page_widths)
        auto_fill = 1.0

    fill = auto_fill if tail_fill is None else tail_fill
    if not math.isfinite(fill) or not (0.0 < fill <= 1.0):
        raise ValueError(f"tail_fill must be in (0, 1], got {fill}")

    base_bytes = int(round(base_mib * MIB))
    page_bytes_full = page_bits / 8.0
    chunks_per_page = max(1.0, page_bits / chunk_bits)

    # Empirical .olean metadata overhead per page/T3/chunk node (~64 B per chunk node + ~4 KiB per Book page).
    per_page_tuple_bytes = 4_096.0 + 64.0 * chunks_per_page
    per_plane_meta_bytes = 512.0 + 64.0 * (chunks_per_page / max(eff_slot, 1))

    # 1. Raw unpacked (full slot width per entry, no zero bit-plane collapse).
    raw_data_bytes = 0.0
    for idx, w in enumerate(page_widths):
        frac = fill if idx == num_pages - 1 else 1.0
        raw_data_bytes += page_bytes_full * frac if w > 0 else 8.0
    raw_total = base_bytes + int(round(raw_data_bytes + num_pages * 512.0))

    # 2. 3-bit transposed Book (`record`): each page has T3 (8 leaves). Nonzero planes scale as ceil_group / 3.
    # Modeling 3-bit group occupancy or fine plane sparsity across `eff_slot` bits:
    t3_data_bytes = 0.0
    for idx, w in enumerate(page_widths):
        sparsity = min(w, eff_slot) / eff_slot
        # Full pages and transposed `.last` tail both allocate a full T3 page shape at compressed bit-plane width.
        t3_data_bytes += page_bytes_full * sparsity + per_page_tuple_bytes
    t3_total = base_bytes + int(round(t3_data_bytes))

    # 3. 3-bit transposed + sub-page `.lastRaw` tail (`recordRaw`): last page omits partial padding & T3 framing.
    raw_tail_data_bytes = 0.0
    for idx, w in enumerate(page_widths):
        sparsity = min(w, eff_slot) / eff_slot
        if idx < num_pages - 1:
            raw_tail_data_bytes += page_bytes_full * sparsity + per_page_tuple_bytes
        else:
            raw_tail_data_bytes += (page_bytes_full * fill * sparsity) + 512.0
    raw_tail_total = base_bytes + int(round(raw_tail_data_bytes))

    # 4. 1-bit bit-plane transposed: best data density, extra leaf-tree node framing.
    bit1_data_bytes = 0.0
    for idx, w in enumerate(page_widths):
        frac = fill if idx == num_pages - 1 else 1.0
        active_planes = min(w, eff_slot)
        plane_bytes = (page_bytes_full * frac / eff_slot) * active_planes
        bit1_data_bytes += plane_bytes + active_planes * per_plane_meta_bytes
    bit1_total = base_bytes + int(round(bit1_data_bytes))

    def _entry(total_bytes: int) -> dict:
        return {
            "bytes": total_bytes,
            "mib": round(total_bytes / MIB, 2),
            "within_cap": total_bytes <= cap_bytes,
            "margin_mib": round((cap_bytes - total_bytes) / MIB, 2),
            "utilization_pct": round(total_bytes / cap_bytes * 100.0, 2),
        }

    layouts = {
        "raw": _entry(raw_total),
        "transposed_3bit": _entry(t3_total),
        "transposed_raw_tail": _entry(raw_tail_total),
        "transposed_1bit": _entry(bit1_total),
    }
    passing = [name for name, info in layouts.items() if info["within_cap"]]
    recommended = min(passing, key=lambda k: layouts[k]["bytes"]) if passing else min(
        layouts, key=lambda k: layouts[k]["bytes"]
    )

    return {
        "mode": "budget",
        "inputs": {
            "lanes": lanes,
            "residues": residues,
            "page_bits": page_bits,
            "chunk_bits": chunk_bits,
            "slot_bits": eff_slot,
            "num_pages": num_pages,
            "page_widths": page_widths,
            "tail_fill": round(fill, 4),
            "base_mib": base_mib,
            "cap_bytes": cap_bytes,
            "cap_mib": round(cap_bytes / MIB, 2),
        },
        "layouts": layouts,
        "recommended": recommended,
        "raw_tail_savings_mib": round((t3_total - raw_tail_total) / MIB, 2),
    }


def build_audit_snippet(module_name: str, min_val: int = 1_000_000) -> str:
    """Return a Lean 4.36.0 environment literal-byte audit snippet for `module_name`."""
    mod = module_name.strip()
    if not mod or not all(_IDENT_RE.match(part) for part in mod.split(".")):
        raise ValueError(f"invalid Lean module identifier: {module_name!r}")
    if min_val < 0:
        raise ValueError(f"min_val must be non-negative, got {min_val}")

    lines = [
        f"import Lean",
        f"import {mod}",
        "",
        "open Lean in",
        "#eval show CoreM Unit from do",
        "  let env ← getEnv",
        "  let mut totalHexChars : Nat := 0",
        "  let mut largeConsts : Nat := 0",
        "  for (name, cinfo) in env.constants.toList do",
        "    if let some val := cinfo.value? then",
        "      let mut hexChars : Nat := 0",
        "      let mut seen : Bool := false",
        "      val.forEach fun",
        f"        | .lit (.natVal n) => if n ≥ {min_val} then",
        "            hexChars := hexChars + (Nat.toDigits 16 n).length",
        "            seen := true",
        "        | _ => pure ()",
        "      if seen then",
        "        largeConsts := largeConsts + 1",
        "        totalHexChars := totalHexChars + hexChars",
        "        IO.println s!\"{name}: ~{hexChars / 2} literal bytes ({hexChars} hex chars)\"",
        "  IO.println s!\"SUMMARY decls={largeConsts} approx_lit_bytes={totalHexChars / 2}\"",
    ]
    return "\n".join(lines) + "\n"


def _format_check(res: dict) -> str:
    return (
        f"[{res['status']}] {res['path']}: {res['size_mib']:.2f} MiB ({res['size_bytes']:,} B) / "
        f"{res['cap_mib']:.2f} MiB cap ({res['utilization_pct']:.2f}%, "
        f"headroom {res['headroom_mib']:+.2f} MiB)"
    )


def _format_budget(res: dict) -> str:
    inp = res["inputs"]
    lines = [
        (
            f"Olean Budget: {inp['num_pages']} pages (page_bits={inp['page_bits']}, "
            f"slot_bits={inp['slot_bits']}, tail_fill={inp['tail_fill']}), "
            f"base={inp['base_mib']:.1f} MiB, cap={inp['cap_mib']:.1f} MiB"
        ),
        f"Widths: {inp['page_widths']}",
    ]
    for name, info in res["layouts"].items():
        tag = "OK" if info["within_cap"] else "OVER"
        lines.append(
            f"  - {name:20s}: {info['mib']:7.2f} MiB ({info['utilization_pct']:5.1f}% of cap, "
            f"margin {info['margin_mib']:+7.2f} MiB) [{tag}]"
        )
    lines.append(
        f"Recommended: {res['recommended']} "
        f"(raw-tail savings vs full transposed last page: {res['raw_tail_savings_mib']:+.2f} MiB)"
    )
    return "\n".join(lines)


def build_parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(
        description="Offline .olean 512 MiB budget estimator, size checker, and Lean audit snippet generator."
    )
    sub = parser.add_subparsers(dest="command", required=True)

    p_chk = sub.add_parser("check", help="Check a compiled .olean file against the 512 MiB cap.")
    p_chk.add_argument("--olean", type=Path, required=True, help="Path to the .olean artifact.")
    p_chk.add_argument("--cap-bytes", type=_positive_int, default=DEFAULT_CAP_BYTES, help="Maximum bytes (default 536870912).")
    p_chk.add_argument(
        "--warn-ratio",
        type=lambda s: _finite_float(s, positive=True),
        default=0.85,
        help="Warning utilization threshold in (0, 1] (default 0.85).",
    )
    p_chk.add_argument("--json", action="store_true", help="Emit JSON output.")

    p_bdg = sub.add_parser("budget", help="Estimate .olean byte footprint across bit-plane packing layouts.")
    p_bdg.add_argument("--lanes", type=_positive_int, required=True, help="Number of cells/lanes per residue.")
    p_bdg.add_argument("--residues", type=_positive_int, required=True, help="Number of coprime residue channels.")
    p_bdg.add_argument("--widths", type=str, required=True, help="Comma-separated max active bit-width(s), e.g. 6,6,5,3.")
    p_bdg.add_argument("--page-bits", type=_positive_int, default=DEFAULT_PAGE_BITS, help="Page bit size (default 262144).")
    p_bdg.add_argument("--chunk-bits", type=_positive_int, default=DEFAULT_CHUNK_BITS, help="Leaf chunk bits (default 4096).")
    p_bdg.add_argument("--slot-bits", type=_positive_int, default=None, help="Unpacked lane width in bits (default max(8, max(widths))).")
    p_bdg.add_argument(
        "--base-mib",
        type=lambda s: _finite_float(s, nonneg=True),
        default=DEFAULT_BASE_MIB,
        help="Fixed Mathlib/proof .olean overhead in MiB (default 40.0).",
    )
    p_bdg.add_argument("--cap-bytes", type=_positive_int, default=DEFAULT_CAP_BYTES, help="Maximum bytes (default 536870912).")
    p_bdg.add_argument(
        "--tail-fill",
        type=lambda s: _finite_float(s, positive=True),
        default=None,
        help="Last-page occupancy fraction in (0, 1].",
    )
    p_bdg.add_argument("--json", action="store_true", help="Emit JSON output.")

    p_snp = sub.add_parser("snippet", help="Print a Lean 4.36.0 #eval .olean literal-byte audit snippet.")
    p_snp.add_argument("--module", type=str, required=True, help="Target Lean module name.")
    p_snp.add_argument("--min-val", type=_nonneg_int, default=1_000_000, help="Minimum Nat literal to inspect (default 1000000).")
    return parser


def main(argv: list[str] | None = None) -> int:
    args = build_parser().parse_args(argv)
    try:
        if args.command == "check":
            res = check_olean(args.olean, cap_bytes=args.cap_bytes, warn_ratio=args.warn_ratio)
            print(json.dumps(res, indent=2) if args.json else _format_check(res))
            return 0 if res["within_cap"] else 1
        if args.command == "budget":
            widths = _parse_widths(args.widths)
            res = estimate_budget(
                lanes=args.lanes,
                residues=args.residues,
                widths=widths,
                page_bits=args.page_bits,
                chunk_bits=args.chunk_bits,
                slot_bits=args.slot_bits,
                base_mib=args.base_mib,
                cap_bytes=args.cap_bytes,
                tail_fill=args.tail_fill,
            )
            print(json.dumps(res, indent=2) if args.json else _format_budget(res))
            return 0 if res["layouts"][res["recommended"]]["within_cap"] else 1
        if args.command == "snippet":
            print(build_audit_snippet(args.module, min_val=args.min_val), end="")
            return 0
    except (ValueError, OSError) as exc:
        print(f"ERROR: {exc}", file=sys.stderr)
        return 2
    return 2


if __name__ == "__main__":
    raise SystemExit(main())
