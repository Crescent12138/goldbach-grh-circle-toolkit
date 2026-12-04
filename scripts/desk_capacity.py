#!/usr/bin/env python3
"""Submission-size budget for explicit-interval certificates.

An explicit certificate proves a bound on an interval ``[lo, hi]`` by shipping
one record per grid cell.  Its size therefore grows linearly with the span, and
the desk's 2 MiB per-file cap turns into a hard limit on the span a single
submission can cover.  This script measures that limit from a real certificate
and extrapolates it to a target interval.

Two modes:

    # measure an existing certificate and extrapolate to a target interval
    python scripts/desk_capacity.py measure --cert path/to/Cert.lean \
        --span 364830015504 640125255696 --target 1e12 1e13

    # pure budget arithmetic: max span one capped file can carry at a density
    python scripts/desk_capacity.py budget --density 1.3748e-6

    # ... and the size a target interval would need at that density
    python scripts/desk_capacity.py budget --density 1.3748e-6 --target 1e12 1e13

The script is offline and stdlib-only; it never executes the certificate.
Interval spans are exact; subtraction needing more than 10,000 working digits
is rejected instead of rounded. Density and budget ratios remain approximate.
"""
from __future__ import annotations

import argparse
import json
import math
import re
import sys
from decimal import Decimal, DecimalException, Inexact, InvalidOperation, localcontext
from pathlib import Path

CAP_BYTES = 2 * 1024 * 1024  # desk cap per submitted .lean file
MIB = 1024 * 1024
MAX_SPAN_PRECISION = 10_000  # Bound work when aligning widely separated exponents.

# A record is one grid cell of the certificate.  Both known frameworks put one
# grid definition per cell (``def u<n> := makeU ...`` / ``def r<n> := make3 ...``),
# so counting those definitions is the most reliable signal.
_GRID_DEF_RE = re.compile(
    r"(?m)^(?:private\s+)?(?:noncomputable\s+)?def\s+\w+\s*:=\s*make(?:U|3)\b"
)

# Fallback for files whose grid defs are generated or inlined: the known
# frameworks name the per-cell theorem ``sU<n>`` (psi walk) or ``stB<n>``
# (slot state); ``theorem <x> : Holds ...`` covers the generic shape.
_RECORD_RES = (
    re.compile(r"(?m)^theorem sU\d+"),
    re.compile(r"(?m)^theorem stB\d+"),
    re.compile(r"(?m)^theorem \w+ : Holds "),
)


def parse_number(text: str) -> Decimal:
    """Parse an exact number: ``123``, ``1_000``, ``1e12``, ``1.5E13``."""
    cleaned = text.strip().replace("_", "").replace(",", "")
    try:
        value = Decimal(cleaned)
    except InvalidOperation as exc:  # pragma: no cover - argparse reports it
        raise argparse.ArgumentTypeError(f"not a number: {text!r}") from exc
    if not value.is_finite():
        raise argparse.ArgumentTypeError(f"not a finite number: {text!r}")
    return value


def count_records(text: str) -> int | None:
    """Record count, or None when no known shape is present.

    Grid definitions (one per cell) win when present; otherwise fall back to the
    largest count over the theorem naming schemes.
    """
    grid = len(_GRID_DEF_RE.findall(text))
    if grid:
        return grid
    counts = [len(r.findall(text)) for r in _RECORD_RES]
    best = max(counts) if counts else 0
    return best or None


def _plain(value: Decimal) -> str:
    """Decimal as a plain positional string, never in exponent notation."""
    return format(value, "f")


def _exact_span(lo: Decimal, hi: Decimal) -> Decimal:
    """Subtract without rounding, preserving the caller's context and range."""
    with localcontext() as context:
        context.traps[Inexact] = True
        try:
            return hi - lo
        except Inexact:
            # Ignore zero's exponent: 0e-10001 needs no extra precision. Align
            # nonzero coefficients and leave room for an opposite-sign carry.
            nonzero = [value for value in (lo, hi) if value]
            precision = (max(value.adjusted() for value in nonzero)
                         - min(value.as_tuple().exponent for value in nonzero) + 2)
            if precision > MAX_SPAN_PRECISION:
                raise InvalidOperation from None
            context.prec = max(context.prec, precision)
            return hi - lo


def _finite(value: float, what: str, source: Decimal | None = None,
            over_hint: str = "use a smaller --density or a shorter --target",
            under_hint: str = "use a larger --density") -> float:
    """Reject values a strict JSON parser cannot read.

    ``Infinity``/``NaN`` are not JSON, and a positive ``Decimal`` that converts
    to ``0.0`` would make the output self-contradictory (zero density, nonzero
    bytes), so both are reported as range errors instead of being serialized.
    """
    if not math.isfinite(value):
        raise SystemExit(f"{what} overflows the JSON number range; {over_hint}")
    if source is not None and source > 0 and value == 0.0:
        raise SystemExit(f"{what} underflows the JSON number range; {under_hint}")
    return value


def measure(cert: Path, lo: Decimal, hi: Decimal, records: int | None) -> dict:
    if not cert.is_file():
        raise SystemExit(f"no such file: {cert}")
    data = cert.read_bytes()
    text = data.decode("utf-8", "replace")
    # The desk cap applies to the committed file (LF), not to a Windows
    # checkout (CRLF), so size the newline-normalized text.
    if "\r\n" in text:
        text = text.replace("\r\n", "\n")
    size = len(text.encode("utf-8"))
    if size == 0:
        raise SystemExit(f"certificate is empty: {cert}")
    try:
        span = _exact_span(lo, hi)
    except DecimalException:
        raise SystemExit("--span is outside the supported decimal range") from None
    if span <= 0:
        raise SystemExit("--span needs lo < hi")
    if records is not None and records <= 0:
        raise SystemExit("--records must be positive")
    if records is None:
        records = count_records(text)
    try:
        density = Decimal(size) / span
    except DecimalException:
        raise SystemExit("bytes per unit span overflows the supported decimal range; "
                         "use a larger --span") from None
    if density == 0:
        raise SystemExit("bytes per unit span underflows the supported decimal range; "
                         "use a smaller --span")
    result = {
        "cert": cert.name,
        "bytes": size,
        "span_lo": _plain(lo),
        "span_hi": _plain(hi),
        "span": _plain(span),
        "records": records,
        "bytes_per_span": _finite(float(density), "bytes per unit span", density,
                                  over_hint="use a larger --span",
                                  under_hint="use a smaller --span"),
    }
    if records:
        try:
            per_record = Decimal(size) / records
            span_record = span / records
        except DecimalException:
            raise SystemExit("record statistics are outside the supported decimal range") from None
        if per_record == 0 or span_record == 0:
            raise SystemExit("record statistics underflow the supported decimal range; "
                             "use a smaller --records")
        result["bytes_per_record"] = _finite(float(per_record), "bytes per record",
                                             per_record,
                                             over_hint="use a smaller --records",
                                             under_hint="use a smaller --records")
        result["span_per_record"] = _finite(float(span_record), "span per record",
                                            span_record,
                                            over_hint="use a smaller --span or a larger --records",
                                            under_hint="use a larger --span or a smaller --records")
    return result


def budget(density: Decimal, lo: Decimal | None = None,
           hi: Decimal | None = None,
           hints: dict[str, str] | None = None) -> dict:
    hints = hints or {}
    if density <= 0:
        raise SystemExit("--density must be positive")
    need_over = hints.get("need_over", "use a smaller --density or a shorter --target")
    density_out = _finite(float(density), "density", density,
                          over_hint=hints.get("density_over", "use a smaller --density"),
                          under_hint=hints.get("density_under", "use a larger --density"))
    try:
        max_span = Decimal(CAP_BYTES) / density
    except DecimalException:
        raise SystemExit("max span overflows the supported decimal range; "
                         "use a larger --density") from None
    if max_span == 0:
        raise SystemExit("max span underflows the supported decimal range; "
                         "use a larger --density")
    result = {
        "density_bytes_per_span": density_out,
        "cap_bytes": CAP_BYTES,
        "cap_mib": CAP_BYTES / MIB,
        # Longest span a single capped file can carry at this density.
        "max_span": _plain(max_span),
    }
    if lo is None or hi is None:
        return result
    try:
        span = _exact_span(lo, hi)
    except DecimalException:
        raise SystemExit("--target is outside the supported decimal range") from None
    if span <= 0:
        raise SystemExit("--target needs lo < hi")
    try:
        need = density * span
    except DecimalException:
        raise SystemExit("the target span is too large to compute exactly") from None
    if need == 0:
        raise SystemExit("required bytes underflow the supported decimal range; "
                         "use a larger --density or a longer --target")
    result.update({
        "target_lo": _plain(lo),
        "target_hi": _plain(hi),
        "target_span": _plain(span),
        "required_bytes": _finite(float(need), "required bytes", need, over_hint=need_over),
        "required_mib": _finite(float(need / MIB), "required MiB", need / MIB, over_hint=need_over),
        "over_cap": _finite(float(need / CAP_BYTES), "over-cap ratio", need / CAP_BYTES,
                            over_hint=need_over),
    })
    return result


def _fmt(value: float) -> str:
    return f"{value:,.4g}" if abs(value) < 1e5 else f"{value:,.1f}"


def _fmt_span(value: str) -> str:
    """Format a plain span string; keep it exact if it does not fit a float."""
    as_float = float(value)
    return _fmt(as_float) if math.isfinite(as_float) else value


def print_measure(result: dict) -> None:
    print(f"certificate        : {result['cert']}")
    print(f"file size          : {result['bytes']:,} B")
    print(f"covered interval   : [{result['span_lo']}, {result['span_hi']}]")
    print(f"span               : {_fmt_span(result['span'])}")
    if result.get("records"):
        print(f"records            : {result['records']:,}")
        print(f"bytes per record   : {result['bytes_per_record']:.2f} B")
        print(f"span per record    : {_fmt(result['span_per_record'])}")
    print(f"bytes per unit span: {result['bytes_per_span']:.4e}")


def print_budget(result: dict) -> None:
    print(f"density            : {result['density_bytes_per_span']:.4e} B per unit of x")
    print(f"cap                : {result['cap_mib']:.0f} MiB")
    print(f"max span under cap : {_fmt_span(result['max_span'])}")
    if "target_span" not in result:
        return
    print(f"target interval    : [{result['target_lo']}, {result['target_hi']}]")
    print(f"target span        : {_fmt_span(result['target_span'])}")
    print(f"required size      : {_fmt(result['required_mib'])} MiB "
          f"({_fmt(result['required_bytes'])} B)")
    print(f"over cap           : {result['over_cap']:.2f}x")


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    common = argparse.ArgumentParser(add_help=False)
    common.add_argument("--json", action="store_true", help="emit JSON on stdout")
    sub = parser.add_subparsers(dest="mode", required=True)

    p_measure = sub.add_parser("measure", parents=[common],
                               help="measure a certificate and extrapolate")
    p_measure.add_argument("--cert", type=Path, required=True)
    p_measure.add_argument("--span", nargs=2, type=parse_number, required=True,
                           metavar=("LO", "HI"), help="interval the certificate covers")
    p_measure.add_argument("--records", type=int, default=None,
                           help="record count (default: count makeU/make3 grid "
                                "defs, else sU/stB/Holds theorems)")
    p_measure.add_argument("--target", nargs=2, type=parse_number, default=None,
                           metavar=("LO", "HI"), help="interval to extrapolate to")

    p_budget = sub.add_parser("budget", parents=[common],
                              help="size budget from a known density")
    p_budget.add_argument("--density", type=parse_number, required=True,
                          help="bytes per unit of x")
    p_budget.add_argument("--target", nargs=2, type=parse_number, default=None,
                          metavar=("LO", "HI"),
                          help="optional interval to size; without it only the "
                               "max span under the cap is reported")

    args = parser.parse_args(argv)

    if args.mode == "measure":
        measured = measure(args.cert, args.span[0], args.span[1], args.records)
        out = {"measure": measured}
        if args.target:
            out["budget"] = budget(Decimal(measured["bytes"]) / Decimal(measured["span"]),
                                   args.target[0], args.target[1],
                                   hints={
                                       "density_over": "use a larger --span",
                                       "density_under": "use a smaller --span",
                                       "need_over": "use a shorter --target",
                                   })
        if args.json:
            print(json.dumps(out, indent=2, allow_nan=False))
        else:
            print_measure(measured)
            if "budget" in out:
                print()
                print_budget(out["budget"])
        return 0

    lo, hi = args.target if args.target else (None, None)
    out = budget(args.density, lo, hi)
    if args.json:
        print(json.dumps(out, indent=2, allow_nan=False))
    else:
        print_budget(out)
    return 0


if __name__ == "__main__":
    sys.exit(main())
