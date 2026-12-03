#!/usr/bin/env python3
"""Generate Mathlib `primality` Lucas witnesses for finite-block Goldbach anchors.

Finite-interval Goldbach covers of the form
`n = (C - s) + (s + (n - C))` need
  * a certified prime anchor `C - s` (the large summand), and
  * a prime small summand below the block width.
This tool produces the Lean certificate for the first half: given a prime `p`, it
factors `p - 1`, finds a primitive root, and prints a
`primality (cert := .witnesses [.lucas { root := ..., primeFactors := [...] }])`
block.  The closure recursively certifies every prime factor of `p - 1` that is at
least `NORMNUM_BOUND`, because smaller factors are discharged by `norm_num`.

It is self-contained (deterministic Miller-Rabin + Pollard rho, no third-party
packages), so it can regenerate the certificates for the F03 block
(`lean/GoldbachCircleToolkit/FiniteBlockAnchorKit.lean`) and for any future
`C - s` anchor.

Usage
-----
    # Reproduce the four F03 anchors and print the ready-to-paste witness block
    python scripts/lucas_anchor_certificates.py --f03

    # Certify arbitrary anchors C - s for a fixed decimal base C
    python scripts/lucas_anchor_certificates.py --base 4000000000000000000 --offset 39221 --offset 651

    # Check only (exit code 1 on a composite / failed Lucas test)
    python scripts/lucas_anchor_certificates.py --f03 --check
"""
from __future__ import annotations

import argparse
import math
import random
import sys

NORMNUM_BOUND = 2 ** 10
SMALL_PRIMES = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    for p in SMALL_PRIMES:
        if n % p == 0:
            return n == p
    d, s = n - 1, 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in SMALL_PRIMES:
        x = pow(a, d, n)
        if x == 1 or x == n - 1:
            continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1:
                break
        else:
            return False
    return True


def _pollard(n: int, rng: random.Random) -> int:
    if n % 2 == 0:
        return 2
    if n % 3 == 0:
        return 3
    while True:
        c = rng.randrange(1, n)
        x = rng.randrange(0, n)
        y, d = x, 1
        while d == 1:
            x = (x * x + c) % n
            y = (y * y + c) % n
            y = (y * y + c) % n
            d = math.gcd(abs(x - y), n)
        if d != n:
            return d


def factorize(n: int, rng: random.Random, out: dict[int, int] | None = None) -> dict[int, int]:
    if out is None:
        out = {}
    if n == 1:
        return out
    if is_prime(n):
        out[n] = out.get(n, 0) + 1
        return out
    d = _pollard(n, rng)
    factorize(d, rng, out)
    factorize(n // d, rng, out)
    return out


def lucas_witness(p: int, rng: random.Random) -> tuple[int, list[int]]:
    """Return (root, sorted distinct prime factors of p - 1) or raise."""
    if not is_prime(p):
        raise ValueError(f"{p} is not prime")
    factors = sorted(factorize(p - 1, rng))
    for root in range(2, 10_000):
        if pow(root, p - 1, p) != 1:
            continue
        if all(pow(root, (p - 1) // q, p) != 1 for q in factors):
            return root, factors
    raise ValueError(f"no Lucas root below 10000 found for {p}")


def closure(primes: list[int], rng: random.Random) -> dict[int, tuple[int, list[int]]]:
    need: dict[int, tuple[int, list[int]]] = {}
    stack = list(primes)
    while stack:
        p = stack.pop()
        if p < NORMNUM_BOUND or p in need:
            continue
        root, factors = lucas_witness(p, rng)
        need[p] = (root, factors)
        stack.extend(q for q in factors if q >= NORMNUM_BOUND)
    return need


def lean_block(witnesses: dict[int, tuple[int, list[int]]]) -> str:
    lines = ["    .lucas { root := %d, primeFactors := [%s] }," %
             (root, ", ".join(str(q) for q in factors))
             for p, (root, factors) in sorted(witnesses.items())]
    return "\n".join(lines)


def lean_block_dag(primes: list[int], C: int, offsets: list[int], rng: random.Random) -> str:
    """One witness block per anchor, each carrying only its own closure (DAG reuse)."""
    blocks: list[str] = []
    for p in primes:
        if p < NORMNUM_BOUND:
            continue
        need = closure([p], rng)
        label = f"{C} - {C - p}" if C - p in offsets else str(p)
        blocks.append(f"-- anchor {label} ({len(need)} witnesses)")
        blocks.append(lean_block(need))
        blocks.append("")
    return "\n".join(blocks).rstrip("\n")


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--base", default=None, help="decimal base C (default: 4*10^18); mutually exclusive with --f03")
    parser.add_argument("--offset", action="append", default=[], type=int, help="anchor offset s, so that p = C - s")
    parser.add_argument("--prime", action="append", default=[], type=int, help="certify an explicit prime instead of C - s")
    parser.add_argument("--f03", action="store_true", help="shorthand for C = 4*10^18 and s in {39221, 14649, 8759, 651}")
    parser.add_argument("--seed", type=int, default=20261201, help="Pollard rho seed for reproducible output")
    parser.add_argument("--format", choices=["flat", "dag"], default="flat",
                        help="flat: one combined witness list; dag: one block per anchor with its own closure")
    parser.add_argument("--check", action="store_true", help="only verify primality / Lucas witnesses")
    args = parser.parse_args()

    rng = random.Random(args.seed)
    if args.f03 and (args.base is not None or args.offset):
        print("--f03 is mutually exclusive with --base / --offset", file=sys.stderr)
        return 2
    C = int(args.base) if args.base is not None else 4000000000000000000
    offsets = [39221, 14649, 8759, 651] if args.f03 else args.offset
    primes = list(args.prime) + [C - s for s in offsets]
    if not primes:
        print("nothing to certify (pass --f03, --offset or --prime)", file=sys.stderr)
        return 2

    for p in primes:
        if not is_prime(p):
            print(f"COMPOSITE {p}", file=sys.stderr)
            return 1
        lucas_witness(p, rng)  # raises if no root / bad factorisation
        print(f"prime {p}" + (f" = {C} - {C - p}" if C - p in offsets else ""), file=sys.stderr)

    witnesses = closure(primes, rng)
    print(f"-- {len(primes)} anchors, {len(witnesses)} Lucas witnesses (norm_num bound {NORMNUM_BOUND})",
          file=sys.stderr)
    if not args.check:
        if args.format == "dag":
            print(lean_block_dag(primes, C, offsets, rng))
        else:
            print(lean_block(witnesses))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
