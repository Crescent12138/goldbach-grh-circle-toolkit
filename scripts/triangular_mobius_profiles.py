"""Exact rational finite-profile cancellation and barrier diagnostics.

All calculations are on finite abstract factor profiles, not prime statistics.
No external dependencies. A profile is a nonempty positive rational list of sum 1.
"""
from __future__ import annotations

import argparse
from collections import defaultdict
from fractions import Fraction as Q
import json
from typing import Callable, Sequence

Kernel = Callable[[Q, Q], Q]


def validate(profile: Sequence[Q]) -> tuple[Q, ...]:
    p = tuple(Q(x) for x in profile)
    if not p or any(x <= 0 for x in p) or sum(p) != 1:
        raise ValueError('profile must be nonempty, positive and sum to 1')
    return p


def half_cut(s: Q) -> Q:
    return Q(1) if s < 1 else Q(1, 2) if s == 1 else Q(0)


def signed_subset_sums(profile: Sequence[Q]) -> dict[Q, int]:
    """Aggregate alternating subset multiplicities; retain labelled factor signs."""
    counts = {Q(0): 1}
    for x in validate(profile):
        nxt: defaultdict[Q, int] = defaultdict(int, counts)
        for u, c in counts.items():
            nxt[u + x] -= c
        counts = {u: c for u, c in nxt.items() if c}
    return counts


def quadratic(u: Q, v: Q) -> Q:
    return 1 - u - v + 2*u*v


def linear(u: Q, v: Q) -> Q:
    return 1 - u - v


def product(u: Q, v: Q) -> Q:
    return u*v


def signed_weight(left: Sequence[Q], right: Sequence[Q], kernel: Kernel = quadratic,
                  *, truncated: bool = True) -> Q:
    a, b = signed_subset_sums(left), signed_subset_sums(right)
    return sum((ca*cb*kernel(u, v)*(half_cut(u+v) if truncated else 1)
                for u, ca in a.items() for v, cb in b.items()), Q(0))


def profile_response(a: Q, x: Q, g: Kernel = product) -> Q:
    """A_a(x)=B_a(x)-B_a(1-x); valid including all boundary ties."""
    a, x = Q(a), Q(x)
    if not 0 < a < 1 or not 0 <= x <= 1:
        raise ValueError('require 0 < a < 1 and 0 <= x <= 1')

    def b(v: Q) -> Q:
        return g(a, v)*half_cut(a+v) + g(1-a, v)*half_cut(1-a+v)

    return b(x)-b(1-x)


def two_three_weight(a: Q, x: Q, y: Q, g: Kernel = product) -> Q:
    a, x, y = Q(a), Q(x), Q(y)
    validate((a, 1-a))
    validate((x, y, 1-x-y))
    return profile_response(a, x, g)+profile_response(a, y, g)-profile_response(a, x+y, g)


def barrier_grid(k: int, g: Kernel = product) -> tuple[tuple[Q, ...], Q]:
    """Exact telescoping grid for symmetric G vanishing on axes.

    The caller supplies the kernel; no claim is made about arbitrary real functions
    from testing a grid. G(a,a)>0 implies at least one positive grid entry.
    """
    if k < 3:
        raise ValueError('k must be at least 3')
    a = Q(1, k)
    values = tuple(two_three_weight(a, Q(j, k), a, g) for j in range(1, k-1))
    return values, k*g(a, a)


def parse_rational(value: str) -> Q:
    """Convert malformed rationals into ordinary argparse usage errors."""
    try:
        return Q(value)
    except (ValueError, ZeroDivisionError) as exc:
        raise argparse.ArgumentTypeError(f'invalid rational: {value!r}') from exc


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest='mode', required=True)
    p = sub.add_parser('profile', help='compute exact truncated and full weights')
    p.add_argument('--left', nargs='+', required=True, type=parse_rational)
    p.add_argument('--right', nargs='+', required=True, type=parse_rational)
    b = sub.add_parser('barrier', help='compute telescoping grid for G=2uv')
    b.add_argument('--k', type=int, required=True)
    args = parser.parse_args(argv)
    try:
        if args.mode == 'profile':
            left, right = validate(args.left), validate(args.right)
            if len(left)+len(right) > 20:
                raise ValueError('CLI allows at most 20 labelled factors in total')
            out = {'kind': 'exact_rational_profile', 'factor_counts': [len(left), len(right)],
                   'quadratic': str(signed_weight(left, right)),
                   'full_quadratic': str(signed_weight(left, right, truncated=False)),
                   'linear': str(signed_weight(left, right, linear)),
                   'twice_uv': str(2*signed_weight(left, right, product))}
        else:
            if not 3 <= args.k <= 10000:
                raise ValueError('CLI requires 3 <= k <= 10000')
            values, expected = barrier_grid(args.k, lambda u,v: 2*u*v)
            out = {'kind': 'exact_rational_grid', 'k': args.k,
                   'sum': str(sum(values)), 'expected': str(expected),
                   'positive_indices': [j for j,v in enumerate(values, 1) if v > 0],
                   'weights': [str(v) for v in values]}
    except ValueError as exc:
        parser.error(str(exc))
    print(json.dumps(out, ensure_ascii=False, sort_keys=True))
    return 0


if __name__ == '__main__':
    raise SystemExit(main())
