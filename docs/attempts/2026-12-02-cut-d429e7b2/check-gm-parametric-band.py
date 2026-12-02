"""Rational test of a proposed cyclotomic error bound, independently of its derivation.

This checks only the displayed majorant. It does not certify the conversion of the
Grenié–Molteni Chebotarev theorem to the Goldbach arithmetic progression sum.
"""
from fractions import Fraction as F
from functools import cache
from math import gcd, isqrt
from pathlib import Path
import runpy

log_bounds = runpy.run_path(str(Path(__file__).with_name("ap-low-height-rationals.py")))["log_endpoints"]
UNIT = 10**12
PI_LO = F("3.141592")
LOG_PI_LO = log_bounds(3141592)[0] - log_bounds(1000000)[1]


@cache
def invariants(q):
    phi = sum(gcd(a, q) == 1 for a in range(q))
    prime_factors = [p for p in range(2, q+1) if q % p == 0 and
                     all(p % j for j in range(2, isqrt(p)+1))]
    disc_hi = log_bounds(q)[1] - sum(log_bounds(p)[0]/(p-1) for p in prime_factors)
    return phi, disc_hi


def interval(q, lo, hi):
    n, d = invariants(q)
    s = isqrt(lo)
    inv_t = F(4*n, s)
    log_x = log_bounds(hi)[1]
    u = log_x/2 - log_bounds(8*n)[0] - LOG_PI_LO
    assert s > 26*n and u > 0 and d > 0
    special = F(".751") if n == 2 else F(0)
    estimate = (d*(u/PI_LO + F("1.704") + F("1.858")*inv_t + F("1.075")/s)
                + u*u/(2*PI_LO) + (2/PI_LO + F("1.858")*inv_t)*u
                - F("1.633") + F("7.729")*inv_t + 4
                + (F("7.834") + F("3.779")*inv_t - special)/n + (7*log_x + 12)/s)
    budget = s/(3360*log_x)
    return budget - estimate, estimate, budget


def main():
    width = UNIT//10
    records = {}
    for lo in range(12*UNIT, 41*UNIT, width):
        records[lo] = {q: interval(q, lo, lo+width) for q in range(3, 106)}
    for start in (12, 13, 14):
        failed = sorted({q for lo,row in records.items() if lo >= start*UNIT
                         for q, (margin, _, _) in row.items() if margin <= 0})
        print(f"from {start}e12: {103-len(failed)}/103 numerical majorants fit; exceptional q={failed}")
    tight = min((values[0],q,lo,values[1],values[2]) for lo,row in records.items()
                if lo >= 14*UNIT for q,values in row.items())
    margin, q, lo, upper, lower = tight
    print(f"tightest q={q}, x=[{lo},{lo+width}], upper={float(upper):.6f}, "
          f"allowed={float(lower):.6f}, margin={float(margin):.6f} (per sqrt(x))")
    assert margin > 0


if __name__ == "__main__":
    main()
