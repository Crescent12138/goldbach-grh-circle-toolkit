#!/usr/bin/env python3
"""Quantitative negative result: the verified Abel bridge cannot deliver
`L-goldbach-mertens-mid-range-upper`.

Task statement (frozen, platform `movan.tech/goldbach`, 65 pt):

    let M0 := eulerMascheroniConstant + sum'_p (log (1 - 1/p) + 1/p)
    forall x, exp 10 < x -> x <= 10^12 ->
        sum_{p < ceil x, p prime} 1/p <= log (log x) + M0 + 2 / (sqrt x * log x)

The verified community module `Conjectures.Goldbach.MertensAbelBridge` reduces
any such statement to a theta error envelope E on an interval [x0, x]:

    |sum_{x0 < p <= x} 1/p - (loglog x - loglog x0)|
      <= E x / (x log x) + E x0 / (x0 log x0)
         + integral_{x0}^{x} E t * (log t + 1) / (t^2 * (log t)^2) dt

This script shows that route is *structurally* unable to close the task:
the endpoint term E x0 / (x0 log x0) alone already consumes a fixed share of
the decreasing target envelope 2 / (sqrt x log x), so no E of size c*sqrt(t)
(which is what the platform's verified psi/theta bounds actually supply)
can fit, for any x0 < x.

Reproduce:  python abel_bridge_gap.py
Requires:   Python 3.10+ with scipy (or fall back to the closed-form notes below).
"""

from __future__ import annotations

import math


def budget(x: float) -> float:
    """Target envelope 2 / (sqrt x * log x) of the task statement."""
    return 2.0 / (math.sqrt(x) * math.log(x))


def _integral_sqrt_weight(x0: float, x: float) -> float:
    """int_{x0}^{x} sqrt(t) * (log t + 1) / (t^2 log^2 t) dt, via scipy."""
    from scipy.integrate import quad  # local import: optional dependency

    f = lambda t: math.sqrt(t) * (math.log(t) + 1.0) / (t * t * math.log(t) ** 2)
    val, _ = quad(f, x0, x, limit=400)
    return val


def bridge_error(c: float, x0: float, x: float) -> float:
    """Abel-bridge error bound when |theta t - t| <= c * sqrt(t) on [x0, x]."""
    endpoint_x = c * math.sqrt(x) / (x * math.log(x))
    endpoint_x0 = c * math.sqrt(x0) / (x0 * math.log(x0))
    integral = c * _integral_sqrt_weight(x0, x)
    return endpoint_x + endpoint_x0 + integral


def tail_error(c: float, x: float) -> float:
    """Tail route: int_{x}^{inf} c sqrt(t) (log t + 1)/(t^2 log^2 t) dt."""
    from scipy.integrate import quad

    f = lambda t: c * math.sqrt(t) * (math.log(t) + 1.0) / (t * t * math.log(t) ** 2)
    val, _ = quad(f, x, math.inf, limit=500)
    return val


def max_fitting_c(x0: float, x: float, iters: int = 80) -> float:
    """Largest c such that the Abel bridge fits the target budget."""
    lo, hi = 0.0, 1.0
    if bridge_error(hi, x0, x) <= budget(x):
        return hi
    for _ in range(iters):
        mid = 0.5 * (lo + hi)
        if bridge_error(mid, x0, x) <= budget(x):
            lo = mid
        else:
            hi = mid
    return lo


def main() -> int:
    print("TABLE 1 - Abel bridge with E(t) = 0.94 sqrt(t) vs target 2/(sqrt x log x)")
    print(f"{'x0':>10} {'x':>10} {'bridge err':>13} {'budget':>13} {'ratio':>8}")
    for x0, x in [
        (1e6, 1e9),
        (1e9, 1e10),
        (1e10, 1e11),
        (1e10, 1e12),
        (1e11, 1e12),
        (1e9, 1e12),
    ]:
        err, bud = bridge_error(0.94, x0, x), budget(x)
        print(f"{x0:>10.0e} {x:>10.0e} {err:>13.4e} {bud:>13.4e} {err / bud:>8.2f}")

    print()
    print("TABLE 2 - largest c that still fits, bridging 1e10 -> 1e12")
    c_max = max_fitting_c(1e10, 1e12)
    print(f"  c_max = {c_max:.5f}   (the verified bounds give 0.94, i.e. {0.94 / c_max:.1f}x too weak)")

    print()
    print("TABLE 3 - tail route int_x^inf, which does fit")
    for x in (1e10, 1e11, 1e12):
        tail, bud = tail_error(0.94, x), budget(x)
        print(f"  x={x:>6.0e}  correction={tail:.3e}  budget={bud:.3e}  ratio={tail / bud:.2e}")

    print()
    print("WHY the interval bridge cannot work:")
    print("  endpoint term E(x0)/(x0 log x0) = c/(sqrt(x0) log x0)")
    print("  is *larger* than c/(sqrt(x) log x) because x0 < x and f(t)=1/(sqrt t log t) decreases.")
    print("  The budget 2/(sqrt x log x) shrinks as x grows, so the fixed endpoint share")
    print("  grows in relative terms.  Only a *tail* identity (integrating to +inf,")
    print("  where the endpoint at infinity vanishes) can absorb a sqrt-sized error.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
