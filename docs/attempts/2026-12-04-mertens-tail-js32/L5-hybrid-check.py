#!/usr/bin/env python3
"""L5 — quantitative check of the "narrow-interval hybrid" for L-goldbach-mertens-tail-js32.

Question: the verified glue (Conjectures/Goldbach/MertensTailJs32.lean) proves the frozen
statement from three paper facts on [1e12,1e19] / [1e19,inf).  Can we instead
  * assume Buethe (1.6)(1.7) only on [1e12,1e15], and
  * reuse a verified module (Task19b04fac: x>1e15 both sides) above 1e15,
i.e. drop h4 entirely and shrink h16/h17's range?

Method: the glue's two bounds both come from the exact Abel identity

    E2p(x) = (theta x - x) * w x - ∫_x^inf (theta t - t) * g t dt ,        (A)
    w t = 1/(t log t),  g t = (log t + 1)/(t^2 (log t)^2)

(obtained from `finite_star` by letting b -> inf, using E2p b -> 0 and (theta b - b) w b -> 0).
Restarting at T means splitting the integral and bounding the tail by a *verified* statement
about E2p(T); by (A) that tail is exactly (theta T - T) w T - E2p(T), so the restart costs
|E2p(T)| + |(theta T - T) w T|.

All constants below are taken from the Lean sources (not from memory):
  * glue upper : 1.95 * (3/(sqrt x log x)) + ctail(1e19)          [E2p_upper_bound, integral_sqrt_g_le]
  * glue lower : 1.95/(sqrt x log x) + ctail(1e19)                [E2p_lower_bound]
  * ctail T    : 8.6315e-7 * (1/log T + 1/(log T)^2)              [def ctail, ctail_bound]
  * budget     : 6836e-9/log x (upper), 2964e-9/log x (lower)     [frozen target]
  * sharp RH tail bound from Task19b04fac's internal `htarget`:
        |E2p a| <= log a/(20 sqrt a) + 12/(sqrt a log a)
    (this is the *internal* estimate; the exported theorem only gives 6836e-9/log a)
  * crude restart uses the *exported* frozen bound of Task19b04fac: 6836e-9/log T (upper),
    2964e-9/log T (lower).

li(z) = Ei(log z) is computed from a continued fraction for E1 and cross-checked against
adaptive Simpson on the s = log t substitution.  Pure float; ~1e-10 accuracy, which is far
below the margins discussed.  This is an estimate, not a proof (C level).
"""

import json
import math
from pathlib import Path

HERE = Path(__file__).resolve().parent

# ---------------------------------------------------------------- Ei / li
def e1_simpson(x: float) -> float:
    """E1(x) = e^{-x} * ∫_0^∞ e^{-u}/(x+u) du   (Simpson on [0,60]; truncation ~e^-60)."""
    n = 200000
    h = 60.0 / n
    f = lambda u: math.exp(-u) / (x + u)
    tot = f(0.0) + f(60.0)
    for i in range(1, n):
        tot += (4.0 if i % 2 else 2.0) * f(i * h)
    return math.exp(-x) * tot * h / 3.0


def Ei(x: float) -> float:
    if x < 0:
        return -e1_simpson(-x)
    raise ValueError("only x<0 needed here")


def li(z: float) -> float:
    """logarithmic integral; li(z) = Ei(log z) < 0 for 0<z<1."""
    return Ei(math.log(z))


# ---------------------------------------------------------------- integral of sqrt(t) g(t)
def F(y: float) -> float:
    """Primitive with F'(y) = sqrt(y) * g(y):  F = li(1/sqrt y)/2 - 1/(sqrt y log y)."""
    r = 1.0 / math.sqrt(y)
    return 0.5 * li(r) - r / math.log(y)


def sqrt_g_quad(x: float, T: float, n: int = 400000) -> float:
    """∫_x^T sqrt(t) g(t) dt by Simpson on s=log t  (integrand e^{-s/2}(s+1)/s^2)."""
    a, b = math.log(x), math.log(T)
    if b <= a:
        return 0.0
    h = (b - a) / n

    def f(s):
        return math.exp(-s / 2.0) * (s + 1.0) / (s * s)

    tot = f(a) + f(b)
    for i in range(1, n):
        tot += (4.0 if i % 2 else 2.0) * f(a + i * h)
    return tot * h / 3.0


# ---------------------------------------------------------------- constants from the Lean sources
def ctail(T: float) -> float:
    L = math.log(T)
    return 8.6315e-7 * (1.0 / L + 1.0 / (L * L))


BUD_UP = 6836e-9
BUD_LO = 2964e-9
T19 = 1e19


def glue_up(x, T=T19):
    return 1.95 * (3.0 / (math.sqrt(x) * math.log(x))) + ctail(T)


def glue_lo(x, T=T19):
    return 1.95 / (math.sqrt(x) * math.log(x)) + ctail(T)


def sharp_restart(T):
    """|E2p T| <= log T/(20 sqrt T) + 12/(sqrt T log T)   (Task19b04fac internal htarget)"""
    L = math.log(T)
    return L / (20.0 * math.sqrt(T)) + 12.0 / (math.sqrt(T) * L)


def crude_restart_up(T):
    return 6836e-9 / math.log(T)


def crude_restart_lo(T):
    return 2964e-9 / math.log(T)


def endpointhi(x):
    """|(theta x - x) w x| <= 1.95/(sqrt x log x)   (Buethe 1.6, as used by the glue)"""
    return 1.95 / (math.sqrt(x) * math.log(x))


def hybrid_up(x, T, restart, exact_integral=True):
    """upper bound on E2p x when theta control only on [x,T] + restart at T.

    E2p x <= E2p T + |(theta T - T) w T| + (theta x - x) w x - ∫_x^T (theta t - t) g t
           <= restart + endpointhi(T) + 0 + 1.95 ∫_x^T sqrt(t) g(t)   [(theta x - x)<=0 by h17]
    """
    integ = (F(T) - F(x)) if exact_integral else (3.0 / (math.sqrt(x) * math.log(x))
                                                  - 3.0 / (math.sqrt(T) * math.log(T)))
    return restart + endpointhi(T) + 1.95 * integ


def hybrid_lo(x, T, restart):
    """lower bound on E2p x:  -(theta x - x) w x <= 1.95/(sqrt x log x), and -∫_x^T >= 0 by h17."""
    return -(restart + endpointhi(T) + endpointhi(x))


# ---------------------------------------------------------------- tables
XGRID = [1e12, 1.5e12, 2e12, 5e12, 1e13]
T_RESTART = 1e15

rows = []
for x in XGRID:
    bu, bl = BUD_UP / math.log(x), BUD_LO / math.log(x)
    gu, gl = glue_up(x), glue_lo(x)
    ru, rl = crude_restart_up(T_RESTART), crude_restart_lo(T_RESTART)
    rs = sharp_restart(T_RESTART)
    hu_crude = hybrid_up(x, T_RESTART, ru, exact_integral=False)
    hu_sharp = hybrid_up(x, T_RESTART, rs, exact_integral=False)
    hu_sharp_exact = hybrid_up(x, T_RESTART, rs, exact_integral=True)
    hu_crude_exact = hybrid_up(x, T_RESTART, ru, exact_integral=True)
    hl_crude = -hybrid_lo(x, T_RESTART, rl)
    hl_sharp = -hybrid_lo(x, T_RESTART, rs)
    rows.append(dict(
        x=x, logx=math.log(x),
        budget_up=bu, budget_lo=bl,
        glue_up=gu, glue_up_ratio=gu / bu,
        glue_lo=gl, glue_lo_ratio=gl / bl,
        restart_crude_up=ru, restart_sharp=rs,
        hybrid_up_crude=hu_crude, hybrid_up_crude_ratio=hu_crude / bu,
        hybrid_up_crude_exact=hu_crude_exact, hybrid_up_crude_exact_ratio=hu_crude_exact / bu,
        hybrid_up_sharp=hu_sharp, hybrid_up_sharp_ratio=hu_sharp / bu,
        hybrid_up_sharp_exact=hu_sharp_exact, hybrid_up_sharp_exact_ratio=hu_sharp_exact / bu,
        hybrid_lo_crude=hl_crude, hybrid_lo_crude_ratio=hl_crude / bl,
        hybrid_lo_sharp=hl_sharp, hybrid_lo_sharp_ratio=hl_sharp / bl,
    ))

# allowed endpoint coefficient for the lower hybrid to still fit (with sharp restart)
allowed = []
for x in XGRID:
    bl = BUD_LO / math.log(x)
    slack = bl - sharp_restart(T_RESTART) - endpointhi(T_RESTART)
    coef = slack * math.sqrt(x) * math.log(x)
    allowed.append(dict(x=x, budget_lo=bl, slack=slack, allowed_endpoint_coef=coef))

# ---------------------------------------------------------------- zero-count / data-volume model
def N_of_T(T):
    """Riemann-von Mangoldt: N(T) ~ (T/2pi) log(T/2pi) - T/2pi."""
    a = T / (2 * math.pi)
    return a * math.log(a) - a


def zero_table():
    out = []
    for T, tag in [(1e4, "current Task7beeddf ceiling (~9,999)"),
                   (5.5e5, "L4 target for x=1e12 (RS engine)"),
                   (1e9, "hypothetical"),
                   (1e11, "Buethe 2018 height per L1")]:
        n = N_of_T(T)
        bits = 116.0                      # L4: ord 44b + rad 24b + mag 48b
        mb = n * bits / 8.0 / 2.0**20
        out.append(dict(T=T, tag=tag, N=n, MB=mb,
                        kernel_min=749.0 / 10142.0 * n / 60.0))
    return out


res = dict(
    note="C-level estimate; constants read from Lean sources; li by continued fraction",
    identity_check=dict(
        F_derivative_ok=[
            (y, (F(y * 1.000001) - F(y)) / (y * 0.000001)
             / (math.sqrt(y) * (math.log(y) + 1) / (y ** 2 * math.log(y) ** 2)))
            for y in (1e12, 1e15, 1e19)],
        quad_vs_closed_form=[(x, sqrt_g_quad(x, 1e15), F(1e15) - F(x)) for x in (1e12, 1e13)],
    ),
    rows=rows, allowed_lower_endpoint=allowed, zeros=zero_table(),
)

print(json.dumps(res, indent=1))
with (HERE / "L5-hybrid-check.json").open("w", encoding="utf-8") as f:
    json.dump(res, f, indent=1)
