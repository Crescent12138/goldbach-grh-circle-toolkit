"""Quantitative feasibility of extending Task7beeddf's RS zero-box certificate
down to L = log x = 27.63 (x = 1e12).

Formulas are copied from Conjectures/Cuts/Task7beeddf...lean:
  coeffAt lam c  = lam / ((1/2 + c i) * (lam - (1/2 + c i)))
  gainModel lam c L = |coeffAt| + Re(e^{i c L} * coeffAt)
  reqUpper L = wDesign + 1.0941 + (1/798000 - 6836e-9) e^{L/2} + 3 e^{-L/2}
  wDesign = lam/(lam-1/2) * (log((lam-1/2)/pi)^2/(2 pi) + 0.32)
  hgrid: exists n <= N, reqUpper L <= sum_{j<n} 2*(gainModel lam c_j L
                                          - (L+0.3)*|coeffAt lam c_j|*delta_j)
with lam = 798001, H_scale = 1e9 (height c_j = ord_j / H_scale), delta_j = (rad_j+1)/H_scale.
Zero data: bit-packed in Task7beeddf part 5 (ordTLit 44 bits/zero, radTLit 24 bits/zero).

Usage:
    python rs_route_feasibility.py --repo /path/to/goldbach-proofs

Writes rs_route_feasibility.json next to this script.
"""
import argparse
import re, math, cmath, json, sys
from pathlib import Path

HERE = Path(__file__).resolve().parent

ap = argparse.ArgumentParser(description="Feasibility probe for extending Task7beeddf's RS certificate to 1e12")
ap.add_argument("--repo", required=True, type=Path,
                help="Path to local goldbach-proofs checkout containing lean/Conjectures/Cuts/Task7beeddf...lean")
args = ap.parse_args()
SRC = args.repo / "lean/Conjectures/Cuts/Task7beeddf299b6c1a134d9ee3f.lean"
if not SRC.is_file():
    print(f"ERROR: missing Lean source: {SRC}; pass --repo <goldbach-proofs checkout>", file=sys.stderr)
    raise SystemExit(1)
txt = SRC.read_text(encoding="utf-8")

def hexlit(name):
    m = re.search(r"def %s : ℕ := 0x([0-9a-fA-F]+)" % name, txt)
    if not m: raise SystemExit("missing literal " + name)
    return int(m.group(1), 16)

ordL = hexlit("ordTLit"); radL = hexlit("radTLit")
N = 10142
H = 10**9
heights = [ (ordL >> (44*k)) & ((1<<44)-1) for k in range(N) ]
radii   = [ (radL >> (24*k)) & ((1<<24)-1) for k in range(N) ]
gamma = [q / H for q in heights]
delta = [(r + 1) / H for r in radii]
print(f"zeros: {N}, height min={min(gamma):.3f} max={max(gamma):.3f}, sorted={all(gamma[i]<=gamma[i+1] for i in range(N-1))}")
print(f"delta max={max(delta):.3e}, delta*H max={max(r for r in radii)}")

lam = 798001.0
def theta_coeff(c):
    rho = complex(0.5, c)
    return lam / (rho * (lam - rho))
def gain_model(c, L):
    a = theta_coeff(c)
    return abs(a) + (cmath.exp(1j*c*L) * a).real
def coeff_abs(c): return abs(theta_coeff(c))
def w_design():
    return lam/(lam-0.5) * (math.log((lam-0.5)/math.pi)**2/(2*math.pi) + 0.32)
def req_upper(L):
    return w_design() + 1.0941 + (1.0/798000 - 6836e-9)*math.exp(L/2) + 3*math.exp(-L/2)

print(f"wDesign = {w_design():.6f}")

def eval_L(L):
    """max over prefixes of the certificate sum at L (exact formulas, float)."""
    s = 0.0; best = -1e9; bestn = 0
    for j in range(N):
        a = coeff_abs(gamma[j])
        term = 2.0*(gain_model(gamma[j], L) - (L + 0.3)*a*delta[j])
        s += term
        if s > best: best, bestn = s, j+1
    return best, bestn

print("\n L      x          reqUpper   bestPrefix  deficit   bestn")
rows=[]
for L in [30.8756, 30.5, 30.0, 29.9336, 29.8, 29.5, 29.2, 29.0, 28.7, 28.5, 28.2, 28.0, 27.63]:
    req = req_upper(L); best, bn = eval_L(L)
    print(f"{L:7.4f} 10^{L/math.log(10):7.4f} {req:9.4f} {best:11.4f} {req-best:9.4f} {bn:6d}")
    rows.append(dict(L=L, x=10**(L/math.log(10)), req=req, best=best, deficit=req-best, bestn=bn))

# ---- extrapolation: how much zero mass is needed for L = 27.63 ----
L0 = 27.63
req0 = req_upper(L0)
# available expected gain for zeros up to height T: sum 2|a| ~ log^2(T/(2 pi))/(2 pi)
def expected_gain(T, lam=lam):
    # integrate over zero density (1/(2pi)) log(t/(2pi)) dt of 2*lam/(|rho||lam-rho|)
    import math as m
    # numeric integration over t in [14, T]
    steps = 20000
    lo, hi = 14.0, max(T, 20.0)
    tot = 0.0
    for i in range(steps):
        t = lo + (hi-lo)*(i+0.5)/steps
        dens = math.log(t/(2*math.pi))/(2*math.pi) if t > 2*math.pi else 0.0
        aa = lam/(math.sqrt(0.25+t*t)*math.sqrt((lam-0.5)**2+t*t))
        tot += 2*aa*dens*(hi-lo)/steps
    return tot
print(f"\nreqUpper(27.63) = {req0:.4f}")
# height needed so that EXPECTED gain = req0
lo, hi = 14.0, 5e6
for _ in range(60):
    mid = math.sqrt(lo*hi)
    if expected_gain(mid) < req0: lo = mid
    else: hi = mid
T_need = hi
cnt = (T_need/(2*math.pi))*math.log(T_need/(2*math.pi)) - T_need/(2*math.pi) if T_need>2*math.pi else 0
print(f"expected-gain matching height T_need ~= {T_need:,.0f}")
print(f"zero count N(T_need) ~= {cnt:,.0f}  (current {N})")
bits_per_zero = 44+48+24   # ord + mag + rad bitfields
extra = max(cnt - N, 0)
print(f"data for extra zeros (bit-packed ~{bits_per_zero} bits/zero): {extra*bits_per_zero/8/1e6:.2f} MB (file limit 2 MiB)")
print(f"kernel-check time scaling: current 10,142 zeros took ~749 s (Task7beeddf build); "
      f"~{749*cnt/N/60:.0f} min for {cnt:,.0f} zeros (limit 30 min)")
# also: absolute maximum gain (all cos = 1) at current max height 1e4
sum4 = sum(2*2*coeff_abs(g) for g in gamma)   # 4|a| per zero * ... wait gainModel max = 2|a|, term=2*gainModel => 4|a|
print(f"\nabsolute theoretical max prefix sum with current {N} zeros = {sum(2*2*coeff_abs(g) for g in gamma):.4f} (req at 27.63 = {req0:.4f})")
OUT = HERE / "rs_route_feasibility.json"
with OUT.open("w", encoding="utf-8") as fh:
    json.dump(dict(rows=rows, T_need=T_need, N_need=cnt), fh, indent=1)
