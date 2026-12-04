#!/usr/bin/env python3
"""Lambda sweep for the RS zero-box certificate extension (quantitative negative result).

Usage:
    python rs_lambda_sweep.py --repo /path/to/goldbach-proofs
"""
import argparse
import math, cmath, re
import sys
from pathlib import Path

ap = argparse.ArgumentParser(description="Lambda sweep for Task7beeddf RS certificate extension")
ap.add_argument("--repo", required=True, type=Path,
                help="Path to local goldbach-proofs checkout containing lean/Conjectures/Cuts/Task7beeddf...lean")
args = ap.parse_args()
SRC = args.repo / "lean/Conjectures/Cuts/Task7beeddf299b6c1a134d9ee3f.lean"
if not SRC.is_file():
    print(f"ERROR: missing Lean source: {SRC}; pass --repo <goldbach-proofs checkout>", file=sys.stderr)
    raise SystemExit(1)
txt = SRC.read_text(encoding="utf-8")
def hexlit(name):
    m = re.search(r"def %s : ℕ := 0x([0-9a-fA-F]+)" % name, txt); return int(m.group(1),16)
N=10142; H=10**9
ordL=hexlit("ordTLit"); radL=hexlit("radTLit")
gamma=[((ordL>>(44*k))&((1<<44)-1))/H for k in range(N)]
delta=[(((radL>>(24*k))&((1<<24)-1))+1)/H for k in range(N)]

def w_design(lam): return lam/(lam-0.5)*(math.log((lam-0.5)/math.pi)**2/(2*math.pi)+0.32)
def req_upper(L,lam): return w_design(lam)+1.0941+(1.0/lam-6836e-9)*math.exp(L/2)+3*math.exp(-L/2)
def coeff_abs(lam,c):
    rho=complex(0.5,c); return abs(lam/(rho*(lam-rho)))

L0=27.63
print(f"{'lam':>12} {'req(27.63)':>11} {'maxgain(all cos=1)':>19} {'feasible(max)':>14}")
best=None
for e in [3.0,3.2,3.4,3.6,3.8,4.0,4.3,4.6,5.0,5.3,5.6,6.0,6.3,6.6,6.9]:
    lam=10**e
    req=req_upper(L0,lam)
    maxgain=sum(4*coeff_abs(lam,g) for g in gamma)
    feas = maxgain>=req
    if best is None or (req-maxgain)<best[1]: best=(lam,req-maxgain,req,maxgain)
    print(f"{lam:12.0f} {req:11.4f} {maxgain:19.4f} {str(feas):>14}")
# finer sweep
best=None
for i in range(200):
    e=3.0+(7.0-3.0)*i/199.0
    lam=10**e
    req=req_upper(L0,lam); maxgain=sum(4*coeff_abs(lam,g) for g in gamma)
    if best is None or (req-maxgain)<best[1]: best=(lam,req-maxgain,req,maxgain)
print("\nBEST lambda:", best)
print("=> even at the best lambda, the theoretical all-cos-aligned maximum gain is still short of reqUpper(1e12)" if best[1]>0 else "=> feasible in principle")

# expected-gain height requirement at the best lambda
lam=best[0]
def expected_gain(T):
    steps=20000; tot=0.0; lo,hi=14.0,max(T,20.0)
    for i in range(steps):
        t=lo+(hi-lo)*(i+0.5)/steps
        dens=math.log(t/(2*math.pi))/(2*math.pi) if t>2*math.pi else 0.0
        aa=lam/(math.sqrt(0.25+t*t)*math.sqrt((lam-0.5)**2+t*t))
        tot+=2*aa*dens*(hi-lo)/steps
    return tot
req0=req_upper(L0,lam)
lo,hi=14.0,5e7
for _ in range(80):
    mid=math.sqrt(lo*hi)
    if expected_gain(mid)<req0: lo=mid
    else: hi=mid
T=hi
cnt=(T/(2*math.pi))*math.log(T/(2*math.pi))-T/(2*math.pi) if T>2*math.pi else 0
print(f"\nbest lambda={lam:.0f}: req={req0:.4f}; expected-gain height T_need={T:,.0f}, N(T)={cnt:,.0f} zeros")
print(f"bit-packed extra data ~{(max(cnt-N,0)*116/8)/1e6:.1f} MB (limit 2 MiB); kernel time ~{749*cnt/N/60:,.0f} min (limit 30)")
