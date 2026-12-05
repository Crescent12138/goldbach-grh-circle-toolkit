#!/usr/bin/env python3
"""Check the truncated Selberg main term X/G(D) versus the target 1.32*Theta/q.

For fixed even N and prime q in the band:
  support A = {p : N/4 <= p <= 3N/4, p = N mod q},  |A| ~ N/(2 q)
  local density nu(l):  l = 2 -> 1/2 ; l | N -> 1/l ; l = q -> 1/q ; else 2/l
  g(l) = nu(l)/(1-nu(l)) = nu/(l-nu)
  G(D) = sum_{d <= D, d squarefree, (d,q)=1} prod_{l|d} g(l)
  main(D) = |A| / G(D)
Target: 1.32 * Theta / q with Theta = C0*D(N)*N/log(N)^2.
"""
import math, sys

def primes_upto(n):
    s = bytearray([1])*(n+1); s[0]=s[1]=0
    for i in range(2,int(n**0.5)+1):
        if s[i]: s[i*i::i] = bytearray(len(range(i*i,n+1,i)))
    return [i for i in range(2,n+1) if s[i]]

def local_factor(N, primes):
    D=1.0; n=N
    for p in primes:
        if p*p>n: break
        if n%p==0:
            while n%p==0: n//=p
            if p>2: D*=(p-1.0)/(p-2.0)
    if n>1 and n>2: D*=(n-1.0)/(n-2.0)
    return D

def solve(N, q, zsieve, Dmax_extra=8.0):
    L = N//2                     # integers in [N/4,3N/4]
    X = L/q                      # |A| approx
    primes = primes_upto(int(zsieve)+2)
    # g(l)
    gl = {}
    gfull = 1.0
    for l in primes:
        if l > zsieve: break
        if l == 2: nu = 0.5
        elif N % l == 0: nu = 1.0/l
        elif l == q: nu = 1.0/q
        else: nu = 2.0/l
        g = nu/(1-nu)
        if l != q:
            gl[l]=g; gfull*= (1+g)
    # enumerate squarefree d <= Dmax with prime factors <= zsieve, (d,q)=1
    Dmax = int(Dmax_extra*math.sqrt(X))+10
    w = [0.0]*(Dmax+1); w[1]=1.0
    sqfree=[True]*(Dmax+1)
    for l in sorted(gl):
        if l> Dmax: break
        g=gl[l]
        for d in range(Dmax//l, 0, -1):
            if w[d]!=0.0 and d % l != 0:
                v = w[d]*g
                if v != 0.0: w[d*l] += v
    # cumulative G(D)
    G=0.0; res=[]
    for D in range(1,Dmax+1):
        G+=w[D]
        res.append((D,G))
    return X, gfull, res, Dmax

def main():
    cases = [(10**10, [47,53,101,211,307]), (10**12, [101,103,1009,5003])]
    for N in [c[0] for c in cases]:
        pass
    for N, qs in cases:
        primes = primes_upto(int(N**0.5)+10)
        Dn = local_factor(N, primes)
        C0 = 0.6601618158468696
        th = C0*Dn*N/math.log(N)**2
        z = int(math.sqrt(N/2))
        print(f"=== N={N:.3e} logN={math.log(N):.2f} D(N)={Dn:.4f} Theta={th:.4e} z=sqrt(N/2)={z:.3e}")
        for q in qs:
            X, gfull, res, Dmax = solve(N,q,z)
            target = 1.32*th/q
            # find D* s.t. main=X/G(D) <= target
            Dstar=None
            for D,G in res:
                if G>0 and X/G <= target:
                    Dstar=D; break
            Gm = res[-1][1]
            print(f" q={q:>6d} X={X:.3e} Dmax={Dmax:.3e} G(Dmax)={Gm:.4e} Gfull={gfull:.4e} capture={Gm/gfull:.4f}")
            print(f"        main(Dmax)= {X/Gm:.4e}   target=1.32*Theta/q= {target:.4e}   ratio={X/Gm/target:.2f}")
            print(f"        D* needed for main<=target: {Dstar}   (D*^2/X = { (Dstar*Dstar/X) if Dstar else float('inf'):.3e})")
            if Dstar:
                Dn_=Dstar
                # feasible level from elementary error: D^2 * polylog <= X  (up to log powers)
                print(f"        feasible D ~ sqrt(X) = {math.sqrt(X):.3e}  =>  D* / sqrt(X) = {Dstar/math.sqrt(X):.1f}")
            # full-product main
            mainfull = X/gfull
            print(f"        main(full level)= {mainfull:.4e}  ratio to target = {mainfull/target:.3f}")

main()
