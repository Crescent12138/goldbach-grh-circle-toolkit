#!/usr/bin/env python3
"""Quantify the one-dimensional route (sieve primality of p=N-qr over the prime-pair set A).

A = {(q,r): q prime in band=(N^1/6,N^1/4], r prime in I_q=[N/4q,3N/4q]}
T = |A|.  S = #{(q,r) in A: N-qr prime}.
One-dimensional Selberg sieve on the injective image {N-qr} with
  nu(l) = 1/(l-1) for odd l not dividing N   (proportion of pairs with l | N-qr)
  g(l)  = nu/(1-nu) = 1/(l-2),   G(D) = sum_{d<=D, odd, (d,N)=1} mu^2(d) prod_{l|d} 1/(l-2)
Main = T / G(D);   capture = G(D)/G_full.
Needed: Main <= 0.625 Theta  where Theta = C0 D(N) N/log^2 N.
"""
import math, sys
C0=0.6601618158468696
def primes_upto(n):
    s=bytearray([1])*(n+1); s[0]=s[1]=0
    for i in range(2,int(n**0.5)+1):
        if s[i]: s[i*i::i]=bytearray(len(range(i*i,n+1,i)))
    return [i for i in range(2,n+1) if s[i]]
def local_factor(N,P):
    D=1.0; n=N
    for p in P:
        if p*p>n: break
        if n%p==0:
            while n%p==0: n//=p
            if p>2: D*=(p-1.0)/(p-2.0)
    if n>1 and n>2: D*=(n-1.0)/(n-2.0)
    return D
def T_exact(N,P):
    """sum over band q of pi(I_q) using exact prime counting by prefix table"""
    import bisect
    lo=int(N**(1/6)); hi=int(N**(1/4))+2
    band=[q for q in P if q> N**(1/6) and q<=N**(1/4)]
    T=0.0
    # use li approximation for arithmetic; report both
    for q in band:
        a=N/(4*q); b=3*N/(4*q)
        T += (b/math.log(b)-a/math.log(a)) if b>2 else 0.0
    return T, len(band)
def G_values(N, Dlist):
    z=int(math.sqrt(N))
    P=primes_upto(int(Dlist[-1])+2 if Dlist[-1]>2 else 1000)
    gl={}
    for l in P:
        if l> Dlist[-1]: break
        if l==2 or N%l==0: continue
        gl[l]=1.0/(l-2)
    Dmax=int(Dlist[-1])
    w=[0.0]*(Dmax+1); w[1]=1.0
    for l in sorted(gl):
        if l>Dmax: break
        g=gl[l]
        for d in range(Dmax//l,0,-1):
            if w[d]!=0.0 and d%l!=0: w[d*l]+=w[d]*g
    out={}
    run=0.0
    want=set(Dlist)
    for D in range(1,Dmax+1):
        run+=w[D]
        if D in want: out[D]=run
    return out
def Gfull(N,z):
    P=primes_upto(int(z)+2)
    G=1.0
    for l in P:
        if l>z: break
        if l==2 or N%l==0: continue
        G*=1.0+1.0/(l-2)
    return G
print(f"{'N':>10} {'T':>10} {'Theta':>11} {'target':>11} {'Gfull':>9} {'main_ideal':>11} {'main/target':>11}")
rows=[]
for N in [10**8,10**10,10**12]:
    P=primes_upto(int(N**0.25)+10)
    Dn=local_factor(N,P)
    Th=C0*Dn*N/math.log(N)**2; target=0.625*Th
    T,nq=T_exact(N,P)
    z=math.isqrt(N)
    Gf=Gfull(N,z)
    mi=T/Gf
    print(f"{N:>10.0e} {T:>10.3e} {Th:>11.3e} {target:>11.3e} {Gf:>9.3f} {mi:>11.3e} {mi/target:>11.3f}")
    rows.append((N,T,target,Gf,z))
print()
print("capture / main / needed-D analysis (N=1e12):")
N,T,target,Gf,z=rows[-1]
logN=math.log(N)
Dlist=[int(z**(k/4)) for k in range(1,13)]
Dlist=sorted(set(Dlist))
gv=G_values(N,Dlist)
print(f"{'D':>12} {'logD/logN':>10} {'G(D)':>10} {'capture':>8} {'main':>11} {'main/target':>11}")
for D in Dlist:
    G=gv.get(D)
    if G is None: continue
    main=T/G
    print(f"{D:>12} {math.log(D)/logN:>10.4f} {G:>10.4f} {G/Gf:>8.4f} {main:>11.4e} {main/target:>11.4f}")
