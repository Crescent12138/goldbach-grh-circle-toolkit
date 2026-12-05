#!/usr/bin/env python3
"""Capture curve G(D)/G_full for the one-dimensional route (support = prime pairs)."""
import math
C0=0.6601618158468696
def primes_upto(n):
    s=bytearray([1])*(n+1); s[0]=s[1]=0
    for i in range(2,int(n**0.5)+1):
        if s[i]: s[i*i::i]=bytearray(len(range(i*i,n+1,i)))
    return [i for i in range(2,n+1) if s[i]]
def Gfull(N,z):
    G=1.0
    for l in primes_upto(int(z)+2):
        if l>z: break
        if l==2 or N%l==0: continue
        G*=1.0+1.0/(l-2)
    return G
def Gcurve(N,z,Dmax):
    plist=[l for l in primes_upto(int(z)+2) if 2<l<=z and N%l!=0]
    w=[0.0]*(Dmax+1); w[1]=1.0
    for l in plist:
        if l>Dmax: break
        g=1.0/(l-2)
        for d in range(Dmax//l,0,-1):
            if w[d]!=0.0 and d%l!=0:
                w[d*l]+=w[d]*g
    # cumulative
    cum=[]; run=0.0
    for D in range(1,Dmax+1):
        run+=w[D]
        if D in (10,30,100,300,1000,3000,10000,30000,100000,300000,1000000,Dmax):
            cum.append((D,run))
    return cum
for N,z in [(10**8,10**4)]:
    Gf=Gfull(N,z)
    print(f"N={N:.0e} z={z} logz={math.log(z):.3f} Gfull={Gf:.4f}")
    cum=Gcurve(N,z,2000000)
    print(f"{'D':>9} {'logD/logz':>10} {'G(D)':>10} {'capture':>8}")
    for D,G in cum:
        print(f"{D:>9} {math.log(D)/math.log(z):>10.3f} {G:>10.4f} {G/Gf:>8.4f}")
