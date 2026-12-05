#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""selberg_numcheck.py — SelbergUpper 可行性数值核实
定义（Lean 源码，已核对）：
  ScratchRTBSelberg: gfac q=2/(q−2), gmul d=∏_{q|d}gfac q, Gp n p R=Σ_{d≤R,d|Pprod}gmul d
  ScratchRTBGp: GpInf=∏(1+gfac)=1/Vg(p−1), epsGap n p R=(Gp·Vg(p−1))⁻¹−1
  ScratchRTBSelbergA.lean:80/83: DBig=⌊n^{9/40}⌋, RpD n p=⌊√(DBig/p)⌋
  ⇒ s_p = log(R_p)/log p = ½·log(D/p)/log p = u_p/2  （u_p := log(D/p)/log p）
  （SELBERG-UPPER-FEASIBILITY 写的 s_p=(u_p−1)/2 少 ½，见报告）
极限：Gp(R)/GpInf → F(β)=P(Y≤β)，Y=∫₀¹ u dN(u)（Poisson 强度 2du/u），β=log R/log p
  E_ratio = Σ_p (2/p)(V(p)/V(z))ε_p → 0.39506·∫ ε(β)(β+0.5)dβ  (β=2.25/θ−0.5, θ=logp/logz)
F(β) 用特征函数精确反演： φ(t)=exp(2(Ci(t)−γ−ln t))·exp(2i·Si(t))
  F(β)=1/2 − (1/π)∫₀^∞ e^{2Ci−2γ−2ln t} sin(2Si(t)−βt) dt/t
"""
import math, time
t0=time.time()
gamma=0.5772156649015329

# ---------- Si, Ci ----------
def _series(x, kmax=200):
    # Si(x)=Σ(-1)^k x^{2k+1}/((2k+1)(2k+1)!), Ci(x)=γ+lnx+Σ_{k≥1}(-1)^k x^{2k}/((2k)(2k)!)
    term=1.0; si=0.0
    for k in range(kmax):
        t=term/(2*k+1)          # x^{2k+1}/(2k+1)!
        si+= (-1)**k * t*x/(2*k+1)
        term*= x*x/((2*k+1)*(2*k+2))
        if k>2 and abs(t*x/(2*k+1))<1e-17*max(1e-300,abs(si)): break
    c=gamma+math.log(x); term=1.0
    for k in range(1,kmax):
        term*= x*x/((2*k-1)*(2*k))
        c+= (-1)**k*term/(2*k)
        if abs(term/(2*k))<1e-17*max(1e-300,abs(c)): break
    return si,c

def _asym(x):
    # Si(x)=π/2−f cos x−g sin x; Ci=f sin x−g cos x; 最优截断渐近
    f=0.0; term=1.0/x; k=0
    while k<200:
        nxt=term*(-(2*k+2)*(2*k+1))/(x*x)
        if abs(nxt)>=abs(term)*x*x/((2*k+2)*(2*k+1)): pass
        if abs(nxt)>abs(term) and k>0: break
        f+=term; term=nxt; k+=1
        if abs(term)<1e-18: break
    g=0.0; term=1.0/(x*x); k=0
    while k<200:
        nxt=term*(-(2*k+3)*(2*k+2))/(x*x)
        if abs(nxt)>abs(term) and k>0: break
        g+=term; term=nxt; k+=1
        if abs(term)<1e-18: break
    si=math.pi/2 - f*math.cos(x) - g*math.sin(x)
    ci= f*math.sin(x) - g*math.cos(x)
    return si,ci

def SiCi(x):
    return _series(x) if x<=12.0 else _asym(x)

# ---------- F(β) ----------
DT=0.004; TMAX=260.0
GRID=[]
nT=int(TMAX/DT)
for i in range(nT):
    t=(i+0.5)*DT
    si,ci=SiCi(t)
    A=math.exp(2*(ci-gamma-math.log(t)))/t
    GRID.append((t,A,2*si))
def F(beta):
    s=0.0
    for (t,A,ph) in GRID:
        s+=A*math.sin(ph-beta*t)
    return 0.5-s*DT/math.pi

# ================= 精确分段 share（NUMTARGET-SEGMENTS 交付） =================
def segment_table(anchor=0.92185):
    """ζ=logz/logp∈[1,16], β=2.25ζ−0.5, E_ratio=2∫ε(β(ζ))ζdζ（等价 0.39506∫ε(β)(β+0.5)dβ）。
    F 用特征函数反演（dt=0.002,T=140，F 收敛到 ~3e−8）；ζ 分段 Simpson。"""
    DT=0.002; T=140.0
    G=[]
    for i in range(int(T/DT)):
        t=(i+0.5)*DT
        si,ci=SiCi(t)
        G.append((t,math.exp(2*(ci-gamma-math.log(t)))/t,2*si))
    def F(b):
        s=0.0
        for (t,A,ph) in G: s+=A*math.sin(ph-b*t)
        return 0.5-s*DT/math.pi
    def eps(b): return 1.0/F(b)-1.0
    bounds=[3.5,4,5,6,8,12,20,48,71]
    zb=[(u+1)/4.5 for u in bounds]           # u_p 段边界→ζ
    Ns=[120,180,180,240,280,280,180,120]
    def contrib(z1,z2,N):
        h=(z2-z1)/N; s=0.0
        for i in range(N+1):
            z=z1+i*h; w=1 if i in (0,N) else (4 if i%2 else 2)
            s+=w*2*eps(2.25*z-0.5)*z
        return s*h/3
    Cs=[contrib(zb[i],zb[i+1],Ns[i]) for i in range(8)]
    tot=sum(Cs)
    print("\n[精确分段] E_ratio(ζ积分 dt=0.002) = %.6f ; ε(β=1.75)=%.6f"%(tot,eps(1.75)))
    print("| i | u_p 段 | ζ 段 | β 段 | C_i | share_i | B_i=share×%.5f |"%(anchor))
    Bs=0.0
    for i in range(8):
        sh=Cs[i]/tot; B=sh*anchor; Bs+=B
        print("| %d | [%g,%g) | [%.4f,%.4f) | [%.3f,%.3f) | %.6f | %.4f%% | %.6f |"
              %(i+1,bounds[i],bounds[i+1],zb[i],zb[i+1],2.25*zb[i]-0.5,2.25*zb[i+1]-0.5,Cs[i],100*sh,B))
    print("Σ share=%.4f%%  ΣB_i=%.6f  (<=0.944? %s)"%(100*sum(Cs)/tot,Bs,Bs<=0.944))
    return tot

# ================= D=n^α 水平扫描（ERATIO-LEVEL-SCAN） =================
def level_scan(anchors=(0.15,0.1567,0.2133,0.225,0.25)):
    """D=n^α, z=n^{1/20}, w=z^{1/16}; s_p=½log(D/p)/logp = 10αζ−½, ζ=logz/logp∈[1,16]
       E(α)=2∫_1^16 ζ·ε(10αζ−0.5)dζ  （推导：Σ_p(2/p)(V(p)/V(z)) → 2∫ ζ·ε dζ）
       α=0.15 → s∈[1,23.5]；临界 E=1 约 α≈0.221。"""
    DT2=0.002; T2=140.0; G=[]
    for i in range(int(T2/DT2)):
        t=(i+0.5)*DT2; si,ci=SiCi(t)
        G.append((t,math.exp(2*(ci-gamma-math.log(t)))/t,2*si))
    def eps(b):
        s=0.0
        for (t,A,ph) in G: s+=A*math.sin(ph-b*t)
        return 1.0/(0.5-s*DT2/math.pi)-1.0
    def E(alpha,N=800):
        h=15.0/N; s=0.0
        for i in range(N+1):
            z=1.0+i*h; w=1 if i in (0,N) else (4 if i%2 else 2)
            s+=w*z*eps(10*alpha*z-0.5)
        return 2*s*h/3
    print("\n[D=n^α 扫描] s_p∈[10α−½,160α−½]，E(α)=2∫_1^16 ζε(10αζ−½)dζ")
    for a in anchors:
        e=E(a)
        print("  α=%-7g D=n^%g  s∈[%.3f,%.2f]  E=%.4f  <1? %s"%(
            a,a,10*a-0.5,160*a-0.5,e,("是" if e<1 else "否")))
    print("  α=0.15 分段(u'_p=20αζ−1): [2,3.5)占 60.75%, [3.5,4) 10.23%, [4,5) 13.39%, [5,6) 7.52%, [6,8) 6.25%, [8,12) 1.82%, [12,20) 0.05%")

# ================= SelbergUpper 精度可行性（SELBERG-UPPER-ACCURACY） =================
def kdist(p,s):
    """有限 p 精确 DFS：T=tail mass/GpInf 按子集大小 k 分解；返回 (T, eps, mean_k, top-k share)."""
    def primes_upto(N):
        b=bytearray([1])*(N+1); b[0]=b[1]=0
        for i in range(2,int(N**0.5)+1):
            if b[i]: b[i*i::i]=bytearray(len(range(i*i,N+1,i)))
        return [i for i in range(3,N+1) if b[i]]
    qs=primes_upto(p-1); gf=[2.0/(q-2.0) for q in qs]; lg=[math.log(q) for q in qs]
    Rlog=s*math.log(p); n=len(qs)
    E=[0.0]*(n+1); E[0]=1.0
    for g in gf:
        for k in range(n,0,-1): E[k]+=E[k-1]*g
    GpInf=sum(E); D={}
    def dfs(start,plog,w,k):
        D[k]=D.get(k,0.0)+w
        for j in range(start,n):
            if plog+lg[j]<=Rlog+1e-12: dfs(j+1,plog+lg[j],w*gf[j],k+1)
    dfs(0,0.0,1.0,0)
    Tk={k:E[k]-D.get(k,0.0) for k in range(1,n+1)}; Tt=sum(Tk.values())
    mk=sum(k*v for k,v in Tk.items())/Tt
    ks=sorted(Tk,key=lambda k:-Tk[k]); cum=0; cov=[]
    for k in ks:
        cum+=Tk[k]/Tt; cov.append(k)
        if cum>=0.90: break
    return Tt/GpInf, Tt/(GpInf-Tt), mk, [(k,round(Tk[k]/Tt,4)) for k in ks[:6]], sorted(cov)

def saddle_excess_table():
    """连续极限：真值 T=1−F(s) vs Chernoff vs Esscher(saddle) 修正的超额因子。"""
    DT2=0.002; T2=140.0; G=[]
    for i in range(int(T2/DT2)):
        t=(i+0.5)*DT2; si,ci=SiCi(t)
        G.append((t,math.exp(2*(ci-gamma-math.log(t)))/t,2*si))
    def Fcdf(b):
        s=0.0
        for (t,A,ph) in G: s+=A*math.sin(ph-b*t)
        return 0.5-s*DT2/math.pi
    def psi(th):
        s=0.0; k=1; fact=1.0; tk=th
        while k<400:
            s+=tk/(k*fact)
            if abs(tk/(k*fact))<1e-18*max(1,abs(s)) and k>5: break
            k+=1; fact*=k; tk*=th
        return s
    def psip(th): return (math.exp(th)-1)/th if th!=0 else 1.0
    def psip2(th):
        s=0.0; k=2; fact=2.0
        while k<400:
            s+=(k-1)*th**(k-2)/fact
            k+=1; fact*=k
        return s
    print("\n[精度] s | T真值 | Chernoff | × | Esscher | ×")
    for s in (2.0,2.25,2.5,3.0,4.0,6.0,10.0):
        Ttrue=1-Fcdf(s)
        if s<=2.0:
            print("  s=%5.2f T=%.6f  Chernoff 不可用（s≤均值2）"%(s,Ttrue)); continue
        lo,hi=1e-9,60.0
        for _ in range(200):
            mid=(lo+hi)/2
            if 2*psip(mid)<s: lo=mid
            else: hi=mid
        th=(lo+hi)/2; ch=math.exp(2*psi(th)-th*s)
        sig=math.sqrt(2*psip2(th))
        ess=ch*math.exp(th*th*sig*sig/2)*0.5*math.erfc(th*sig/math.sqrt(2))
        print("  s=%5.2f T=%.6f  Ch=%.6f (×%.2f)  Ess=%.6f (×%.3f)"%(s,Ttrue,ch,ch/Ttrue,ess,ess/Ttrue))

if __name__=="__main__":
    # 校验 Si/Ci
    print("[校验] Si(1)=%.10f(0.9460830704) Ci(1)=%.10f(0.3374039229) Si(10)=%.8f(1.65834759) Ci(10)=%.8f(-0.04545643)"
          %(SiCi(1.0)[0],SiCi(1.0)[1],SiCi(10.0)[0],SiCi(10.0)[1]))
    print("[校验] F 单调性/极限:", end=" ")
    prev=-1.0; ok=True
    for b in [x*0.1 for x in range(10,400,5)]:
        f=F(b)
        if f<prev-1e-9: ok=False
        prev=f
    print("monotone" if ok else "NONMONO", " F(30)=%.8f"%F(30.0))
    print("[校验] ε(1.75)=%.6f (repo 极限 1.247)"%(1/F(1.75)-1))
    print("[校验] ε(1.25)=%.6f, ε(2)=%.6f, ε(3)=%.6f"%(1/F(1.25)-1,1/F(2.0)-1,1/F(3.0)-1))
    # ε 网格与收敛检查
    bs=[1.0+0.05*i for i in range(0,182)]+[10.0+0.5*i for i in range(1,62)]
    eps={}
    for b in bs: eps[b]=1.0/F(b)-1.0
    def epsf(b):
        if b in eps: return eps[b]
        k=min(eps.keys(), key=lambda x: abs(x-b))
        return eps[k]
    def Eint(a,b,shift):  # 0.39506∫ eps(β)(β+shift)dβ，Simpson 10000
        N=10000; h=(b-a)/N; s=0.0
        for i in range(N+1):
            x=a+i*h; w=1 if i in (0,N) else (4 if i%2 else 2)
            s+=w*epsf(x)*(x+shift)
        return 0.39506*s*h/3
    Ec=Eint(1.75,35.5,0.5)     # 正确取法 R_p=√(D/p)
    Ed=Eint(1.25,35.0,1.0)     # 文档取法 s_p=(u_p−1)/2
    print("\n[E_ratio] 正确取法 R_p=√(D/p)（s_p=u_p/2）: E_ratio = %.6f" % Ec)
    print("[E_ratio] FEASIBILITY 文档取法 s_p=(u_p−1)/2 : E_ratio = %.6f" % Ed)
    C=256.0
    print("[εu] 459/128030=%.7f ; E_ratio正确/256=%.7f ; 文档取法/256=%.7f" % (459/128030, Ec/C, Ed/C))
    # 紧点截断
    print("\n[紧点] u_p=3.5 (β=1.75): F=%.6f, 缺失质量1−F=%.4f, GpInf/Gp=1+ε=%.4f"%(F(1.75),1-F(1.75),(1+epsf(1.75))))
    print("[紧点] 文档 β=1.25: F=%.6f, 缺失=%.4f, 1+ε=%.4f"%(F(1.25),1-F(1.25),1+epsf(1.25)))
    # 分段表（u_p 段；正确 β=u_p/2）
    segs=[(3.5,4.0),(4.0,5.0),(5.0,6.0),(6.0,8.0),(8.0,12.0),(12.0,20.0),(20.0,48.0),(48.0,71.0)]
    print("\n[分段表] u_p 段 | θ 段 | 权重V(p)/V(z)占比 | ε(β)端点 | 对 E_ratio 贡献 | 占比")
    tot=0.0; rows=[]
    for (u1,u2) in segs:
        th1=4.5/(u2+1); th2=4.5/(u1+1)   # θ=4.5/(u+1)
        # 权重 = ∫2θ^{-3}dθ = θ1^{-2}−θ2^{-2}
        w=th1**-2 - th2**-2
        # 贡献 = 0.39506∫_{u1}^{u2} ε(u/2)(u/2+0.5)·(du/2)? 直接用 β 形式
        b1=u1/2; b2=u2/2
        N=2000; h=(b2-b1)/N; s=0.0
        for i in range(N+1):
            x=b1+i*h; wt=1 if i in (0,N) else (4 if i%2 else 2)
            s+=wt*epsf(x)*(x+0.5)
        c=0.39506*s*h/3
        tot+=c; rows.append((u1,u2,b1,b2,w,c))
    print("  权重合计=%.2f (应=255)"%sum(r[4] for r in rows))
    for (u1,u2,b1,b2,w,c) in rows:
        print("  u∈[%4.1f,%4.1f) β∈[%5.2f,%5.2f) 权重=%.1f (%.1f%%) ε(%g..%g)=%.2f..%.2f 贡献=%.4f (%.1f%%)"
              %(u1,u2,b1,b2,w,100*w/255,epsf(b1),epsf(b2),epsf(b1),epsf(b2),c,100*c/tot))
    print("  合计 E_ratio=%.6f （分解和）"%tot)
    segment_table()
    level_scan()
    print("\n用时 %.1fs"%(time.time()-t0))
