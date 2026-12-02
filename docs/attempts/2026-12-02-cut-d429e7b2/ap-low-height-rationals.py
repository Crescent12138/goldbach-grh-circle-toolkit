"""Rational endpoint checks for the Gm and low-height character estimates."""
from fractions import Fraction as F
from functools import cache
from math import gcd, isqrt

@cache
def log_endpoints(n):
    if n <= 1:
        return F(0), F(0)
    k = n.bit_length() - 1
    p = 1 << k
    a, b = n - p, n + p
    scale = 10**6
    lo, hi = k * 693147, k * 693148
    for j in (1, 3, 5, 7):
        nn, dd = 2 * scale * a**j, j * b**j
        lo += nn // dd
        hi += (nn + dd - 1) // dd
    hi += (scale*a**9+4*b**9-1)//(4*b**9)
    return F(lo, scale), F(hi, scale)

def box(A, B, c=9):
    s=F(isqrt(A))
    al=log_endpoints(A)[0]
    bh=log_endpoints(B)[1]
    cl,ch=log_endpoints(c)
    l14,h14=log_endpoints(14)
    q=log_endpoints(4)[1]
    tlo=log_endpoints(58)[0]-log_endpoints(10)[1]
    thi=log_endpoints(58)[1]-log_endpoints(10)[0]
    t0=F(58,10)
    delta=c/s
    ed=1+delta+delta**2
    edh=1+delta/2+(delta/2)**2
    uh=F('0.693148')+bh/2-cl
    ul=F('0.693147')+al/2-ch
    U=2*s/c
    pi=F('3.1415')
    z2=(-F('2.8377')*(ul-h14)+(uh**2-l14**2)/2)/pi+F('11.75')/14+F('.4')*(1+h14)/14
    z3=3/(2*pi)*(-F('2.8377')+uh+F('.5'))+(F('11.75')+F('.4')*(uh+F(1,3)))/U
    z=edh*((1+delta**2/32)*z2+(1+delta**2/8)*(z3+F('.002')))+8*ed/c+(1+2*(bh+2*delta))/s
    c2=((q-F('2.8377'))*(ul-thi)+(uh**2-tlo**2)/2)/pi+(F('.35')*q+F('6.5'))/t0+F('.35')*(1+thi)/t0
    c3=3/(2*pi)*(q-F('2.8377')+uh+F('.5'))+(F('.35')*q+F('6.5')+F('.35')*(uh+F(1,3)))/U
    chi=edh*((1+delta**2/32)*c2+(1+delta**2/8)*(c3+F('.002')))+(F('1.5')*(F('2.62')*q+F('11.78'))+F('.012')+7*(bh+2*delta))/s
    bound=(c+2*c*c/s+z+chi)/2
    budget=s/(3360*bh)
    return bound,budget

@cache
def phi(d):
    return sum(gcd(i,d)==1 for i in range(1,d+1))

def general_box(A,B,d):
    ph=phi(d)
    c=min(ph,32)
    qa=d//2 if d%4==2 else d
    s=F(isqrt(A))
    t=log_endpoints(B)[1]
    lq=log_endpoints(qa)[1]
    ld=log_endpoints(d)[1]/log_endpoints(2)[0]
    cl,ch=log_endpoints(c)
    ul=log_endpoints(2)[0] + log_endpoints(A)[0]/2 - ch
    uh=log_endpoints(2)[1] + t/2 - cl
    dh=c/s
    ed=1+dh+dh**2
    edh=1+dh/2+(dh/2)**2
    p=(uh**2/2+lq*uh)/F('3.1415')-F('.416')*ul+F('1.922')*lq+F('11.232')
    ex=F('1.5')*(F('2.62')*lq+F('11.78'))+F('.012')+(5+ld)*(t+2*dh)
    bound=F(ph-1,ph)*(edh*(1+dh**2/8)*p+ex/s)+ed*(t+2*dh)**2/(8*F('3.1415')*ph)+(F(c,ph))*(1+F('1.2')*dh)+ld*t/(ph*s)
    budget=s/(3360*t)
    return bound,budget

def mod_three_six_box(A,B):
    log_b=log_endpoints(B)[1]
    z=log_b-F('27.302')
    bound=F('36.9')+F('2.16')*z+F('.04')*z**2+F('.01')
    return bound,F(isqrt(A))/(3360*log_b)

def emit(label,A,B,worst_q,bound,budget):
    assert bound < budget, (label,A,B,worst_q,bound,budget)
    print(label,A,B,worst_q,(bound*1000).__ceil__(),
          (budget*1000).__floor__(),((budget-bound)*1000).__floor__())

if __name__ == '__main__':
    scale=10**12
    print("method A B worst_q bound_up budget_down margin_down (last three in thousandths)")
    for start,end in [(11,12),(12,13),(13,15),(15,20),(20,30),(30,50),(50,82)]:
        emit("q4",start,end,4,*box(start*scale,end*scale))
    for start,end in [(22,24),(24,30),(30,48),(48,82)]:
        emit("q3_q6",start,end,6,*mod_three_six_box(start*scale,end*scale))
    slabs={
        10: [(29,30),(30,33),(33,41)],
        30: [(36,37),(37,40),(40,41)],
        105: [(41,42),(42,44),(44,50),(50,60),(60,82),(82,100)]
    }
    for dmax,intervals in slabs.items():
        for start,end in intervals:
            a,b=start*scale,end*scale
            bound,worst_q=max((general_box(a,b,d)[0],d) for d in range(3,dmax+1))
            budget=general_box(a,b,worst_q)[1]
            emit("q_le_"+str(dmax),start,end,worst_q,bound,budget)


