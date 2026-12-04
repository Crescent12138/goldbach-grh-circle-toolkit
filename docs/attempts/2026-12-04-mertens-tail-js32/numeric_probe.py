import math, sys, time

def primes_upto(n):
    if n < 2: return []
    sieve = bytearray([1])*(n+1); sieve[0]=sieve[1]=0
    for i in range(2, int(n**0.5)+1):
        if sieve[i]:
            sieve[i*i::i] = bytearray(len(sieve[i*i::i]))
    return [i for i in range(2, n+1) if sieve[i]]

def mertens_const(limit_prime=10_000_000):
    # gamma + sum_p (log(1-1/p) + 1/p); tail beyond limit tiny
    g = 0.57721566490153286060651209008240243104215933593992
    ps = primes_upto(limit_prime)
    s = 0.0
    for p in ps:
        s += math.log1p(-1.0/p) + 1.0/p
    return g + s

def reciprocal_sum_sieve(n):
    # segmented sieve summing 1/p for p <= n
    if n < 2: return 0.0
    r = int(n**0.5)+1
    base = primes_upto(r)
    total = 0.0
    seg = 1 << 20
    start = 2
    while start <= n:
        end = min(n, start+seg-1)
        block = bytearray([1])*(end-start+1)
        for p in base:
            lo = max(p*p, ((start+p-1)//p)*p)
            if lo > end: continue
            step = p
            block[lo-start::step] = bytearray(len(range(lo-start, end-start+1, step)))
        # sum reciprocals of surviving numbers > 1
        chunk = 0.0
        for i, v in enumerate(block):
            if v:
                m = start+i
                if m >= 2: chunk += 1.0/m
        total += chunk
        start = end+1
    return total

if __name__ == "__main__":
    t0=time.time()
    M0 = mertens_const()
    print(f"M0(approx) = {M0:.15f}   [{time.time()-t0:.1f}s]")
    for n in [10**6, 10**7, 10**8]:
        t=time.time()
        S = reciprocal_sum_sieve(n)
        R = S - math.log(math.log(n)) - M0
        print(f"x=1e{int(round(math.log10(n)))}  S={S:.12f}  R={R:.3e}  budget_low={2.964e-6/math.log(n):.3e}  budget_up={6.836e-6/math.log(n):.3e}  ratioR/budget_low={R/(2.964e-6/math.log(n)):.3f}  [{time.time()-t:.1f}s]")
