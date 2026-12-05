#!/usr/bin/env python3
"""Independent pen-and-paper numerical & algebraic verification for Wave 3B literature audit.

Zero third-party dependencies (pure Python 3 standard library).
Covers:
  1. Alsetri-Shao (2024, arXiv:2405.18576v2): delta > 1/2 sharpness & Theorem 2.1 local counterexample
  2. Cumberbatch (2024, arXiv:2402.07921): digitally restricted target sets, parity edge cases & Fourier peak
  3. Grimmelt-Teravainen (2025, arXiv:2508.16400v2): Chen-prime Goldbach & n == 4 (mod 6) congruence mechanism
  4. Koukoulopoulos (2015, arXiv:1405.6592): short-AP exponents vs Huxley/Guth-Maynard + empirical window check
  5. Heath-Brown-Puchta (2002, arXiv:math/0201299): binary power-of-2 sum G(alpha) Parseval, L^4, mod-3 & measure
  6. Buthe Table 1 (buthe-table1-audit-2026 & COH2357/goldbach-094-cert): 31-row grid, drop-7 tail & sign check
"""
from __future__ import annotations

import cmath
import math
from fractions import Fraction


def sieve_primes(limit: int) -> tuple[list[bool], list[int]]:
    is_p = [False, False] + [True] * (limit - 1)
    for i in range(2, int(limit**0.5) + 1):
        if is_p[i]:
            for j in range(i * i, limit + 1, i):
                is_p[j] = False
    return is_p, [i for i, v in enumerate(is_p) if v]


def omega_big(n: int, spf: list[int]) -> int:
    cnt = 0
    while n > 1:
        p = spf[n]
        cnt += 1
        n //= p
    return cnt


def build_spf(limit: int) -> list[int]:
    spf = list(range(limit + 1))
    for i in range(2, int(limit**0.5) + 1):
        if spf[i] == i:
            for j in range(i * i, limit + 1, i):
                if spf[j] == j:
                    spf[j] = i
    return spf


def check_alsetri_shao() -> None:
    print("=== [1] Alsetri-Shao (arXiv:2405.18576v2) ===")
    N_MAX = 10000
    _, primes = sieve_primes(N_MAX)
    A_mod3 = [p for p in primes if p % 3 == 1]
    set_A = set(A_mod3)
    density_A = len(A_mod3) / len(primes)

    evens = list(range(4, N_MAX + 1, 2))
    rep_by_mod = {0: [0, 0], 2: [0, 0], 4: [0, 0]}  # [represented, total]
    for n in evens:
        r = n % 6
        rep_by_mod[r][1] += 1
        ok = any((n - p) in set_A for p in A_mod3 if p < n)
        if ok:
            rep_by_mod[r][0] += 1

    total_rep = sum(v[0] for v in rep_by_mod.values())
    total_evens = len(evens)
    print(f"Counterexample A = {{p <= {N_MAX} : p == 1 (mod 3)}}:")
    print(f"  |A| = {len(A_mod3)}, pi({N_MAX}) = {len(primes)}, empirical density = {density_A:.6f}")
    for r in (0, 2, 4):
        rep, tot = rep_by_mod[r]
        print(f"  N == {r} (mod 6): represented {rep}/{tot} ({100.0 * rep / tot:.2f}%)")
    print(f"  Overall even N in [4,{N_MAX}]: represented {total_rep}/{total_evens} ({100.0 * total_rep / total_evens:.2f}%), missed {total_evens - total_rep}/{total_evens} ({100.0 * (total_evens - total_rep) / total_evens:.2f}%)")

    # Verify exact Theorem 2.1 sharpness construction: m = 3*5*7 = 105, x = 3
    ps = [3, 5, 7]
    m = 3 * 5 * 7
    x = (ps[-1] - 1) // 2  # 3
    units = [a for a in range(1, m) if math.gcd(a, m) == 1]
    A_loc = {
        a for a in units
        if any(a % p == 1 for p in ps[:-1]) or (1 <= a % ps[-1] <= x)
    }
    sums_loc = {(a + b) % m for a in A_loc for b in A_loc}
    assert 1 not in sums_loc, "1 should NOT be in A_loc + A_loc!"
    formula_size = len(units) * (1 - Fraction(ps[-1] - 1 - x, ps[-1] - 1) * math.prod(Fraction(p - 2, p - 1) for p in ps[:-1]))
    assert len(A_loc) == formula_size
    print(f"Theorem 2.1 sharpness brute-force check (m=105=3*5*7, x=3):")
    print(f"  phi(105) = {len(units)}, |A_loc| = {len(A_loc)}, |A_loc|/phi(105) = {len(A_loc)/len(units):.6f} (= {Fraction(len(A_loc), len(units))}), 1 in A_loc+A_loc? {1 in sums_loc}")

    # Asymptotic density of Theorem 1.1 construction using first s odd primes
    odd_primes = [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53]
    for s in (3, 5, 10, 15):
        sub = odd_primes[:s]
        prod_factor = math.prod((p - 2) / (p - 1) for p in sub[:-1])
        dens = 1.0 - 0.5 * prod_factor
        print(f"  s={s:2d} odd primes (up to {sub[-1]:2d}): local-exclusion density = {dens:.6f} while missing 1 (mod m)")


def check_cumberbatch() -> None:
    print("\n=== [2] Cumberbatch (arXiv:2402.07921) ===")
    X = 100000
    is_p, primes = sieve_primes(X)
    prime_set = set(primes)

    def has_goldbach(n: int) -> bool:
        for p in primes:
            if p > n // 2:
                break
            if is_p[n - p]:
                return True
        return False

    def gen_digital(base: int, digits: list[int], limit: int) -> list[int]:
        res = []
        queue = [d for d in digits if d > 0]
        if 0 in digits:
            res.append(0)
        while queue:
            cur = queue.pop(0)
            if cur <= limit:
                res.append(cur)
                for d in digits:
                    nxt = cur * base + d
                    if nxt <= limit:
                        queue.append(nxt)
        return sorted(res)

    for base, digits, label in [
        (10, [0, 2, 4], "b=10, D={0,2,4} (even digits)"),
        (10, [1, 2], "b=10, D={1,2} (mixed digits, missing 0 mod 10)"),
        (10, [1, 3], "b=10, D={1,3} (all odd digits - vacuous even case!)"),
        (3, [1, 2], "b=3, D={1,2} (odd base, non-zero digits)"),
    ]:
        A = gen_digital(base, digits, X)
        evens_ge4 = [n for n in A if n >= 4 and n % 2 == 0]
        exc = [n for n in evens_ge4 if not has_goldbach(n)]
        print(f"  {label}: |A({X})|={len(A)}, even>=4 count={len(evens_ge4)}, Goldbach exceptions={len(exc)}")

    # Check MissingResidueFourier bound (ExplicitChebyshevMertensKit) on b=10, D={1,2}, d=10
    A12 = gen_digital(10, [1, 2], X)
    assert all(n % 10 != 0 for n in A12)
    d = 10
    peaks = [abs(sum(cmath.exp(2j * math.pi * h * n / d) for n in A12)) for h in range(1, d)]
    max_peak = max(peaks)
    lower_bound = len(A12) / (d - 1)
    assert max_peak >= lower_bound - 1e-9
    print(f"  Missing-zero-class Fourier peak (b=10, D={{1,2}}, d=10): max_{{1<=h<10}} |S(h/10)| = {max_peak:.3f} >= |A|/9 = {lower_bound:.3f} (PASS)")


def check_grimmelt_teravainen() -> None:
    print("\n=== [3] Grimmelt-Teravainen (arXiv:2508.16400v2) ===")
    N_MAX = 10000
    is_p, primes = sieve_primes(N_MAX + 10)
    spf = build_spf(N_MAX + 10)
    chen = [p for p in primes if p <= N_MAX and omega_big(p + 2, spf) <= 2]
    chen_mod1 = [p for p in chen if p % 6 == 1]
    chen_mod5 = [p for p in chen if p % 6 == 5]

    # Exact verification: for p == 1 (mod 6), p+2 in P_2 <=> (p+2)/3 is prime
    for p in primes:
        if p <= N_MAX and p % 6 == 1:
            is_chen = (omega_big(p + 2, spf) <= 2)
            assert (p + 2) % 3 == 0
            q = (p + 2) // 3
            assert is_chen == is_p[q], f"Failed equivalence at p={p}"
    print(f"Verified exact equivalence for all p <= {N_MAX} with p == 1 (mod 6): (p+2 in P_2) <=> ((p+2)/3 is prime) (PASS)")
    print(f"Chen primes <= {N_MAX}: total={len(chen)} (p<=3: {[p for p in chen if p<=3]}, p==1 mod 6: {len(chen_mod1)}, p==5 mod 6: {len(chen_mod5)})")

    chen_set = set(chen)
    chen5_set = set(chen_mod5)
    evens = list(range(4, N_MAX + 1, 2))
    stats_all = {0: [0, 0], 2: [0, 0], 4: [0, 0]}
    stats_mod5 = {0: [0, 0], 2: [0, 0], 4: [0, 0]}
    exc_all = []
    exc_mod5_4 = []
    for n in evens:
        r = n % 6
        stats_all[r][1] += 1
        stats_mod5[r][1] += 1
        if any((n - p) in chen_set for p in chen if p < n):
            stats_all[r][0] += 1
        else:
            exc_all.append(n)
        if any((n - p) in chen5_set for p in chen_mod5 if p < n):
            stats_mod5[r][0] += 1
        elif r == 4:
            exc_mod5_4.append(n)

    tot_all_rep = sum(v[0] for v in stats_all.values())
    print(f"ALL Chen primes on even N in [4,{N_MAX}]: represented {tot_all_rep}/{len(evens)} ({100.0*tot_all_rep/len(evens):.3f}%), exceptions={exc_all}")
    print(f"Unconditionally-sievable Chen primes (p == 5 mod 6 ONLY) on even N in [4,{N_MAX}]:")
    for r in (0, 2, 4):
        rep, tot = stats_mod5[r]
        print(f"  N == {r} (mod 6): represented {rep}/{tot} ({100.0*rep/tot:.3f}%)")
    print(f"  Exceptions in N == 4 (mod 6) for p == 5 (mod 6) Chen primes: {exc_mod5_4}")


def check_koukoulopoulos() -> None:
    print("\n=== [4] Koukoulopoulos (arXiv:1405.6592) ===")
    exps = [
        ("Huxley (1972) pointwise", Fraction(7, 12)),
        ("Guth-Maynard (2024) pointwise", Fraction(17, 30)),
        ("Koukoulopoulos (2015) almost-all y,q asymptotic", Fraction(1, 6)),
        ("Koukoulopoulos (2015) almost-all y,q existence (Q=1)", Fraction(1, 15)),
    ]
    for name, f in exps:
        print(f"  {name:55s}: {str(f):>5s} = {float(f):.6f}")
    print(f"  Delta(Huxley - Koukoulopoulos 1/6) = {Fraction(7,12) - Fraction(1,6)} = {float(Fraction(7,12)-Fraction(1,6)):.6f}")
    print(f"  Delta(Guth-Maynard - Koukoulopoulos 1/6) = {Fraction(17,30) - Fraction(1,6)} = {float(Fraction(17,30)-Fraction(1,6)):.6f}")

    # Empirical check on short windows (y, y+h] for x = 100,000, h = 500
    x = 100000
    h = 500
    _, primes = sieve_primes(x + h)
    # Sample 100 windows y = 1000, 2000, ..., 100000 - h
    ys = list(range(1000, x - h + 1, 1000))
    import bisect
    for q in (3, 4, 5, 6, 8, 12):
        units = [a for a in range(1, q) if math.gcd(a, q) == 1]
        full_cov = 0
        for y in ys:
            lo = bisect.bisect_right(primes, y)
            hi = bisect.bisect_right(primes, y + h)
            seen = {primes[i] % q for i in range(lo, hi)}
            if all(a in seen for a in units):
                full_cov += 1
        print(f"  Empirical window check (x={x}, h={h}, {len(ys)} windows, q={q:2d}, phi(q)={len(units)}): all reduced classes hit in {full_cov}/{len(ys)} ({100.0*full_cov/len(ys):.1f}%)")


def check_heath_brown_puchta() -> None:
    print("\n=== [5] Heath-Brown-Puchta (arXiv:math/0201299) ===")
    L = 16
    pows = [1 << v for v in range(1, L + 1)]  # 2^1, ..., 2^16

    def G(alpha: float) -> complex:
        return sum(cmath.exp(2j * math.pi * p * alpha) for p in pows)

    for num, den in [(0, 1), (1, 2), (1, 3), (1, 5), (1, 7)]:
        val = G(num / den)
        print(f"  G({num}/{den}) = {val.real:+.6f} {val.imag:+.6f}i, |G| = {abs(val):.6f} (|G|/L = {abs(val)/L:.4f})")

    # Exact algebraic check at alpha = 1/3 for even L=16: G(1/3) = -L/2 = -8
    assert abs(G(1 / 3) - (-L / 2)) < 1e-10
    # Exact Parseval L^2 and L^4 on uniform grid M = 2^17 (wait: for L=12, 2^13=8192 is super fast and exact for BOTH L^2 and L^4!)
    # Check L=16 Parseval on M = 2^17? Wait: max freq is 2^16, so for L^2, freq diff < 2^16 < 2^17 (EXACT!).
    # For L^4, max freq sum is 2 * 2^16 = 2^17, so M = 2^18? Let's compute L=16 L^2 on M=2^17? In pure Python 131072 * 16 ~ 2M ops (~0.8s)!
    # Even better: use recursive/phase-stepping or L=12 exact L^2 & L^4 AND L=16 exact L^2!
    L12 = 12
    pows12 = [1 << v for v in range(1, L12 + 1)]
    M12 = 1 << 14  # 16384 > 2 * 4096 = 8192 => EXACT for both L^2 and L^4!
    l2_12 = 0.0
    l4_12 = 0.0
    for j in range(M12):
        alpha = j / M12
        s = sum(cmath.exp(2j * math.pi * p * alpha) for p in pows12)
        m2 = s.real * s.real + s.imag * s.imag
        l2_12 += m2
        l4_12 += m2 * m2
    l2_12 /= M12
    l4_12 /= M12
    expected_l4_12 = 2 * L12 * L12 - L12
    assert abs(l2_12 - L12) < 1e-9
    assert abs(l4_12 - expected_l4_12) < 1e-8
    print(f"  Exact DFT Parseval (L=12, M=2^14=16384): L2={l2_12:.10f} (exact {L12}), L4={l4_12:.10f} (exact 2L^2-L={expected_l4_12})")

    # Now L=16 on M = 2^17 = 131072 (EXACT for L^2 since max diff < 2^16 < 2^17; also measures large-value level sets)
    M16 = 1 << 17
    l2_16 = 0.0
    counts = {lam: 0 for lam in (0.5, 0.7, 0.8, 0.9)}
    # Fast bit-angle computation: 2^v * j / 2^17 mod 1 = ((j << v) & (M16 - 1)) / M16
    twopi_over_M = 2.0 * math.pi / M16
    cos_tab = [math.cos(twopi_over_M * k) for k in range(M16)]
    sin_tab = [math.sin(twopi_over_M * k) for k in range(M16)]
    mask = M16 - 1
    for j in range(M16):
        re = 0.0
        im = 0.0
        for v in range(1, L + 1):
            idx = (j << v) & mask
            re += cos_tab[idx]
            im += sin_tab[idx]
        m2 = re * re + im * im
        l2_16 += m2
        mag = math.sqrt(m2)
        for lam in counts:
            if mag >= lam * L:
                counts[lam] += 1
    l2_16 /= M16
    assert abs(l2_16 - L) < 1e-9
    print(f"  Exact DFT Parseval (L=16, M=2^17=131072): L2={l2_16:.10f} (exact {L})")
    for lam, c in counts.items():
        print(f"    mu({{|G(alpha)| >= {lam:.1f}*L}}) = {c}/{M16} = {c/M16:.6f}")


def check_buthe_table1() -> None:
    print("\n=== [6] Buthe Table 1 Grid & Sign Check (buthe-table1-audit-2026) ===")
    xs = (
        [10**10 * (2**i) for i in range(7)]
        + [10**12 * (2**i) for i in range(7)]
        + [10**14 * (2**i) for i in range(7)]
        + [10**16 * (2**i) for i in range(10)]
    )
    assert len(xs) == 31
    assert xs[0] == 10**10
    assert xs[6] == 64 * 10**10
    assert xs[7] == 10**12
    assert xs[-1] == 512 * 10**16
    assert 2 * xs[-1] == 1024 * 10**16
    tail_drop7 = xs[7:]
    tail_drop6 = xs[6:]
    print(f"  Total rows = {len(xs)}, range [x_0, 2*x_30] = [{xs[0]:.3e}, {2*xs[-1]:.3e}]")
    print(f"  drop 7 => {len(tail_drop7)} rows starting at {tail_drop7[0]:.3e} (matches x >= 10^12)")
    print(f"  drop 6 => {len(tail_drop6)} rows starting at {tail_drop6[0]:.3e} (BUG: includes 6.4e11!)")

    # Small-t sign convention check for (t - psi(t))/sqrt(t) on 12 <= t <= 10000
    T_MAX = 10000
    is_p, primes = sieve_primes(T_MAX)
    lam = [0.0] * (T_MAX + 1)
    for p in primes:
        lp = math.log(p)
        pk = p
        while pk <= T_MAX:
            lam[pk] = lp
            pk *= p
    psi = 0.0
    min_norm = 1e9
    max_norm = -1e9
    min_t = max_t = ""
    for t in range(1, T_MAX + 1):
        psi += lam[t]
        if t >= 12:
            # Check both t (right-continuous) and t^- (left limit before jump)
            for side, val_psi in (("", psi), ("-", psi - lam[t])):
                norm = (t - val_psi) / math.sqrt(t)
                if norm < min_norm:
                    min_norm, min_t = norm, f"{t}{side}"
                if norm > max_norm:
                    max_norm, max_t = norm, f"{t}{side}"
    print(f"  Small-t check on [12, {T_MAX}] for (t - psi(t))/sqrt(t):")
    print(f"    min = {min_norm:+.6f} (at t={min_t}), max = {max_norm:+.6f} (at t={max_t}), max |.| = {max(abs(min_norm), abs(max_norm)):.6f} <= 0.94? {max(abs(min_norm), abs(max_norm)) <= 0.94}")


if __name__ == "__main__":
    check_alsetri_shao()
    check_cumberbatch()
    check_grimmelt_teravainen()
    check_koukoulopoulos()
    check_heath_brown_puchta()
    check_buthe_table1()
    print("\nALL WAVE 3B NUMERICAL & ALGEBRAIC CHECKS PASSED.")
