#!/usr/bin/env python3
"""Independent pen-and-paper mathematical & numerical verification for Wave 4A (10 papers).

Zero external dependencies (Python 3 standard library only). Deterministic outputs.
Covers:
  1. yamada-2015-explicit-chen & 2. bordignon-johnston-starichkova-2022-explicit-chen
  3. bmor-2018-explicit-primes-ap (including exact left-limit jump points x^-)
  4. matomaki-radziwill-2016-multiplicative-short-intervals (incl. Ramare eq.(9) bugfix)
  5. matomaki-radziwill-tao-2015-averaged-chowla (incl. Lemma 1.4 Fourier identity)
  6. tao-2016-log-averaged-chowla (log vs unweighted 2-point Chowla & sign densities)
  7. helfgott-radziwill-2021-expansion-divisibility-parity (divisibility expander spectrum)
  8. pintz-2018-explicit-formula-ii-exceptional-set (exponent ladder & P=X^{2/5} trade-off)
  9. pintz-ruzsa-2003-linnik-goldbach-i (G(alpha) level-set > 0.716344 L & mod-3 K=7 vs K=8)
 10. wu-2004-chen-double-sieve (factor-of-2 Theta(N) reconciliation & exact D(N), D_{1,2}(N))
"""
from __future__ import annotations

import cmath
import math
import sys


def sieve_primes_and_spf(limit: int) -> tuple[list[int], list[int]]:
    """Return (primes <= limit, smallest prime factor array spf[0..limit])."""
    spf = list(range(limit + 1))
    spf[0] = 0
    if limit >= 1:
        spf[1] = 1
    r = int(math.isqrt(limit))
    for i in range(2, r + 1):
        if spf[i] == i:
            for j in range(i * i, limit + 1, i):
                if spf[j] == j:
                    spf[j] = i
    primes = [i for i in range(2, limit + 1) if spf[i] == i]
    return primes, spf


def compute_omega_liouville_mobius(limit: int, spf: list[int]) -> tuple[list[int], list[int], list[int]]:
    """Compute Omega(n), lambda(n), mu(n) for 0..limit."""
    big_omega = [0] * (limit + 1)
    lam = [0] * (limit + 1)
    mu = [0] * (limit + 1)
    lam[1] = 1
    mu[1] = 1
    for n in range(2, limit + 1):
        p = spf[n]
        m = n // p
        big_omega[n] = big_omega[m] + 1
        lam[n] = -lam[m]
        mu[n] = 0 if m % p == 0 else -mu[m]
    return big_omega, lam, mu


def li_numeric(x: float, steps: int = 4000) -> float:
    """Simpson integration of Li(x) = int_2^x dt / log(t) (BMOR eq. (4))."""
    if x <= 2.0:
        return 0.0
    if steps % 2 == 1:
        steps += 1
    # Split [2, x] into log-spaced or sub-intervals for high accuracy
    # Change of variable t = exp(u), u in [ln 2, ln x]: int exp(u)/u du
    a = math.log(2.0)
    b = math.log(x)
    h = (b - a) / steps
    s = math.exp(a) / a + math.exp(b) / b
    for k in range(1, steps):
        u = a + k * h
        w = 4.0 if (k & 1) else 2.0
        s += w * (math.exp(u) / u)
    return s * h / 3.0


def section_1_2_explicit_chen() -> None:
    print("=" * 72)
    print("[1 & 2] Yamada (2015) vs Bordignon-Johnston-Starichkova (2022/2025)")
    print("=" * 72)
    ln10 = math.log(10.0)
    gamma = 0.5772156649015328606
    for label, a in [
        ("Yamada 2015 (uncond, unrefereed)", 36.0),
        ("BJS 2022/2025 v6/IJNT (uncond, proved)", 32.7),
        ("BJS earlier draft (cited in BS 2024)", 32.6),
        ("Bordignon-Starichkova 2024 (GRH)", 14.0),
        ("Chen-Wang 1989 ternary Goldbach", 11.503),
    ]:
        log_N = math.exp(a)
        log10_N = log_N / ln10
        print(f"  exp(exp({a:6.3f})) [{label}]: log N = {log_N:.6e}, log10 N = {log10_N:.6e}")
    print(f"  Exponent reduction ratio exp(36)/exp(32.7) = exp(3.3) = {math.exp(3.3):.6f}")
    print(f"  BJS Theorem 2 universal prime-factor bound: exp(29.3) = {math.exp(29.3):.6e}")

    # Linear sieve functions F(s), f(s) on [1, 4]
    def F_lin(s: float) -> float:
        if 0 < s <= 3.0:
            return 2.0 * math.exp(gamma) / s
        # For 3 <= s <= 5: s*F(s) = 2e^gamma * (1 + int_2^{s-1} log(t-1)/t dt)
        # Numeric integration on [2, s-1]
        n = 1000
        a0, b0 = 2.0, s - 1.0
        h = (b0 - a0) / n
        acc = 0.0
        for k in range(n + 1):
            t = a0 + k * h
            w = 1.0 if k in (0, n) else (4.0 if k % 2 else 2.0)
            acc += w * (math.log(t - 1.0) / t if t > 1.0 else 0.0)
        return 2.0 * math.exp(gamma) * (1.0 + acc * h / 3.0) / s

    def f_lin(s: float) -> float:
        if s <= 2.0:
            return 0.0
        if s <= 4.0:
            return 2.0 * math.exp(gamma) * math.log(s - 1.0) / s
        raise ValueError("s > 4 not needed here")

    print("  Linear sieve F(s), f(s) checks:")
    for s in (1.0, 2.0, 2.5, 3.0, 3.5, 4.0):
        print(f"    s={s:3.1f}: F(s)={F_lin(s):.6f}, f(s)={f_lin(s):.6f}")
    # Check delay ODE (s*f(s))' = F(s-1) at s = 2.5, 3.0, 3.5
    eps_d = 1e-6
    for s in (2.5, 3.0, 3.5):
        lhs = ((s + eps_d) * f_lin(s + eps_d) - (s - eps_d) * f_lin(s - eps_d)) / (2 * eps_d)
        rhs = F_lin(s - 1.0)
        assert abs(lhs - rhs) < 1e-8, (lhs, rhs)
    print("    ODE check (s*f(s))' = F(s-1) on s in {2.5, 3.0, 3.5}: PASS (< 1e-8)")

    # Twin prime constant C_2 and Yamada/BJS U_N base constant
    primes_small, _ = sieve_primes_and_spf(200000)
    C2 = 1.0
    for p in primes_small:
        if p > 2:
            C2 *= 1.0 - 1.0 / ((p - 1) ** 2)
    U_base = 2.0 * math.exp(-gamma) * C2
    print(f"  C_2 (primes <= 2e5) = {C2:.10f}; U_N / prod_{{p|N,p>2}}((p-1)/(p-2)) = 2*e^(-gamma)*C_2 = {U_base:.10f}")
    print(f"  Yamada lower coeff 0.007*2*e^(-gamma) = {0.007 * 2 * math.exp(-gamma):.6f} * Theta(N)")
    print(f"  BJS    lower coeff 2e-4 *2*e^(-gamma) = {2e-4 * 2 * math.exp(-gamma):.6f} * Theta(N)")


def section_3_bmor(primes: list[int], spf: list[int]) -> None:
    print("\n" + "=" * 72)
    print("[3] BMOR (2018) Explicit Primes in AP & Exact Jump-Point Left Limits x^-")
    print("=" * 72)
    # Verify exact BMOR Appendix worst-case left limits x^- vs right limits x
    # Helper to compute psi, theta, pi at x^- (strictly < x) and x (<= x)
    def eval_ap(limit_n: int, q: int, a: int) -> tuple[tuple[float, float, int], tuple[float, float, int]]:
        psi_m = theta_m = 0.0
        pi_m = 0
        # Primes strictly < limit_n
        for p in primes:
            if p >= limit_n:
                break
            lp = math.log(p)
            if p % q == a:
                theta_m += lp
                pi_m += 1
            pk = p
            while pk < limit_n:
                if pk % q == a:
                    psi_m += lp
                pk *= p
        # Jump at limit_n itself
        psi_p, theta_p, pi_p = psi_m, theta_m, pi_m
        # Check if limit_n is prime power
        n = limit_n
        p0 = spf[n]
        if p0 > 1:
            m = n
            while m % p0 == 0:
                m //= p0
            if m == 1 and n % q == a:
                lp0 = math.log(p0)
                psi_p += lp0
                if p0 == n:
                    theta_p += lp0
                    pi_p += 1
        return (psi_m, theta_m, pi_m), (psi_p, theta_p, pi_p)

    phi_map = {3: 2, 4: 2, 5: 4, 8: 4, 46: 22}
    # BMOR Appendix reported worst cases:
    # x >= 10^3: psi at q=4, x=1423^- (0.1659); theta at q=4, x=1597^- (0.3126); pi at q=3, x=1009^- (0.4236)
    # x >= 10^6: psi at q=46, x=1015853^- (0.0106); theta at q=4, x=1000117^- (typo 100117^- in TeX! 0.0233);
    #            pi at q=4, x=1000117^- (0.0267)
    checks = [
        ("psi  (x>=1e3)", 4, 1, 1423, "psi", 0.1659, 0.19),
        ("theta(x>=1e3)", 4, 1, 1597, "theta", 0.3126, 0.40),
        ("pi   (x>=1e3)", 3, 1, 1009, "pi", 0.4236, 0.53),
        ("theta(x>=1e6 typo check 100117)", 4, 1, 100117, "theta", 0.0233, 0.024),
        ("theta(x>=1e6 true 1000117)", 4, 1, 1000117, "theta", 0.0233, 0.024),
        ("pi   (x>=1e6 true 1000117)", 4, 1, 1000117, "pi", 0.0267, 0.027),
        ("psi  (x>=1e6 true 1015853)", 46, 1, 1015853, "psi", 0.0106, 0.011),
    ]
    for label, q, a_hint, x, kind, bmor_val, cor_bound in checks:
        phi_q = phi_map[q]
        best_a_m = None
        best_val_m = -1.0
        best_val_p = -1.0
        lx = math.log(x)
        lix = li_numeric(float(x)) if kind == "pi" else 0.0
        for a in range(1, q):
            if math.gcd(a, q) != 1:
                continue
            (pm, tm, pim), (pp, tp, pip) = eval_ap(x, q, a)
            if kind == "psi":
                vm = abs(pm - x / phi_q) / (x / lx)
                vp = abs(pp - x / phi_q) / (x / lx)
            elif kind == "theta":
                vm = abs(tm - x / phi_q) / (x / lx)
                vp = abs(tp - x / phi_q) / (x / lx)
            else:
                vm = abs(pim - lix / phi_q) / (x / (lx * lx))
                vp = abs(pip - lix / phi_q) / (x / (lx * lx))
            if vm > best_val_m:
                best_val_m = vm
                best_val_p = vp
                best_a_m = a
        print(
            f"  {label:32s} q={q:2d}, a={best_a_m:2d}, x={x:7d}: "
            f"left(x^-)={best_val_m:.6f} vs right(x)={best_val_p:.6f} "
            f"(BMOR={bmor_val:.4f}, Cor1.7<{cor_bound})"
        )

    # Full scan of q in {3, 4, 5, 8} across all coprime a for 1000 <= x <= 200000 checking Cor 1.7, Thm 1.9, Cor 1.6
    scan_max = 200000
    print(f"  Full jump-point scan (both x^- and x) on 10^3 <= x <= {scan_max:,} for q in {{3,4,5,8}}:")
    for q in (3, 4, 5, 8):
        phi_q = phi_map[q]
        coprimes = [a for a in range(1, q) if math.gcd(a, q) == 1]
        theta_cur = {a: 0.0 for a in coprimes}
        pi_cur = {a: 0 for a in coprimes}
        max_theta_cor = 0.0
        max_theta_sqrt = 0.0
        cor16_violations = 0
        # Walk every prime <= scan_max (extrema of step(x) - x/phi(q) occur at primes x^- and x)
        for p in primes:
            if p > scan_max:
                break
            if p >= 1000:
                lp = math.log(p)
                sp = math.sqrt(p)
                for a in coprimes:
                    # Left limit p^-
                    err_m = abs(theta_cur[a] - p / phi_q)
                    max_theta_cor = max(max_theta_cor, err_m / (p / lp))
                    max_theta_sqrt = max(max_theta_sqrt, err_m / sp)
                    if p >= 50 * q * q:
                        lo = p / (phi_q * lp)
                        hi = lo * (1.0 + 2.5 / lp)
                        # Check left limit p^- for Cor 1.6!
                        if not (lo < pi_cur[a] < hi):
                            # Check if p == 50*q^2 or strictly inside; p is prime so p^- > 50*q^2 when p > 50*q^2
                            if p > 50 * q * q:
                                cor16_violations += 1
            a_p = p % q
            if a_p in theta_cur:
                theta_cur[a_p] += math.log(p)
                pi_cur[a_p] += 1
            if p >= 1000:
                lp = math.log(p)
                sp = math.sqrt(p)
                for a in coprimes:
                    # Right-continuous value at p
                    err_p = abs(theta_cur[a] - p / phi_q)
                    max_theta_cor = max(max_theta_cor, err_p / (p / lp))
                    max_theta_sqrt = max(max_theta_sqrt, err_p / sp)
                    if p >= 50 * q * q:
                        lo = p / (phi_q * lp)
                        hi = lo * (1.0 + 2.5 / lp)
                        if not (lo < pi_cur[a] < hi):
                            cor16_violations += 1
        assert max_theta_cor < 0.40
        assert max_theta_sqrt <= 2.072
        assert cor16_violations == 0
        print(
            f"    q={q} (phi={phi_q}): max |theta - x/phi|/(x/log x) = {max_theta_cor:.6f} (<0.40), "
            f"max |theta - x/phi|/sqrt(x) = {max_theta_sqrt:.6f} (<=2.072), Cor1.6 violations = {cor16_violations}"
        )


def section_4_5_6_mr_mrt_tao(primes: list[int], lam: list[int], mu: list[int]) -> None:
    print("\n" + "=" * 72)
    print("[4, 5, 6] Matomaki-Radziwill (2016), MRT (2015), Tao (2016)")
    print("=" * 72)
    # 4a. Verify exact Ramare identity (MR eq. (9) v4 bugfix!) on [1000, 2000] with P=3, Q=19
    X_r = 1000
    block_primes = [p for p in primes if 3 <= p <= 19]
    def in_S(n: int) -> bool:
        return any(n % p == 0 for p in block_primes)

    lhs = sum(lam[n] for n in range(X_r, 2 * X_r + 1) if in_S(n))
    rhs_exact = 0.0
    rhs_buggy = 0.0
    for p in block_primes:
        lo = (X_r + p - 1) // p
        hi = (2 * X_r) // p
        for m in range(lo, hi + 1):
            cnt_m = sum(1 for q in block_primes if m % q == 0)
            ind_coprime = 1 if (m % p != 0) else 0
            rhs_exact += lam[p] * lam[m] / (cnt_m + ind_coprime)
            rhs_buggy += lam[p] * lam[m] / (cnt_m + 1)
    assert abs(lhs - rhs_exact) < 1e-12
    assert abs(lhs - rhs_buggy) > 1.0
    print(
        f"  [MR eq.(9) Ramare bugfix on [1000,2000], P=[3,19]]: "
        f"LHS={lhs}, RHS(exact +1_{{p nmid m}})={rhs_exact:.12f} (err={abs(lhs-rhs_exact):.2e}), "
        f"RHS(buggy +1)={rhs_buggy:.6f} (err={abs(lhs-rhs_buggy):.6f})"
    )

    # 4b. Short-interval variance vs worst-case max for lambda(n) on [50000, 100000]
    X0 = 50000
    pref = [0] * (2 * X0 + 2005)
    for n in range(1, len(pref)):
        pref[n] = pref[n - 1] + lam[n]
    long_avg = (pref[2 * X0] - pref[X0]) / X0
    print(f"  [MR short-interval variance] X={X0:,}, long avg on (X,2X] = {long_avg:+.6f}")
    for h in (10, 30, 100, 300, 1000):
        sq_sum = 0.0
        max_dev = 0.0
        for x in range(X0, 2 * X0):
            s_avg = (pref[x + h] - pref[x]) / h
            d = abs(s_avg - long_avg)
            sq_sum += d * d
            if d > max_dev:
                max_dev = d
        rms = math.sqrt(sq_sum / X0)
        print(f"    h={h:4d}: RMS |short - long| = {rms:.6f} (L2={sq_sum/X0:.6f}), pointwise max = {max_dev:.6f}")

    # 5a. Exact verification of MRT Lemma 1.4 (Fourier identity) on finite sequence f(n)=lambda(n), n in [1, 40]
    N_f = 40
    H_f = 6
    f_seq = [0] + [lam[n] for n in range(1, N_f + 1)]
    # RHS = sum_{|h|<=H} (H - |h|)^2 * |sum_n f(n) f(n+h)|^2
    rhs_f = 0.0
    for h in range(-H_f, H_f + 1):
        c_h = 0
        for n in range(1, N_f + 1):
            m = n + h
            if 1 <= m <= N_f:
                c_h += f_seq[n] * f_seq[m]
        rhs_f += ((H_f - abs(h)) ** 2) * (c_h ** 2)
    # LHS: int_T (int_R |sum_{x <= n <= x+H} f(n) e(alpha n)|^2 dx)^2 dalpha
    # Notice int_R 1_{x<=n, n'<=x+H} dx = max(0, H - |n-n'|), so inner integral = sum_{n,n'} f(n)f(n') max(0,H-|n-n'|) e(alpha(n-n'))
    # Evaluate outer integral over T exactly via M-point DFT with M > 2*H_f (exact since trig poly degree <= H_f!)
    M_dft = 64
    lhs_f = 0.0
    for j in range(M_dft):
        alpha = j / M_dft
        # Inner real trigonometric polynomial P(alpha) = sum_{|h|<=H} (H-|h|) C(h) e(-alpha h)
        inner = 0j
        for h in range(-H_f, H_f + 1):
            c_h = sum(f_seq[n] * f_seq[n + h] for n in range(1, N_f + 1) if 1 <= n + h <= N_f)
            inner += (H_f - abs(h)) * c_h * cmath.exp(-2j * math.pi * alpha * h)
        lhs_f += (inner.real ** 2)
    lhs_f /= M_dft
    assert abs(lhs_f - rhs_f) < 1e-9
    print(f"  [MRT Lemma 1.4 exact Fourier identity (N={N_f}, H={H_f})]: LHS={lhs_f:.6f}, RHS={rhs_f:.6f}, err={abs(lhs_f-rhs_f):.2e}")

    # 5b. Empirical averaged 2-point Chowla over 1 <= h <= H at X = 50,000
    X_c = 50000
    H_max = 200
    corr = {}
    for h in range(1, H_max + 1):
        s = 0
        for n in range(1, X_c + 1):
            s += lam[n] * lam[n + h]
        corr[h] = s
    print(f"  [MRT averaged 2-pt Chowla] X={X_c:,}:")
    for H in (1, 5, 20, 50, 100, 200):
        avg_abs = sum(abs(corr[h]) for h in range(1, H + 1)) / (H * X_c)
        print(f"    H={H:3d}: (1/(H*X)) sum_{{h<=H}} |sum_{{n<=X}} lam(n)lam(n+h)| = {avg_abs:.6f}")

    # 6. Tao (2016) log-averaged vs unweighted 2-point Chowla & 4 sign-pattern log densities
    print("  [Tao 2016 log-averaged vs unweighted 2-pt Chowla (h=1) & sign patterns]:")
    unw = 0
    log_sum = 0.0
    harm = 0.0
    pat_log = {(1, 1): 0.0, (1, -1): 0.0, (-1, 1): 0.0, (-1, -1): 0.0}
    checkpoints = {1000, 10000, 50000, 100000}
    for n in range(1, 100001):
        v = lam[n] * lam[n + 1]
        unw += v
        inv_n = 1.0 / n
        log_sum += v * inv_n
        harm += inv_n
        pat_log[(lam[n], lam[n + 1])] += inv_n
        if n in checkpoints:
            dens = {k: pat_log[k] / harm for k in pat_log}
            print(
                f"    x={n:6d}: unw/x={unw/n:+.6f}, log_avg/H_x={log_sum/harm:+.6f}, "
                f"log_dens(++/+ -/- +/- -) = ({dens[(1,1)]:.4f}, {dens[(1,-1)]:.4f}, {dens[(-1,1)]:.4f}, {dens[(-1,-1)]:.4f})"
            )
    # Truncated logarithmic window (Tao Thm 1.1: x/omega < n <= x eliminates small-n bias!)
    for x_hi, om in ((100000, 100), (100000, 1000)):
        lo = x_hi // om
        w_sum = sum(lam[n] * lam[n + 1] / n for n in range(lo + 1, x_hi + 1))
        w_harm = sum(1.0 / n for n in range(lo + 1, x_hi + 1))
        print(f"    Truncated window ({lo}, {x_hi}] (omega={om}): log_avg/log(omega) = {w_sum/math.log(om):+.6f} (vs /H_win={w_sum/w_harm:+.6f})")
    # Contrast with Goldbach reflected correlation C(N)/N = (1/N) sum_{1<=n<N} lam(n)lam(N-n)
    print("  [Contrast: Goldbach reflected correlation C(N)/N (open P04/B06)]:")
    for N_g in (10000, 50000, 100000):
        c_ref = sum(lam[n] * lam[N_g - n] for n in range(1, N_g))
        print(f"    N={N_g:6d}: C(N)/N = {c_ref/N_g:+.6f}")


def section_7_helfgott_radziwill(primes: list[int], lam: list[int]) -> None:
    print("\n" + "=" * 72)
    print("[7] Helfgott-Radziwill (2021) Divisibility Expander Toy Spectral Check")
    print("=" * 72)
    # Dyadic block V = (N, 2N] with N = 1000, P = primes in [7, 47]
    N = 1000
    P_set = [p for p in primes if 7 <= p <= 47]
    L_sum = sum(1.0 / p for p in P_set)
    # Exclude high-degree vertices with > ceil(2*L_sum) prime factors in P_set (typical X subset V)
    max_deg = math.ceil(2.5 * L_sum)
    verts = list(range(N + 1, 2 * N + 1))
    X_mask = [False] * N
    for idx, n in enumerate(verts):
        deg = sum(1 for p in P_set if n % p == 0)
        if deg <= max_deg:
            X_mask[idx] = True
    kept = sum(X_mask)

    # Operator (A|_X f)(n) = sum_{p in P, p|n, n+-p in X} f(n+-p) - sum_{p in P, n+-p in X} f(n+-p)/p
    # Notice A is NOT symmetric (p|n vs p|(n+-p) — wait: p|n iff p|(n+-p)!! SO A IS EXACTLY SYMMETRIC!!).
    # Verify symmetry explicitly!
    def apply_A(f: list[float]) -> list[float]:
        out = [0.0] * N
        for idx in range(N):
            if not X_mask[idx]:
                continue
            n = N + 1 + idx
            acc = 0.0
            for p in P_set:
                inv_p = 1.0 / p
                div_p = (n % p == 0)
                for sgn in (-1, 1):
                    j = idx + sgn * p
                    if 0 <= j < N and X_mask[j]:
                        if div_p:
                            acc += f[j]
                        acc -= f[j] * inv_p
            out[idx] = acc
        return out

    # Verify exact self-adjointness <Af, g> = <f, Ag> on deterministic test vectors
    u = [math.sin(0.13 * i + 0.5) if X_mask[i] else 0.0 for i in range(N)]
    v = [math.cos(0.29 * i - 0.3) if X_mask[i] else 0.0 for i in range(N)]
    Au = apply_A(u)
    Av = apply_A(v)
    ip1 = sum(Au[i] * v[i] for i in range(N))
    ip2 = sum(u[i] * Av[i] for i in range(N))
    assert abs(ip1 - ip2) < 1e-10, (ip1, ip2)

    # Power iteration for spectral radius ||A|_X||_2 (with deterministic seed)
    w = [math.sin(1.2345 * (i + 1)) if X_mask[i] else 0.0 for i in range(N)]
    norm_w = math.sqrt(sum(x * x for x in w))
    w = [x / norm_w for x in w]
    rayleigh = 0.0
    for _ in range(80):
        Aw = apply_A(w)
        # Apply A^2 for spectral radius regardless of sign
        A2w = apply_A(Aw)
        norm_a2 = math.sqrt(sum(x * x for x in A2w))
        w = [x / norm_a2 for x in A2w]
    Aw = apply_A(w)
    spec_rad = math.sqrt(sum(x * x for x in Aw))

    # Check Corollary eq:choclo mean-square for f = lambda on V
    f_lam = [float(lam[N + 1 + i]) if X_mask[i] else 0.0 for i in range(N)]
    A_lam = apply_A(f_lam)
    msq_lam = sum(x * x for x in A_lam) / kept
    print(f"  Block (1000, 2000], |P|={len(P_set)} (primes in [7,47]), L = sum 1/p = {L_sum:.6f}, sqrt(L) = {math.sqrt(L_sum):.6f}")
    print(f"  Vertex retention |X|/|V| = {kept}/{N} = {kept/N:.4f} (excluded deg > {max_deg})")
    print(f"  Exact self-adjointness check (p|n <=> p|n+-p): |<Au,v>-<u,Av>| = {abs(ip1-ip2):.2e}")
    print(f"  Spectral radius ||A|_X||_2 = {spec_rad:.6f}, ratio ||A|_X||_2 / sqrt(L) = {spec_rad / math.sqrt(L_sum):.4f}")
    print(f"  Mean-square (1/|X|) sum |A|_X lambda|^2 = {msq_lam:.6f}, ratio / L = {msq_lam / L_sum:.4f} (O(1) Ramanujan scaling)")
    print("  Decay rate comparison O(1/sqrt(log log x)) [HR21] vs 1/(log x)^0.99 [Lichtman 2026]:")
    for exp10 in (10, 100, 1000):
        lx = exp10 * math.log(10.0)
        llx = math.log(lx)
        print(f"    x = 10^{exp10:4d}: 1/sqrt(log log x) = {1.0/math.sqrt(llx):.6f}, (log x)^(-0.99) = {lx**(-0.99):.6e}")


def section_8_pintz_exceptional() -> None:
    print("\n" + "=" * 72)
    print("[8] Pintz (2018 Part II) Exceptional Set E(X) < X^0.72 Scaling Ladder")
    print("=" * 72)
    exps = [
        ("Chen-Liu 1989", 0.95),
        ("Li 1999", 0.921),
        ("Li 2000", 0.914),
        ("Lu 2010", 0.879),
        ("Pintz 2018 Thm 1 (uncond)", 0.72),
        ("Pintz 2018 Thm B (Siegel zero)", 0.60),
        ("GRH Parseval floor (HL/Goldston)", 0.50),
    ]
    print("  log10(X^alpha) at X = 10^20, 10^50, 10^100:")
    for name, alpha in exps:
        print(f"    {name:34s} (alpha={alpha:5.3f}): 10^{20*alpha:5.2f} | 10^{50*alpha:5.2f} | 10^{100*alpha:6.2f}")
    # Minor arc budget check: P = X^(2/5) => X/P = X^(3/5) = X^0.60
    print(f"  Minor-arc threshold P = X^(2/5) => X/P = X^{1 - 2/5:.2f} (matches Thm B Siegel-zero floor 3/5 + eps)")
    print(f"  Part I explicit-formula major-arc ceiling kappa < 4/9 = {4/9:.6f} > 2/5 = 0.400000")


def section_9_pintz_ruzsa() -> None:
    print("\n" + "=" * 72)
    print("[9] Pintz-Ruzsa (2003 Part I) G(alpha) Level Set & Mod-3 K=7 vs K=8")
    print("=" * 72)
    thr = 0.716344
    # Exact DFT on M = 2^(L+1) grid (or M = 2^18 for L=16) for G(alpha) = sum_{m=1}^L e(2^m alpha)
    for L, M in ((12, 1 << 14), (16, 1 << 17)):
        # Evaluate G(j/M) directly in O(M * L)
        cnt_thr = 0
        max_abs = 0.0
        l2_acc = 0.0
        for j in range(M):
            # G(j/M) = sum_{m=1}^L exp(2pi i * (j * 2^m mod M) / M)
            s = 0j
            val = (j * 2) % M
            for _ in range(L):
                ang = (2.0 * math.pi * val) / M
                s += complex(math.cos(ang), math.sin(ang))
                val = (val * 2) % M
            a = abs(s)
            l2_acc += a * a
            if a > max_abs:
                max_abs = a
            if a > thr * L:
                cnt_thr += 1
        meas = cnt_thr / M
        n_scale = 2 ** L
        print(
            f"  L={L:2d} (N=2^L={n_scale:6d}, M={M:6d}): "
            f"Parseval L2={l2_acc/M:.6f} (exact {L}), "
            f"mu(|G| > 0.716344 L) = {cnt_thr}/{M} = {meas:.6e}, "
            f"ratio mu / N^(-1/2) = {meas * math.sqrt(n_scale):.4f}"
        )
    # Mod-3 power sum gamma_3(1)^K = (-1/2)^K for K=7 (Part I GRH) vs K=8 (Part II uncond)
    for K in (7, 8):
        g3k = (-0.5) ** K
        print(f"  K={K}: gamma_3(1)^K = (-1/2)^{K} = {g3k:+.8f} ({'negative for 3|N' if g3k < 0 else 'positive for 3|N'})")


def section_10_wu_chen(primes: list[int], big_omega: list[int]) -> None:
    print("\n" + "=" * 72)
    print("[10] Wu (2004) Chen's Double Sieve Constants & Factor-of-2 Reconciliation")
    print("=" * 72)
    # Compute C_2 accurately
    C2 = 1.0
    for p in primes:
        if p > 2 and p <= 200000:
            C2 *= 1.0 - 1.0 / ((p - 1) ** 2)
    prime_set = set(primes)

    def singular_C_N(N: int) -> float:
        prod = C2
        m = N
        for p in primes:
            if p * p > m:
                break
            if m % p == 0:
                if p > 2:
                    prod *= (p - 1) / (p - 2)
                while m % p == 0:
                    m //= p
        if m > 2:
            prod *= (m - 1) / (m - 2)
        return prod

    print("  Normalization reconciliation: Wu's Theta(N) = C_N * N / log^2 N, HL predicts D(N) ~ 2*Theta(N)")
    print("  Goldbach upper D(N) <= K*Theta(N) (ratio K/2 to HL):")
    for label, K in [
        ("Selberg 1949", 16.0),
        ("Pan 1964", 12.0),
        ("Bombieri-Davenport 1966", 8.0),
        ("Chen 1978", 7.8342),
        ("Wu 2004 Thm 1", 7.8209),
    ]:
        print(f"    {label:24s}: K = {K:7.4f} * Theta(N)  = {K/2:7.5f} * [2*Theta(N)]")
    print("  Chen lower D_{1,2}(N) >= H*Theta(N) (ratio H/2 to 2*Theta(N)):")
    for label, H in [
        ("Chen 1973", 0.67),
        ("Halberstam-Richert 1974", 0.689),
        ("Chen 1978a", 0.7544),
        ("Chen 1978b", 0.81),
        ("Cai-Lu 2002", 0.8285),
        ("Wu 2004 Thm 2", 0.836),
        ("Cai 2002/2008", 0.867),
        ("Wu 2008 Part II (0709.3764)", 0.899),
    ]:
        print(f"    {label:28s}: H = {H:6.4f} * Theta(N) = {H/2:7.5f} * [2*Theta(N)]")

    print("  Exact empirical D(N) and D_{1,2}(N) vs Wu (2004) bounds:")
    for N in (10000, 50000, 100000):
        CN = singular_C_N(N)
        theta_N = CN * N / (math.log(N) ** 2)
        D_N = 0
        D_12 = 0
        for p in primes:
            if p >= N:
                break
            rem = N - p
            om = big_omega[rem]
            if om == 1:
                D_N += 1
            if om <= 2:
                D_12 += 1
        print(
            f"    N={N:6d}: Theta(N)={theta_N:8.2f}, D(N)={D_N:4d} ({D_N/theta_N:.3f}*Theta <= 7.8209), "
            f"D_{{1,2}}(N)={D_12:5d} ({D_12/theta_N:.3f}*Theta >= 0.836 [Wu04], >= 0.899 [Wu08])"
        )
        assert D_N <= 7.8209 * theta_N
        assert D_12 >= 0.899 * theta_N


def main() -> int:
    limit = 1050000
    primes, spf = sieve_primes_and_spf(limit)
    big_omega, lam, mu = compute_omega_liouville_mobius(limit, spf)
    section_1_2_explicit_chen()
    section_3_bmor(primes, spf)
    section_4_5_6_mr_mrt_tao(primes, lam, mu)
    section_7_helfgott_radziwill(primes, lam)
    section_8_pintz_exceptional()
    section_9_pintz_ruzsa()
    section_10_wu_chen(primes, big_omega)
    print("\nALL WAVE 4A INDEPENDENT MATHEMATICAL & NUMERICAL CHECKS PASSED.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
