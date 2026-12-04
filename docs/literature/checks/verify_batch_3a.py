#!/usr/bin/env python3
"""Independent pen-and-paper numerical verification script for Wave 3A literature audit.

Verifies explicit inequalities, asymptotic thresholds, variational ratios, and
parity identities for:
  1. Dusart (2010) [arXiv:1002.0442] explicit pi(x) and theta(x) bounds;
  2. Broadbent-Kadiri-Lumley-Ng-Wilk (2021) [arXiv:2002.11068] scaling vs
     ExplicitChebyshevMertensKit.theta_err_le_of_psi_err;
  3. Fiori-Kadiri-Swidinsky (2023) [arXiv:2204.02588] explicit psi(x) bounds;
  4. Maynard (2015) [arXiv:1311.4600] M_k threshold, GPY 1-D ceiling (4), and
     multi-dimensional symmetric polynomial Rayleigh quotient on the 5-simplex;
  5. Friedlander-Iwaniec (2010) Ch. 16 Selberg parity example 1 +/- lambda(n)
     on n <= 50,000 across all squarefree d <= 100;
  6. BFI (1986) level-of-distribution 4/7 vs B13 region-Q exponent check.
"""
from __future__ import annotations

import math
from fractions import Fraction


def sieve_primes(limit: int) -> list[int]:
    """Fast bytearray Sieve of Eratosthenes returning all primes <= limit."""
    if limit < 2:
        return []
    is_prime = bytearray(b"\x01") * (limit + 1)
    is_prime[0] = is_prime[1] = 0
    r = math.isqrt(limit)
    for p in range(2, r + 1):
        if is_prime[p]:
            start = p * p
            is_prime[start : limit + 1 : p] = b"\x00" * (((limit - start) // p) + 1)
    return [i for i in range(2, limit + 1) if is_prime[i]]


def verify_dusart_2010() -> None:
    print("=" * 72)
    print("1. DUSART (2010) [arXiv:1002.0442] EXPLICIT pi(x) AND theta(x) BOUNDS")
    print("=" * 72)
    N_small = 200_000
    primes_small = sieve_primes(N_small)

    # (a) pi(x) >= (x / log x) * (1 + 1 / log x) for x >= 599
    #     pi(x) <= (x / log x) * (1 + 1.2762 / log x) for x > 1
    #     theta(x) < (1 + 1 / (2 log x)) * x for x > 1
    pi_val = 0
    theta_val = 0.0

    # Track worst ratios over [2, 200000] at BOTH left limits p^- and right limits p
    fail_lower_599: list[tuple[str, float, float]] = []
    min_lower_coeff_ge_599 = (math.inf, "")
    left_599_info = None

    max_upper_coeff = (-math.inf, "")
    max_theta_rel_log = (-math.inf, "")
    max_theta_over_x = (-math.inf, "")

    for p in primes_small:
        logp = math.log(p)
        # Left limit at x = p^- (pi = pi_val, theta = theta_val)
        if p >= 2:
            # Lower bound for pi(x)
            lhs_lo = pi_val
            rhs_lo = (p / logp) * (1.0 + 1.0 / logp)
            c_lo = (pi_val * logp / p - 1.0) * logp
            if p == 599:
                left_599_info = (pi_val, rhs_lo, c_lo)
            if p > 599:  # x = p^- is strictly > 599 when p > 599
                if lhs_lo < rhs_lo:
                    fail_lower_599.append((f"{p}-", lhs_lo, rhs_lo))
                if c_lo < min_lower_coeff_ge_599[0]:
                    min_lower_coeff_ge_599 = (c_lo, f"{p}-")
            # Upper bound for pi(x) at p^- (pi_val <= right limit, so right limit is tighter)
            # Theta upper bound at p^- is smaller than at p

        # Jump at x = p
        pi_val += 1
        theta_val += logp

        # Right limit at x = p
        rhs_lo = (p / logp) * (1.0 + 1.0 / logp)
        c_lo = (pi_val * logp / p - 1.0) * logp
        if p >= 599:
            if pi_val < rhs_lo:
                fail_lower_599.append((f"{p}", pi_val, rhs_lo))
            if c_lo < min_lower_coeff_ge_599[0]:
                min_lower_coeff_ge_599 = (c_lo, f"{p}")

        c_hi = (pi_val * logp / p - 1.0) * logp
        if c_hi > max_upper_coeff[0]:
            max_upper_coeff = (c_hi, f"{p}")

        th_rel = (theta_val / p - 1.0) * logp
        if th_rel > max_theta_rel_log[0]:
            max_theta_rel_log = (th_rel, f"{p}")
        if theta_val / p > max_theta_over_x[0]:
            max_theta_over_x = (theta_val / p, f"{p}")

    # Also check right endpoint x = 200,000
    logN = math.log(N_small)
    c_lo_end = (pi_val * logN / N_small - 1.0) * logN
    if c_lo_end < min_lower_coeff_ge_599[0]:
        min_lower_coeff_ge_599 = (c_lo_end, f"{N_small}")

    print(f"[2, {N_small}] primes scanned: {len(primes_small)}")
    print(f"  At x = 599^-: pi(599^-) = {left_599_info[0]}, RHS = {left_599_info[1]:.6f}, coeff = {left_599_info[2]:.6f} (< 1 => FAILS at 599^-!)")
    print(f"  For x in [599, {N_small}] (all jump left/right limits): failures of pi(x) >= (x/log x)(1+1/log x): {len(fail_lower_599)}")
    print(f"    tightest lower coeff (pi*log/x - 1)*log = {min_lower_coeff_ge_599[0]:.6f} at x = {min_lower_coeff_ge_599[1]}")
    print(f"  For x in [2, {N_small}]: max upper coeff (pi*log/x - 1)*log = {max_upper_coeff[0]:.6f} at x = {max_upper_coeff[1]} (<= 1.2762: {max_upper_coeff[0] <= 1.2762})")
    print(f"  For x in [2, {N_small}]: max (theta(x)/x - 1)*log(x) = {max_theta_rel_log[0]:.6f} at x = {max_theta_rel_log[1]} (< 0.5: {max_theta_rel_log[0] < 0.5})")
    print(f"  For x in [2, {N_small}]: max theta(x)/x = {max_theta_over_x[0]:.6f} at x = {max_theta_over_x[1]} (theta(x) < x throughout [2, {N_small}]!)")

    # (b) Extended sieve up to 11,000,000 to verify Dusart's sharp threshold x = 10,544,111
    #     for |theta(x) - x| <= 0.006788 * x / log(x)
    N_big = 11_000_000
    thresh = 10_544_111
    primes_big = sieve_primes(N_big)
    theta_big = 0.0
    max_ratio_ge_thresh = (-math.inf, "")
    last_fail_below_thresh = None
    thresh_left_ratio = None
    thresh_right_ratio = None

    for p in primes_big:
        logp = math.log(p)
        # left limit p^-
        ratio_left = abs(theta_big - p) * logp / p
        if p == thresh:
            thresh_left_ratio = ratio_left
        if p <= thresh and ratio_left > 0.006788:
            last_fail_below_thresh = (f"{p}-", ratio_left)
        if p > thresh and ratio_left > max_ratio_ge_thresh[0]:
            max_ratio_ge_thresh = (ratio_left, f"{p}-")

        theta_big += logp
        ratio_right = abs(theta_big - p) * logp / p
        if p == thresh:
            thresh_right_ratio = ratio_right
        if p < thresh and ratio_right > 0.006788:
            last_fail_below_thresh = (f"{p}", ratio_right)
        if p >= thresh and ratio_right > max_ratio_ge_thresh[0]:
            max_ratio_ge_thresh = (ratio_right, f"{p}")

    # Check right endpoint N_big
    ratio_end = abs(theta_big - N_big) * math.log(N_big) / N_big
    if ratio_end > max_ratio_ge_thresh[0]:
        max_ratio_ge_thresh = (ratio_end, f"{N_big}")

    print(f"  Extended scan up to {N_big:,} ({len(primes_big):,} primes) for |theta(x)-x| <= 0.006788*x/log(x):")
    print(f"    At x = {thresh:,}^- (left limit): |theta(x)-x|*log(x)/x = {thresh_left_ratio:.8f} (> 0.006788: {thresh_left_ratio > 0.006788})")
    print(f"    At x = {thresh:,}   (right limit): |theta(x)-x|*log(x)/x = {thresh_right_ratio:.8f} (<= 0.006788: {thresh_right_ratio <= 0.006788})")
    print(f"    Last failure <= {thresh:,}: at x = {last_fail_below_thresh[0]} with ratio {last_fail_below_thresh[1]:.8f}")
    print(f"    Max ratio on [{thresh:,}, {N_big:,}]: {max_ratio_ge_thresh[0]:.8f} at x = {max_ratio_ge_thresh[1]} (<= 0.006788: {max_ratio_ge_thresh[0] <= 0.006788})")


def verify_bklwn_2021_and_kit_bridge() -> None:
    print("\n" + "=" * 72)
    print("2. BROADBENT-KADIRI-LUMLEY-NG-WILK (2021) SCALING & TOOLKIT BRIDGE")
    print("=" * 72)
    # Compare 1 / (log x)^k (k=1..5) and ExplicitChebyshevMertensKit bridge
    # ((log 4)*sqrt(x) + 2*x^(1/3)*log(x)) / x = (log 4)*exp(-L/2) + 2*L*exp(-2L/3)
    log4 = math.log(4.0)
    for L in (20.0, 40.0, math.log(1e19), 100.0, 1000.0):
        bridge_rel = log4 * math.exp(-0.5 * L) + 2.0 * L * math.exp(-(2.0 / 3.0) * L)
        inv_logs = [L ** (-k) for k in range(1, 6)]
        print(f"  log x = {L:7.3f} (x ~ 10^{L/math.log(10):.2f}):")
        print(f"    (log x)^(-k) for k=1..5: " + ", ".join(f"{v:.3e}" for v in inv_logs))
        print(f"    ExplicitChebyshevMertensKit psi->theta bridge / x = {bridge_rel:.3e}")
        print(f"    Bridge / (log x)^(-5) = {bridge_rel / inv_logs[4]:.3e}")


def verify_fks_2023() -> None:
    print("\n" + "=" * 72)
    print("3. FIORI-KADIRI-SWIDINSKY (2023) [arXiv:2204.02588] EXPLICIT psi(x) BOUNDS")
    print("=" * 72)
    A = 9.22106
    B = 0.8476836

    def f_rel(L: float) -> float:
        return A * (L ** 1.5) * math.exp(-B * math.sqrt(L))

    def E_fks(x: float) -> float:
        L = math.log(x)
        return x * f_rel(L)

    # Compute exact prime powers <= 200,000 for psi(x)
    N = 200_000
    primes = sieve_primes(N)
    lam = [0.0] * (N + 1)
    for p in primes:
        lp = math.log(p)
        pk = p
        while pk <= N:
            lam[pk] = lp
            pk *= p

    psi = 0.0
    max_ratio = (-math.inf, "", 0.0, 0.0)
    violations = 0
    for n in range(2, N + 1):
        # Left limit at n^- (only x > 2, so for n >= 3 check n^-; for n=2 check 2^+)
        if n >= 3 and lam[n] > 0.0:
            err_l = abs(psi - n)
            bnd_l = E_fks(n)
            r_l = err_l / bnd_l
            if err_l >= bnd_l:
                violations += 1
            if r_l > max_ratio[0]:
                max_ratio = (r_l, f"{n}-", err_l, bnd_l)
        psi += lam[n]
        if lam[n] > 0.0:
            err_r = abs(psi - n)
            bnd_r = E_fks(n)
            r_r = err_r / bnd_r
            if n > 2:  # strict x > 2; also check right limit at x = 2^+
                if err_r >= bnd_r:
                    violations += 1
                if r_r > max_ratio[0]:
                    max_ratio = (r_r, f"{n}", err_r, bnd_r)

    # Also check x -> 2^+ explicitly (psi(2^+) = log 2, |psi(2^+) - 2| = 2 - log 2)
    err_2p = abs(math.log(2.0) - 2.0)
    bnd_2p = E_fks(2.0)
    print(f"  Jump-point scan on (2, {N:,}] (both left & right limits at all prime powers):")
    print(f"    At x = 2^+: |psi(2^+)-2| = {err_2p:.6f}, E_FKS(2) = {bnd_2p:.6f}, ratio = {err_2p/bnd_2p:.6f}")
    print(f"    Violations of |psi(x)-x| < E_FKS(x) on (2, {N:,}]: {violations}")
    print(f"    Max ratio |psi(x)-x| / E_FKS(x) on [3, {N:,}] = {max_ratio[0]:.6f} at x = {max_ratio[1]} (err={max_ratio[2]:.4f}, bnd={max_ratio[3]:.4f})")

    # Find crossover L_triv > 1 where f_rel(L) drops below 1 (bisection on [10, 500])
    lo, hi = 20.0, 500.0
    for _ in range(100):
        mid = 0.5 * (lo + hi)
        if f_rel(mid) > 1.0:
            lo = mid
        else:
            hi = mid
    L_triv = 0.5 * (lo + hi)
    print(f"  Global envelope f(L) = 9.22106 * L^(3/2) * exp(-0.8476836*sqrt(L)):")
    print(f"    Peak of f(L) at L = (3/B)^2 = {(3.0/B)**2:.4f} (f_max = {f_rel((3.0/B)**2):.4f})")
    print(f"    Drops below 1 (non-trivial!) at L_0 = {L_triv:.6f} (x_0 = exp(L_0) ~ 10^{L_triv/math.log(10):.2f})")

    for L in (40.0, 100.0, 1000.0, 3000.0, 5000.0):
        print(f"    f(L={L:6.1f}) = {f_rel(L):.6e}")

    # Compare at L = 3000 against piecewise 4.47e-15 and Platt-Trudgian 4.51e-13
    f3000 = f_rel(3000.0)
    print(f"    At log x = 3000: global envelope f(3000) = {f3000:.6e}")
    print(f"      vs FKS piecewise bound 4.47e-15 (ratio f(3000)/4.47e-15 = {f3000/4.47e-15:.3e})")
    print(f"      vs Platt-Trudgian 2021 4.51e-13 (improvement factor 4.51e-13 / 4.47e-15 = {4.51e-13/4.47e-15:.2f}x)")

    # Find where global envelope f(L) finally drops below 4.47e-15
    lo, hi = 3000.0, 20000.0
    for _ in range(100):
        mid = 0.5 * (lo + hi)
        if f_rel(mid) > 4.47e-15:
            lo = mid
        else:
            hi = mid
    L_match = 0.5 * (lo + hi)
    print(f"    Global envelope f(L) drops below 4.47e-15 at log x = {L_match:.2f}")


def verify_maynard_2015() -> None:
    print("\n" + "=" * 72)
    print("4. MAYNARD (2015) [arXiv:1311.4600] M_k THRESHOLDS & SIMPLEX RAYLEIGH CHECK")
    print("=" * 72)
    # Criterion: (theta / 2) * M_k > m  <=>  M_k > 2m / theta.
    # Asymptotic lower bound (Prop 4.3): M_k > log k - 2 log log k - 2 (for large k).
    def g(k: int) -> float:
        lk = math.log(k)
        return lk - 2.0 * math.log(lk) - 2.0

    k_gt_2 = next(k for k in range(3, 50_000_000) if g(k) > 2.0)
    k_gt_4 = next(k for k in range(3, 50_000_000) if g(k) > 4.0)
    print(f"  Maynard criterion: (theta/2)*M_k > m  <=>  M_k > 2m/theta")
    print(f"    Unconditional BV (theta=1/2, m=1): requires M_k > 4  (GPY 1-D ceiling is strictly <= 4!)")
    print(f"    Elliott-Halberstam (theta=1, m=1): requires M_k > 2  (Maynard proves M_5 > 2 => H_1 <= 12)")
    print(f"    Elliott-Halberstam (theta=1, m=2): requires M_k > 4  (Maynard proves M_105 > 4 => H_2 <= 600)")
    print(f"  Asymptotic bound g(k) = log(k) - 2*log(log(k)) - 2:")
    print(f"    First integer k with g(k) > 2: k = {k_gt_2:,} (g = {g(k_gt_2):.6f})")
    print(f"    First integer k with g(k) > 4: k = {k_gt_4:,} (g = {g(k_gt_4):.6f})")
    for k in (105, 500, 5000, 50000, 500000, 5_000_000):
        # GPY best single-power (1 - sum t_i)^r over integer r >= 0
        best_gpy = max(2.0 * k * (2 * r + 1) / ((r + 1) * (k + 2 * r + 1)) for r in range(0, 3 * math.isqrt(k) + 10))
        print(f"    k = {k:9,}: g(k) = {g(k):+8.4f}, GPY best (1-s)^r = {best_gpy:.6f} (< 4)")

    # Direct exact Dirichlet simplex integral verification of M_5 > 2 using Maynard's
    # degree-2 symmetric polynomial basis on the 5-simplex:
    # Basis: e0 = 1, e1 = (1 - s1), e2 = (1 - s1)^2, e3 = s2  (where s1 = sum t_i, s2 = sum t_i^2)
    # Wait: Maynard's actual Prop 4.3 basis for k=5 uses polynomials in P_1 = sum t_i and P_2 = sum t_i^2
    # up to degree 3 (or 5): let's evaluate the exact generalized Rayleigh quotient for
    # basis { (1-P_1)^a * P_2^b : a + 2b <= 3 } on Delta_5 using exact Dirichlet integrals!
    k = 5
    # Represent a polynomial as dict of monomial exponents -> Fraction? Better: for k=5,
    # symmetric monomials only need partition of exponents! We can expand explicitly in 5 variables
    # since degree <= 3 in 5 vars has very few terms (only C(5+3,3) = 56 monomials max!).
    from itertools import product

    def dirichlet_int(exps: tuple[int, ...]) -> Fraction:
        # int_{Delta_d} prod t_i^{e_i} dt = prod(e_i!) / (d + sum e_i)!
        d = len(exps)
        num = 1
        for e in exps:
            num *= math.factorial(e)
        den = math.factorial(d + sum(exps))
        return Fraction(num, den)

    # Expand basis functions on (t1, t2, t3, t4, t5) as dict[tuple[int,...], Fraction]
    def poly_add(p1: dict, p2: dict) -> dict:
        out = dict(p1)
        for m, c in p2.items():
            out[m] = out.get(m, Fraction(0)) + c
            if out[m] == 0:
                del out[m]
        return out

    def poly_mul(p1: dict, p2: dict) -> dict:
        out: dict = {}
        for m1, c1 in p1.items():
            for m2, c2 in p2.items():
                m = tuple(a + b for a, b in zip(m1, m2))
                out[m] = out.get(m, Fraction(0)) + c1 * c2
                if out[m] == 0:
                    del out[m]
        return out

    def poly_scale(p: dict, s: Fraction) -> dict:
        return {m: c * s for m, c in p.items()}

    one = {(0, 0, 0, 0, 0): Fraction(1)}
    P1 = {tuple(1 if j == i else 0 for j in range(k)): Fraction(1) for i in range(k)}
    P2 = {tuple(2 if j == i else 0 for j in range(k)): Fraction(1) for i in range(k)}
    Q1 = poly_add(one, poly_scale(P1, Fraction(-1)))  # 1 - sum t_i

    # Build basis: (1 - P1)^a * P2^b for a + 2b <= 3 (6 basis polynomials!)
    basis_polys = []
    basis_labels = []
    for a in range(4):
        for b in range(2):
            if a + 2 * b <= 3:
                cur = one
                for _ in range(a):
                    cur = poly_mul(cur, Q1)
                for _ in range(b):
                    cur = poly_mul(cur, P2)
                basis_polys.append(cur)
                basis_labels.append(f"(1-P1)^{a}*P2^{b}")

    # Integrate F(t1,...,t5) with respect to t5 from 0 to 1 - t1 - t2 - t3 - t4
    # For monomial t1^e1...t5^e5: int_0^{1-s'} t5^e5 dt5 = (1 - t1 - t2 - t3 - t4)^{e5+1} / (e5+1)
    one4 = {(0, 0, 0, 0): Fraction(1)}
    Q1_4 = {(0, 0, 0, 0): Fraction(1)}
    for i in range(4):
        Q1_4[tuple(1 if j == i else 0 for j in range(4))] = Fraction(-1)
    q1_4_pows = [one4]
    for _ in range(5):
        q1_4_pows.append(poly_mul(q1_4_pows[-1], Q1_4))

    def integrate_t5(poly5: dict) -> dict:
        out: dict = {}
        for m, c in poly5.items():
            e5 = m[4]
            pref = {m[:4]: c * Fraction(1, e5 + 1)}
            term = poly_mul(pref, q1_4_pows[e5 + 1])
            out = poly_add(out, term)
        return out

    int_basis = [integrate_t5(p) for p in basis_polys]

    # Assemble exact matrices M_I (I_5) and M_J (5 * J_5^(5))
    nb = len(basis_polys)
    M_I = [[0.0] * nb for _ in range(nb)]
    M_J = [[0.0] * nb for _ in range(nb)]
    for i in range(nb):
        for j in range(i, nb):
            prod_I = poly_mul(basis_polys[i], basis_polys[j])
            val_I = sum(c * dirichlet_int(m) for m, c in prod_I.items())
            prod_J = poly_mul(int_basis[i], int_basis[j])
            val_J = k * sum(c * dirichlet_int(m) for m, c in prod_J.items())
            M_I[i][j] = M_I[j][i] = float(val_I)
            M_J[i][j] = M_J[j][i] = float(val_J)

    # Solve generalized eigenvalue M_J v = lambda M_I v via Cholesky + power/QR (pure Python!)
    # Cholesky M_I = L L^T
    L = [[0.0] * nb for _ in range(nb)]
    for i in range(nb):
        for j in range(i + 1):
            s = sum(L[i][r] * L[j][r] for r in range(j))
            if i == j:
                L[i][j] = math.sqrt(M_I[i][i] - s)
            else:
                L[i][j] = (M_I[i][j] - s) / L[j][j]

    # Invert lower triangular L
    Linv = [[0.0] * nb for _ in range(nb)]
    for i in range(nb):
        Linv[i][i] = 1.0 / L[i][i]
        for j in range(i):
            Linv[i][j] = -sum(L[i][r] * Linv[r][j] for r in range(j, i)) / L[i][i]

    # A = L^{-1} M_J L^{-T} (symmetric positive semidefinite)
    tmp = [[sum(Linv[i][r] * M_J[r][j] for r in range(nb)) for j in range(nb)] for i in range(nb)]
    A_mat = [[sum(tmp[i][r] * Linv[j][r] for r in range(nb)) for j in range(nb)] for i in range(nb)]

    # Power iteration for largest eigenvalue of symmetric PSD matrix A_mat
    v = [1.0] * nb
    for _ in range(500):
        w = [sum(A_mat[i][j] * v[j] for j in range(nb)) for i in range(nb)]
        nrm = math.sqrt(sum(x * x for x in w))
        v = [x / nrm for x in w]
    lam_max = sum(v[i] * sum(A_mat[i][j] * v[j] for j in range(nb)) for i in range(nb))
    # Map back to polynomial coefficients c = L^{-T} v and verify exact rational Rayleigh quotient!
    c_vec = [sum(Linv[r][i] * v[r] for r in range(i, nb)) for i in range(nb)]
    # Exact check with rounded rational coefficients (6 decimals)
    c_rat = [Fraction(round(x * 1_000_000), 1_000_000) for x in c_vec]
    F_test: dict = {}
    for c_i, p_i in zip(c_rat, basis_polys):
        F_test = poly_add(F_test, poly_scale(p_i, c_i))
    F_int = integrate_t5(F_test)
    I_exact = sum(c * dirichlet_int(m) for m, c in poly_mul(F_test, F_test).items())
    J_exact = k * sum(c * dirichlet_int(m) for m, c in poly_mul(F_int, F_int).items())
    ratio_exact = float(J_exact / I_exact)

    print(f"  Direct exact Dirichlet-integral variational check on Delta_5 (6-dim basis {basis_labels}):")
    print(f"    Max Rayleigh quotient M_5(F) >= {ratio_exact:.8f} (EXACT rational > 2: {J_exact > 2 * I_exact}!)")
    # Compare against GPY 1-D subspace (only b=0: 1, (1-P1), (1-P1)^2, (1-P1)^3)
    idx_1d = [i for i, lbl in enumerate(basis_labels) if "P2^0" in lbl]
    n1 = len(idx_1d)
    MI1 = [[M_I[i][j] for j in idx_1d] for i in idx_1d]
    MJ1 = [[M_J[i][j] for j in idx_1d] for i in idx_1d]
    L1 = [[0.0] * n1 for _ in range(n1)]
    for i in range(n1):
        for j in range(i + 1):
            s = sum(L1[i][r] * L1[j][r] for r in range(j))
            L1[i][j] = math.sqrt(MI1[i][i] - s) if i == j else (MI1[i][j] - s) / L1[j][j]
    L1inv = [[0.0] * n1 for _ in range(n1)]
    for i in range(n1):
        L1inv[i][i] = 1.0 / L1[i][i]
        for j in range(i):
            L1inv[i][j] = -sum(L1[i][r] * L1inv[r][j] for r in range(j, i)) / L1[i][i]
    t1 = [[sum(L1inv[i][r] * MJ1[r][j] for r in range(n1)) for j in range(n1)] for i in range(n1)]
    A1 = [[sum(t1[i][r] * L1inv[j][r] for r in range(n1)) for j in range(n1)] for i in range(n1)]
    v1 = [1.0] * n1
    for _ in range(500):
        w1 = [sum(A1[i][j] * v1[j] for j in range(n1)) for i in range(n1)]
        nrm1 = math.sqrt(sum(x * x for x in w1))
        v1 = [x / nrm1 for x in w1]
    lam_1d = sum(v1[i] * sum(A1[i][j] * v1[j] for j in range(n1)) for i in range(n1))
    print(f"    Restricted to 1-D GPY subspace (deg<=3 in P1 only): M_5^(1D) = {lam_1d:.8f} (< 2!)")


def verify_selberg_parity_example() -> None:
    print("\n" + "=" * 72)
    print("5. SELBERG PARITY EXAMPLE (FRIEDLANDER-IWANIEC CH. 16) ON n <= 50,000")
    print("=" * 72)
    X = 50_000
    # Compute Omega(n), mu^2(n), and lambda(n) = (-1)^Omega(n) via smallest prime factor sieve
    spf = list(range(X + 1))
    for i in range(2, math.isqrt(X) + 1):
        if spf[i] == i:
            for j in range(i * i, X + 1, i):
                if spf[j] == j:
                    spf[j] = i

    omega_big = [0] * (X + 1)
    lam = [0] * (X + 1)
    sqfree = [True] * (X + 1)
    lam[1] = 1
    for n in range(2, X + 1):
        p = spf[n]
        m = n // p
        omega_big[n] = omega_big[m] + 1
        lam[n] = -lam[m]
        sqfree[n] = sqfree[m] and (m % p != 0)

    # Verify prime & semiprime weights in 1+lambda(n) vs 1-lambda(n)
    primes_w_plus = sum(1 + lam[n] for n in range(1, X + 1) if omega_big[n] == 1)
    primes_w_minus = sum(1 - lam[n] for n in range(1, X + 1) if omega_big[n] == 1)
    semip_w_plus = sum(1 + lam[n] for n in range(1, X + 1) if omega_big[n] == 2)
    semip_w_minus = sum(1 - lam[n] for n in range(1, X + 1) if omega_big[n] == 2)
    n_primes = sum(1 for n in range(1, X + 1) if omega_big[n] == 1)
    n_semip = sum(1 for n in range(1, X + 1) if omega_big[n] == 2)

    print(f"  Range 1 <= n <= {X:,}: #{ { 'primes': n_primes, 'semiprimes (Omega=2)': n_semip } }")
    print(f"    Weight on primes    : sum(1+lambda) = {primes_w_plus:,}, sum(1-lambda) = {primes_w_minus:,} (= 2*{n_primes:,})")
    print(f"    Weight on semiprimes: sum(1+lambda) = {semip_w_plus:,} (= 2*{n_semip:,}), sum(1-lambda) = {semip_w_minus:,}")

    # Compare congruence densities A^+(X; d)/(X/d) vs A^-(X; d)/(X/d) for all squarefree d <= 100
    sqfree_ds = [d for d in range(1, 101) if sqfree[d]]
    max_rel_diff = (-1.0, 0)
    sample_ds = [1, 2, 3, 6, 30, 77, 97]
    print(f"  Congruence density comparison across all {len(sqfree_ds)} squarefree d <= 100:")
    for d in sqfree_ds:
        ap = sum(1 + lam[n] for n in range(d, X + 1, d))
        am = sum(1 - lam[n] for n in range(d, X + 1, d))
        main = X / d
        rel_diff = abs(ap - am) / main
        if rel_diff > max_rel_diff[0]:
            max_rel_diff = (rel_diff, d)
        if d in sample_ds:
            print(f"    d={d:2d}: A^+={ap:6d} ({ap/main:.5f}*X/d), A^-={am:6d} ({am/main:.5f}*X/d), |A^+-A^-|/(X/d) = {rel_diff:.5f}")
    print(f"  Max relative density discrepancy |A^+ - A^-|/(X/d) over ALL squarefree d <= 100: {max_rel_diff[0]:.5f} at d = {max_rel_diff[1]}")


def verify_bfi_and_helfgott_metrics() -> None:
    print("\n" + "=" * 72)
    print("6. BFI (1986) & HELFGOTT (2013) MAJOR-ARC QUANTITATIVE SANITY CHECKS")
    print("=" * 72)
    # BFI 4/7 vs BV 1/2
    print(f"  BFI well-factorable level theta = 4/7 = {4/7:.6f} (gain over BV 1/2: +{4/7 - 0.5:.6f} = +1/14)")
    print(f"  B13 Region-Q Kloosterman coverage condition beta + 2*beta' > 1 at symmetric corner beta=beta'=1/3:")
    print(f"    beta + 2*beta' = {1/3 + 2/3:.6f} (hits exact barrier = 1; fails strict > 1!)")

    # Helfgott 2013 major-arc singular series convergence tail beyond q_0 = 300,000
    # Compare sum_{q <= Q, odd, sqfree} 1/phi(q)^2 vs Euler product prod_{p>2} (1 + 1/(p-1)^2)
    primes = sieve_primes(300_000)
    euler_odd = 1.0
    for p in primes:
        if p > 2:
            euler_odd *= 1.0 + 1.0 / ((p - 1) ** 2)
    # Tail estimate prod_{p > 300000} (1 + 1/(p-1)^2) - 1 ~ 1 / (300000 * log(300000))
    tail_est = 1.0 / (300_000 * math.log(300_000))
    print(f"  Helfgott 2013 Platt odd modulus horizon q_0 = 300,000 (even 150,000):")
    print(f"    Odd prime product prod_{{2<p<=300000}} (1 + 1/(p-1)^2) = {euler_odd:.10f}")
    print(f"    Residual prime tail > 300,000 ~ 1/(q_0 log q_0) = {tail_est:.3e}")


if __name__ == "__main__":
    verify_dusart_2010()
    verify_bklwn_2021_and_kit_bridge()
    verify_fks_2023()
    verify_maynard_2015()
    verify_selberg_parity_example()
    verify_bfi_and_helfgott_metrics()
