#!/usr/bin/env python3
"""Independent pen-and-paper numerical & algebraic verification script for Wave 2 Batch A
(10 classic Goldbach & explicit prime-distribution papers).

Uses Python standard library only (zero external dependencies).
"""
from __future__ import annotations

import cmath
from decimal import Decimal, getcontext
import math


def sieve_primes(limit: int) -> tuple[list[int], bytearray]:
    is_prime = bytearray(b"\x01") * (limit + 1)
    is_prime[0] = 0
    if limit >= 1:
        is_prime[1] = 0
    for i in range(2, int(limit ** 0.5) + 1):
        if is_prime[i]:
            is_prime[i * i : limit + 1 : i] = b"\x00" * ((limit - i * i) // i + 1)
    primes = [i for i in range(2, limit + 1) if is_prime[i]]
    return primes, is_prime


def mobius_sieve(limit: int) -> list[int]:
    mu = [1] * (limit + 1)
    mu[0] = 0
    is_comp = bytearray(limit + 1)
    primes: list[int] = []
    for i in range(2, limit + 1):
        if not is_comp[i]:
            primes.append(i)
            mu[i] = -1
        for p in primes:
            ip = i * p
            if ip > limit:
                break
            is_comp[ip] = 1
            if i % p == 0:
                mu[ip] = 0
                break
            mu[ip] = -mu[i]
    return mu


def von_mangoldt_table(limit: int, primes: list[int]) -> list[float]:
    lam = [0.0] * (limit + 1)
    for p in primes:
        lp = math.log(p)
        pk = p
        while pk <= limit:
            lam[pk] = lp
            pk *= p
    return lam


def is_prime_64(n: int) -> bool:
    """Deterministic Miller-Rabin for all n < 2^64 (bases from Sinclair 2011)."""
    if n < 2:
        return False
    small = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)
    for p in small:
        if n == p:
            return True
        if n % p == 0:
            return False
    d = n - 1
    s = 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in (2, 325, 9375, 28178, 450775, 9780504, 1795265022):
        if a % n == 0:
            continue
        x = pow(a, d, n)
        if x == 1 or x == n - 1:
            continue
        for _ in range(s - 1):
            x = (x * x) % n
            if x == n - 1:
                break
        else:
            return False
    return True


def check_hardy_littlewood_1923(primes: list[int], is_prime: bytearray, lam: list[float]) -> None:
    print("=== 1. Hardy-Littlewood (1923) Singular Series S_2(n) and S_3(n) ===")
    c2 = 1.0
    for p in primes:
        if p > 2:
            c2 *= 1.0 - 1.0 / ((p - 1) ** 2)
    print(f"C_2 (primes <= {primes[-1]}): {c2:.10f} (reference ~0.6601618158)")

    def s2(n: int) -> float:
        if n % 2 != 0:
            return 0.0
        val = 2.0 * c2
        m = n
        while m % 2 == 0:
            m //= 2
        d = 3
        while d * d <= m:
            if m % d == 0:
                val *= (d - 1) / (d - 2)
                while m % d == 0:
                    m //= d
            d += 2
        if m > 1:
            val *= (m - 1) / (m - 2)
        return val

    for n in (1000, 10000, 50000, 100000, 210000):
        g_n = sum(lam[k] * lam[n - k] for k in range(2, n - 1))
        r2_n = sum(1 for p in primes if p < n and is_prime[n - p])
        s2_n = s2(n)
        pred_g = s2_n * n
        pred_r2 = s2_n * n / (math.log(n) ** 2)
        print(
            f"  Even n={n:6d}: S2(n)={s2_n:.6f}, G(n)={g_n:.2f}, S2(n)*n={pred_g:.2f} "
            f"(ratio={g_n/pred_g:.5f}), r2(n)={r2_n}, pred_r2={pred_r2:.1f} (ratio={r2_n/pred_r2:.4f})"
        )

    # Ternary singular series S_3(n)
    c3_base = 1.0
    for p in primes:
        if p > 2:
            c3_base *= 1.0 + 1.0 / ((p - 1) ** 3)

    def s3(n: int) -> float:
        if n % 2 == 0:
            return 0.0
        # p = 2 not dividing odd n gives factor (1 + 1/(2-1)^3) = 2
        val = 2.0 * c3_base
        m = n
        d = 3
        while d * d <= m:
            if m % d == 0:
                val *= (1.0 - 1.0 / ((d - 1) ** 2)) / (1.0 + 1.0 / ((d - 1) ** 3))
                while m % d == 0:
                    m //= d
            d += 2
        if m > 1:
            val *= (1.0 - 1.0 / ((m - 1) ** 2)) / (1.0 + 1.0 / ((m - 1) ** 3))
        return val

    # Compute G(k) up to 2001 for fast ternary convolution R_3(n) = sum_{a+k=n} Lambda(a) G(k)
    max_t = 2001
    g_arr = [0.0] * (max_t + 1)
    for k in range(2, max_t + 1):
        if lam[k] != 0.0:
            lk = lam[k]
            for j in range(2, max_t - k + 1):
                if lam[j] != 0.0:
                    g_arr[k + j] += lk * lam[j]
    for n in (101, 501, 1001, 2001):
        r3_n = sum(lam[a] * g_arr[n - a] for a in range(2, n - 1) if lam[a] != 0.0)
        s3_n = s3(n)
        pred_r3 = 0.5 * s3_n * (n ** 2)
        print(
            f"  Odd  n={n:6d}: S3(n)={s3_n:.6f}, R3(n)={r3_n:.1f}, 0.5*S3(n)*n^2={pred_r3:.1f} "
            f"(ratio={r3_n/pred_r3:.5f})"
        )
    print(f"  Parity check: S3(1000)={s3(1000):.1f} (factor p=2 vanishes for even n)")


def check_vinogradov_1937(primes: list[int]) -> None:
    print("\n=== 2. Vinogradov (1937) Prime Exponential Sums & Reciprocal Sum Bound ===")
    for alpha_name, alpha in (("sqrt(2)-1", math.sqrt(2.0) - 1.0), ("13/101", 13.0 / 101.0)):
        for N in (1000, 10000, 50000):
            s = 0j
            th = 0.0
            for p in primes:
                if p > N:
                    break
                lp = math.log(p)
                th += lp
                s += lp * cmath.exp(2j * math.pi * alpha * p)
            print(
                f"  alpha={alpha_name:9s}, N={N:5d}: |S(alpha)|={abs(s):8.2f}, "
                f"theta(N)={th:8.2f}, |S|/theta={abs(s)/th:.5f}"
            )

    # Verify Vinogradov reciprocal sum bound: sum_{1<=m<=M} min(U, 1/(2||m*a/q||)) <= (M/q + 1)*(U + q*(1 + log q))
    for M, U, a, q in ((100, 50.0, 7, 29), (250, 120.0, 19, 67), (500, 200.0, 31, 101)):
        lhs = 0.0
        for m in range(1, M + 1):
            frac = ((m * a) % q) / q
            dist = min(frac, 1.0 - frac)
            lhs += U if dist == 0.0 else min(U, 0.5 / dist)
        rhs_std = (M / q + 1.0) * (U + q * math.log(q))
        rhs_safe = (M / q + 1.0) * (U + q * (1.0 + math.log(q)))
        print(
            f"  Reciprocal sum M={M}, U={U:.0f}, a/q={a}/{q}: LHS={lhs:.2f}, "
            f"(M/q+1)(U+q log q)={rhs_std:.2f} (ok={lhs <= rhs_std}), safe={rhs_safe:.2f}"
        )


def check_bombieri_1965(lam: list[float], mu: list[int]) -> None:
    print("\n=== 3. Bombieri (1965) Large Sieve & Bombieri-Vinogradov Error Sum ===")
    for N, Q in ((200, 15), (400, 20)):
        for name, seq in (("vonMangoldt", lam[1 : N + 1]), ("Moebius", [float(x) for x in mu[1 : N + 1]])):
            l2 = sum(x * x for x in seq)
            lhs = 0.0
            for q in range(1, Q + 1):
                for a in range(1, q + 1):
                    if math.gcd(a, q) != 1:
                        continue
                    s = 0j
                    for idx, val in enumerate(seq, 1):
                        if val != 0.0:
                            s += val * cmath.exp(2j * math.pi * (a * idx) / q)
                    lhs += (s.real * s.real + s.imag * s.imag)
            mv_bound = (N - 1 + Q * Q) * l2
            print(
                f"  Large sieve N={N}, Q={Q}, seq={name:11s}: LHS={lhs:.2f}, "
                f"(N-1+Q^2)||a||_2^2={mv_bound:.2f}, ratio={lhs/mv_bound:.5f}"
            )

    # Bombieri-Vinogradov error sum E(x; Q) = sum_{q<=Q} max_{(a,q)=1} |psi(x;q,a) - x/phi(q)|
    for x in (10000, 50000, 100000):
        lx = math.log(x)
        qs = [
            ("sqrt(x)/log^2", max(1, int(math.sqrt(x) / (lx * lx)))),
            ("sqrt(x)/log", max(1, int(math.sqrt(x) / lx))),
            ("sqrt(x)", int(math.sqrt(x))),
        ]
        # Precompute totients up to max Q
        max_q = qs[-1][1]
        phi = list(range(max_q + 1))
        for i in range(2, max_q + 1):
            if phi[i] == i:
                for j in range(i, max_q + 1, i):
                    phi[j] -= phi[j] // i
        # Compute per-q max error
        max_err = [0.0] * (max_q + 1)
        for q in range(1, max_q + 1):
            buckets = [0.0] * q
            for n in range(2, x + 1):
                if lam[n] != 0.0:
                    buckets[n % q] += lam[n]
            target = x / phi[q]
            best = 0.0
            for a in range(q):
                if math.gcd(a, q) == 1:
                    e = abs(buckets[a] - target)
                    if e > best:
                        best = e
            max_err[q] = best
        for label, Q in qs:
            E = sum(max_err[1 : Q + 1])
            print(
                f"  BV x={x:6d}, Q={Q:3d} ({label:13s}): E(x;Q)={E:9.2f}, "
                f"E/x={E/x:.5f}, E*log(x)/x={E*lx/x:.4f}"
            )


def check_rosser_schoenfeld_1962(primes: list[int], lam: list[float], limit: int = 300000) -> None:
    print(f"\n=== 4. Rosser-Schoenfeld (1962) Explicit Prime Formulas (scan up to {limit}) ===")
    # High-precision Meissel-Mertens constant B = M0 and Euler-Mascheroni gamma
    B = 0.2614972128476427837554268386086958590516
    gamma = 0.5772156649015328606065120900824024310422
    exp_neg_gamma = math.exp(-gamma)

    # Scan jump points for pi(x), theta(x), psi(x), sum 1/p, prod (1-1/p)
    pi_cnt = 0
    theta_val = 0.0
    psi_val = 0.0
    recip_sum = 0.0
    mertens_prod = 1.0

    max_pi_ratio = (0.0, 0)
    pi_lower_violations_ge17 = []
    pi_lower_last_fail = None

    max_theta_ratio = (0.0, 0)
    max_psi_ratio = (0.0, 0)

    # Mertens sum: |sum_{p<=x} 1/p - loglog x - B| <= 1/(2 (log x)^2)
    mertens_sum_lo_last_fail = None
    mertens_sum_hi_last_fail = None
    mertens_sum_max_scaled_ge286 = (0.0, 0.0, "")

    # Mertens product: prod_{p<=x}(1-1/p) vs exp(-gamma)/log x * (1 +- 1/(2 (log x)^2))
    mertens_prod_lo_last_fail = None
    mertens_prod_hi_last_fail = None
    mertens_prod_max_scaled_ge286 = (0.0, 0.0, "")

    p_idx = 0
    num_p = len(primes)

    for n in range(2, limit + 1):
        is_p = p_idx < num_p and primes[p_idx] == n
        # Check left limit x = n^- (using values BEFORE adding n)
        if n >= 3:
            lx = math.log(n)
            llx = math.log(lx)
            err_bound = 0.5 / (lx * lx)
            # pi(n^-) > n / log n?
            if pi_cnt <= n / lx:
                pi_lower_last_fail = (n, "left", pi_cnt, n / lx)
                if n >= 18:  # note 17^- is < 17!
                    pi_lower_violations_ge17.append((n, "left"))
            # Mertens sum left limit (minimum of sum - loglog x occurs at p^-)
            diff_l = recip_sum - llx - B
            if diff_l < -err_bound:
                mertens_sum_lo_last_fail = (n, "left", diff_l, -err_bound)
            if diff_l > err_bound:
                mertens_sum_hi_last_fail = (n, "left", diff_l, err_bound)
            if n >= 286:
                sc = abs(diff_l) / err_bound
                if sc > mertens_sum_max_scaled_ge286[0]:
                    mertens_sum_max_scaled_ge286 = (sc, float(n), "left")
            # Mertens product left limit (prod * log x / exp(-gamma) - 1 is max at p^-)
            rel_p_l = mertens_prod * lx / exp_neg_gamma - 1.0
            if rel_p_l < -err_bound:
                mertens_prod_lo_last_fail = (n, "left", rel_p_l, -err_bound)
            if rel_p_l > err_bound:
                mertens_prod_hi_last_fail = (n, "left", rel_p_l, err_bound)
            if n >= 286:
                sc = abs(rel_p_l) / err_bound
                if sc > mertens_prod_max_scaled_ge286[0]:
                    mertens_prod_max_scaled_ge286 = (sc, float(n), "left")

        # Update at n
        if is_p:
            pi_cnt += 1
            theta_val += math.log(n)
            recip_sum += 1.0 / n
            mertens_prod *= 1.0 - 1.0 / n
            p_idx += 1
        if lam[n] != 0.0:
            psi_val += lam[n]

        # Check right limit at x = n
        lx = math.log(n)
        r_pi = pi_cnt * lx / n
        if r_pi > max_pi_ratio[0]:
            max_pi_ratio = (r_pi, n)
        if n >= 17 and pi_cnt <= n / lx:
            pi_lower_violations_ge17.append((n, "right"))
        if pi_cnt <= n / lx:
            pi_lower_last_fail = (n, "right", pi_cnt, n / lx)

        r_th = theta_val / n
        if r_th > max_theta_ratio[0]:
            max_theta_ratio = (r_th, n)
        r_ps = psi_val / n
        if r_ps > max_psi_ratio[0]:
            max_psi_ratio = (r_ps, n)

        if n >= 3:
            llx = math.log(lx)
            err_bound = 0.5 / (lx * lx)
            diff_r = recip_sum - llx - B
            if diff_r < -err_bound:
                mertens_sum_lo_last_fail = (n, "right", diff_r, -err_bound)
            if diff_r > err_bound:
                mertens_sum_hi_last_fail = (n, "right", diff_r, err_bound)
            if n >= 286:
                sc = abs(diff_r) / err_bound
                if sc > mertens_sum_max_scaled_ge286[0]:
                    mertens_sum_max_scaled_ge286 = (sc, float(n), "right")
            rel_p_r = mertens_prod * lx / exp_neg_gamma - 1.0
            if rel_p_r < -err_bound:
                mertens_prod_lo_last_fail = (n, "right", rel_p_r, -err_bound)
            if rel_p_r > err_bound:
                mertens_prod_hi_last_fail = (n, "right", rel_p_r, err_bound)
            if n >= 286:
                sc = abs(rel_p_r) / err_bound
                if sc > mertens_prod_max_scaled_ge286[0]:
                    mertens_prod_max_scaled_ge286 = (sc, float(n), "right")

    print(f"  pi(x) > x/log x: last fail={pi_lower_last_fail}, violations for x>=17: {len(pi_lower_violations_ge17)}")
    print(f"  Check x=17^-: pi(17^-)=6 vs 17/log(17)={17/math.log(17):.6f}; x=17: pi(17)=7 > {17/math.log(17):.6f}")
    print(f"  max pi(x)*log(x)/x = {max_pi_ratio[0]:.8f} at x={max_pi_ratio[1]} (RS62 bound: 1.25506)")
    print(f"  max theta(x)/x     = {max_theta_ratio[0]:.8f} at x={max_theta_ratio[1]} (RS62 bound: 1.01624)")
    print(f"  max psi(x)/x       = {max_psi_ratio[0]:.8f} at x={max_psi_ratio[1]} (RS62 bound: 1.03883)")
    print(
        f"  Mertens sum |sum 1/p - loglog x - B| <= 1/(2 log^2 x): "
        f"last lo fail={mertens_sum_lo_last_fail}, last hi fail={mertens_sum_hi_last_fail}"
    )
    print(f"    max |err|/(1/(2 log^2 x)) for x>=286: {mertens_sum_max_scaled_ge286}")
    print(
        f"  Mertens prod |prod(1-1/p)*log x*e^gamma - 1| <= 1/(2 log^2 x): "
        f"last lo fail={mertens_prod_lo_last_fail}, last hi fail={mertens_prod_hi_last_fail}"
    )
    print(f"    max |rel_err|/(1/(2 log^2 x)) for x>=286: {mertens_prod_max_scaled_ge286}")


def check_schoenfeld_1976(primes: list[int], lam: list[float], limit: int = 300000) -> None:
    print(f"\n=== 5. Schoenfeld (1976) RH Explicit Bounds for psi(x) & theta(x) (scan up to {limit}) ===")
    psi_val = 0.0
    theta_val = 0.0
    p_idx = 0
    num_p = len(primes)

    psi_viol_73_2 = []
    psi_max_ratio = (0.0, 0.0, "")
    theta_viol_599 = []
    theta_max_ratio = (0.0, 0.0, "")
    psi_last_fail = None
    theta_last_fail = None

    def bound_fn(x: float) -> float:
        return math.sqrt(x) * (math.log(x) ** 2) / (8.0 * math.pi)

    for n in range(2, limit + 1):
        is_p = p_idx < num_p and primes[p_idx] == n
        # Left limit x = n^-
        b = bound_fn(float(n))
        ep_l = abs(psi_val - n)
        et_l = abs(theta_val - n)
        if ep_l > b:
            psi_last_fail = (n, "left", ep_l, b)
            if n > 73:
                psi_viol_73_2.append((n, "left", ep_l / b))
        if n >= 74:
            r = ep_l / b
            if r > psi_max_ratio[0]:
                psi_max_ratio = (r, float(n), "left")
        if et_l > b:
            theta_last_fail = (n, "left", et_l, b)
            if n > 599:
                theta_viol_599.append((n, "left", et_l / b))
        if n >= 600:
            r = et_l / b
            if r > theta_max_ratio[0]:
                theta_max_ratio = (r, float(n), "left")

        if is_p:
            theta_val += math.log(n)
            p_idx += 1
        if lam[n] != 0.0:
            psi_val += lam[n]

        # Right limit x = n
        ep_r = abs(psi_val - n)
        et_r = abs(theta_val - n)
        if ep_r > b:
            psi_last_fail = (n, "right", ep_r, b)
            if n >= 74:
                psi_viol_73_2.append((n, "right", ep_r / b))
        if n >= 74:
            r = ep_r / b
            if r > psi_max_ratio[0]:
                psi_max_ratio = (r, float(n), "right")
        if et_r > b:
            theta_last_fail = (n, "right", et_r, b)
            if n >= 599:
                theta_viol_599.append((n, "right", et_r / b))
        if n >= 599:
            r = et_r / b
            if r > theta_max_ratio[0]:
                theta_max_ratio = (r, float(n), "right")

        # Exact boundary checks around 73.2 and 599
        if n == 73:
            for xtest in (73.0, 73.1, 73.19, 73.2):
                err = abs(psi_val - xtest)
                bnd = bound_fn(xtest)
                print(f"  Boundary psi at x={xtest:5.2f}: psi={psi_val:.6f}, |psi-x|={err:.6f}, bound={bnd:.6f}, ok={err<=bnd}")
        if n == 599:
            for xtest, th_use in ((598.9999, theta_val - math.log(599)), (599.0, theta_val)):
                err = abs(th_use - xtest)
                bnd = bound_fn(xtest)
                print(f"  Boundary theta at x={xtest:8.4f}: theta={th_use:.6f}, |theta-x|={err:.6f}, bound={bnd:.6f}, ok={err<=bnd}")

    print(f"  psi(x) bound last fail={psi_last_fail}, violations x>=73.2: {len(psi_viol_73_2)}, max ratio={psi_max_ratio}")
    print(f"  theta(x) bound last fail={theta_last_fail}, violations x>=599: {len(theta_viol_599)}, max ratio={theta_max_ratio}")

    # Cross-check ExplicitChebyshevMertensKit.schoenfeld_theta_transfer at x = 1e19
    x19 = 1e19
    e_theta_19 = bound_fn(x19) + math.log(4.0) * math.sqrt(x19) + 2.0 * (x19 ** (1.0 / 3.0)) * math.log(x19)
    ceff_19 = e_theta_19 * math.log(x19) / x19
    print(
        f"  ExplicitChebyshevMertensKit.schoenfeld_theta_transfer at x=1e19: "
        f"E_theta={e_theta_19:.6e}, Ceff=E_theta*log(x)/x={ceff_19*1e9:.2f}e-9 (cf. GRH_EXPLICIT_BOUNDS.md 1073.6e-9)"
    )


def check_vaughan_1977(lam: list[float], mu: list[int]) -> None:
    print("\n=== 6. Vaughan (1977) Exact Pointwise & Exponential-Sum Identity (N=5000, U=20, V=30) ===")
    N, U, V = 5000, 20, 30
    # Precompute c_{U,V}(d) for d <= U*V and a_U(m) for m <= N
    c_uv = [0.0] * (U * V + 1)
    for u in range(1, U + 1):
        if mu[u] == 0:
            continue
        for v in range(1, V + 1):
            if lam[v] != 0.0:
                c_uv[u * v] += mu[u] * lam[v]
    a_u = [0] * (N + 1)
    for u in range(1, U + 1):
        if mu[u] == 0:
            continue
        for m in range(u, N + 1, u):
            a_u[m] += mu[u]

    # Pointwise check for ALL V < k <= N
    type_ia = [0.0] * (N + 1)
    for d in range(1, U + 1):
        if mu[d] == 0:
            continue
        for m in range(1, N // d + 1):
            type_ia[d * m] += mu[d] * math.log(m)
    type_ib = [0.0] * (N + 1)
    for d in range(1, U * V + 1):
        if c_uv[d] == 0.0:
            continue
        cd = c_uv[d]
        for m in range(1, N // d + 1):
            type_ib[d * m] += cd
    type_ii = [0.0] * (N + 1)
    for m in range(U + 1, N + 1):
        am = a_u[m]
        if am == 0:
            continue
        for n in range(V + 1, N // m + 1):
            if lam[n] != 0.0:
                type_ii[m * n] += am * lam[n]

    max_pt_err = 0.0
    for k in range(V + 1, N + 1):
        rhs = type_ia[k] - type_ib[k] - type_ii[k]
        err = abs(lam[k] - rhs)
        if err > max_pt_err:
            max_pt_err = err
    # Check boundary k <= V discrepancy
    head_max_err = max(abs(lam[k] - (type_ia[k] - type_ib[k] - type_ii[k])) for k in range(1, V + 1))
    print(f"  Pointwise max error for {V} < k <= {N}: {max_pt_err:.3e}")
    print(f"  Boundary check (if k <= V mistakenly omitted head): max error on 1<=k<=V is {head_max_err:.6f}")

    # Exponential sum check over V < k <= N
    for alpha in (0.137, math.sqrt(2.0) - 1.0, 3.0 / 17.0):
        lhs = sum(lam[k] * cmath.exp(2j * math.pi * alpha * k) for k in range(V + 1, N + 1))
        s_ia = sum(type_ia[k] * cmath.exp(2j * math.pi * alpha * k) for k in range(V + 1, N + 1))
        s_ib = sum(type_ib[k] * cmath.exp(2j * math.pi * alpha * k) for k in range(V + 1, N + 1))
        s_ii = sum(type_ii[k] * cmath.exp(2j * math.pi * alpha * k) for k in range(V + 1, N + 1))
        diff = abs(lhs - (s_ia - s_ib - s_ii))
        print(
            f"  alpha={alpha:.6f}: |S_tail|={abs(lhs):.4f}, |S_Ia|={abs(s_ia):.2f}, "
            f"|S_Ib|={abs(s_ib):.2f}, |S_II|={abs(s_ii):.2f}, |LHS-RHS|={diff:.3e}"
        )


def check_pan_1982(lam: list[float], mu: list[int]) -> None:
    print("\n=== 7. Pan Chengdong (1982) Double-Moebius Identity & Region Q (R_3) ===")
    for N in (100, 200, 500, 1000, 2000):
        D = int(math.isqrt(N))
        g_true = sum(lam[n] * lam[N - n] for n in range(1, N))
        # Precompute f_le(n) = sum_{d|n, d<=D} mu(d) log d, f_gt(n) = sum_{d|n, d>D} mu(d) log d
        # and abs_gt(n) = sum_{d|n, d>D} |mu(d)| log d
        f_le = [0.0] * N
        f_gt = [0.0] * N
        abs_gt = [0.0] * N
        for d in range(2, N):
            md = mu[d]
            if md == 0:
                continue
            ld = math.log(d)
            val = md * ld
            if d <= D:
                for m in range(d, N, d):
                    f_le[m] += val
            else:
                for m in range(d, N, d):
                    f_gt[m] += val
                    abs_gt[m] += ld
        r1 = sum(f_le[n] * f_le[N - n] for n in range(1, N))
        r2 = sum(f_le[n] * f_gt[N - n] + f_gt[n] * f_le[N - n] for n in range(1, N))
        r3_q = sum(f_gt[n] * f_gt[N - n] for n in range(1, N))
        q_abs = sum(abs_gt[n] * abs_gt[N - n] for n in range(1, N))
        total = r1 + r2 + r3_q
        asymp_triv = N * (math.log(N) ** 4) / 16.0
        print(
            f"  N={N:4d} (D={D:2d}): G(N)={g_true:8.3f}, R1+R2+Q={total:8.3f}, err={abs(g_true-total):.2e} | "
            f"R1+R2={r1+r2:9.2f}, Q(R3)={r3_q:9.2f}, Q_abs={q_abs:10.1f}, N(log N)^4/16={asymp_triv:10.1f}"
        )


def check_tao_2014(primes: list[int], is_prime: bytearray) -> None:
    print("\n=== 8. Tao (2014) Five-Primes Theorem Small-Range & Kernel L1 Sanity Check ===")
    # Check every odd N in [3, 2001] as sum of <= 5 primes, and odd N in [15, 2001] as sum of 5 odd primes
    odd_primes = [p for p in primes if 3 <= p <= 2001]
    two_odd = set()
    for p in odd_primes:
        for q in odd_primes:
            if p + q <= 2001:
                two_odd.add(p + q)
    three_odd = set()
    for s in two_odd:
        for p in odd_primes:
            if s + p <= 2001:
                three_odd.add(s + p)
    four_odd = set()
    for s in three_odd:
        for p in odd_primes:
            if s + p <= 2001:
                four_odd.add(s + p)
    five_odd = set()
    for s in four_odd:
        for p in odd_primes:
            if s + p <= 2001:
                five_odd.add(s + p)

    fails_le5 = []
    fails_exact5_odd = []
    for n in range(3, 2002, 2):
        # At most 5 primes (allowing 2):
        ok_le5 = (
            is_prime[n]
            or (n >= 4 and is_prime[n - 2])
            or (n in three_odd)
            or (n - 4 >= 2 and is_prime[n - 4])
            or (n in five_odd)
        )
        if not ok_le5:
            fails_le5.append(n)
        if n >= 15 and n not in five_odd:
            fails_exact5_odd.append(n)
    print(f"  Odd N in [3, 2001] failing 'at most 5 primes': {fails_le5}")
    print(f"  Odd N in [15, 2001] failing 'exactly 5 odd primes': {fails_exact5_odd}")
    print(f"  Small boundary check: 13 in five_odd? {13 in five_odd} (min sum of 5 odd primes is 5*3=15)")

    # Kernel L1 norm comparison (Dirichlet vs Fejer on grid M=20000)
    M = 20000
    for N in (50, 200, 1000):
        # Numerical midpoint integration on (0, 1)
        l1_dir = 0.0
        l1_fej = 0.0
        for j in range(M):
            x = (j + 0.5) / M
            s = math.sin(math.pi * x)
            d_val = abs(math.sin(math.pi * (2 * N + 1) * x) / s)
            f_val = (math.sin(math.pi * N * x) / s) ** 2 / N
            l1_dir += d_val / M
            l1_fej += f_val / M
        print(
            f"  Kernel L1 norm N={N:4d}: ||D_N||_1={l1_dir:.4f} (asymp (4/pi^2)log N + O(1)={4/math.pi**2*math.log(N):.4f}), "
            f"||F_N||_1={l1_fej:.6f} (exact=1.0)"
        )


def check_oliveira_e_silva_2014(primes: list[int], is_prime: bytearray) -> None:
    print("\n=== 9. Oliveira e Silva, Herzog & Pardi (2014) Goldbach Records & 9781 Verification ===")
    max_n = 1_000_000
    best_p = 0
    records = []
    fails = 0
    for n in range(4, max_n + 1, 2):
        found = 0
        for p in primes:
            if p > n // 2:
                break
            if is_prime[n - p]:
                found = p
                break
        if found == 0:
            fails += 1
        elif found > best_p:
            best_p = found
            records.append((n, found))
    print(f"  Exhaustive binary Goldbach 4 <= N <= {max_n}: fails={fails}, max minimal prime p(N)={best_p}")
    print(f"  Record progression (last 10 up to 10^6): {records[-10:]}")

    # Direct deterministic 64-bit Miller-Rabin verification of the paper's 4*10^18 global record!
    N_rec = 3_325_581_707_333_960_528
    p_rec = 9781
    smaller_hits = [p for p in primes if p < p_rec and is_prime_64(N_rec - p)]
    rec_hit = is_prime_64(p_rec) and is_prime_64(N_rec - p_rec)
    print(
        f"  Paper global record N={N_rec}: hits with p < {p_rec}: {smaller_hits}, "
        f"p={p_rec} & N-p={N_rec - p_rec} both prime? {rec_hit}"
    )


def check_platt_trudgian_2021() -> None:
    print("\n=== 10. Platt-Trudgian (2021) RH up to 3*10^12 Riemann-von Mangoldt Consistency ===")
    getcontext().prec = 50
    H0 = Decimal("3000175332800")
    N_reported = Decimal("12363153437138")
    # High-precision pi via Machin formula
    def arctan_dec(inv_x: int) -> Decimal:
        x2 = Decimal(inv_x * inv_x)
        term = Decimal(1) / Decimal(inv_x)
        total = term
        k = 1
        while True:
            term = -term / x2
            add = term / Decimal(2 * k + 1)
            if abs(add) < Decimal("1e-48"):
                break
            total += add
            k += 1
        return total

    pi = Decimal(4) * (Decimal(4) * arctan_dec(5) - arctan_dec(239))
    two_pi = Decimal(2) * pi
    e_val = Decimal(1).exp()
    main_term = (H0 / two_pi) * (H0 / (two_pi * e_val)).ln() + Decimal("0.875")
    s_h0 = N_reported - main_term
    # Trudgian (2014) explicit bound |S(T)| <= 0.112 log T + 0.278 log log T + 2.510
    log_h0 = float(H0.ln())
    trudgian_bnd = 0.112 * log_h0 + 0.278 * math.log(log_h0) + 2.510
    print(f"  H0           = {H0}")
    print(f"  N_main(H0)   = {main_term:.6f}")
    print(f"  N_reported   = {N_reported}")
    print(f"  Implied S(H0)= {s_h0:+.6f} (Trudgian 2014 bound |S(H0)| <= {trudgian_bnd:.3f}, ok={abs(float(s_h0)) <= trudgian_bnd})")


def main() -> None:
    primes, is_prime = sieve_primes(1_000_000)
    mu = mobius_sieve(5000)
    lam = von_mangoldt_table(300_000, [p for p in primes if p <= 300_000])

    check_hardy_littlewood_1923([p for p in primes if p <= 500_000], is_prime, lam)
    check_vinogradov_1937([p for p in primes if p <= 50_000])
    check_bombieri_1965(lam, mu)
    check_rosser_schoenfeld_1962([p for p in primes if p <= 300_000], lam, 300_000)
    check_schoenfeld_1976([p for p in primes if p <= 300_000], lam, 300_000)
    check_vaughan_1977(lam, mu)
    check_pan_1982(lam, mu)
    check_tao_2014([p for p in primes if p <= 2001], is_prime)
    check_oliveira_e_silva_2014(primes, is_prime)
    check_platt_trudgian_2021()


if __name__ == "__main__":
    main()
