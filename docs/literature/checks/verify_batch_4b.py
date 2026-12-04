#!/usr/bin/env python3
"""Independent mathematical & numerical verification suite for Wave 4B Literature Audit.

Covers:
1. Estermann (1938) & van der Corput (1937): Binary Goldbach counts up to N=100,000,
   n=2 boundary convention (Q(n) vs E_{[4,X]}(X)), exact discrete Parseval check,
   and L^2 concentration of Lambda-convolution around the singular-series main term.
2. Ramare (1995): Snirel'man constant boundary checks (n=2..1000), dyadic binary-Goldbach
   density check (Theorem 2 vs 1/5), and independent verification of the eq. (3.9) Euler
   product erratum on p. 659 (calr3 Finding 5: product exceeds 8, exact crossing prime!).
3. Four Core Monographs (Vaughan 1997, Montgomery-Vaughan 2007, Pan-Pan 1992, Wang 2002):
   exact Vaughan identity check on n<=5,000, Chebyshev/Mertens constants & jump point x=97,
   twin-prime constant 2*C_2, singular series lower bounds, and Chen p+P_2 counts.
4. Lin (2026, Zenodo 24645305): piecewise box exponents b(gamma), ell(gamma), finite-scale
   sharp Mobius box Fourier norm probe at X=4096, and Theorem 5 unconditional shared-cofactor
   diagonalization + both sharpness counterexamples.
5. calr3/ternary-goldbach & Garald1/RSBounds numerical cross-checks:
   Helfgott (5.32) integral counterexample (Finding 1), Backlund center constant
   zeta(5/4)/zeta(5/2) in (3.425382, 3.425390), Rosser (1941) Thm 19 at T=100,
   and Ramare Mobius bound |m(k)|*log(k+1) around k=11820.
"""
from __future__ import annotations

import math


def sieve_primes(limit: int) -> tuple[bytearray, list[int]]:
    is_prime = bytearray(b"\x01") * (limit + 1)
    is_prime[0] = 0
    if limit >= 1:
        is_prime[1] = 0
    for i in range(2, int(limit**0.5) + 1):
        if is_prime[i]:
            start = i * i
            is_prime[start : limit + 1 : i] = bytearray((limit - start) // i + 1)
    primes = [i for i in range(2, limit + 1) if is_prime[i]]
    return is_prime, primes


def compute_mobius_and_spf(limit: int) -> tuple[list[int], list[int]]:
    spf = list(range(limit + 1))
    mu = [0] * (limit + 1)
    mu[1] = 1
    primes: list[int] = []
    for i in range(2, limit + 1):
        if spf[i] == i:
            primes.append(i)
            mu[i] = -1
        for p in primes:
            ip = i * p
            if ip > limit:
                break
            spf[ip] = p
            if i % p == 0:
                mu[ip] = 0
                break
            mu[ip] = -mu[i]
    return mu, spf


def compute_von_mangoldt(limit: int, primes: list[int]) -> list[float]:
    lam = [0.0] * (limit + 1)
    for p in primes:
        lp = math.log(p)
        pk = p
        while pk <= limit:
            lam[pk] = lp
            pk *= p
    return lam


def twin_prime_constant(primes: list[int]) -> float:
    c2 = 1.0
    for p in primes:
        if p > 2:
            c2 *= 1.0 - 1.0 / ((p - 1) ** 2)
    return c2


def singular_series_2(n: int, c2: float, spf: list[int]) -> float:
    if n % 2 != 0:
        return 0.0
    val = 2.0 * c2
    m = n
    while m % 2 == 0:
        m //= 2
    while m > 1:
        p = spf[m]
        val *= (p - 1) / (p - 2)
        while m % p == 0:
            m //= p
    return val


def is_p2(n: int, spf: list[int]) -> bool:
    """Return True iff n is a prime or product of at most two primes (Omega(n) <= 2, n >= 2)."""
    if n < 2:
        return False
    p1 = spf[n]
    rem = n // p1
    if rem == 1:
        return True
    return spf[rem] == rem


def check_estermann_and_vdc() -> None:
    print("=== 1. Estermann (1938) & van der Corput (1937): Binary Goldbach & L^2 Concentration ===")
    N_MAX = 100_000
    is_prime, primes = sieve_primes(N_MAX)
    _, spf = compute_mobius_and_spf(N_MAX)
    c2 = twin_prime_constant(primes)

    # Verify existence r2(2k)>=1 for EVERY even 4 <= 2k <= 100,000 via first-prime witness
    # and explicitly compute r2(2) from the prime table (no hardcoded count).
    r2_2 = sum(1 for p in primes if p < 2 and is_prime[2 - p])
    exceptions_from_4 = []
    min_witness_gap = (0, 0)
    for n in range(4, N_MAX + 1, 2):
        found = False
        for p in primes:
            if p > n // 2:
                break
            if is_prime[n - p]:
                found = True
                if p > min_witness_gap[1]:
                    min_witness_gap = (n, p)
                break
        if not found:
            exceptions_from_4.append(n)
    exceptions_pos_even = ([2] if r2_2 == 0 else []) + exceptions_from_4
    assert len(primes) == 9592, f"Unexpected pi(100,000)={len(primes)}"
    assert r2_2 == 0, f"Expected r2(2)=0, got {r2_2}"
    assert len(exceptions_from_4) == 0, f"Unexpected binary Goldbach exceptions in [4, 100000]: {exceptions_from_4}"
    assert exceptions_pos_even == [2], f"Expected Estermann Q(100,000) exceptions == [2], got {exceptions_pos_even}"
    print(f"pi(100,000) = {len(primes)}")
    print(
        f"r2(2) = {r2_2} (computed Estermann Q(100,000) over positive even <= X is "
        f"{len(exceptions_pos_even)}; E_[4,100000] = {len(exceptions_from_4)})"
    )
    print(f"Largest minimal Goldbach prime p_min(2k) on [4, 100,000]: n={min_witness_gap[0]}, p_min={min_witness_gap[1]}")

    # Exact ordered counts r2(2k) and Lambda-convolution G(2k) up to 20,000
    M = 20_000
    primes_M = [p for p in primes if p <= M]
    lam = compute_von_mangoldt(M, primes_M)
    r2_M = [0] * (M + 1)
    for p in primes_M:
        for q in primes_M:
            s = p + q
            if s > M:
                break
            r2_M[s] += 1

    assert r2_M[2] == 0 and r2_M[4] == 1 and r2_M[6] == 1 and r2_M[8] == 2
    min_r2_ge1000 = min((r2_M[n], n) for n in range(1000, M + 1, 2))
    assert min_r2_ge1000[0] >= 1, f"Unexpected zero r2 in [1000, {M}]: {min_r2_ge1000}"
    print(f"r2(4)={r2_M[4]}, r2(6)={r2_M[6]}, r2(8)={r2_M[8]}, r2(1000)={r2_M[1000]}, r2(10000)={r2_M[10000]}, r2(20000)={r2_M[20000]}")
    print(f"min r2(2k) for 1000 <= 2k <= 20,000: r2({min_r2_ge1000[1]}) = {min_r2_ge1000[0]}")

    # Weighted von Mangoldt convolution G(2k) and relative L^2 variance decay
    G = [0.0] * (M + 1)
    nz_lam = [(n, lam[n]) for n in range(2, M + 1) if lam[n] > 0.0]
    for a, la in nz_lam:
        for b, lb in nz_lam:
            s = a + b
            if s > M:
                break
            G[s] += la * lb

    mse_by_X: dict[int, float] = {}
    for X in (2000, 5000, 10000, 20000):
        sq_errs = []
        for n in range(X // 2, X + 1, 2):
            if n < 4:
                continue
            main = singular_series_2(n, c2, spf) * n
            rel = G[n] / main - 1.0
            sq_errs.append(rel * rel)
        mse = sum(sq_errs) / len(sq_errs)
        mse_by_X[X] = mse
        print(f"Dyadic (X/2, X] with X={X:5d}: mean relative L^2 error E[(G(n)/(S2(n)n) - 1)^2] = {mse:.6f}")
    assert mse_by_X[20000] < mse_by_X[10000] < mse_by_X[5000] < mse_by_X[2000], (
        f"Expected monotone L^2 relative variance decay: {mse_by_X}"
    )

    # Exact discrete Parseval identity on prime exponential sum S(alpha) = sum_{p<=X0} log(p) e(alpha p)
    X0 = 1000
    p_x0 = [p for p in primes if p <= X0]
    conv = [0.0] * (2 * X0 + 1)
    for p in p_x0:
        lp = math.log(p)
        for q in p_x0:
            conv[p + q] += lp * math.log(q)
    lhs_sum_sq = sum(v * v for v in conv)
    # Discrete DFT at M_fft = 4096 > 2*X0 gives exact integral int_0^1 |S(alpha)|^4 d alpha
    # because deg(|S|^4) <= 2*X0 < 4096 (actually max frequency in |S|^4 is 2*X0 = 2000 < 4096)
    M_fft = 4096
    # Use complex DFT via O(M_fft * pi(X0)) = 4096 * 168 ~ 688k ops (instant!)
    # Better: compute via exact trigonometric sum at k/M_fft
    twopi_over_M = 2.0 * math.pi / M_fft
    p_logs = [(p, math.log(p)) for p in p_x0]
    rhs_int = 0.0
    for k in range(M_fft):
        ang_base = twopi_over_M * k
        re = 0.0
        im = 0.0
        for p, lp in p_logs:
            a = ang_base * p
            re += lp * math.cos(a)
            im += lp * math.sin(a)
        mag2 = re * re + im * im
        rhs_int += mag2 * mag2
    rhs_int /= M_fft
    rel_diff = abs(lhs_sum_sq - rhs_int) / lhs_sum_sq
    assert rel_diff < 1e-12, f"Parseval identity mismatch: rel_diff={rel_diff}"
    print(f"Exact Parseval at X0={X0}: sum G_p(n)^2 = {lhs_sum_sq:.6f}, int_0^1 |S(a)|^4 da = {rhs_int:.6f}, rel_diff = {rel_diff:.3e} [ASSERTED]")


def check_ramare_1995() -> None:
    print("\n=== 2. Ramare (1995): Snirel'man Constant Boundaries, Dyadic Density, and Eq. (3.9) Erratum ===")
    LIMIT = 2_000_000
    is_prime, primes = sieve_primes(LIMIT)

    # Boundary check for n = 2..1000: minimal number of primes summing to n
    min_primes_needed = {}
    for n in range(2, 1001):
        if is_prime[n]:
            min_primes_needed[n] = 1
        elif n % 2 == 0:
            # check sum of 2 primes
            found2 = any(is_prime[n - p] for p in primes if p <= n // 2)
            min_primes_needed[n] = 2 if found2 else -1
        else:
            # odd composite: check 2 + (n-2) first, else 3 + even
            if is_prime[n - 2]:
                min_primes_needed[n] = 2
            else:
                # n-3 is even >= 6, sum of 2 primes
                found3 = any(is_prime[n - 3 - p] for p in primes if p <= (n - 3) // 2)
                min_primes_needed[n] = 3 if found3 else -1

    assert min_primes_needed[2] == 1
    assert all(min_primes_needed[n] == 2 for n in range(4, 1001, 2)), "Expected every even n in [4, 1000] to be sum of 2 primes"
    assert all(1 <= min_primes_needed[n] <= 3 for n in range(3, 1001, 2)), "Expected every odd n in [3, 1000] to need <= 3 primes"
    print("Boundary values min_primes_needed(n) for n=2..12:", {n: min_primes_needed[n] for n in range(2, 13)})
    print(f"Max primes needed on [2, 1000]: even={max(min_primes_needed[n] for n in range(2, 1001, 2))}, odd={max(min_primes_needed[n] for n in range(3, 1001, 2))}")
    print("Note: n=2 is prime (1 <= 6 primes), NOT a sum of 2 primes; every even n >= 4 in [4, 1000] is a sum of 2 primes [ASSERTED].")

    # Dyadic density check (Theorem 2: >= x/5)
    for x in (1000, 10_000, 50_000):
        even_count = 0
        rep_count = 0
        for n in range(x + 1, 2 * x + 1):
            if n % 2 == 0:
                even_count += 1
                if any(is_prime[n - p] for p in primes if p <= n // 2):
                    rep_count += 1
        assert rep_count == even_count and rep_count / x >= 0.2, (
            f"Dyadic density failure on ({x}, {2*x}]: {rep_count}/{even_count}"
        )
        print(f"Dyadic ({x}, {2*x}]: representable even N = {rep_count} / {even_count} (ratio to x = {rep_count / x:.4f} >= 0.2000) [ASSERTED]")

    # Exact verification of Ramare (1995) eq. (3.9) erratum (p. 659, calr3 Finding 5):
    # Claimed: prod_p (1 + (p^(1/3) + p^(2/3)) / (p * (p - 1))) <= 8
    prod = 1.0
    crossing_prime = None
    crossing_val = None
    pre_crossing_val = None
    snapshots = {}
    targets = {100, 1000, 10_000, 100_000, 1_000_000, 2_000_000}
    next_t = sorted(targets)
    t_idx = 0
    for p in primes:
        while t_idx < len(next_t) and p > next_t[t_idx]:
            snapshots[next_t[t_idx]] = prod
            t_idx += 1
        prev_prod = prod
        term = (p ** (1.0 / 3.0) + p ** (2.0 / 3.0)) / (p * (p - 1.0))
        prod *= 1.0 + term
        if crossing_prime is None and prod > 8.0:
            crossing_prime = p
            crossing_val = prod
            pre_crossing_val = prev_prod
    while t_idx < len(next_t):
        snapshots[next_t[t_idx]] = prod
        t_idx += 1

    assert crossing_prime == 14629, f"Expected first crossing prime 14629, got {crossing_prime}"
    assert pre_crossing_val is not None and crossing_val is not None
    assert pre_crossing_val <= 8.0 < crossing_val, (
        f"Expected crossing around 8.0: prev={pre_crossing_val}, curr={crossing_val}"
    )
    assert snapshots[2_000_000] > 8.07, f"Unexpected P(2e6)={snapshots[2_000_000]}"
    print("Ramare (1995) eq. (3.9) Euler product P(B) = prod_{p<=B} (1 + (p^{1/3}+p^{2/3})/(p(p-1))):")
    for B in sorted(snapshots):
        print(f"  B = {B:9d}: P(B) = {snapshots[B]:.8f}")
    print(f"  FIRST prime crossing 8.0: p = {crossing_prime}, P({crossing_prime}) = {crossing_val:.8f} (> 8.0, confirming eq. (3.9) is FALSE) [ASSERTED]")
    # Tail estimate above B=2,000,000: sum_{p>B} p^{-4/3} ~ integral_B^inf dt/(t^{4/3} log t) ~ 3 B^{-1/3} / log B
    B = 2_000_000
    tail_est = 3.0 * (B ** (-1.0 / 3.0)) / math.log(B)
    print(f"  Tail estimate above 2e6: ~ {tail_est:.6f}, so full infinite product ~ {prod * math.exp(tail_est):.6f}")

    # Ramare (1995) Lemma 3.4 constant: c_E = gamma + sum_p (log p) / (p * (p - 1))
    # Exact algebraic split: 1/(p*(p-1)) = 1/(p^2 - 1) + 1/(p*(p^2 - 1)),
    # where sum_p (log p)/(p^2 - 1) = -zeta'(2)/zeta(2) and the remaining tail above B=2e6 is < 4e-12.
    gamma = 0.5772156649015329
    c_E_partial = gamma + sum(math.log(p) / (p * (p - 1.0)) for p in primes)
    N_em = 2000
    neg_zeta_p_2 = sum(math.log(n) / (n * n) for n in range(1, N_em))
    neg_zeta_p_2 += (math.log(N_em) + 1.0) / N_em + 0.5 * math.log(N_em) / (N_em * N_em)
    neg_zeta_p_2 += (2.0 * math.log(N_em) - 1.0) / (12.0 * (N_em ** 3))
    zeta_2 = (math.pi ** 2) / 6.0
    s_cubic_corr = sum(math.log(p) / (p * (p * p - 1.0)) for p in primes)
    c_E = gamma + (neg_zeta_p_2 / zeta_2) + s_cubic_corr
    tail_upper = (math.log(LIMIT) + 1.0) / ((LIMIT - 1.0) ** 2)
    assert c_E_partial < c_E < c_E + tail_upper
    assert 1.3325822 <= c_E <= 1.3325823 and 1.3325822 <= c_E + tail_upper <= 1.3325823, (
        f"c_E out of [1.3325822, 1.3325823]: {c_E}"
    )
    print(
        f"  Ramare Lemma 3.4 constant c_E = {c_E:.10f} (tail <= {tail_upper:.2e}; "
        f"partial sum to 2e6 = {c_E_partial:.10f}; rigorously in [1.3325822, 1.3325823]) [ASSERTED]"
    )


def check_monographs() -> None:
    print("\n=== 3. Four Core Monographs: Vaughan, MV, Pan-Pan, Wang Exact Checks ===")
    LIMIT = 100_000
    is_prime, primes = sieve_primes(LIMIT)
    mu, spf = compute_mobius_and_spf(LIMIT)
    lam = compute_von_mangoldt(LIMIT, primes)
    c2 = twin_prime_constant(primes)

    # 3a. Vaughan (1997) Ch. 3: Exact Vaughan identity on n <= 5000 with U=V=30
    N_V = 5000
    U, V = 30, 30
    max_vaughan_err = 0.0
    for n in range(U + 1, N_V + 1):
        # Type 0 (n <= U): skipped since n > U
        # S1 = sum_{d|n, d<=U} mu(d) log(n/d)
        # S2 = - sum_{k*m*r = n, k<=U, m<=V} mu(k) Lambda(m)
        # S3 = - sum_{m*k = n, m>V, k>U} (sum_{d|k, d<=U} mu(d)) * Lambda(m)  -- wait: check sign!
        # Standard Vaughan identity (Vaughan 1997 §3.1):
        # For n > U: Lambda(n) = sum_{d|n, d<=V} mu(d) log(n/d)
        #            - sum_{m*d*r=n, m<=U, d<=V} Lambda(m) mu(d)
        #            + sum_{m*k=n, m>U, k>V} Lambda(m) * (sum_{d|k, d<=V} mu(d)) ? No, sign!
        # Let's derive cleanly: F(s) = sum_{m<=U} Lambda(m) m^{-s}, G(s) = sum_{d<=V} mu(d) d^{-s}.
        # -zeta'/zeta = (-zeta'/zeta - F)(1 - zeta*G) + F - zeta'*G - F*zeta*G
        # For n > U, coeff of F is 0:
        # coeff of (-zeta'*G) = sum_{d|n, d<=V} mu(d) log(n/d)
        # coeff of (-F*zeta*G) = - sum_{m*d*r=n, m<=U, d<=V} Lambda(m) mu(d)
        # coeff of (-zeta'/zeta - F)(1 - zeta*G) = - sum_{m*k=n, m>U, k>V} Lambda(m) (sum_{d|k, d<=V} mu(d))
        # Wait: (1 - zeta*G) at k=1 is 1 - 1 = 0, and for k>1 is -(sum_{d|k, d<=V} mu(d)), which is 0 for 1 < k <= V!
        # So yes, MINUS sum_{m*k=n, m>U, k>V} Lambda(m) (sum_{d|k, d<=V} mu(d))!
        # Wait: let's compute divisors of n cleanly!
        divs = []
        d = 1
        while d * d <= n:
            if n % d == 0:
                divs.append(d)
                if d * d != n:
                    divs.append(n // d)
            d += 1
        t1 = sum(mu[d] * math.log(n / d) for d in divs if d <= V)
        t2 = 0.0
        for m in divs:
            if m <= U and lam[m] != 0.0:
                rem = n // m
                # sum_{d | rem, d <= V} mu(d)
                s_mu = sum(mu[d] for d in divs if d <= V and rem % d == 0)
                t2 -= lam[m] * s_mu
        t3 = 0.0
        for m in divs:
            if m > U and lam[m] != 0.0:
                k = n // m
                if k > V:
                    s_mu = sum(mu[d] for d in divs if d <= V and k % d == 0)
                    t3 -= lam[m] * s_mu
        err = abs(lam[n] - (t1 + t2 + t3))
        if err > max_vaughan_err:
            max_vaughan_err = err
    assert max_vaughan_err < 1e-12, f"Vaughan identity max error too large: {max_vaughan_err}"
    print(f"Vaughan identity (U={U}, V={V}) verified on {U+1} <= n <= {N_V}: max |LHS - RHS| = {max_vaughan_err:.3e} [ASSERTED]")

    # 3b. Montgomery-Vaughan (2007) Ch. 2: Chebyshev/Mertens at x=100,000 + jump point x=97
    psi_1e5 = sum(lam[1 : LIMIT + 1])
    theta_1e5 = sum(math.log(p) for p in primes)
    mertens_sum = sum(1.0 / p for p in primes)
    mertens_prod = 1.0
    for p in primes:
        mertens_prod *= 1.0 - 1.0 / p
    gamma = 0.5772156649015329
    M0 = mertens_sum - math.log(math.log(LIMIT))
    assert psi_1e5 > theta_1e5 > 0.0
    assert 0.99 < psi_1e5 / LIMIT < 1.01 and 0.99 < theta_1e5 / LIMIT < 1.01
    assert abs(M0 - 0.26149721) < 5e-4, f"Mertens M0 drift: {M0}"
    assert abs(mertens_prod * math.log(LIMIT) - math.exp(-gamma)) < 5e-4
    print(f"MV Ch.2 at x=100,000: psi(x)/x = {psi_1e5/LIMIT:.6f}, theta(x)/x = {theta_1e5/LIMIT:.6f}, (psi-theta)/sqrt(x) = {(psi_1e5-theta_1e5)/math.sqrt(LIMIT):.6f} [ASSERTED]")
    print(f"MV Ch.2 Mertens at x=100,000: sum 1/p - log log x = {M0:.8f} (M_0 = 0.26149721), prod(1-1/p)*log x = {mertens_prod*math.log(LIMIT):.8f} (e^-gamma = {math.exp(-gamma):.8f}) [ASSERTED]")
    psi_97_left = sum(lam[1:97])
    psi_97 = sum(lam[1:98])
    assert abs((psi_97 - psi_97_left) - math.log(97)) < 1e-12
    print(f"Jump point check at prime x=97: psi(97^-) = {psi_97_left:.6f}, psi(97) = {psi_97:.6f}, diff = {psi_97 - psi_97_left:.6f} == log(97) = {math.log(97):.6f} [ASSERTED]")
    assert 0.66016 < c2 < 0.66017, f"Unexpected twin-prime constant partial product: {c2}"
    print(f"Twin-prime constant C_2 = {c2:.10f}, 2*C_2 = {2*c2:.10f} [ASSERTED]")

    # 3c. Pan-Pan (1992) & Wang (2002): Binary Goldbach vs Chen p+P_2 counts
    for N in (1000, 2000, 10_000):
        hl_pred = singular_series_2(N, c2, spf) * N / (math.log(N) ** 2)
        g_cnt = sum(1 for p in primes if p < N and is_prime[N - p])
        chen_cnt = sum(1 for p in primes if p < N and is_p2(N - p, spf))
        assert chen_cnt >= g_cnt > 0 and hl_pred > 0.0
        print(f"N={N:5d}: r2(N)={g_cnt:4d}, HL_pred={hl_pred:7.2f}, Chen(p+P2)={chen_cnt:4d}, ratio Chen/HL={chen_cnt/hl_pred:.3f} [ASSERTED]")


def check_lin_2026_sharp_box() -> None:
    print("\n=== 4. Lin (2026, Zenodo 24645305): Box Exponents, Finite Fourier Probe, & Theorem 5 ===")
    def b_exp(g: float) -> float:
        return max((1.0 + g) / 2.0, min(1.0 - g, 0.75))

    def ell_exp(g: float) -> float:
        return 2.0 * b_exp(g) - 1.0

    assert abs(b_exp(0.1) - 0.75) < 1e-12 and abs(ell_exp(0.1) - 0.5) < 1e-12
    assert abs(b_exp(0.25) - 0.75) < 1e-12 and abs(ell_exp(0.25) - 0.5) < 1e-12
    assert abs(b_exp(1.0 / 3.0) - 2.0 / 3.0) < 1e-12 and abs(ell_exp(1.0 / 3.0) - 1.0 / 3.0) < 1e-12
    assert abs(b_exp(5.0 / 11.0) - 8.0 / 11.0) < 1e-12 and abs(ell_exp(5.0 / 11.0) - 5.0 / 11.0) < 1e-12
    # Verify gamma = 1/3 attains the global minimum of b(gamma) on (0, 1)
    assert all(b_exp(k / 300.0) >= b_exp(1.0 / 3.0) - 1e-12 for k in range(1, 300))
    for g in (0.1, 0.25, 1.0 / 3.0, 0.4, 5.0 / 11.0, 0.5, 0.8):
        print(f"  gamma={g:.6f}: b(gamma)={b_exp(g):.6f}, ell(gamma)={ell_exp(g):.6f}")

    # Finite-scale sharp box Fourier probe at X = 4096 (small-scale intuition check only, NOT an asymptotic proof)
    X = 4096
    mu, _ = compute_mobius_and_spf(2 * X)
    for U, A in ((16, 256), (32, 128), (64, 64)):
        g = math.log(U) / math.log(X)
        # F_U(n) = sum_{u in [U,2U], a in [A,2A], u*a=n} mu(a) * log(a)
        # F_hat(alpha) = sum_{a=A}^{2A} mu(a) log(a) * sum_{u=U}^{2U} e(alpha * a * u)
        M_grid = 2048
        max_abs = 0.0
        argmax_k = 0
        a_list = [(a, mu[a] * math.log(a)) for a in range(A, 2 * A + 1) if mu[a] != 0]
        len_u = U + 1
        for k in range(M_grid):
            alpha = k / M_grid
            re_tot = 0.0
            im_tot = 0.0
            for a, w in a_list:
                theta = (alpha * a) % 1.0
                if abs(theta) < 1e-12 or abs(theta - 1.0) < 1e-12:
                    re_tot += w * len_u
                else:
                    amp = math.sin(math.pi * theta * len_u) / math.sin(math.pi * theta)
                    phase = 2.0 * math.pi * theta * (U + 0.5 * (len_u - 1))
                    re_tot += w * amp * math.cos(phase)
                    im_tot += w * amp * math.sin(phase)
            val = math.hypot(re_tot, im_tot)
            if val > max_abs:
                max_abs = val
                argmax_k = k
        xb = X ** b_exp(g)
        assert max_abs > 0.0 and xb > 0.0
        print(f"  Finite probe X={X}, U={U:2d}, A={A:3d} (gamma={g:.4f}): max_grid |F_hat| = {max_abs:.2f} at k={argmax_k}/{M_grid}, X^b(gamma) = {xb:.2f}, ratio = {max_abs/xb:.3f}")

    # Verify Theorem 5 positive diagonalization on a concrete coprime-cofactor instance
    N_pos, r_pos, q_pos, H_pos, Y_pos = 1024, 26, 15, 15, 3
    r_eff_pos = r_pos // math.gcd(r_pos, q_pos)
    assert min(3 * Y_pos, H_pos / q_pos) < r_eff_pos
    valid_pairs = [
        (N_pos - A * q_pos, A)
        for A in range(Y_pos, 4 * Y_pos + 1)
    ]
    for x_a, a_a in valid_pairs:
        for x_b, a_b in valid_pairs:
            if (x_a - x_b) % r_pos == 0 and abs(x_a - x_b) <= H_pos:
                assert a_a == a_b and x_a == x_b, (
                    f"Theorem 5 diagonalization violated: ({x_a},{a_a}) vs ({x_b},{a_b})"
                )

    # Verify Theorem 5 counterexample 1 from MidscaleLocalizedParity.lean (raw step r fails when gcd(r,q)>1)
    N, r, q, H, Y = 1024, 26, 13, 32, 3
    x1, A1, x2, A2 = 985, 3, 959, 5
    r_eff = r // math.gcd(r, q)
    assert x1 + A1 * q == N and x2 + A2 * q == N
    assert (x1 - x2) % r == 0 and abs(x1 - x2) <= H
    assert Y <= A1 <= 4 * Y and Y <= A2 <= 4 * Y
    assert A1 != A2 and x1 != x2
    assert r_eff == 2 and (H / q) > r_eff and 3 * Y < r
    assert (A2 - A1) % r_eff == 0
    print(f"  Thm 5 counterexample 1 (raw step fails): N={N}, r={r}, q={q}, r_eff={r_eff}, H/q={H/q:.4f} > r_eff, 3Y={3*Y} < r, yet A1={A1} != A2={A2} (x1={x1}, x2={x2}, both === {x1%r} mod {r}) [ASSERTED]")

    # Verify Theorem 5 counterexample 2 (unshared cofactors q1 != q2 break cross-edge label equality)
    N2, x_shared, A1_c2, q1_c2, A2_c2, q2_c2, H2, r2_mod, Y2 = 1024, 979, 3, 15, 5, 9, 1, 1, 3
    assert x_shared + A1_c2 * q1_c2 == N2 and x_shared + A2_c2 * q2_c2 == N2
    assert Y2 <= A1_c2 <= 4 * Y2 and Y2 <= A2_c2 <= 4 * Y2
    assert H2 < q1_c2 and H2 < q2_c2
    assert q1_c2 != q2_c2 and A1_c2 != A2_c2
    # Confirm that EACH individual edge satisfies Theorem 5 uniqueness when its cofactor is fixed:
    edge1_labels = [A for A in range(Y2, 4 * Y2 + 1) if abs((N2 - A * q1_c2) - x_shared) <= H2 and ((N2 - A * q1_c2) - x_shared) % r2_mod == 0]
    edge2_labels = [A for A in range(Y2, 4 * Y2 + 1) if abs((N2 - A * q2_c2) - x_shared) <= H2 and ((N2 - A * q2_c2) - x_shared) % r2_mod == 0]
    assert edge1_labels == [A1_c2] and edge2_labels == [A2_c2], (
        f"Expected unique per-edge labels [{A1_c2}] and [{A2_c2}], got {edge1_labels}, {edge2_labels}"
    )
    print(
        f"  Thm 5 counterexample 2 (unshared cofactor): {x_shared} + {A1_c2}*{q1_c2} = {x_shared} + {A2_c2}*{q2_c2} = {N2}, "
        f"each edge uniquely determines its own label under H={H2} < min({q1_c2},{q2_c2}), yet labels {A1_c2} != {A2_c2} because q1={q1_c2} != q2={q2_c2} [ASSERTED]"
    )


def check_lean_repos_math() -> None:
    print("\n=== 5. calr3/ternary-goldbach & Garald1/RSBounds Mathematical Cross-Checks ===")
    # 5a. calr3 Finding 1: [H, (5.32)] is false for v=2
    int_T2_1_4 = (math.log(2) - 0.5) + 0.5 * math.log(1.5) + (1.0 / 3.0) * math.log(4.0 / 3.0) + 1.0 / 24.0
    claim_532 = 0.37273 * math.log(4.0)
    excess_532 = int_T2_1_4 - claim_532
    assert int_T2_1_4 > claim_532, f"Expected [H, (5.32)] violation: {int_T2_1_4} <= {claim_532}"
    assert abs(int_T2_1_4 - 0.533440) < 1e-6, f"Unexpected int_1^4 T2(S) dS/S = {int_T2_1_4}"
    assert abs(claim_532 - 0.516713) < 1e-6, f"Unexpected 0.37273*log(4) = {claim_532}"
    assert abs(excess_532 - 0.016727) < 1e-6, f"Unexpected excess = {excess_532}"
    print(f"calr3 Finding 1 ([H, (5.32)]): int_1^4 T2(S) dS/S = {int_T2_1_4:.6f} > 0.37273*log(4) = {claim_532:.6f} (excess = {excess_532:.6f}) [ASSERTED]")

    # 5b. Garald1/RSBounds Backlund center constant catch: zeta(5/4)/zeta(5/2)
    # Compute zeta(s) accurately using Euler-Maclaurin (N=2000)
    def zeta_em(s: float, N: int = 2000) -> float:
        total = sum(n ** (-s) for n in range(1, N))
        rem = (N ** (1.0 - s)) / (s - 1.0) + 0.5 * (N ** (-s))
        rem += (s / 12.0) * (N ** (-s - 1.0))
        rem -= (s * (s + 1.0) * (s + 2.0) / 720.0) * (N ** (-s - 3.0))
        return total + rem

    z54 = zeta_em(1.25)
    z52 = zeta_em(2.5)
    ratio = z54 / z52
    assert 3.425382 < ratio < 3.425390, f"Backlund ratio out of (3.425382, 3.425390): {ratio}"
    assert 3.425 < ratio < 3.426, f"Backlund ratio not strictly between 3.425 and 3.426: {ratio}"
    print(f"RSBounds Backlund center check: zeta(5/4) = {z54:.8f}, zeta(5/2) = {z52:.8f}, ratio = {ratio:.8f} (strictly in (3.425382, 3.425390), > 3.425, < 3.426) [ASSERTED]")

    # 5c. Rosser (1941) Thm 19 at T=100 (actual N(100) = 29 zeros)
    T = 100.0
    N_100 = 29
    F_100 = (T / (2.0 * math.pi)) * math.log(T / (2.0 * math.pi)) - T / (2.0 * math.pi) + 7.0 / 8.0
    rosser_bound_100 = 0.137 * math.log(T) + 0.443 * math.log(math.log(T)) + 1.588
    err_100 = abs(N_100 - F_100)
    assert err_100 < 1.0, f"Expected |N(100) - F(100)| < 1.0, got {err_100}"
    assert err_100 < rosser_bound_100, f"Expected |N(100) - F(100)| < Rosser bound {rosser_bound_100}, got {err_100}"
    assert abs(F_100 - 29.002344) < 1e-6, f"Unexpected F(100) = {F_100}"
    assert abs(rosser_bound_100 - 2.895449) < 1e-6, f"Unexpected Rosser bound at T=100: {rosser_bound_100}"
    print(f"RSBounds Rosser (1941) Thm 19 at T=100: N(100)={N_100}, F(100)={F_100:.6f}, |N-F|={err_100:.6f} (< 1.0 and < Rosser bound {rosser_bound_100:.6f}) [ASSERTED]")

    # 5d. Ramare Mobius bound |m(k)|*log(k+1) <= 0.03 around k=11815..100,000
    mu, _ = compute_mobius_and_spf(100_000)
    m_sum = 0.0
    max_val = (0.0, 0)
    for k in range(1, 100_001):
        m_sum += mu[k] / k
        if k >= 11815:
            v = abs(m_sum) * math.log(k + 1)
            if v > max_val[0]:
                max_val = (v, k)
    assert max_val[0] <= 0.03, f"Ramare Mobius bound exceeded 0.03: {max_val}"
    assert max_val[1] == 11820, f"Expected argmax k=11820, got k={max_val[1]}"
    assert abs(max_val[0] - 0.029496) < 1e-6, f"Expected max ~0.029496, got {max_val[0]}"
    print(f"Ramare Mobius bound on 11815 <= k <= 100,000: max |m(k)|*log(k+1) = {max_val[0]:.6f} at k={max_val[1]} (<= 0.03, matches 0.029496 at k=11820) [ASSERTED]")


def main() -> None:
    check_estermann_and_vdc()
    check_ramare_1995()
    check_monographs()
    check_lin_2026_sharp_box()
    check_lean_repos_math()
    print("\nALL WAVE 4B INDEPENDENT MATHEMATICAL & NUMERICAL ASSERTIONS PASSED.")


if __name__ == "__main__":
    main()
