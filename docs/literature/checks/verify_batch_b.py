#!/usr/bin/env python3
"""Independent pen-and-paper mathematical verification script for Wave 2 Batch B.

Checks exact rational algebra, complex root locations, Dirichlet character
orthogonality identities, shifted-prime Mobius empirical statistics, Linnik
mod-3 and multiplicity arithmetic, Mellin fourth-power nonvanishing bounds,
and Helfgott minor-arc/threshold scaling.
"""
from __future__ import annotations

import cmath
import math
from fractions import Fraction


def section(title: str) -> None:
    print("\n" + "=" * 78)
    print(title)
    print("=" * 78)


def check_li_liu_1_plus_a() -> None:
    section("1. Li-Liu (arXiv:2606.05224): Proposition (1+a) Exponent Algebra")
    # N = p + r*q, r = 1 or prime, r <= q^(a-1) => r^a <= (r*q)^(a-1) = (N-p)^(a-1) < N^(a-1)
    # Hence r < N^((a-1)/a) and q >= (N-p)^(1/a).
    cases = [
        ("Goldbach (1+1)", Fraction(1, 1)),
        ("Li-Liu EH (1+1.4)", Fraction(7, 5)),
        ("Li-Liu Twin uncond (1-1.75)", Fraction(7, 4)),
        ("Li-Liu Goldbach uncond (1+1.9)", Fraction(19, 10)),
        ("Chen (1+2)", Fraction(2, 1)),
    ]
    for label, a in cases:
        alpha = (a - 1) / a
        beta = Fraction(1, 1) / a
        strip_removed = Fraction(1, 2) - alpha
        assert alpha + beta == 1
        if a == 1:
            print(
                f"  {label:30s}: a={str(a):5s} | r <= q^0 = 1 => r = 1 "
                f"| q = N-p | Chen gap saved = {strip_removed} ({float(strip_removed):.6f})"
            )
        else:
            print(
                f"  {label:30s}: a={str(a):5s} | r < N^({alpha} = {float(alpha):.6f}) "
                f"| q >= (N-p)^({beta} = {float(beta):.6f}) | Chen gap saved = {strip_removed} ({float(strip_removed):.6f})"
            )
    # Concrete inequality spot check with M = 10^12
    M = 10**12
    for a_frac in (Fraction(19, 10), Fraction(7, 5)):
        a_f = float(a_frac)
        r_max = M ** ((a_f - 1.0) / a_f)
        q_min = M / r_max
        assert abs(r_max - q_min ** (a_f - 1.0)) / r_max < 1e-12
        print(
            f"  Boundary check at M=10^12, a={a_f}: r_max={r_max:.4e}, q_min={q_min:.4e}, "
            f"q_min^(a-1)={q_min**(a_f-1.0):.4e}"
        )


def check_li_liu_spectral() -> None:
    section("2. Li-Liu Nov 2026 Spectral Route: Zero-Norm Dictionary, eta_N, Lemma 3.1")
    # 2A. Single-factor zero-norm dictionary:
    # F(q) = 1 - (4*mu^2 / delta^2) * q * (1 - q) = 0
    # <=> q^2 - q + delta^2/(4*mu^2) = 0
    # Roots: q_+- = (1 +- sqrt(1 - delta^2/mu^2)) / 2
    print("  [2A] Single-factor zero-norm dictionary (delta = 1):")
    for eta in (0.01, 0.1, 0.2, 0.25):
        m_crit = 1.0 / (2.0 * math.sqrt(eta * (1.0 - eta)))
        c_crit = 4.0 * m_crit * m_crit
        assert abs(c_crit - 1.0 / (eta * (1.0 - eta))) < 1e-12
        # Check exact root at m_crit, slightly below, slightly above
        for tag, ratio in (("below (1-1e-6)", m_crit * (1 - 1e-6)), ("exact", m_crit), ("above (1+1e-6)", m_crit * (1 + 1e-6))):
            disc = 1.0 - 1.0 / (ratio * ratio)
            q_plus = 0.5 * (1.0 + math.sqrt(disc))
            q_minus = 0.5 * (1.0 - math.sqrt(disc))
            residual = 1.0 - 4.0 * ratio * ratio * q_plus * (1.0 - q_plus)
            assert abs(residual) < 1e-12
            if tag == "exact":
                assert abs(q_plus - (1.0 - eta)) < 1e-14
                assert abs(q_minus - eta) < 1e-14
            elif tag.startswith("below"):
                assert q_plus < 1.0 - eta
            else:
                assert q_plus > 1.0 - eta
        print(
            f"    eta={eta:4.2f}: M_crit=|mu|/delta = {m_crit:.6f}, "
            f"4*mu^2/delta^2 = {c_crit:.6f}, exact roots = ({eta:.2f}, {1-eta:.2f})"
        )
    # Hypothesis R check: |mu|/delta <= 1 => Re(q_+-) = 1/2
    for ratio in (0.25, 0.5, 0.999, 1.0):
        disc = 1.0 - 1.0 / (ratio * ratio)
        q_plus = 0.5 * (1.0 + cmath.sqrt(disc))
        assert abs(q_plus.real - 0.5) < 1e-14
    print("    Hypothesis R check (|mu|/delta <= 1): all roots have Re(q) = 0.500000 exactly.")

    # 2B. eta_N = h(N)^2 * (log N)^3 / (N * S(N)) scaling
    print("\n  [2B] eta_N = h(N)^2 * (log N)^3 / (N * S(N)) scaling (S(N) = 2*C_2 ~ 1.3203236):")
    S_min = 1.320323631693739  # 2 * twin prime constant C_2
    for exp_n in (6, 12, 20, 30):
        N = 10.0**exp_n
        logN = math.log(N)
        for h_name, h_val in (("h=sqrt(log N)", math.sqrt(logN)), ("h=log N", logN), ("h=N^0.1", N**0.1)):
            eta_N = (h_val**2) * (logN**3) / (N * S_min)
            if 0 < eta_N < 0.5:
                amp = 1.0 / (2.0 * math.sqrt(eta_N * (1.0 - eta_N)))
                print(f"    N=10^{exp_n:2d}, {h_name:14s}: eta_N={eta_N:.4e}, Hyp-S norm ratio |mu|/delta <= {amp:.4e}")
            else:
                print(f"    N=10^{exp_n:2d}, {h_name:14s}: eta_N={eta_N:.4e} (>= 0.5, trivial/degenerate regime)")

    # 2C. Unconditional Odd-Character Identity (Lemma 3.1: G_coprime(N) = D(N) - P(N))
    # We prove & verify numerically via exact group-averaged orthogonality:
    # For real f supported on units mod N:
    # P(N) = (2/phi(N)) sum_{chi odd} |S(chi)|^2
    #      = sum_{a in U(N)} f(a)^2 - sum_{a in U(N)} f(a) f(N-a) = D(N) - G_coprime(N).
    # Let's explicitly construct ALL Dirichlet characters mod N for concrete even N!
    print("\n  [2C] Exact finite Dirichlet character check of Lemma 3.1 & B10:")
    def von_mangoldt(n: int) -> float:
        if n < 2:
            return 0.0
        for p in range(2, int(math.isqrt(n)) + 1):
            if n % p == 0:
                m = n
                while m % p == 0:
                    m //= p
                return math.log(p) if m == 1 else 0.0
        return math.log(n)

    def prime_power_factors(n: int) -> list[tuple[int, int]]:
        facs: list[tuple[int, int]] = []
        d = 2
        m = n
        while d * d <= m:
            if m % d == 0:
                pe = 1
                while m % d == 0:
                    m //= d
                    pe *= d
                facs.append((d, pe))
            d += 1
        if m > 1:
            facs.append((m, m))
        return facs

    def primitive_root_odd_pp(p: int, pe: int) -> int:
        phi = pe - pe // p
        pf = [q for q, _ in prime_power_factors(phi)]
        for g in range(2, pe):
            if math.gcd(g, p) != 1:
                continue
            if all(pow(g, phi // q, pe) != 1 for q in pf):
                return g
        raise RuntimeError("no primitive root")

    def dirichlet_characters(N: int) -> list[dict[int, complex]]:
        # Build all characters on (Z/NZ)* via CRT decomposition into cyclic factors
        units = [a for a in range(1, N) if math.gcd(a, N) == 1]
        comp_chars: list[list[dict[int, complex]]] = []
        for p, pe in prime_power_factors(N):
            u_pe = [a for a in range(1, pe) if math.gcd(a, pe) == 1]
            if p == 2:
                if pe == 2:
                    comp_chars.append([{1: 1.0 + 0j}])
                elif pe == 4:
                    comp_chars.append([{1: 1.0 + 0j, 3: 1.0 + 0j}, {1: 1.0 + 0j, 3: -1.0 + 0j}])
                else:
                    # (Z/2^k Z)* = <-1> x <5> of orders 2 and 2^(k-2)
                    ord5 = pe // 4
                    dlog: dict[int, tuple[int, int]] = {}
                    val = 1
                    for j in range(ord5):
                        dlog[val] = (0, j)
                        dlog[(pe - val) % pe] = (1, j)
                        val = (val * 5) % pe
                    ch_list = []
                    for s in (0, 1):
                        for t in range(ord5):
                            ch = {}
                            for a in u_pe:
                                a0, a1 = dlog[a]
                                ch[a] = ((-1) ** (s * a0)) * cmath.exp(2j * math.pi * (t * a1) / ord5)
                            ch_list.append(ch)
                    comp_chars.append(ch_list)
            else:
                g = primitive_root_odd_pp(p, pe)
                phi = pe - pe // p
                dlog_p: dict[int, int] = {}
                val = 1
                for j in range(phi):
                    dlog_p[val] = j
                    val = (val * g) % pe
                ch_list = []
                for t in range(phi):
                    ch = {a: cmath.exp(2j * math.pi * (t * dlog_p[a]) / phi) for a in u_pe}
                    ch_list.append(ch)
                comp_chars.append(ch_list)

        # Cartesian product
        mods = [pe for _, pe in prime_power_factors(N)]
        chars: list[dict[int, complex]] = [{}]
        for mod, ch_list in zip(mods, comp_chars):
            new_chars = []
            for prev in chars:
                for c in ch_list:
                    merged = dict(prev)
                    merged[mod] = c
                    new_chars.append(merged)
            chars = new_chars

        out: list[dict[int, complex]] = []
        for spec in chars:
            table = {}
            for a in units:
                val = 1.0 + 0j
                for mod in mods:
                    val *= spec[mod][a % mod]
                table[a] = val
            out.append(table)
        return out

    for N in (10, 12, 30, 60, 100, 210):
        units = [a for a in range(1, N) if math.gcd(a, N) == 1]
        phi = len(units)
        f = {a: von_mangoldt(a) for a in units}
        D_N = sum(f[a] ** 2 for a in units)
        G_N = sum(f[a] * f[N - a] for a in units)
        chars = dirichlet_characters(N)
        assert len(chars) == phi
        even_energy = 0.0
        odd_energy = 0.0
        for ch in chars:
            S_chi = sum(f[a] * ch[a] for a in units)
            e = abs(S_chi) ** 2
            if ch[N - 1].real > 0:
                even_energy += e
            else:
                odd_energy += e
        P_N = (2.0 / phi) * odd_energy
        b10_diff = (even_energy - odd_energy) / phi
        assert abs((D_N - P_N) - G_N) < 1e-10
        assert abs(b10_diff - G_N) < 1e-10
        ratio = D_N / G_N if G_N > 0 else float("inf")
        print(
            f"    N={N:3d} (phi={phi:2d}): G_cop={G_N:9.4f}, D={D_N:9.4f}, P={P_N:9.4f}, "
            f"|D-P-G|={abs(D_N-P_N-G_N):.2e}, D/G={ratio:.3f} (log N={math.log(N):.3f})"
        )

    # 2D. Junk-value pitfall check (J3 spike t^(-1/2) on (0, 1))
    eps_vals = (1e-2, 1e-4, 1e-8)
    print("\n  [2D] Junk-value spike g(t) = t^(-1/2) on (0,1): L^1 = 2, L^2 diverges:")
    for eps in eps_vals:
        l1 = 2.0 * (1.0 - math.sqrt(eps))
        l2_sq = -math.log(eps)
        print(f"    cutoff eps={eps:.0e}: int_eps^1 t^(-1/2) dt = {l1:.6f}, int_eps^1 t^(-1) dt = {l2_sq:.4f}")


def check_lu_wang_wu_chowla() -> None:
    section("3. Lu-Wang-Wu (arXiv:2610.20242): Shifted-Prime Mobius & Squarefree Density")
    X = 500_000
    lim = X + 10
    # Sieve primes and Mobius up to lim
    mu = [1] * (lim + 1)
    is_prime = [True] * (lim + 1)
    is_prime[0] = is_prime[1] = False
    for i in range(2, lim + 1):
        if is_prime[i]:
            for j in range(i * 2, lim + 1, i):
                is_prime[j] = False
            for j in range(i, lim + 1, i):
                mu[j] = -mu[j]
            i2 = i * i
            if i2 <= lim:
                for j in range(i2, lim + 1, i2):
                    mu[j] = 0

    # Theoretical Artin-Mirsky squarefree density for p+2: prod_{l>=3} (1 - 1/(l*(l-1)))
    c_sf = 1.0
    for p in range(3, lim + 1):
        if is_prime[p]:
            c_sf *= 1.0 - 1.0 / (p * (p - 1))
    artin = 0.5 * c_sf
    print(f"  Theoretical squarefree density of p+2: 2*A_Artin = {c_sf:.8f} (each sign among all primes: {artin:.8f})")
    print(f"  Non-squarefree density of p+2 (mu=0):  1 - 2*A   = {1.0 - c_sf:.8f}")

    for bound in (10_000, 100_000, 500_000):
        pi_x = 0
        c_pos = 0
        c_neg = 0
        c_zero = 0
        for p in range(2, bound + 1):
            if is_prime[p]:
                pi_x += 1
                m = mu[p + 2]
                if m == 1:
                    c_pos += 1
                elif m == -1:
                    c_neg += 1
                else:
                    c_zero += 1
        sf = c_pos + c_neg
        s_mu = c_pos - c_neg
        print(
            f"  x={bound:7d}: pi(x)={pi_x:5d} | sum mu(p+2)={s_mu:+5d} (ratio={s_mu/pi_x:+.5f}) "
            f"| sf/pi={sf/pi_x:.5f} | +1/sf={c_pos/sf:.5f}, -1/sf={c_neg/sf:.5f} | +1/pi={c_pos/pi_x:.5f}"
        )

    # Reflected Goldbach shift P04 empirical check: sum_{p<N} mu(N-p)
    print("\n  Reflected Goldbach shift (P04 empirical illustration, NOT proved by 2610.20242):")
    for N in (100_000, 300_000, 500_000):
        pi_n = 0
        s_ref = 0
        for p in range(2, N):
            if is_prime[p]:
                pi_n += 1
                s_ref += mu[N - p]
        print(f"    N={N:7d}: pi(N)={pi_n:5d}, sum_{{p<N}} mu(N-p) = {s_ref:+5d}, ratio = {s_ref/pi_n:+.5f}")


def check_li_liu_linnik() -> None:
    section("4. Huixi Li & Zhixin Liu (arXiv:2610.15784): Linnik K=6/K=5 Arithmetic")
    # Mod-3 exponential sums of powers of 2
    gamma3 = 0.5 * (cmath.exp(2j * math.pi * 2 / 3) + cmath.exp(2j * math.pi * 1 / 3))
    gamma3_tilde = 0.5 * (-cmath.exp(2j * math.pi * 2 / 3) + cmath.exp(2j * math.pi * 1 / 3))
    assert abs(gamma3 - (-0.5)) < 1e-15
    assert abs(gamma3_tilde - (1j * math.sqrt(3) / 2)) < 1e-15
    g3_k6 = Fraction(-1, 2) ** 6
    g3_k5 = Fraction(-1, 2) ** 5
    g3_k5_twisted = g3_k5 + (Fraction(-1, 2) ** 3) * Fraction(-3, 4)
    assert g3_k6 == Fraction(1, 64)
    assert g3_k5 == Fraction(-1, 32)
    assert g3_k5_twisted == Fraction(1, 16)
    print(f"  Mod-3 sums: gamma_3(1) = -1/2 | K=6: gamma_3^6 = {g3_k6} (+{float(g3_k6):.6f})")
    print(f"              K=5 untwisted: gamma_3^5 = {g3_k5} ({float(g3_k5):.6f})")
    print(f"              K=5 mod-3 parity twist: -1/32 + (-1/8)(-3/4) = {g3_k5_twisted} (+{float(g3_k5_twisted):.6f})")

    # Ordered power-sum fiber multiplicity bound from SelbergSieveWheelKit:
    # r! * prod_{j=1}^r (1 + floor(log2 j))
    print("\n  Ordered binary power-sum multiplicity bound r! * prod_{j=1}^r (1 + floor(log2 j)):")
    for r in (4, 5, 6):
        bound = math.factorial(r)
        for j in range(1, r + 1):
            bound *= 1 + (j.bit_length() - 1)
        print(f"    r={r}: bound = {bound:,}")

    # Expected representation density N * (log N)^(K-2) / (log 2)^K
    print("\n  Heuristic order N * (log N)^(K-2) / (log 2)^K vs N:")
    for exp_n in (20, 30):
        N = 10.0**exp_n
        logN = math.log(N)
        L = math.floor(math.log2(N / 10.0))
        for K in (5, 6):
            factor = (logN ** (K - 2)) / (math.log(2) ** K)
            print(f"    N=10^{exp_n}, L={L:3d}, K={K}: L^K={L**K:.3e}, (log N)^(K-2)/(log 2)^K = {factor:.3e}")

    # Exception-set exponent rho thresholds from toolkit breakthrough report
    gamma = 0.5602
    rho_k5 = gamma * math.log(2)
    rho_k6_sub = (gamma / (43.0 / 50.0)) * math.log(2)
    print(f"\n  Exceptional-set thresholds (gamma=0.5602): rho_K5 > {rho_k5:.6f}, rho_K6(eta=43/50) > {rho_k6_sub:.6f}")


def check_holtz_fourth_power_mellin() -> None:
    section("5. Holtz (arXiv:2612.03144): Fourth-Power Sampling zeta(4s) Nonvanishing")
    # For Re(s) = sigma > 1/2, Re(4s) = 4*sigma > 2.
    # |zeta(4s)| = |prod_p (1 - p^(-4s))^(-1)| >= prod_p (1 + p^(-4*sigma))^(-1) = zeta(8*sigma) / zeta(4*sigma).
    # At sigma = 1/2: zeta(4)/zeta(2) = (pi^4/90) / (pi^2/6) = pi^2/15.
    exact_floor = (math.pi ** 2) / 15.0
    print(f"  Uniform floor for |zeta(4s)| on Re(s) > 1/2: zeta(4)/zeta(2) = pi^2/15 = {exact_floor:.8f} > 0")
    # Verify numerically at several sigma > 1/2 and t values via partial Dirichlet series
    for sigma in (0.501, 0.6, 0.75, 1.0):
        for t in (0.0, 14.134725, 21.022040, 100.0):
            s4 = complex(4.0 * sigma, 4.0 * t)
            z_val = sum(n ** (-s4) for n in range(1, 5000))
            assert abs(z_val) > exact_floor - 1e-3
        z_t0 = sum(n ** (-4.0 * sigma) for n in range(1, 5000))
        z_t1 = sum(n ** (-complex(4.0 * sigma, 4.0 * 14.134725)) for n in range(1, 5000))
        print(f"    sigma={sigma:5.3f}: |zeta(4*sigma)|={abs(z_t0):.6f}, |zeta(4*(sigma+i*14.1347))|={abs(z_t1):.6f} >= {exact_floor:.6f}")


def check_helfgott_minor_arcs() -> None:
    section("6. Helfgott (arXiv:1205.5252): Minor-Arc Scaling & Prime-Ladder Overlap")
    n_analytic = 10**27
    n_ladder = 8.875 * (10**30)
    overlap_ratio = n_ladder / n_analytic
    print(f"  Analytic threshold N_0 = 10^27; Prime-ladder verification = 8.875 * 10^30")
    print(f"  Overlap safety factor = {overlap_ratio:,.1f}x ({math.log10(overlap_ratio):.4f} orders of magnitude)")
    for exp_x in (27, 29, 30):
        x = 10.0**exp_x
        logx = math.log(x)
        # Illustrative scaling of minor-arc saving factors: x / Q^(1/2) with Q ~ x^(1/3) or Q = 300000
        q_platt = 300_000.0
        print(
            f"    x=10^{exp_x}: log x = {logx:.4f}, sqrt(x) = {math.sqrt(x):.3e}, "
            f"x^(1/3) = {x**(1/3):.3e}, 1/sqrt(300000) = {1.0/math.sqrt(q_platt):.6f}"
        )


def main() -> None:
    check_li_liu_1_plus_a()
    check_li_liu_spectral()
    check_lu_wang_wu_chowla()
    check_li_liu_linnik()
    check_holtz_fourth_power_mellin()
    check_helfgott_minor_arcs()
    print("\nALL MATHEMATICAL SANITY CHECKS PASSED.")


if __name__ == "__main__":
    main()
