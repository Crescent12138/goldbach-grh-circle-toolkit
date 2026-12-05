"""Verify the finite rational bounds used for the binary Markov gate."""

from fractions import Fraction
from math import factorial


def arctan_bounds(x: Fraction, terms: int) -> tuple[Fraction, Fraction]:
    partial = sum((-1) ** k * x ** (2 * k + 1) / (2 * k + 1) for k in range(terms))
    following = partial + (-1) ** terms * x ** (2 * terms + 1) / (2 * terms + 1)
    return min(partial, following), max(partial, following)


def main() -> None:
    # Machin's identity and consecutive alternating partial sums enclose pi.
    fifth_lo, fifth_hi = arctan_bounds(Fraction(1, 5), 8)
    other_lo, other_hi = arctan_bounds(Fraction(1, 239), 3)
    pi_lo = 16 * fifth_lo - 4 * other_hi
    pi_hi = 16 * fifth_hi - 4 * other_lo
    pi_approx = Fraction(3141593, 10**6)
    pi_error = Fraction(1, 10**6)
    assert pi_approx - pi_error < pi_lo <= pi_hi < pi_approx

    digits = 12
    grid = 2**digits
    switch = Fraction(3, 16)
    mass_total = Fraction(0)
    expectation = Fraction(0)
    for word in range(grid):
        transitions = ((word ^ (word >> 1)) & (grid // 2 - 1)).bit_count()
        mass = switch**transitions * (1 - switch) ** (digits - 1 - transitions) / 2
        angle = 2 * pi_approx * min(word, grid - word) / grid
        cosine = sum((-1) ** k * angle ** (2 * k) / factorial(2 * k) for k in range(8))
        mass_total += mass
        expectation += mass * cosine

    assert mass_total == 1
    error = pi_approx**16 / factorial(16) + pi_error + 2 * pi_approx / grid
    assert Fraction(501, 1000) < expectation - error
    assert expectation + error < Fraction(51, 100)
    assert 16**16 > 2**11 * 3**3 * 13**13
    print("Verified: 0.501 < mean cosine < 0.51 and entropy > 11/16 bits.")


if __name__ == "__main__":
    main()
