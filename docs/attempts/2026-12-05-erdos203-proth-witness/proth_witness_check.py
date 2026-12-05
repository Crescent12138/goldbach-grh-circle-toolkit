"""Check the Proth witness for one failed Erdős #203 multiplier."""

from math import gcd

MULTIPLIER = 1160302858119980220575052495161930634754913
EXPONENT = 144
EXPECTED_PRIME = 232880565528544569835973214892326684278104136079376371632061030312200844756251440054273


def main() -> None:
    odd_part = 3**2 * MULTIPLIER
    power_of_two = 1 << EXPONENT
    candidate = odd_part * power_of_two + 1
    if gcd(MULTIPLIER, 6) != 1:
        raise ValueError("The multiplier must be coprime to 6")
    if candidate != EXPECTED_PRIME:
        raise ValueError("The computed candidate differs from the printed integer")
    if not (0 < odd_part < power_of_two and odd_part % 2 == 1):
        raise ValueError("The candidate lacks the required Proth form")
    if pow(5, (candidate - 1) // 2, candidate) != candidate - 1:
        raise ValueError("Base 5 does not give residue -1")
    print("PASS: the term at (144, 2) is prime by Proth's theorem.")


if __name__ == "__main__":
    main()
