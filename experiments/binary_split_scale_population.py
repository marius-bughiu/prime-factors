"""Check the exact-square and raw-gcd classifications on full small populations.

Run with python3 -m experiments.binary_split_scale_population.
"""

from itertools import combinations
from math import gcd, isqrt

from scripts.factor import primes_through


def readout(n):
    base = (n + 1) & -(n + 1)
    quotient = (n + 1) // base
    digit = -quotient % base
    coefficient = (quotient + digit) // base
    delta = digit**2 + 4*coefficient
    root = isqrt(delta)
    high = (root + digit)//2*base + 1
    low = max(0, (root - digit)//2*base - 1)
    return base, root**2 == delta, high, low


def shape(p, q):
    """Test the factor-side description without reading the product coefficients."""
    common = gcd(p + 1, q - 1)
    base = 2
    while common % base == 0:
        diff = (q - 1)//base - (p + 1)//base
        if 0 < diff < base and diff % 2:
            return True
        base *= 2
    return False


def census(bits):
    primes = [p for p in primes_through((1 << bits) - 1) if p.bit_length() == bits]
    eligible = squares = hits = extra = base_two_squares = 0
    for p, q in combinations(primes, 2):
        n = p*q
        if n.bit_length() != 2*bits:
            continue
        base, square, high, low = readout(n)
        proper = any(1 < gcd(n, candidate) < n for candidate in (high, low))
        assert square == shape(p, q)
        assert not square or (high, low) == (q, p)
        assert proper == (square or q == p + 8)
        eligible += 1
        squares += square
        hits += proper
        extra += proper and not square
        base_two_squares += square and base == 2
    return eligible, squares, hits, extra, base_two_squares


def population_capacity():
    x = 1 << 1023
    total = x  # all possible first primes of gap-eight pairs
    for k in range(1024):
        width = 3 << max(0, 1021-k) if k <= 510 else 1 << (1023-k)
        height = 1 << min(max(0, k-1), 1023-k)
        total += width * height
    assert 21_000_000 * (total << 991) <= 1 << 2046
    return total


def main():
    for p, q, outcome in (
        (719, 769, (16, True, 769, 719)),
        (743, 751, (2, False, 747, 743)),
    ):
        n = p*q
        assert readout(n) == outcome
        assert (p+q)//2 - isqrt(n-1) == 1
        assert 1 < gcd(outcome[3], n) < n
    expected = {
        6: (14, 2, 3, 1, 0), 8: (148, 13, 15, 2, 3),
        10: (1718, 47, 54, 7, 12), 12: (19546, 142, 166, 24, 23),
        14: (228713, 730, 800, 70, 79),
    }
    print('factor bits | eligible | squares | proper gcd | extra gap-eight | scale-two squares')
    for bits, counts in expected.items():
        assert census(bits) == counts
        print(bits, *counts, sep=' | ')
    capacity = population_capacity()
    print('Full-width capacity divided by 2^1023:', round(capacity / (1 << 1023), 4))


if __name__ == '__main__':
    main()
