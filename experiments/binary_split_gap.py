"""Exact small prime-pair census for the positive- and negative-unit split codes.

Run python3 -m experiments.binary_split_gap. The census uses known test
primes to measure the true split costs. For six- and seven-bit primes it
also tries every nonnegative residual with positive other group.
"""
from collections import Counter
from itertools import combinations
from math import isqrt

from experiments.binary_split_square import fermat, interval, split_cost
from scripts.factor import primes_through


def orientation_control(n, p, q):
    roots = set()
    for r in range(n + 1):
        discriminant = (r - 2) ** 2 + 4 * n
        w = isqrt(discriminant)
        if w * w == discriminant:
            roots.add(r)
    expected = {q - p + 2}
    if q == p + 2:
        expected.add(0)
    assert roots == expected


def census(width):
    counts = Counter()
    primes = [p for p in primes_through(2**width - 1) if p >= 2**(width - 1)]
    for p, q in combinations(primes, 2):
        n = p * q
        if n.bit_length() != 2 * width:
            continue
        positive = split_cost(n - 1, p + q - 2)
        negative = split_cost(n + 1, q - p + 2)
        canonical = negative == 0
        actual = canonical or q == p + 2
        counts[positive == 0, actual] += 1
        counts['twins'] += q == p + 2
        counts['extra_twin_gap_hits'] += actual and not canonical
        if width <= 7:
            orientation_control(n, p, q)
    return counts


def fixture(p, q):
    """Count bounded residuals and square tests for this fixed small comparison."""
    n = p * q
    assert n.bit_length() == 20
    # q<2p gives q-p<sqrt(n/2). For odd p,q, q-p+2 ≡ n+1 mod 4.
    last = isqrt((n - 1) // 2) + 2
    lane = range((n + 1) % 4, last + 1, 4)
    viable = [r for r in lane if split_cost(n + 1, r) == 0]
    actual = q - p + 2
    hit = actual in viable
    return (n, split_cost(n - 1, p + q - 2), split_cost(n + 1, actual),
            len(lane), len(viable), viable.index(actual) + 1 if hit else None,
            (p + q) // 2 - isqrt(n - 1), fermat(n, *interval(n))[1])


def main():
    categories = [(False, False), (True, False), (False, True), (True, True)]
    expected = {6: (8, 0, 4, 2), 7: (9, 2, 28, 3), 8: (79, 5, 60, 4),
                9: (326, 21, 177, 19), 10: (1231, 55, 391, 41)}
    print('prime bits | neither | sum only | gap only | both | twin gap additions')
    for width in range(6, 11):
        counts = census(width)
        row = tuple(counts[k] for k in categories)
        assert row == expected[width]
        print(width, *row, counts['extra_twin_gap_hits'], sep=' | ')
    print('N | sum cost | gap cost | public gap residuals | zero-cost residuals | '
          'gap square tests to hit | ordinary Fermat tests | Fermat with parity')
    for p, q, expected in [(557, 977, (544189, 5, 0, 131, 64, 58, 30, 15)),
                           (617, 929, (573193, 0, 5, 134, 6, None, 16, 8))]:
        record = fixture(p, q)
        assert record == expected
        print(*record, sep=' | ')


if __name__ == '__main__':
    main()
