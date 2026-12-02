"""Exact cell distances for supplied small equal-product integer pairs."""

import argparse
from fractions import Fraction
from itertools import combinations
from math import gcd, isqrt

try:
    population_count = int.bit_count
except AttributeError:
    def population_count(mask):
        return bin(mask).count("1")


def row_distance(first, second):
    """Use all 2N half-open cells; each supplied slope divides N."""
    a, b = first
    c, d = second
    n = a * b
    if n != c * d or min(a, b, c, d) < 1:
        raise ValueError("two positive pairs must have the same product")
    if (a + b + c + d) % 2:
        return Fraction(1, 2)
    all_cells = (1 << (2 * n)) - 1
    mask = 0
    for slope in (a, b, c, d):
        width = n // slope
        mask ^= (all_cells // ((1 << width) + 1)) << width
    return Fraction(population_count(mask), 2 * n)


def census(limit):
    comparisons = 0
    minimum = Fraction(1)
    minimizing = []
    runner_up = Fraction(1)
    for n in range(2, limit + 1):
        pairs = [(a, n // a) for a in range(1, isqrt(n) + 1) if n % a == 0]
        for first, second in combinations(pairs, 2):
            if gcd(gcd(*first), gcd(*second)) != 1:
                continue
            comparisons += 1
            distance = row_distance(first, second)
            if distance < minimum:
                runner_up, minimum, minimizing = minimum, distance, []
            if distance == minimum:
                minimizing.append((first, second))
            elif distance < runner_up:
                runner_up = distance
    return comparisons, minimum, minimizing, runner_up


def conditioned_signs(base, dilation):
    """Sums conditional on the CRT residue at a base cell boundary."""
    m = len(base)
    totals = [0] * m
    for q, sign in enumerate(base):
        for j in range(q * dilation, (q + 1) * dilation):
            totals[j % m] += sign
    return totals


def finite_base_family(h, k):
    """Compute the exact minimum over every coprime dilation pair for this base."""
    if not (0 < h < k and gcd(h, k) == 1):
        raise ValueError("expected distinct ordered coprime base slopes")
    m = 2 * h * k
    base = [(-1) ** (q // k + q // h) for q in range(m)]
    total = sum(base)
    remainders = [conditioned_signs(base, r) for r in range(m)]
    # The pair (1,M+1) guarantees termination even without a better control.
    arcs = h + k - 2
    cutoff = 4 * arcs
    tables = []
    tested = 0
    mu_squared = Fraction(total, m) ** 2
    minimum = (1 - mu_squared) * Fraction(m, 2 * (m + 1))
    attaining = []
    while True:
        for v in range(len(tables), cutoff):
            totals = [total * (v // m) + entry for entry in remainders[v % m]]
            tables.append(totals)
            for u in range(1, v):
                if gcd(u, v) != 1:
                    continue
                tested += 1
                correlation_sum = sum(a * b for a, b in zip(tables[u], totals))
                distance = Fraction(m * u * v - correlation_sum, 2 * m * u * v)
                if distance < minimum:
                    minimum, attaining = distance, []
                if distance == minimum:
                    attaining.append((u, v))
        # Each negative arc changes a shifted grid count by at most one.
        # The centered covariance is bounded by (1−mu²) * arcs / v.
        excess = 1 - 2 * minimum - mu_squared
        if excess <= 0:
            raise AssertionError("the control (1,M+1) must have positive excess")
        threshold = (1 - mu_squared) * min(arcs, Fraction(m, 2)) / excess
        # A strict cutoff also proves that the displayed list contains *all* ties.
        needed = threshold.numerator // threshold.denominator + 1
        if needed <= cutoff:
            return cutoff, tested, minimum, attaining
        cutoff = needed


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--product-cap", type=int, default=1800)
    parser.add_argument("--base-cap", type=int, default=6)
    args = parser.parse_args()
    print("Primitive product census", census(args.product_cap))
    for k in range(2, args.base_cap + 1):
        for h in range(1, k):
            if gcd(h, k) == 1:
                print("Base", (h, k), finite_base_family(h, k))
