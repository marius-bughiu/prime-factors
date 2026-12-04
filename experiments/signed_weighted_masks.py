"""Bounded comparisons of weighted digits and masks on public multiples."""
from collections import Counter
from itertools import combinations
from math import gcd

from experiments.signed_mask_scope import compare
from experiments.signed_trinomial_factors import signed_digits
from scripts.factor import primes_through


def read(n, weights):
    return sum((weights[e % len(weights)] * s) << e for e, s in signed_digits(n))


def run_count(length):
    previous, current = 1, 3
    for _ in range(length):
        previous, current = current, current + 2 * previous
    return previous


def check_run_extrema():
    masks_tested = 0
    for width in range(15):
        masks = 1 << width
        # Initially count sign assignments for each exact support.
        counts = [0 if m & (m >> 1) else 2**bin(m).count("1") for m in range(masks)]
        # Sum over all submasks to count words fitting each allowed-position set.
        for bit in range(width):
            for m in range(masks):
                if m & (1 << bit):
                    counts[m] += counts[m ^ (1 << bit)]
        maximum = [0] * (width + 1)
        for mask, count in enumerate(counts):
            size = bin(mask).count("1")
            maximum[size] = max(maximum[size], count)
        for size, actual in enumerate(maximum):
            singles = min(size, width - size)
            assert actual == 3**singles * run_count(size - singles)
        masks_tested += masks
    assert masks_tested == 32767
    assert (3**341 * run_count(342)).bit_length() == 883
    return masks_tested


def census():
    counts = Counter()
    primes = primes_through(1023)
    for width in range(4, 11):
        cohort = [p for p in primes if p.bit_length() == width]
        for p, q in combinations(cohort, 2):
            n = p * q
            if n.bit_length() != 2 * width:
                continue
            counts["products"] += 1
            g = gcd(n, read(n, (-1, 0, 1)))
            groups = [read(n, tuple(int(r == j) for r in range(3))) for j in range(3)]
            if 1 < g < n:
                counts["weighted"] += 1
                if all(gcd(n, group) in (1, n) for group in groups):
                    counts["weighted_only_vs_groups"] += 1
            for k in range(1, 16, 2):
                value = read(k * n, (1, 0, 0))
                if 1 < gcd(n, value) < n:
                    counts["multiplier_menu"] += 1
                    counts["unscaled"] += int(k == 1)
                    break
    return counts


if __name__ == "__main__":
    assert compare(43039) is None and compare(10807) is None
    weighted = read(43039, (-1, 0, 1))
    scaled = read(15 * 10807, (1, 0, 0))
    assert (weighted, gcd(43039, weighted)) == (-30687, 193)
    assert (scaled, gcd(10807, scaled)) == (32825, 101)
    counts = census()
    assert counts == dict(products=2472, weighted=16, weighted_only_vs_groups=12,
                          multiplier_menu=76, unscaled=13)
    print("Signed run extremizers checked on", check_run_extrema(), "lower-position masks.")
    print("Eligible finite census:", dict(counts))
    print("43039 = 193 × 223 by a ternary mask; 10807 = 101 × 107 by a mask of 15N.")
