"""Compare five public Pascal ambiguity scores with exact interval histograms."""
from fractions import Fraction
from itertools import combinations
from math import isqrt

from experiments.pascal_interval_histogram import histograms_between
from experiments.pascal_reading_curve import MENU, primes_through
from experiments.pascal_survivor_choice import priority, SURVIVORS
from scripts.factor import fermat_split, prime_witness


THRESHOLD = 16_934_400


def field_score(ell, a):
    return -priority(SURVIVORS, ell, a)[0]


def gaps():
    """All pairs of parameters for distinct menu primes, including singular parameters."""
    minima = {}
    tested = 0
    for left, right in combinations(MENU, 2):
        pairs = [(abs(field_score(left, a)-field_score(right, b)), a, b)
                 for a in range(1, left) for b in range(1, right)]
        tested += len(pairs)
        minimum = min(pairs)
        assert minimum[0] > 0
        minima[left, right] = minimum
    assert tested == 5124
    assert [row[0] for row in minima.values()] == [
        Fraction(1, 10368), Fraction(13, 15488), Fraction(27, 6272), Fraction(299, 28800),
        Fraction(4, 9801), Fraction(11, 7938), Fraction(19, 4050),
        Fraction(19, 47432), Fraction(19, 18150), Fraction(1, 88200)]
    assert minima[29, 31] == (Fraction(1, 88200), 1, 3)
    assert (field_score(29, 1), field_score(31, 3)) == (Fraction(27, 392), Fraction(31, 450))
    return minima


def comparison(n, lo, hi):
    buckets = histograms_between(n, lo, hi)
    total = sum(buckets[MENU[0]])
    assert total > 0 and all(sum(row) == total for row in buckets.values())
    local = {ell: field_score(ell, 2*n % ell) for ell in MENU}
    masses = {ell: sum(v*v for v in buckets[ell]) for ell in MENU}
    field_order = sorted(MENU, key=lambda ell: (local[ell], -ell))
    interval_order = sorted(MENU, key=lambda ell: (masses[ell], -ell))
    for ell in MENU:
        assert abs(Fraction(masses[ell], total*total)-local[ell]) <= Fraction(96, total)
    return total, local, masses, field_order, interval_order


def short_intervals():
    primes = primes_through(503)
    first = None
    tested = mismatched = strictly_worse = tied_minima = orders_agree = 0
    for p in primes:
        if not 31 < p <= 251:
            continue
        for q in primes:
            if not p < q < 2*p:
                continue
            n = p*q
            t, _, masses, field, interval = comparison(n, isqrt(n), isqrt(2*n-1))
            if field[0] != interval[0]:
                mismatched += 1
                strictly_worse += masses[field[0]] > masses[interval[0]]
                if first is None:
                    first = n, t, field[0], interval[0], list(masses.values())
            tied_minima += sum(m == min(masses.values()) for m in masses.values()) > 1
            orders_agree += field == interval
            tested += 1
    assert (tested, mismatched, strictly_worse, tied_minima, orders_agree) == (1027, 298, 269, 111, 424)
    assert first == (1591, 7, 31, 29, [9, 11, 9, 7, 9])
    print(f"{tested} short intervals: {mismatched} different winners ({strictly_worse} strictly worse "
          f"under the field choice), {tied_minima} tied interval minima, {orders_agree} identical rankings")
    print("first different winner (product, candidate count, field winner, interval winner, masses):", first)


def wide_interval(n, width, expected_t, expected_order, expected_tests):
    """Choose and score before performing the separate bounded factorization check."""
    lo, hi = isqrt(n), min(isqrt(2*n-1), (1 << width)-1)
    t, local, masses, field, interval = comparison(n, lo, hi)
    assert t == expected_t and t > THRESHOLD
    assert field == interval == expected_order and len(set(masses.values())) == len(MENU)
    p, tests = fermat_split(n, 1000)
    assert tests == expected_tests and p and n % p == 0
    q = n//p
    assert p.bit_length() == q.bit_length() == width and lo < q <= hi
    assert prime_witness(p) is not None and prime_witness(q) is not None
    print(f"N={n}={p}*{q}, {tests} Fermat midpoints; interval ({lo}, {hi}], T={t}, ranking={field}")
    print("prime | parameter | field score | interval score (squared-bin mass / T²)")
    for ell in MENU:
        print(f"{ell} | {2*n%ell} | {local[ell]} | {masses[ell]}/{t*t}")


def main():
    print("minimum absolute score gap and attaining parameters for each pair of primes:")
    for pair, (gap, a, b) in gaps().items():
        print(f"{pair}: {gap} at ({a}, {b})")
    short_intervals()
    wide_interval(998_244_359_987_710_471, 30, 29_732_392, [31, 29, 23, 19, 17], 386)
    wide_interval(1_000_000_016_000_000_063, 30, 29_382_466, [29, 31, 23, 17, 19], 1)


if __name__ == "__main__":
    main()
