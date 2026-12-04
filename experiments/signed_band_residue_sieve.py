"""Finite controls for square-discriminant pruning on signed digit assignments.

The bounded examples compare exact square counts and operations. They do
not compute gcds or extract factors. Run with --timings for local CPU times.
"""
import argparse
from collections import Counter, defaultdict
from itertools import combinations
from math import isqrt, prod
from statistics import median
from time import process_time

from experiments.signed_trinomial_factors import signed_digits
from scripts.factor import primes_through


def _word(n):
    return [sign * (1 << exponent) for exponent, sign in signed_digits(n)]


def _endpoints(word):
    rows = [(0, 0)]
    for digit in word:
        rows = (rows + [(s + digit, t) for s, t in rows]
                + [(s, t + digit) for s, t in rows])
    return rows


def _disc(n, s, t):
    return (n - s - t) ** 2 - 4 * s * t


def _measure(n, rows):
    roots = 0
    nonempty = 0
    squares = Counter()
    for s, t in rows:
        if s == 0 or t == 0:
            continue
        nonempty += 1
        d = _disc(n, s, t)
        if d < 0:
            continue
        roots += 1
        if isqrt(d) ** 2 == d:
            squares[s, t] += 1
    return nonempty, roots, squares


def _baseline(n):
    return _measure(n, _endpoints(_word(n)))


def _filtered(n, primes, tail=4):
    """Reuse occupied suffix residue buckets at every compatible prefix."""
    word = _word(n)
    modulus = prod(primes)
    squares = {i * i % modulus for i in range(modulus)}
    prefixes = _endpoints(word[:-tail])
    suffixes = _endpoints(word[-tail:])
    buckets = defaultdict(list)
    for s, t in suffixes:
        buckets[s % modulus, t % modulus].append((s, t))

    # Keys occurring in real prefixes suffice. Prime-specific survival
    # rates need no independence assumption on the actual digit assignments.
    keys = {(s % modulus, t % modulus) for s, t in prefixes}
    allowed = {
        (s, t): [bucket for (u, v), bucket in buckets.items()
                 if _disc(n, s + u, t + v) % modulus in squares]
        for s, t in keys
    }
    rows = ((s + u, t + v) for s, t in prefixes
            for bucket in allowed[s % modulus, t % modulus] for u, v in bucket)
    count, tests, square_hits = _measure(n, rows)
    costs = {
        "prefixes": len(prefixes),
        "suffixes": len(suffixes),
        "bucket_tests": len(keys) * len(buckets),
        "surviving_nonempty": count,
        "integer_roots": tests,
    }
    return costs, square_hits


def _rejection3(word):
    """Signed exact formula proved in SignedBandResidueSieve.exact_phase."""
    assert word and sum(word) % 3
    h = len(word)
    phase = sum(1 if digit % 3 == 1 else -1 for digit in word) % 12
    sign = -1 if phase < 3 or phase >= 10 else 1
    return 3 ** (h - 1) + sign * 3 ** ((h - 1) // 2)


def _verify(n, totals):
    word = _word(n)
    base_nonempty, base_roots, base_hits = _baseline(n)
    assert base_nonempty == 3 ** len(word) - 2 * 2 ** len(word) + 1
    totals["products"] += 1
    totals["baseline_nonempty"] += base_nonempty
    totals["baseline_roots"] += base_roots
    totals["ordered_squares"] += sum(base_hits.values())
    for primes in ((3,), (3, 5)):
        costs, square_hits = _filtered(n, primes)
        assert square_hits == base_hits
        if primes == (3,):
            assert base_nonempty - costs["surviving_nonempty"] == _rejection3(word)
        for key, value in costs.items():
            totals[f"{prod(primes)}_{key}"] += value


def _time(f):
    elapsed = []
    for _ in range(5):
        start = process_time()
        f()
        elapsed.append(process_time() - start)
    return 1000 * median(elapsed)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--timings", action="store_true")
    args = parser.parse_args()
    cohort = [p for p in primes_through(199) if p >= 127]
    totals = Counter()
    for p, q in combinations(cohort, 2):
        _verify(p * q, totals)
    assert tuple(totals[key] for key in ("products", "baseline_roots", "3_integer_roots",
                 "15_integer_roots", "ordered_squares", "3_bucket_tests", "15_bucket_tests")) == (
        120, 137832, 85964, 49224, 304, 7002, 94275)
    print("All pairs of different primes from 127 through 199", dict(sorted(totals.items())))

    n = 3691 * 4001
    sample = Counter()
    _verify(n, sample)
    assert tuple(sample[key] for key in ("baseline_roots", "3_integer_roots", "15_integer_roots",
                 "ordered_squares")) == (145656, 95364, 57004, 2)
    print(f"N={n}, signed digits={len(_word(n))}", dict(sorted(sample.items())))
    plain, plain_hits = _filtered(n, ())
    direct_nonempty, direct_roots, direct_hits = _baseline(n)
    assert (plain["surviving_nonempty"], plain["integer_roots"], plain_hits) == (
        direct_nonempty, direct_roots, direct_hits)
    if args.timings:
        for label, fn in [
            ("direct", lambda: _baseline(n)),
            ("same join without a sieve", lambda: _filtered(n, ())),
            ("mod 3", lambda: _filtered(n, (3,))),
            ("mod 15", lambda: _filtered(n, (3, 5))),
        ]:
            print(f"{label} median CPU ms over five repetitions: {_time(fn):.2f}")


if __name__ == "__main__":
    main()
