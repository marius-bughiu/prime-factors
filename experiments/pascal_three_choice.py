"""Verify three-prime selection, its fixed-order lookup cost and a 60-bit control."""
from collections import Counter
from fractions import Fraction
from itertools import permutations, product
from math import isqrt

from experiments.pascal_interval_histogram import histograms_between
from experiments.pascal_interval_stability import field_score
from experiments.pascal_reading_curve import MENU
from experiments.pascal_survivor_choice import local_label
from scripts.factor import fermat_split, prime_witness


THREE = (23, 29, 31)
ORDER = (31, 29, 23)


def tables():
    """Precompute scores and check the bounds used to skip public lookups."""
    rows = {ell: {a: field_score(ell, a) for a in range(1, ell)} for ell in MENU}
    minimum = {ell: min(row.values()) for ell, row in rows.items()}
    worst31 = max(rows[31].values())
    assert worst31 == Fraction(17, 225) < min(minimum[17], minimum[19])
    assert (minimum[17], minimum[19]) == (Fraction(11, 128), Fraction(13, 162))
    assert (minimum[23], minimum[29]) == (Fraction(17, 242), Fraction(23, 392))
    assert sum(score < minimum[29] for score in rows[31].values()) == 4
    assert sum(score > minimum[23] for score in rows[31].values()) == 4
    assert sum(score > minimum[23] for score in rows[29].values()) == 11
    return rows, minimum


def choose(parameter, rows, minimum, order):
    """Compute 2N mod ell only for a prime that could improve the best score."""
    winner = None
    best = None
    reads = 0
    for ell in order:
        if best is not None and best < minimum[ell]:
            continue
        score = rows[ell][parameter(ell)]
        reads += 1
        if best is None or score < best:
            winner, best = ell, score
    return winner, reads


def census(rows, minimum):
    """Compare every order with the full menu, allowing 17 and 19 their best scores."""
    counts = {order: Counter() for order in permutations(THREE)}
    winners = Counter()
    for values in product(*(rows[ell] for ell in THREE)):
        parameters = dict(zip(THREE, values))
        # If both omitted primes lose at their minima, they lose on all 16 × 18
        # extensions. This covers 5,322,240 parameter vectors in 18,480 steps.
        scores = {ell: rows[ell][parameters[ell]] for ell in THREE}
        scores.update({17: minimum[17], 19: minimum[19]})
        full = min(MENU, key=scores.get)
        assert full in THREE
        winners[full] += 1
        for order, histogram in counts.items():
            winner, lookups = choose(parameters.__getitem__, rows, minimum, order)
            assert winner == full
            histogram[lookups] += 1

    assert winners == {23: 92, 29: 6700, 31: 11688}
    totals = {order: sum(k*n for k, n in hist.items()) for order, hist in counts.items()}
    assert totals == {
        (23, 29, 31): 55_440, (23, 31, 29): 52_976,
        (29, 23, 31): 44_220, (29, 31, 23): 37_928,
        (31, 23, 29): 36_960, (31, 29, 23): 35_464,
    }
    assert totals[ORDER] < min(t for order, t in totals.items() if order != ORDER)
    assert counts[ORDER] == {1: 2464, 2: 15048, 3: 968}
    for order, hist in counts.items():
        print(f"{order}: {[hist[k] for k in (1, 2, 3)]} vectors at 1/2/3 lookups; "
              f"{totals[order]} lookups in total")
    mean = Fraction(totals[ORDER], sum(winners.values()))
    assert mean == Fraction(403, 210)
    print("minimum mean:", mean, "winners:", dict(sorted(winners.items())))


def control(rows, minimum):
    """Check the public decision, then identify the occupied bins retrospectively."""
    n = 860_259_761_767_004_057
    winner, reads = choose(lambda ell: 2*n % ell, rows, minimum, ORDER)
    lo, hi = isqrt(n), min(isqrt(2*n-1), (1 << 30)-1)
    buckets = histograms_between(n, lo, hi)
    field_order = sorted(MENU, key=lambda ell: rows[ell][2*n % ell])
    interval_order = sorted(MENU, key=lambda ell: sum(v*v for v in buckets[ell]))
    assert (winner, reads) == (23, 3)
    assert field_order == interval_order == [23, 31, 29, 17, 19]
    assert [rows[ell][2*n % ell] for ell in THREE] == [Fraction(9, 121), Fraction(4, 49), Fraction(17, 225)]
    assert (lo, hi) == (927_501_893, 1_073_741_823)
    assert all(sum(bucket) == 58_269_378 for bucket in buckets.values())
    # Cross-check against a direct scan of this interval with multiples of the
    # six excluded primes removed. These are the squared label counts summed by prime.
    assert [sum(v*v for v in buckets[ell]) for ell in MENU] == [
        318_311_201_268_530, 335_340_369_663_794, 252_544_507_939_262,
        277_169_014_455_116, 256_535_316_948_402,
    ]
    # Factor only after recording the public choice. This also supplies a
    # retrospective reading via the factor identity in FactorSumPascalCoefficient.
    p, steps = fermat_split(n, 2000)
    assert p is not None and n % p == 0
    q = n//p
    assert (p, q, steps) == (927_000_001, 928_004_057, 136)
    assert prime_witness(p) is not None and prime_witness(q) is not None
    c = (q*q-3*q+2)//2-p
    assert c == 430_595_762_585_223_539
    assert all(local_label(n, q, ell) == 2*c % ell for ell in MENU)
    observed = [buckets[ell][2*c % ell] for ell in MENU]
    assert observed == [3641836, 3237188, 2648609, 6243150, 1942312]
    print(f"N={n}, public choice={winner} in {reads} lookups, exact interval ranks={interval_order}")
    print(f"Fermat control {p} × {q}, {steps} tests; actual bin counts in menu order: {observed}")


if __name__ == "__main__":
    scores, bounds = tables()
    census(scores, bounds)
    control(scores, bounds)
