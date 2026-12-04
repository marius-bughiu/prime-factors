"""Compare exact Pascal candidate counts with and without a known common prime width."""
from collections import Counter
from dataclasses import dataclass
import json
from math import comb, gcd, isqrt
from pathlib import Path

from experiments.pascal_interval_histogram import choice, histograms, histograms_between
from experiments.pascal_reading_curve import MENU, primes_through
from experiments.pascal_survivor_choice import MODULUS, local_label


@dataclass
class Totals:
    cases: int = 0
    changed: int = 0
    ratio_start: int = 0
    capped_start: int = 0
    ratio_survivors: int = 0
    capped_survivors: int = 0
    ratio_singletons: int = 0
    capped_singletons: int = 0


def census():
    totals = Totals()
    primes = primes_through(251)
    for p in primes:
        if p <= 31:
            continue
        width = p.bit_length()
        for q in primes:
            n = p*q
            if not p < q < 2**width or n.bit_length() != 2*width:
                continue
            lo, hi = isqrt(n), 2**width-1
            ratio = histograms(n)
            capped = histograms_between(n, lo, hi)
            candidates = [x for x in range(lo+1, hi+1) if gcd(x, 2*MODULUS) == 1]
            assert q in candidates
            for ell in MENU:
                direct = Counter(local_label(n, x, ell) for x in candidates)
                assert capped[ell] == [direct[label] for label in range(ell)]
            before, after = choice(ratio), choice(capped)
            c = comb(n-1, 2*lo) % n
            count_before = ratio[before][2*c % before]
            count_after = capped[after][2*c % after]
            totals.cases += 1
            totals.changed += before != after
            totals.ratio_start += sum(ratio[before])
            totals.capped_start += len(candidates)
            totals.ratio_survivors += count_before
            totals.capped_survivors += count_after
            totals.ratio_singletons += count_before == 1
            totals.capped_singletons += count_after == 1
            if n == 43139:
                survivors = [x for x in candidates if local_label(n, x, after) == 2*c % after]
                assert (c, before, after, count_before, survivors) == (28501, 31, 29, 3, [241])
    assert totals == Totals(204, 57, 5702, 3367, 412, 290, 88, 141)
    return totals


def full_width():
    path = Path(__file__).resolve().parents[1]/"benchmarks"/"sparse-product-positions.json"
    cases = json.loads(path.read_text())
    n = int(next(case["n"] for case in cases if case["id"] == "sparse-product-positions-2048"))
    assert n.bit_length() == 2048
    ratio = histograms(n)
    capped = histograms_between(n, isqrt(n), 2**1024-1)
    before, after = choice(ratio), choice(capped)
    original, remaining = sum(ratio[before]), sum(capped[after])
    assert before == after == 31
    assert 804737*original < 10**6*remaining < 804738*original
    assert all(sum(counts) == remaining for counts in capped.values())
    return original, remaining


if __name__ == "__main__":
    print(census())
    original, remaining = full_width()
    print(f"The common-width cap retains {remaining/original:.6%} of the full-width interval candidates.")
