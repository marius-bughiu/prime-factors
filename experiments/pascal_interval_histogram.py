"""Count public Pascal-label buckets by two endpoints and a five-prime CRT table."""
from functools import lru_cache
from hashlib import sha256
from itertools import combinations
import json
from math import comb, isqrt, prod
from pathlib import Path

from experiments.pascal_reading_curve import MENU, primes_through
from experiments.pascal_survivor_choice import INTERVAL, prepare


def signed_products(primes):
    for k in range(len(primes)+1):
        for subset in combinations(primes, k):
            yield (-1)**k, prod(subset)


@lru_cache(maxsize=1)
def table():
    """Constants shared by all inputs, including the inverses for their local labels."""
    rows = {}
    strides = set()
    for ell in MENU:
        # y = 0 mod d and y = r mod 2ℓ have representative d*(r/d mod 2ℓ).
        others = tuple(p for p in MENU if p != ell)
        divisors = [(sign, d, pow(d, -1, 2*ell)) for sign, d in signed_products(others)]
        for x in range(1, ell):
            r = x if x % 2 else x+ell
            terms = []
            for sign, d, inv in divisors:
                m = 2*ell*d
                y = d*(r*inv % (2*ell))
                terms.append((sign, m, y))
                strides.add(m)
            rows[ell, x] = (pow(x, -1, ell), terms)
    return rows, sorted(strides)


def histograms(n):
    """All five complete label histograms from N alone, on sqrt(N) < z < sqrt(2N)."""
    if n < 1:
        raise ValueError("the interval requires a positive integer")
    return histograms_between(n, isqrt(n), isqrt(2*n-1))


def histograms_between(n, lo, hi):
    """Count each reading among eligible integers lo < z <= hi."""
    if not 0 <= lo <= hi:
        raise ValueError("expected ordered nonnegative endpoints")
    rows, strides = table()
    periods = {}
    for m in strides:
        qlo, rlo = divmod(lo, m)
        qhi, rhi = divmod(hi, m)
        periods[m] = qhi-qlo, rlo, rhi

    buckets = {ell: [0]*ell for ell in MENU}
    params = {ell: 2*n % ell for ell in MENU}
    for (ell, x), (inverse, terms) in rows.items():
        count = 0
        for sign, m, y in terms:
            periods_crossed, rlo, rhi = periods[m]
            count += sign*(periods_crossed-(rhi < y)+(rlo < y))
        assert count >= 0
        label = (x*x-3*x+2-params[ell]*inverse) % ell
        buckets[ell][label] += count
    return buckets


def choice(buckets):
    return min(MENU, key=lambda ell: (sum(value*value for value in buckets[ell]), -ell))


def bounded():
    """Compare every bucket with an independent direct scan, even at unobserved labels."""
    cells = products = candidates = observed = unique = 0
    primes = primes_through(503)
    for p in primes:
        if not 31 < p <= 251:
            continue
        for q in primes:
            if not p < q < 2*p:
                continue
            n = p*q
            eligible, direct, policies = prepare(n)
            buckets = histograms(n)
            for ell in MENU:
                assert buckets[ell] == [direct[ell][label] for label in range(ell)]
                cells += ell
            best = choice(buckets)
            assert best == policies[INTERVAL]
            c = comb(n-1, 2*isqrt(n)) % n
            surviving = buckets[best][2*c % best]
            if n == 13439:
                assert c == 11086 and best == 29 and len(eligible) == 18
                assert [sum(v*v for v in buckets[ell]) for ell in MENU] == [40, 34, 32, 24, 28]
                assert [buckets[ell][2*c % ell] for ell in MENU] == [2, 3, 3, 1, 3]
            products += 1
            candidates += len(eligible)
            observed += surviving
            unique += surviving == 1
    assert (products, cells, candidates, observed, unique) == (1027, 122213, 33739, 2351, 381)
    return products, cells, candidates, observed, unique


def full_width():
    # The fixture already carries a certificate. Only its public N is passed to the histogram.
    path = Path(__file__).resolve().parents[1]/"benchmarks"/"sparse-product-positions.json"
    case = next(row for row in json.loads(path.read_text()) if row["id"] == "sparse-product-positions-2048")
    n = int(case["n"])
    assert n.bit_length() == 2048
    buckets = histograms(n)
    lo, hi = isqrt(n), isqrt(2*n-1)
    # Independent check of the total by ordinary divisibility over all six primes.
    eligible = sum(sign*(hi//d-lo//d) for sign, d in signed_products((2, *MENU)))
    assert all(sum(counts) == eligible for counts in buckets.values())
    encoded = json.dumps([buckets[ell] for ell in MENU], separators=(",", ":")).encode()
    digest = sha256(encoded).hexdigest()
    best = choice(buckets)
    assert ((hi-lo).bit_length(), eligible.bit_length(), best) == (1023, 1021, 31)
    assert digest == "46ca59dc3afc68bcc5dcdbd130424973fda4cd3056ff14d1634820120acdeb52"
    return hi-lo, eligible, best, digest


def main():
    rows, strides = table()
    terms = sum(len(terms) for _, terms in rows.values())
    assert (len(rows), len(strides), terms) == (114, 31, 1824)
    print(f"{len(rows)} unit classes, {terms} signed terms, {len(strides)} distinct strides, "
          f"{2*len(strides)} endpoint divmods per input")
    products, cells, candidates, observed, unique = bounded()
    print(f"{products} products, {cells} exact bucket comparisons; "
          f"{candidates} starting candidates, {observed} survivors, {unique} singleton intervals")
    span, eligible, best, digest = full_width()
    print(f"2,048-bit control: {span.bit_length()}-bit interval length, "
          f"{eligible.bit_length()}-bit eligible count; choose {best}; SHA-256 {digest}")


if __name__ == "__main__":
    main()
