"""Charge companion sieves on complete small, equal-prime-width cohorts.

Run with python3 -m experiments.signed_band_companion [--timings]. Every
partition uses two nonempty, unordered groups. The least free digit is assigned
to the first group to avoid testing the same discriminant twice. The direct
oracle checks both orientations. The empty remainder is included but unsieved.
"""
import argparse
from collections import Counter
from itertools import combinations
from math import gcd, isqrt, prod
from statistics import median
from time import process_time

from experiments.signed_band_quadratic import partitions, square_readouts
from experiments.signed_trinomial_factors import signed_digits
from scripts.factor import primes_through


SMALL_PRIMES = (3, 5, 7, 11, 13)
NEXT_PRIME = 17
SMALL_PRODUCT = prod(SMALL_PRIMES)
POLICIES = ("baseline", "prime", "capped", "hybrid", "hybrid31")
WIDTHS = (5, 6, 7, 8)


def trial_prime(m, start, work):
    """Odd m with smaller prime divisors already ruled out."""
    work["primality_calls"] += 1
    work["primality_isqrts"] += 1
    for d in range(start, isqrt(m) + 1, 2):
        work["primality_remainders"] += 1
        if m % d == 0:
            return False
    return True


def bounds(n):
    """Public companion-divisor intervals from distinct equal-width primes."""
    width = (n.bit_length() + 1) // 2
    low_p = max(1 << (width - 1), isqrt((n - 1) // 2) + 1)
    high_p = isqrt(n)
    low_q = high_p + 1
    high_q = (1 << width) - 1
    return low_p // 8 + 1, 4 * high_p - 1, low_q // 8 + 1, 4 * high_q - 1


def divisor_interval(m, limits, work):
    """A divisor b must fit the p range, with a=m/b fitting the q range."""
    low_b, high_b, low_a, high_a = limits
    work["interval_divisions"] += 2
    return max(low_b, (m + high_a - 1) // high_a), min(high_b, m // low_a)


def strip_small(m, work):
    """Return all divisors of the smooth part and the untouched cofactor."""
    work["sieve_gcds"] += 1
    common = gcd(m, SMALL_PRODUCT)
    divisors = [1]
    z = m
    if common > 1:
        for p in SMALL_PRIMES:
            work["strip_remainders"] += 1
            if common % p:
                continue
            base = divisors[:]
            power = 1
            while True:
                z //= p
                power *= p
                work["strip_divisions"] += 1
                work["smooth_divisor_products"] += len(base)
                divisors.extend(d * power for d in base)
                work["strip_remainders"] += 1
                if z % p:
                    break
    return divisors, z


def rejection(m, limits, policy, work):
    if policy == "prime":
        return "prime" if trial_prime(m, 3, work) else None

    low, high = divisor_interval(m, limits, work)
    if low > high:
        return "empty_interval"
    divisors, z = strip_small(m, work)
    # Any proper, nonunit divisor of z is between 17 and floor(z/17).
    # If this interval is empty and z>1, z itself is certified prime.
    if len(divisors) == 1 and z < NEXT_PRIME**2:
        return "prime"
    work["interval_divisions"] += 1
    upper_middle = z // NEXT_PRIME
    maybe_middle = False
    for d in divisors:
        work["divisor_visits"] += 1
        if low <= d <= high or low <= d * z <= high:
            return None
        if NEXT_PRIME <= upper_middle:
            if d * NEXT_PRIME <= high and low <= d * upper_middle:
                maybe_middle = True
    if not maybe_middle:
        return "excluded_interval"
    if policy in ("hybrid", "hybrid31") and trial_prime(z, NEXT_PRIME, work):
        return "prime" if len(divisors) == 1 else "prime_cofactor"
    return None


def search(n, policy, verify=None):
    """Uses n alone and the promise of two distinct equal-width primes ≥5."""
    work = Counter()
    word = [s << e for e, s in signed_digits(n)]
    sums = [0]
    for digit in word:
        sums.extend(s + digit for s in sums[:])
    work["subset_additions"] = len(sums) - 1
    full = len(sums) - 1
    limits = None
    if policy in ("capped", "hybrid", "hybrid31"):
        limits = bounds(n)
        work["interval_setup_isqrts"] = 2
        work["interval_setup_divisions"] = 4
    cache = {}
    hits = {}
    for rest_mask, r in enumerate(sums):
        free = full ^ rest_mask
        if free == 0 or free & (free - 1) == 0:
            continue
        work["remainder_groups"] += 1
        if rest_mask and policy != "baseline":
            m = abs(n - 2*r)
            if m in cache:
                work["cache_reuses"] += 1
                reason = cache[m]
            elif policy == "hybrid31" and bin(free).count("1") < 6:
                # Fewer than 31 possible partitions. A later, larger
                # complementary group can still pay for this companion.
                work["deferred_small_groups"] += 1
                reason = None
            else:
                work["distinct_companions"] += 1
                reason = rejection(m, limits, policy, work)
                cache[m] = reason
                if reason and verify is not None:
                    verify(m, reason)
            if reason:
                work["rejected_" + reason] += 1
                continue
        first = free & -free
        optional = free ^ first
        mask_t = optional
        while mask_t:
            s, t = sums[free ^ mask_t], sums[mask_t]
            work["discriminants"] += 1
            disc = r*r - 4*s*t
            if disc >= 0:
                work["integer_roots"] += 1
                w = isqrt(disc)
                if w*w == disc:
                    # Order the signed sums for a single reproducible hit key.
                    s, t = min(s, t), max(s, t)
                    work["readout_gcds"] += 2
                    pair = (gcd(n, (r+w)//2+s), gcd(n, (r-w)//2+s))
                    hits[s, t] = pair
            mask_t = (mask_t - 1) & optional
    work["square_hits"] = len(hits)
    return hits, work


def check_hits(n, factors, hits):
    """Independent enumeration and verification, excluded from search charges."""
    expected = {}
    source = dict(signed_digits(n))
    support = {0: ()}
    for i, sign in source.items():
        support.update({total+(sign << i): occupied+(i,) for total, occupied in support.items()})
    for s, t in partitions(n):
        if s >= t:
            continue
        pair = square_readouts(n, s, t)
        if pair is None:
            continue
        assert set(pair) == set(factors)
        assert square_readouts(n, t, s) == pair[::-1]
        r = n - s - t
        z = n - 2*r
        orientation = 1 if z > 0 else -1
        m = abs(z)
        ms, mt = orientation*s, orientation*t
        flipped = dict(signed_digits(m))
        assert flipped.keys() == source.keys()
        assert ms == sum(flipped[i] << i for i in support[s])
        assert mt == sum(flipped[i] << i for i in support[t])
        assert abs(2*(ms+mt)-m) == n
        assert (m-ms-mt)**2-4*ms*mt == r*r-4*s*t
        other = square_readouts(m, ms, mt)
        assert other is not None and any(1 < d < m for d in other)
        expected[s, t] = pair
    assert hits == expected


def direct_trial(n):
    """Simple product-only comparator, stopped at the first successful divisor."""
    for attempts, d in enumerate(range(3, isqrt(n) + 1, 2), 1):
        if n % d == 0:
            return (d, n//d), attempts
    raise AssertionError("cohort product is not an odd composite")


def exclusion_checker(n):
    """Exhaustively check every distinct claimed exclusion outside timed work."""
    cache = set()
    limits = bounds(n)

    def check(m, reason):
        test = (m, reason == "prime")
        if test in cache:
            return
        small = [d for d in range(1, isqrt(m) + 1) if m % d == 0]
        if reason == "prime":
            assert m > 1 and small == [1]
        else:
            low, high = divisor_interval(m, limits, Counter())
            assert not any(low <= d <= high or low <= m//d <= high for d in small)
        cache.add(test)

    return check


def census():
    totals = {policy: Counter() for policy in POLICIES}
    widths = {}
    attempts = 0
    inputs = []
    primes = primes_through((1 << max(WIDTHS)) - 1)
    for width in WIDTHS:
        bounds_primes = [p for p in primes if p.bit_length() == width]
        found = count = 0
        for p, q in combinations(bounds_primes, 2):
            n = p*q
            inputs.append(n)
            count += 1
            baseline, work = search(n, "baseline")
            totals["baseline"].update(work)
            found += bool(baseline)
            check_hits(n, (p, q), baseline)
            verify = exclusion_checker(n)
            for policy in POLICIES[1:]:
                hits, work = search(n, policy, verify)
                assert hits == baseline
                totals[policy].update(work)
            recovered, cost = direct_trial(n)
            assert recovered == (p, q)
            attempts += cost
        widths[width] = (count, found)
    return inputs, widths, totals, attempts


def simultaneous_control():
    n, m = 205, 301
    s, t = 1, 252
    r = n-s-t
    assert m == abs(n-2*r)
    assert r*r-4*s*t == 36**2
    assert search(n, "baseline")[0][s, t] == (5, 41)
    assert search(m, "baseline")[0][s, t] == (43, 7)
    return n, m, s, t, r


def timing(inputs):
    for policy in POLICIES + ("direct_trial",):
        samples = []
        for _ in range(3):
            start = process_time()
            for n in inputs:
                if policy == "direct_trial":
                    direct_trial(n)
                else:
                    search(n, policy)
            samples.append(process_time() - start)
        print(policy, "CPU seconds (median of three)", round(median(samples), 3))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--timings", action="store_true")
    args = parser.parse_args()
    print("Simultaneous control (N, M, S, T, R)", simultaneous_control())
    inputs, widths, totals, attempts = census()
    assert widths == {5: (10, 9), 6: (21, 13), 7: (78, 52), 8: (253, 118)}
    assert all(totals[policy]["square_hits"] == 406 for policy in POLICIES)
    assert [totals[policy]["integer_roots"] for policy in POLICIES] == [
        183664, 150727, 183587, 101110, 159510
    ]
    print("Prime width (all pairs, products with at least one square)", widths)
    for policy in POLICIES:
        print(policy, dict(sorted(totals[policy].items())))
    print("Direct trial division of each original input", len(inputs), "integer roots,",
          attempts, "remainders,", len(inputs), "exact cofactor divisions")
    if args.timings:
        timing(inputs)


if __name__ == "__main__":
    main()
