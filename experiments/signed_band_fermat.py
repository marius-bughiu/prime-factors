"""Bounded census of complementary Fermat-square masks on signed binary words.

The routines select corrections using the public product alone. The primes
used to generate the finite census check the resulting midpoint and half-gap.
"""
from collections import Counter
from itertools import combinations
from math import isqrt

from experiments.signed_trinomial_factors import signed_digits
from scripts.factor import primes_through


def _magnitudes(n):
    word = signed_digits(n)
    positive = sum(1 << i for i, sign in word if sign > 0)
    negative = positive - n
    return word, positive, negative


def _floor_mask(occupied, cap):
    """Greatest submask below the cap, clearing the first forbidden bit."""
    difference = cap & ~occupied
    if not difference:
        return cap
    bit = 1 << (difference.bit_length() - 1)
    return (cap & -(2 * bit)) | (occupied & (bit - 1))


def _skip(positive, negative):
    occupied = positive + negative
    cap = negative - 1
    passes = roots = 0
    while cap >= 0:
        passes += 1
        before = cap
        cap = _floor_mask(occupied, cap)
        # At entry negative - before is already a square: it starts at
        # one and the last projection of each pass supplies the next one.
        a = isqrt(positive - cap - 1) + 1
        roots += 1
        cap = positive - a * a
        if cap < 0:
            return None, passes, roots
        if cap == before:
            return cap, passes, roots
        g = isqrt(negative - cap - 1) + 1
        roots += 1
        next_cap = negative - g * g
        if next_cap == cap and (cap & occupied) == cap:
            return cap, passes, roots
        cap = next_cap
    return None, passes, roots


def _all_masks(positive, negative):
    """Check all possible orientations, after the necessary positivity test."""
    occupied = positive + negative
    if not negative:
        return [], 0
    hits = []
    tests = 0
    e = _floor_mask(occupied, negative - 1)
    while True:
        a2, g2 = positive - e, negative - e
        tests += 1
        # Independently test the original square discriminant as well as
        # the stronger complementary-square prediction for prime products.
        original = 4 * a2 * g2
        if isqrt(original) ** 2 == original:
            assert isqrt(a2) ** 2 == a2 and isqrt(g2) ** 2 == g2
            hits.append(e)
        if e == 0:
            return hits, tests
        e = (e - 1) & occupied


def _cheap(word, positive, negative):
    """Public subsets of corrections: signs, one move, one cut or a tiny square."""
    sign = {0} if negative else set()
    one_move = {1 << i for i, _ in word if 1 << i < negative} | sign
    prefix = set()
    tiny = set()
    lower = 0
    support = dict(word)
    for i, digit in word:
        weight = 1 << i
        lower += digit * weight
        if lower < 0:
            # The lower prefix is assigned wholly to the negative square.
            prefix.add(negative + lower)
        if i % 2:
            continue
        base = positive if digit > 0 else negative
        tiny.add(base - weight)
        if support.get(i + 3) == digit:
            # The only square of two separated powers is 9 * 4^k.
            tiny.add(base - 9 * weight)
    occupied = positive + negative

    def valid(pool):
        return {e for e in pool if 0 <= e < negative and (occupied & e) == e}

    return {
        "sign_only": sign,
        "at_most_one_move": one_move,
        "prefix_cut": valid(prefix),
        "tiny_square": valid(tiny),
    }


def _check_predecessor():
    for mask in range(256):
        submasks = [i for i in range(256) if (i & mask) == i]
        for cap in range(256):
            pos = _floor_mask(mask, cap)
            assert pos == max(i for i in submasks if i <= cap)


def census():
    totals = Counter()
    flips = Counter()
    primes = primes_through(4095)
    farthest = None
    for width in range(3, 13):
        cohort = [p for p in primes if p >= 5 and p.bit_length() == width]
        for p, q in combinations(cohort, 2):
            n = p * q
            if n.bit_length() != 2 * width:
                continue
            word, positive, negative = _magnitudes(n)
            e_values, exhaust = _all_masks(positive, negative)
            result, passes, roots = _skip(positive, negative)
            cheap = _cheap(word, positive, negative)
            totals["products"] += 1
            totals["exhaustive_discriminants"] += exhaust
            totals["predecessor_passes"] += passes
            totals["predecessor_roots"] += roots
            expected = (p + q) // 2, (q - p) // 2
            fermat = expected[0] - isqrt(n)
            totals["ordinary_fermat_midpoints"] += fermat
            witness = positive - expected[0] ** 2
            possible = 0 <= witness < negative and (witness & (positive + negative)) == witness
            assert e_values == ([witness] if possible else [])
            assert result == (witness if possible else None)
            for name, pool in cheap.items():
                totals[name + "_candidates"] += len(pool)
            if result is None:
                continue
            assert (isqrt(positive - result), isqrt(negative - result)) == expected
            totals["witnesses"] += 1
            totals["witness_fermat_midpoints"] += fermat
            totals["witness_predecessor_roots"] += roots
            totals["witness_exhaustive_discriminants"] += exhaust
            totals["first_fermat"] += fermat == 1
            for name, pool in cheap.items():
                totals[name + "_hits"] += result in pool
            totals["any_cheap_hits"] += any(result in pool for pool in cheap.values())
            moves = bin(result).count("1")
            flips[moves] += 1
            assert (result in cheap["at_most_one_move"]) == (moves <= 1)
            owner = ["midpoint" if (sgn > 0) != bool((result >> i) & 1) else "gap"
                     for i, sgn in word]
            assert (result in cheap["tiny_square"]) == (min(owner.count("gap"), owner.count("midpoint")) <= 2)
            assert (result in cheap["prefix_cut"]) == (owner == sorted(owner))
            record = (fermat, n, p, q, result, exhaust, passes, roots)
            if farthest is None or record > farthest:
                farthest = record
    return dict(sorted(totals.items())), dict(sorted(flips.items())), farthest


if __name__ == "__main__":
    _check_predecessor()
    totals, flips, example = census()
    assert tuple(totals[key] for key in ("products", "witnesses", "exhaustive_discriminants",
                 "predecessor_roots", "witness_predecessor_roots", "witness_fermat_midpoints",
                 "any_cheap_hits")) == (27549, 411, 4834776, 399076, 1225, 1725, 347)
    assert example == (93, 9875401, 2467, 4003, 20544, 124, 12, 24)
    print("All distinct prime products with equal factor width and double product width (3–12)", totals)
    print("Number of sign corrections among full-mask witnesses", flips)
    print("Largest Fermat work among witnesses (midpoints, N, p, q, E, masks, passes, roots)", example)
