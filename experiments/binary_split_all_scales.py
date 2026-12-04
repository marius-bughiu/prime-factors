"""Count actual eligible pairs, with full public-divisor replays on the small panels."""

from itertools import combinations
from math import gcd, isqrt

from experiments.binary_split_signed_scales import candidates
from experiments.shared_multiplier_prefix import divisors
from scripts.factor import primes_through


def classify(p, q):
    dyadic = odd = any_scale = False
    for plus, minus in ((p, q), (q, p)):
        g = gcd(plus-1, minus+1)
        gap = abs(plus-minus-2)
        b = g & -g
        dyadic |= b*b > gap
        odd_part = g//b
        odd |= odd_part > 1 and odd_part**2 > gap
        any_scale |= g*g > gap
    return dyadic, odd, any_scale


def public(n):
    hits = []
    tests = 0
    for b in divisors(n+1):
        if b < 2:
            continue
        for x, factors in candidates(n, b):
            tests += 1
            if factors is not None:
                hits.append((b, x, factors, tests))
    return hits, tests


def census(bits):
    primes = [p for p in primes_through((1 << bits)-1) if p.bit_length() == bits]
    eligible = dyadic = all_bases = odd_extra = mixed_extra = replayed = 0
    for p, q in combinations(primes, 2):
        n = p*q
        if n.bit_length() != 2*bits:
            continue
        d, o, a = classify(p, q)
        # Re-evaluate the formula on the product alone for every pair through
        # 10 bits and every 256th eligible pair in each larger complete census.
        if bits <= 10 or eligible % 256 == 0:
            hits, _ = public(n)
            assert all(sorted(pair) == [p, q] for _, _, pair, _ in hits)
            assert d == any(b & (b-1) == 0 for b, _, _, _ in hits)
            assert o == any(b % 2 for b, _, _, _ in hits)
            assert a == bool(hits)
            replayed += 1
        eligible += 1
        dyadic += d
        all_bases += a
        odd_extra += o and not d
        mixed_extra += a and not (d or o)
    return eligible, dyadic, all_bases, odd_extra, mixed_extra, replayed


def main():
    rows = {6: (14, 5, 10, 2, 3, 14), 8: (148, 25, 87, 33, 29, 148),
            10: (1718, 112, 545, 172, 261, 1718),
            12: (19546, 365, 3610, 1290, 1955, 77),
            14: (228713, 1873, 22799, 7600, 13326, 894)}
    print('bits | eligible | dyadic | all | extra odd | extra mixed-only | public replays')
    for bits, expected in rows.items():
        counts = census(bits)
        assert counts == expected
        print(bits, *counts, sep=' | ')

    n = 136992161
    hits, tests = public(n)
    assert [(b, x) for b, x, _, _ in hits] == [(93, 86), (186, 43)]
    assert tests == 62 and hits[0][3] == 14
    p, q = sorted(hits[0][2])
    assert (p, q) == (8369, 16369) and (p+q)//2-isqrt(n-1) == 665
    print('Odd-scale example', n, 'accepts at', [row[0] for row in hits],
          'first hit at', hits[0][3], 'of', tests, 'normalized square tests')


if __name__ == '__main__':
    main()
