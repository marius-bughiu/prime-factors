"""Finite checks for the Gaussian character raised from level four to 4N."""
from collections import Counter
from fractions import Fraction
from itertools import combinations
from math import gcd, isqrt

from experiments.negative_eight_tame_pair import reduced_class_number
from scripts.factor import primes_through


def chi4(x):
    return (0, 1, 0, -1)[x % 4]


def modular_circle(n):
    squares = Counter((y*y) % n for y in range(n))
    return sum(squares[(1-x*x) % n] for x in range(n))


def control():
    counts = Counter()
    for p, q in combinations(primes_through(251)[1:], 2):
        n = p*q
        circle = (p-chi4(p))*(q-chi4(q))
        ratio = (1-Fraction(chi4(p), p))*(1-Fraction(chi4(q), q))
        assert n*ratio == circle and circle % 16 == 0
        distance = abs(circle-n-chi4(n))
        assert distance == (p+q if n%4 == 1 else q-p)
        rounded = 16*((n+8)//16)
        blind = rounded == circle
        assert blind == (q-p in (2, 6))
        fermat = 1+isqrt(n-1) == (p+q)//2
        if blind:
            assert fermat
        counts["pairs"] += 1
        counts["blind_exact"] += int(blind)
        counts["extra_first_fermat"] += int(fermat and not blind)
        for k in range(1, p+1):
            raised = chi4(k) if gcd(k, 4*n) == 1 else 0
            assert raised == (chi4(k) if k < p else 0)
            counts["coefficients"] += 1
        for B, expected in ((p-1, 1), (p, 1-Fraction(chi4(p), p)),
                            (q-1, 1-Fraction(chi4(p), p)), (q, ratio)):
            acc = Fraction(1)
            for prime in primes_through(B):
                if n % prime == 0:
                    acc *= 1-Fraction(chi4(prime), prime)
            assert acc == expected
            counts["cutoff_boundaries"] += 1
    assert (counts["pairs"], counts["blind_exact"], counts["extra_first_fermat"]) == (1378, 46, 207)
    assert counts["cutoff_boundaries"] == 5512
    for n, expected in ((55,48),(91,96)):
        assert modular_circle(n) == expected
        assert 2*reduced_class_number(-4*n*n) == expected
    assert modular_circle(3149) == 3264 and 16*((3149+8)//16) == 3152
    print("Gaussian conductor controls:", dict(counts))
    print("N=55 and 91: direct circle counts 48 and 96, ring class numbers 24 and 48.")
    print("3149 = 47 × 67: Fermat's first midpoint succeeds, while early rounding is off by 112.")


if __name__ == "__main__":
    control()
