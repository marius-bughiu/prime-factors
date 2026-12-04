"""Bounded comparisons of conditional boundary-zero measurements."""
from collections import defaultdict
from itertools import combinations
from math import gcd, isclose, isqrt, log, pi

from scripts.factor import primes_through


def height(candidate):
    return 2*pi / log(candidate)


def compare(a, x, b, y):
    assert 1 < b < a <= x < y and a*x == b*y
    first = (height(x)-height(y))/2
    second = (height(b)-height(a))/2
    spacing = ((height(b)-height(y)) - (height(a)-height(x)))/4
    assert 0 < first <= second
    assert isclose(second/first, log(x)*log(y)/(log(a)*log(b)), rel_tol=1e-10)
    assert isclose(spacing, (first+second)/2, rel_tol=1e-10)
    return first, second, spacing


def main():
    checks = 0
    for n in range(2, 4097):
        by_width = defaultdict(list)
        for a in range(2, isqrt(n)+1):
            if n % a == 0:
                x = n//a
                if x.bit_length() == a.bit_length():
                    by_width[x.bit_length()].append((a, x))
        for pairs in by_width.values():
            for (b, y), (a, x) in combinations(pairs, 2):
                compare(a, x, b, y)
                checks += 1
    assert checks == 54

    triples = 0
    for p, q, r in combinations(primes_through(80), 3):
        assert all((gcd(k, p*q)==1) == (gcd(k, p*r)==1) for k in range(1, q))
        assert gcd(q, p*q) > 1 and gcd(q, p*r) == 1
        assert height(r) < height(q)
        triples += 1
    assert triples == 1540
    p, q, r = 101, 157, 163
    assert p*q == 15857 and all((gcd(k,p*q)==1) == (gcd(k,p*r)==1) for k in range(1,q))
    assert q < r < p*p and gcd(q,p*q) != gcd(q,p*r)
    print(checks, "equal-width candidate comparisons;", triples, "coefficient-prefix comparisons")
    print("2,520 radii (one timing, both timings, shared bias):", compare(45, 56, 42, 60))


if __name__ == "__main__":
    main()
