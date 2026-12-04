"""Count possible reduced binomial readings and their ambiguity from the public product class."""
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from math import comb, isqrt

MENU = (17, 19, 23, 29, 31)


def primes_through(limit):
    return [p for p in range(2, limit+1) if all(p % d for d in range(2, isqrt(p)+1))]


def character(value, ell):
    power = pow(value % ell, (ell-1)//2, ell)
    return -1 if power == ell-1 else power


@lru_cache(maxsize=None)
def counts(ell, a):
    """Use the doubled label. Scaling by two preserves all fiber sizes."""
    values = Counter((x*x-3*x+2-a*pow(x, -1, ell)) % ell for x in range(1, ell))
    unique = sum(v == 1 for v in values.values())
    empty = ell-len(values)
    branches = sum(((x-3)**2-4*a*pow(x, -1, ell)) % ell == 0 for x in range(1, ell))
    points = 1+sum(1+character((3*x+a)**2+4*x**3, ell) for x in range(ell))
    if a != 1:
        assert 2*unique + branches + points == 2*ell+1
        assert points == 3*empty
        assert (points-ell-1)**2 <= 4*ell
    else:
        assert unique == (ell-1)//2 + (ell % 3 == 1)
    return values, unique, empty, points


def census():
    parameters = 0
    for ell in primes_through(127):
        if ell > 3:
            for a in range(1, ell):
                counts(ell, a)
                parameters += 1
    print(f"{parameters} nonzero public parameters at primes 5 through 127")

    primes = primes_through(503)
    hit = Counter()
    choices = Counter()
    example = None
    for p in primes:
        if not 31 < p <= 251:
            continue
        for q in primes:
            if not p < q < 2*p:
                continue
            n = p*q
            c = comb(n-1, 2*isqrt(n)) % n
            local = {ell: counts(ell, 2*n % ell) for ell in MENU}
            # Choose before looking at c or q. Prefer the larger modulus on an exact tie.
            best = max(MENU, key=lambda ell: (Fraction(local[ell][1], ell-1), ell))
            good = {}
            for ell in MENU:
                mult = local[ell][0][2*c % ell]
                assert mult >= 1
                good[ell] = mult == 1
                hit[ell] += good[ell]
            choices[best] += 1
            hit["adaptive"] += good[best]
            hit["total"] += 1
            if example is None and good[best] and not good[31]:
                example = n, p, q, c, best
    print(f"bounded products: {hit['total']}; unique with the public choice: {hit['adaptive']}")
    print("fixed moduli:", [(ell, hit[ell]) for ell in MENU])
    print("choices before the reading:", sorted(choices.items()))
    print("example (N, p, q, C, chosen prime):", example)
    assert parameters == 1686
    assert (hit["total"], hit["adaptive"]) == (1027, 633)
    assert [hit[ell] for ell in MENU] == [520, 509, 522, 515, 504]
    assert example == (1591, 37, 43, 824, 17)
    fixed = {ell: counts(ell, 2 * 4187 % ell) for ell in MENU}
    assert [fixed[l][0][2 * 2950 % l] for l in MENU] == [1, 1, 2, 3, 3]
    return parameters, hit, choices, example


if __name__ == "__main__":
    census()
