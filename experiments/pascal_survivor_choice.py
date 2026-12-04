"""Compare the remaining search after one supplied reduced Pascal reading."""
from collections import Counter
from dataclasses import dataclass
from fractions import Fraction
from functools import lru_cache
from math import comb, gcd, isqrt, prod

from experiments.pascal_reading_curve import MENU, counts, primes_through


SINGLES = "most singleton classes"
SURVIVORS = "fewest expected residue classes (fraction)"
INTERVAL = "fewest expected interval candidates"
POLICIES = (*MENU, SINGLES, SURVIVORS, INTERVAL)
MODULUS = prod(MENU)


@lru_cache(maxsize=None)
def scores(ell, a):
    """Uniform input class at a fixed public parameter; return two exact rates."""
    fibers, singles, _, points = counts(ell, a)
    tangents = sum((x*x*(3-2*x)-a) % ell == 0 for x in range(1, ell))
    mass = ell-4+points-tangents
    assert mass == sum(f*f for f in fibers.values())
    return Fraction(singles, ell-1), Fraction(mass, (ell-1)**2)


def priority(policy, ell, a):
    unique, survivors = scores(ell, a)
    return (unique if policy == SINGLES else -survivors, ell)


def local_label(n, x, ell):
    return (x*x-3*x+2-2*n*pow(x, -1, ell)) % ell


def prepare(n):
    """Select all three policies from N before observing C or the true factor."""
    candidates = [z for z in range(isqrt(n)+1, isqrt(2*n-1)+1)
                  if z % 2 and gcd(z, MODULUS) == 1]
    buckets = {ell: Counter(local_label(n, z, ell) for z in candidates) for ell in MENU}
    choices = {ell: ell for ell in MENU}
    for policy in (SINGLES, SURVIVORS):
        choices[policy] = max(MENU, key=lambda ell: priority(policy, ell, 2*n % ell))
    choices[INTERVAL] = min(MENU, key=lambda ell: (sum(v*v for v in buckets[ell].values()), -ell))
    return candidates, buckets, choices


@dataclass
class Result:
    class_fraction: Fraction = Fraction()
    class_singletons: int = 0
    candidates: int = 0
    interval_fraction: Fraction = Fraction()
    interval_singletons: int = 0

    def observe(self, ell, multiplicity, surviving, starting):
        self.class_fraction += Fraction(multiplicity, ell-1)
        self.class_singletons += multiplicity == 1
        self.candidates += surviving
        self.interval_fraction += Fraction(surviving, starting)
        self.interval_singletons += surviving == 1


def bounded():
    primes = primes_through(503)
    totals = {policy: Result() for policy in POLICIES}
    products = starting = 0
    for p in primes:
        if not 31 < p <= 251:
            continue
        for q in primes:
            if not p < q < 2*p:
                continue
            n = p*q
            candidates, buckets, choices = prepare(n)
            assert q in candidates
            c = comb(n-1, 2*isqrt(n)) % n
            multiplicities = {}
            for ell in MENU:
                actual = 2*c % ell
                assert actual == local_label(n, q, ell)
                multiplicities[ell] = counts(ell, 2*n % ell)[0][actual]
            for policy, ell in choices.items():
                remaining = buckets[ell][2*c % ell]
                totals[policy].observe(ell, multiplicities[ell], remaining, len(candidates))
            if n == 6161:
                assert (c, choices[SINGLES], choices[SURVIVORS]) == (4889, 19, 29)
                assert list(multiplicities.values()) == [3, 1, 3, 1, 3]
            products += 1
            starting += len(candidates)

    assert (products, starting) == (1027, 33739)
    assert [totals[k].candidates for k in POLICIES] == [4119, 3777, 3165, 2616, 2500, 2978, 2467, 2351]
    assert [totals[k].interval_singletons for k in POLICIES] == [133, 171, 244, 331, 359, 271, 370, 381]
    assert [totals[k].class_singletons for k in (*MENU, SINGLES, SURVIVORS)] == [520, 509, 522, 515, 504, 633, 546]
    assert totals[SURVIVORS].class_fraction/products == Fraction(304321, 4744740)
    return products, starting, totals


def independent_mean(policy):
    """Count all parameter vectors by winner and average over independent true classes."""
    size = prod(ell-1 for ell in MENU)
    covered = 0
    unique = survivors = Fraction()
    for ell in MENU:
        for a in range(1, ell):
            if policy in MENU:
                wins = size//(ell-1) if policy == ell else 0
            else:
                chosen = priority(policy, ell, a)
                wins = prod(sum(priority(policy, other, b) < chosen for b in range(1, other))
                            for other in MENU if other != ell)
            covered += wins
            u, f = scores(ell, a)
            unique += wins*u
            survivors += wins*f
    assert covered == size
    if policy in MENU:
        ell = policy
        assert survivors/size == Fraction(2*ell*ell-6*ell+6, (ell-1)**3)
    return survivors/size, unique/size


def main():
    n, starting, totals = bounded()
    print(f"{n} prime products, {starting} starting interval candidates")
    print("policy | mean class fraction | unique class | interval candidates | mean interval fraction | unique integer")
    for policy, row in totals.items():
        print(f"{policy} | {float(row.class_fraction/n):.6%} | {row.class_singletons} | "
              f"{row.candidates} | {float(row.interval_fraction/n):.6%} | {row.interval_singletons}")
    print("independent parameter and factor vectors | mean class fraction | singleton probability")
    for policy in (*MENU, SINGLES, SURVIVORS):
        fraction, unique = independent_mean(policy)
        print(f"{policy} | {fraction} | {unique}")
    assert independent_mean(SURVIVORS) == (Fraction(1234469153, 19722225600), Fraction(4710089, 8537760))


if __name__ == "__main__":
    main()
