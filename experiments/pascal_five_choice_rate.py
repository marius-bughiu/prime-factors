"""Exact probability of a unique local factor reading for five candidate primes."""
from collections import Counter
from fractions import Fraction
from math import comb, isqrt, prod

from experiments.pascal_reading_curve import MENU, counts


def rates():
    # Weight a local score by the number of public nonzero input residues attaining it.
    hist = {ell: Counter(Fraction(counts(ell, a)[1], ell-1) for a in range(1, ell))
            for ell in MENU}
    vectors = prod(ell-1 for ell in MENU)
    cutoffs = sorted({score for row in hist.values() for score in row})
    earlier = 0
    weighted = Fraction(0)
    for cutoff in cutoffs:
        cumulative = prod(sum(m for score, m in hist[ell].items() if score <= cutoff)
                          for ell in MENU)
        weighted += (cumulative-earlier) * cutoff
        earlier = cumulative
    assert earlier == vectors
    fixed = {ell: sum(s*m for s, m in hist[ell].items())/(ell-1) for ell in MENU}
    return weighted/vectors, fixed


def main():
    adaptive, fixed = rates()
    assert adaptive == Fraction(2325290237, 3688312320)
    assert all(fixed[ell] == Fraction(1, 2) + Fraction(1, (ell-1)**2) for ell in MENU)
    population = prod(ell-1 for ell in MENU)**2
    assert population*adaptive == 17858229020160
    assert max(fixed.values()) == Fraction(129, 256)
    n = 5723
    c = comb(n-1, 2*isqrt(n)) % n
    best = max(MENU, key=lambda ell: (Fraction(counts(ell, 2*n % ell)[1], ell-1), ell))
    counts_at_c = [counts(ell, 2*n % ell)[0][2*c % ell] for ell in MENU]
    assert (c, best, counts_at_c) == (4501, 29, [2, 3, 1, 1, 3])
    print(f"Uniform cells: {population}; selected unique: {population*adaptive}; rate: {adaptive}")
    print("Fixed order rates:", [(ell, str(fixed[ell])) for ell in MENU])
    print(f"At {n}, choose {best}; its one reading identifies {97 % best} modulo {best}.")


if __name__ == "__main__":
    main()
