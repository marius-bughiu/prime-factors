"""Check the global Pascal-label histogram by counting field preimages and curve points."""

from math import gcd

from experiments.pascal_reading_curve import counts, primes_through


def census(ell):
    histogram = [0]*4
    point_total = 0
    for a in range(1, ell):
        values, _, missing, points = counts(ell, a)
        for c in range(ell):
            histogram[values[c]] += 1
        assert points == 3*missing + (a == 1)
        point_total += points
    expected = [(ell**2-1)//3, (ell-1)**2//2+1, ell-3, (ell**2-6*ell+11)//6]
    assert histogram == expected
    assert point_total == ell**2
    assert sum(histogram) == ell*(ell-1)
    assert sum(i*h for i, h in enumerate(histogram)) == (ell-1)**2
    return histogram


def main():
    primes = [p for p in primes_through(127) if p > 3]
    for ell in primes:
        histogram = census(ell)
        if ell in (5, 11, 127):
            print(ell, histogram, 'field labels;', [i*h for i, h in enumerate(histogram)], 'actual-input pairs')
    print('Checked all', len(primes), 'primes from 5 through 127')
    modulus = 5*11
    units = [u for u in range(modulus) if gcd(u, modulus) == 1]
    observed = {(a, (x*x-3*x+2-a*pow(x, -1, modulus)) % modulus) for a in units for x in units}
    assert len(observed) == 840 and len(units)*modulus == 2200
    print('Modulo 55:', len(observed), 'feasible parameter/label pairs out of', len(units)*modulus)



if __name__ == '__main__':
    main()
