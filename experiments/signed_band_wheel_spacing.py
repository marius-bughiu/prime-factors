"""Reproduce the finite spacing certificates for the mod-105 square sieve.

All bounds use integer arithmetic or Fraction. No individual large integer
or assumed distribution of digits is required. The refined calculation sums
the three separate coordinate contractions for each nonzero frequency.
"""
from fractions import Fraction
from itertools import product


MOD = 105
PERIOD = 12
BLOCKS = 172
PRECISION = 10 ** 18


def weights(a):
    values = [a * pow(2, i, MOD) % MOD for i in range(PERIOD)]
    return [min(26, v, MOD - v) ** 2 for v in values]


def block_penalty(values, shift, cutoff):
    """One position from each neighboring pair at most."""
    return sum(max(0, cutoff - min(values[(2*t-shift) % PERIOD],
                                  values[(2*t+1-shift) % PERIOD]))
               for t in range(PERIOD // 2))


def energy_bound(a, height):
    values = weights(a)
    cutoffs = sorted(set(values + [256, 676]))
    return max(0, max(height * c - BLOCKS * block_penalty(values, shift, c)
                      for c, shift in product(cutoffs, (0, 1))))


def certify_spacing():
    assert pow(2, PERIOD, MOD) == 1
    count = {}
    for a in range(1, MOD):
        values = weights(a)
        witness = next((shift, c) for c in (256, 676) for shift in (0, 1)
                       if 39160 + BLOCKS * block_penalty(values, shift, c) <= 544*c)
        count[witness] = count.get(witness, 0) + 1
    # Finite check on the whole exponent range, including the end effects.
    for shift in (0, 1):
        for i in range(2049):
            pair = (i + shift) // 2
            assert pair < BLOCKS * 6
            assert i in (2*pair-shift, 2*pair+1-shift)
    return count


def inverse_exp_upper(x):
    """Upper bound on exp(-x) in units of 10^-18 via a positive Taylor sum."""
    term = total = Fraction(1)
    for k in range(1, 65):
        term *= x / k
        total += term
    return (PRECISION * total.denominator + total.numerator - 1) // total.numerator


def estimate(height):
    lower = [energy_bound(a, height) for a in range(MOD)]
    attenuation = [inverse_exp_upper(Fraction(16*x, 9*MOD*MOD)) for x in lower]
    assert attenuation[0] == PRECISION
    # The average cell indicator is 8/35. Character phases, negative
    # digits and the signs of the Fourier coefficients need no estimates.
    error = Fraction(8 * sum(attenuation[a] * attenuation[b] * attenuation[(a-b) % MOD]
                             for a in range(MOD) for b in range(MOD) if a or b),
                     35 * PRECISION**3)
    return min(lower[1:]), error


def exhaustive_short():
    # Independent exhaustive enumeration of a small window checks the cost
    # argument, including optional endpoints and each orientation of the pairs.
    stop = 11
    for mask in range(1 << stop):
        if mask & (mask << 1):
            continue
        places = [i for i in range(stop) if mask & (1 << i)]
        for a in (1, 7, 17, 35, 91):
            values = weights(a)
            direct = sum(values[i % PERIOD] for i in places)
            for shift, cutoff in product((0, 1), (256, 676)):
                assert len({(i + shift) // 2 for i in places}) == len(places)
                assert direct >= cutoff * len(places) - block_penalty(values, shift, cutoff)


if __name__ == '__main__':
    exhaustive_short()
    print('Lean certificate frequencies by (pair shift, cutoff):', certify_spacing())
    for h in (400, 448, 480, 512, 544, 576, 600, 672):
        energy, error = estimate(h)
        # Rounding upward keeps these displays valid rational upper bounds.
        ceiling = (error.numerator * PRECISION + error.denominator - 1) // error.denominator
        print('Weight', h, 'minimum energy', energy, 'error at most', str(ceiling) + '/10^18')
