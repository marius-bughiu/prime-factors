"""One initially regular row, one powering, and two discriminant readings."""

from collections import Counter
from itertools import product
from math import gcd
import unittest

from experiments.projective_word_moments import jacobi
from tests.test_cubic_coefficient_population import discriminant
from tests.test_cubic_power_permutation import read


def census(modulus, exponent):
    before = Counter()
    lost = Counter()
    for row in product(range(modulus), repeat=2):
        sign = jacobi(discriminant(*row), modulus)
        before[sign] += 1
        if sign and not jacobi(discriminant(*read(row, exponent, modulus)), modulus):
            lost[sign] += 1
    return before, lost


class CubicPowerRamificationTests(unittest.TestCase):
    def test_composite_and_prime_exponents(self):
        for p in (3, 5, 7, 11, 13, 19, 23):
            m = p*p + p + 1
            g = gcd(3, p - 1)
            for k in range(1, 40):
                if gcd(k, p*p - 1) != 1:
                    continue
                before, lost = census(p, k)
                self.assertEqual(before[0], p - 1)
                self.assertEqual(lost[-1], 0)
                self.assertEqual(3*lost[1], gcd(m, k*g) - g)

    def test_scalar_multiplicity_and_prime_square(self):
        # Both 7 and 49 divide 67²+67+1; 47 and 61 are same-width primes.
        for p, k, expected in ((7, 19, 18), (11, 7, 2), (47, 61, 20),
                               (67, 7, 6), (67, 49, 48)):
            _, lost = census(p, k)
            self.assertEqual((lost[1], lost[-1]), (expected, 0))

    def test_product_readings_and_both_denominators(self):
        # All values below are read via the literal recurrence modulo N.
        for n, accepted, plus, minus in ((35, 903, 0, 0), (77, 4773, 44, 42),
                                        (133, 14749, 3096, 3078)):
            before, lost = census(n, n)
            self.assertEqual(sum(before.values()), n*n)
            self.assertEqual(before[1] + before[-1], accepted)
            self.assertEqual((lost[1], lost[-1]), (plus, minus))
