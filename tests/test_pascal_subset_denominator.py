"""Exact common denominators for products of distinct small positive integers."""
from fractions import Fraction
from itertools import combinations
from math import gcd, lcm, prod
import unittest


def denominator(v, r):
    return prod(lcm(*range(1, v//j+1)) for j in range(1, r+1))


class PascalSubsetDenominatorTests(unittest.TestCase):
    def test_exact_lcm_of_all_subsets(self):
        for v in range(13):
            combined = 1
            for r in range(v+4):
                for subset in combinations(range(1, v+1), r):
                    combined = lcm(combined, prod(subset))
                self.assertEqual(denominator(v, r), combined, (v, r))

    def test_second_coefficient_and_public_numerator(self):
        terms = [Fraction(1, i*j) for i, j in combinations(range(1, 11), 2)]
        exact = denominator(10, 2)
        self.assertEqual((len(terms), exact, lcm(*range(1, 11))**2), (45, 151200, 6350400))
        self.assertTrue(all(exact % term.denominator == 0 for term in terms))
        summed = sum(terms)
        self.assertEqual(summed, Fraction(177133, 50400))
        self.assertEqual(exact * summed, 531399)
        n = 16103*16111
        self.assertEqual((n, gcd(exact, n), gcd(531399, n)), (259435433, 1, 16103))

    def test_uniform_size_cutoff_for_second_coefficient(self):
        base = [1]
        first = second = Fraction()
        for v in range(1, 468):
            base.append(lcm(base[-1], v))
            second += first/v
            first += Fraction(1, v)
            scaled = base[v]*base[v//2]*second
            old = base[v]**2*second
            self.assertEqual(scaled.denominator, 1)
            self.assertEqual(scaled < 2**1023, v <= 466)
            self.assertEqual(old < 2**1023, v <= 352)
            if v == 467:
                self.assertEqual((scaled.numerator.bit_length(), second.numerator.bit_length()), (1029, 1016))


if __name__ == '__main__':
    unittest.main()
