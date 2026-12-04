"""Finite precision Pascal controls using integer binomials and rational prefix products."""

from fractions import Fraction
from itertools import combinations
from math import comb, factorial, gcd, lcm, prod
import unittest


def signed(n, k):
    return (-1)**k * comb(n - 1, k)


def prefix_coefficients(stop, depth):
    terms = [Fraction(1)] + [Fraction(0)]*depth
    for j in range(1, stop + 1):
        for i in range(depth, 0, -1):
            terms[i] -= terms[i-1]/j
    return terms


def denominator(v, depth):
    return prod(lcm(*range(1, v//j+1)) for j in range(1, depth+1))


class PascalTruncatedDigitsTests(unittest.TestCase):
    def test_subset_clearance_and_truncated_congruence(self):
        for v in range(1, 10):
            for depth in range(5):
                d = denominator(v, depth)
                subset_products = (prod(js) for i in range(depth+1)
                                   for js in combinations(range(1, v+1), i))
                self.assertEqual(d, lcm(*subset_products))
                b = prefix_coefficients(v, depth)
                for u in range(v):
                    a = prefix_coefficients(u, depth)
                    scaled = [(right-left)*d for left, right in zip(a, b)]
                    self.assertTrue(all(x.denominator == 1 for x in scaled))
                    self.assertTrue(all(abs(x) <= (v+1)*d for x in scaled))
                    for n in (143, 323, 437):
                        expected = sum(int(x)*n**i for i, x in enumerate(scaled))
                        observed = d*(signed(n, v)-signed(n, u))
                        self.assertEqual((expected-observed) % n**(depth+1), 0)

    def test_low_digits_are_units_but_later_digit_splits(self):
        p, q = 333803, 337223
        n = p*q
        self.assertEqual(n, 112566049069)
        d = denominator(9, 2)
        self.assertEqual((d, 11*d), (30240, 332640))
        self.assertLess(11*d, p)
        self.assertGreater(factorial(10)+factorial(9), p)
        self.assertGreater(11*lcm(*range(1, 10))**2, p)
        for v in range(1, 10):
            for u in range(v):
                a = signed(n, v)-signed(n, u)
                for i in range(3):
                    digit = a//n**i % n
                    self.assertTrue(digit == 0 or gcd(digit, n) == 1)
        a = signed(n, 9)-signed(n, 8)
        self.assertEqual([a//n**i % n for i in range(3)], [0, 87551371498, 86255968552])
        digit = a//n**7 % n
        self.assertEqual((digit, gcd(digit, n)), (16356013197, p))

    def test_1024_bit_boundaries(self):
        for depth, last, expected, following in (
            (2, 465, 1017, 1025),
            (3, 385, 1023, 1031),
            (4, 338, 1020, 1027),
            (8, 262, 1016, 1024),
            (16, 216, 1022, 1027),
        ):
            with self.subTest(depth=depth):
                lower = (last+2)*denominator(last, depth)
                upper = (last+3)*denominator(last+1, depth)
                self.assertEqual((lower.bit_length(), upper.bit_length()), (expected, following))
                self.assertLess(lower, 2**1023)
                self.assertGreaterEqual(upper, 2**1023)


if __name__ == '__main__':
    unittest.main()
