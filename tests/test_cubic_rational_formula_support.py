"""Numerical controls for a fixed rational expression on a supplied cubic root."""

from itertools import product
from math import gcd, isqrt
import unittest


def norm(x, y):
    return x*x - x*y + y*y


def norms(a, b, c, d):
    return norm(a+d, b-c+d), norm(a+c-d, b+c)


def roots(n):
    return [r for r in range(n) if (r*r+r+1) % n == 0]


class CubicRationalFormulaSupport(unittest.TestCase):
    def test_selected_product_and_product_dependent_terms(self):
        p, q, n, r = 283, 307, 86881, 80416
        self.assertEqual(p*q, n)
        for prime in (p, q):
            self.assertTrue(all(prime % k for k in range(2, isqrt(prime) + 1)))
        self.assertEqual((r*r+r+1) % n, 0)
        e, f = norms(17, 3, 3, 1)
        self.assertEqual((e, f, e*f), (q, p, n))
        numerator, denominator = 17 + 3*r, 3 + r
        raised = (numerator + n*(1+r**4), denominator + n**3*r*r)
        for u, v in ((numerator, denominator), raised):
            self.assertEqual(gcd(v, n), 1)
            s = (u * pow(v, -1, n)) % n
            self.assertEqual((s, (s*s+s+1) % n), (32217, 0))
            self.assertEqual((gcd(n, s-r), gcd(n, s-r*r)), (q, p))
        first = isqrt(n-1) + 1
        self.assertEqual((first, first*first-n, first-12, first+12), (295, 144, p, q))

    def test_all_small_mixed_outputs_divide_fixed_norms(self):
        for p, q, expected in ((7, 13, 48), (7, 19, 16), (13, 19, 16)):
            n = p*q
            possible = roots(n)
            mixed = 0
            for a, b, c, d in product(range(-2, 3), repeat=4):
                e, f = norms(a, b, c, d)
                self.assertEqual(f-e, 3*(b*c-a*d))
                for r in possible:
                    denominator = c+d*r
                    if gcd(n, denominator) != 1:
                        continue
                    s = (a+b*r)*pow(denominator, -1, n) % n
                    direct = gcd(n, s-r)
                    if s in possible and 1 < direct < n:
                        mixed += 1
                        self.assertGreater(min(e, f), 0)
                        self.assertEqual((e % direct, f % (n//direct), (e*f) % n), (0, 0, 0))
            self.assertEqual(mixed, expected)

    def test_bivariate_coefficients_are_independent_of_the_product(self):
        # Keys are (product exponent, root exponent).
        numerator = {(0, 15): 17, (0, 10): 4, (0, 1): -1, (1, 4): 19, (3, 0): -11}
        denominator = {(0, 0): 4, (0, 2): 1, (0, 4): 2, (2, 5): 29}
        for n in (91, 133, 247):
            for r in roots(n):
                for terms, (a, b) in ((numerator, (17, 3)), (denominator, (3, 1))):
                    actual = sum(coefficient * n**i * r**j for (i, j), coefficient in terms.items())
                    self.assertEqual(actual % n, (a+b*r) % n)

    def test_zero_norms_and_missing_denominator_inverse(self):
        n, r = 91, 9
        # With denominator 3+r these forms are exactly r and r² respectively.
        for a, b, zero_index, target in [(-1, 2, 0, r), (-2, -3, 1, r*r)]:
            e, f = norms(a, b, 3, 1)
            self.assertEqual((e, f)[zero_index], 0)
            self.assertEqual((a+b*r)*pow(3+r, -1, n) % n, target % n)
        # A nonunit can satisfy the cleared equation for distinct output roots.
        a, b, c, d = -1, -3, -2, 1
        self.assertEqual((gcd(n, c+d*r), norms(a, b, c, d)[0]), (7, 0))
        for s in (9, 74):
            self.assertEqual(((s*s+s+1) % n, (a+b*r-s*(c+d*r)) % n), (0, 0))
        self.assertEqual(gcd(n, 74-r), 13)

    def test_one_sided_gcd_without_a_second_root(self):
        n, r = 307*331, 79802
        s = (17+3*r)*pow(3+r, -1, n) % n
        self.assertEqual(((r*r+r+1) % n, s, (s*s+s+1) % n), (0, 10420, 59865))
        self.assertEqual((gcd(n, s-r), gcd(n, s-r*r)), (307, 1))
        self.assertNotEqual((307*283) % n, 0)

    def test_full_width_menu_bound(self):
        self.assertEqual((2**1023)**5, 2**5115)
        self.assertLess(2**1977 * 16 * 10**12 * 21_000_000, 2**2046)
