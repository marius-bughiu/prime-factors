"""Sharp degrees, candidate factors, and both possible equal-degree gaps."""

from math import gcd, isqrt
import unittest

from test_cubic_hasse_content import cutoff
from test_cubic_hasse_degree_decoder import differences
from test_cubic_hasse_general_peak import partner_degree, shifted_coefficients


def candidates(n, degree):
    result = [2*degree + 1]
    for gap in (degree, degree + 1):
        multiplier = 8 if gap % 2 else 4
        result.append((isqrt(gap*gap + multiplier*n) - gap) // 2)
    return result


class CubicDegreeGapTests(unittest.TestCase):
    def test_degree_endpoints_across_small_fields(self):
        for prime in (3, 5, 7, 11, 13):
            for h in range(prime):
                cap = min(h, prime - 1 - 2*h % prime)
                for root in range(prime):
                    for linear in range(prime):
                        polynomial = [root, linear, 1, 2]
                        row = shifted_coefficients(polynomial, h, prime)
                        degree = max((i for i, v in enumerate(row) if v), default=-1)
                        if degree >= 0:
                            self.assertIn(degree, (cap, cap-1))
                        if cap == h:
                            self.assertEqual(degree, h)

    def test_product_orders_and_weighted_gap_ties(self):
        for p, q, f, d, top, divis, expected in (
                (11, 13, [0, 1, 0, 1], 1, 55, 11, [3, 16, 11]),
                (7, 11, [2, 1, -1, 1], 3, 34, 1, [7, 11, 7]),
                (13, 19, [1, 0, 0, 1], 6, 136, 1, [13, 13, 19]),
                (19, 37, [2, 1, -1, 1], 9, 323, 19, [19, 33, 21])):
            n = p*q
            coeff = shifted_coefficients(f, (n-1)//2, n)
            values = [sum(a*pow(x, j, n) for j, a in enumerate(coeff)) % n
                      for x in range(cutoff(n)+1)]
            peak = max((j, v) for j, v in enumerate(differences(values, n)) if v)
            self.assertEqual(peak, (d, top))
            self.assertEqual(gcd(top, n), divis)
            self.assertEqual(candidates(n, d), expected)
            self.assertTrue(p in expected or q in expected)
            if divis == 1:
                self.assertEqual(partner_degree(f, p, q), partner_degree(f, q, p))
                self.assertEqual(abs(2*q-3*p), 1)
                self.assertEqual(24*n+1, (3*p+2*q)**2)
