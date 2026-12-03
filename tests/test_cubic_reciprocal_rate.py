"""Check the stationary lower bound and both public square-root branches."""

from itertools import combinations
from math import gcd, isqrt
import unittest

from tests.test_cubic_coefficient_population import count_at


def public_high(n):
    radicand = 24 * n + 1
    root = isqrt(radicand)
    return root * root == radicand and root % 12 == 5


class CubicReciprocalRateTests(unittest.TestCase):
    def test_signed_root_and_reduced_ratio(self):
        primes = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47)
        for p, q in combinations(primes, 2):
            g = gcd(p - 1, q - 1)
            self.assertEqual(public_high(p * q), (p, q) == (2 * g + 1, 3 * g + 1))
        self.assertEqual(isqrt(24 * 551 + 1), 115)
        self.assertEqual(115**2, 24 * 551 + 1)
        self.assertFalse(public_high(551))

    def test_stationary_distinct_rows_are_counted(self):
        for p, q in ((13, 19), (31, 41), (19, 29), (37, 47)):
            fixed = [u for u in range(1, p) if pow(u, q, p) == u]
            triples = [(x, y, z) for x, y, z in combinations(fixed, 3) if x*y*z % p == 1]
            coefficients = {((x+y+z) % p, (x*y+x*z+y*z) % p) for x, y, z in triples}
            g = gcd(p - 1, q - 1)
            self.assertEqual(len(fixed), g)
            self.assertEqual(len(coefficients), len(triples))
            self.assertEqual(6*len(triples)+3*g, g*g+2*gcd(g, 3))
            _, all_hits, regular_hits = count_at(p, q)
            self.assertLessEqual(len(triples), regular_hits)
            self.assertEqual(all_hits, regular_hits+g)
            self.assertLessEqual(6*regular_hits, g*g+3*p+12*q)

    def test_full_size_control_shapes(self):
        for k, a, b in ((2576982697, 2, 3), (1933149104, 3, 4)):
            g = k << 991
            p, q = a*g+1, b*g+1
            self.assertEqual((p.bit_length(), q.bit_length(), (p*q).bit_length()),
                             (1024, 1024, 2048))
            self.assertEqual(gcd(p-1, q-1), g)
            self.assertEqual(public_high(p*q), a == 2)


if __name__ == "__main__":
    unittest.main()
