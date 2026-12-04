"""Independent arithmetic checks for affine transforms of a nontrivial cubic root."""

from itertools import product
from math import gcd, isqrt
import unittest


def norm(x, y):
    return x*x - x*y + y*y


def grouped(terms):
    totals = [0, 0, 0]
    for degree, coefficient in terms.items():
        totals[degree % 3] += coefficient
    u, v, w = totals
    return u - w, v - w


class AffineCubicRootNorms(unittest.TestCase):
    def test_planted_semiprime(self):
        n, p, q = 121477, 331, 367
        a, b, r = 21, 12, 2285
        s = (a + b*r) % n
        for prime in (p, q):
            self.assertTrue(all(prime % k for k in range(2, isqrt(prime) + 1)))
        self.assertEqual((p*q, s, gcd(n, 3*b)), (n, 27441, 1))
        self.assertEqual(((r*r+r+1) % n, (s*s+s+1) % n), (0, 0))
        self.assertEqual((s % p, s % q), (r % p, r*r % q))
        e, f = norm(a, b-1), norm(a+1, b+1)
        self.assertEqual((e, f, f-e), (p, q, 3*b))
        self.assertEqual((gcd(n, s-r), gcd(n, s-r*r)), (gcd(n, e), gcd(n, f)))
        first = isqrt(n-1) + 1
        self.assertEqual((first, first*first-n, first-18, first+18), (349, 18**2, p, q))

    def test_constant_and_nonunit_slopes(self):
        n, r = 91, 9
        # All four affine forms give the same second root modulo n.
        for a, b, slope_gcd, pair in [(1, -2, 1, (13, 7)), (11, 7, 7, (91, 7)),
                                      (-17, 0, 91, (91, 91)), (-17, 91, 91, (91, 91))]:
            s = (a + b*r) % n
            self.assertEqual((s, (s*s+s+1) % n), (74, 0))
            self.assertEqual((gcd(n, s-r), gcd(n, s-r*r)), (13, 7))
            self.assertEqual((gcd(n, b), gcd(n, norm(a, b-1)), gcd(n, norm(a+1, b+1))),
                             (slope_gcd, *pair))
        for a, b, pair in [(0, 1, (91, 1)), (-1, -1, (1, 91))]:
            self.assertEqual((gcd(n, norm(a, b-1)), gcd(n, norm(a+1, b+1))), pair)

    def test_high_degree_groups(self):
        n, r = 121477, 2285
        k = 3_000_000_000
        terms = {3: 7, 6: -7, k: 23, k+1: 14, k+2: 2}
        a, b = grouped(terms)
        self.assertEqual((a, b), (21, 12))
        value = sum(c * pow(r, i, n) for i, c in terms.items()) % n
        self.assertEqual((value, (a + b*r) % n), (27441, 27441))
        self.assertEqual(sum(abs(c) for c in terms.values()), 53)
        for i in range(3):
            value = pow(r, k+i, n)
            self.assertEqual(gcd(n, value-r), (1, n, 1)[i])

    def test_height_and_mass_bounds(self):
        for coeffs in product(range(-2, 3), repeat=4):
            terms = dict(enumerate(coeffs))
            a, b = grouped(terms)
            h = max(abs(a), abs(b))
            mass = sum(map(abs, coeffs))
            e = norm(a, b-1)
            self.assertLessEqual(e, min(3*h*h + 3*h + 1, (mass+1)**2))
            for r in (9, 16, 74, 81):
                n = 91
                self.assertEqual((r*r+r+1) % n, 0)
                value = sum(c * pow(r, i, n) for i, c in terms.items()) % n
                self.assertEqual(value, (a+b*r) % n)
                direct = gcd(n, value-r)
                if 1 < direct < n:
                    self.assertGreaterEqual(e, direct)
                    self.assertEqual(e % direct, 0)
        # A proper direct gcd can occur even if the output fails the root equation.
        self.assertEqual((gcd(91, 2-9), norm(2, -1), (2**2+2+1) % 91), (7, 7, 7))
        self.assertLess(3*(2**510)**2 + 3*2**510 + 1, 2**1023)
        self.assertLess((2**511+1)**2, 2**1023)
