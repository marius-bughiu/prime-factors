"""Expand translation coefficients directly at the public composite index."""

from math import comb, gcd
import unittest


def cubic_terms(n, b=1, offset=0):
    half = (n-1)//2
    order = n-1-offset
    terms = {}
    for i in range(half+1):
        if 3*i < order:
            continue
        j = 3*i-order
        c = comb(half, i)*comb(3*i, j)*pow(b, half-i, n) % n
        if c:
            terms[j] = c
    return terms


class CubicHassePublicSupportTests(unittest.TestCase):
    def test_exact_progression_for_unit_twists(self):
        for p, q in ((5, 7), (11, 19), (17, 13), (23, 19), (29, 31), (47, 37)):
            n = p*q
            a = (p-5)//6
            last = min(a, (q-3-(p-1) % q)//3)
            expected = [q*(3*s+2) for s in range(last+1)]
            for b in (-1, 1, 2, p):
                terms = cubic_terms(n, b)
                self.assertEqual(list(terms), expected, (p, q, b))
                for j, c in terms.items():
                    self.assertEqual((gcd(j, n), gcd(c, n)), (q, p))
        self.assertEqual(cubic_terms(209), {38: 132, 95: 198})
        self.assertEqual(cubic_terms(1643), {62: 795, 155: 212, 248: 159})

    def test_offsets_for_every_odd_modulus_below_80(self):
        for n in range(3, 80, 2):
            for s in range(min(n-1, 6)):
                for j in cubic_terms(n, offset=s):
                    if s < j < n:
                        self.assertTrue(any(gcd(n, j-i) > 1 for i in range(s+1)))
        # With one offset the coefficient itself can be a unit.
        self.assertEqual(cubic_terms(35, offset=1)[15], 18)
        self.assertEqual((gcd(35, 18), gcd(35, 15), gcd(35, 14)), (1, 5, 7))

    def test_unrestricted_polynomial_and_shift_of_origin(self):
        # Translate a polynomial of degree 2n−1, above the cubic degree bound.
        # Looking at a new origin cannot turn a coprime exponent into a signal.
        for n in (15, 25, 35, 45, 77):
            for origin in (-2, 0, 3):
                for s in range(4):
                    k = n-1-s
                    terms = [(d, (d*d+1) % n) for d in range(2*n)]
                    for j in range(s+1, n):
                        value = sum(c*comb(d, k)*comb(d-k, j)*pow(origin, d-k-j, n)
                                    for d, c in terms if d >= k+j) % n
                        if all(gcd(n, j-i) == 1 for i in range(s+1)):
                            self.assertEqual(value, 0)


if __name__ == '__main__':
    unittest.main()
