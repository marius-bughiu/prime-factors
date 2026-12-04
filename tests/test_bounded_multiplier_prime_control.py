"""Direct small-product census and independent large-certificate arithmetic."""

from fractions import Fraction
from math import gcd
import unittest


class BoundedMultiplierControlTests(unittest.TestCase):
    def test_entire_menu_uses_the_same_base(self):
        p, q = 29, 67
        n = p*q
        counts = {"either": 0, "proper": 0}
        for u in range(n):
            if gcd(u, n) != 1:
                continue
            outputs = [gcd(pow(u, (n-1)*k, n)-1, n) for k in range(1, 5)]
            counts["either"] += any(d > 1 for d in outputs)
            split = any(1 < d < n for d in outputs)
            self.assertEqual(split, any(1 < d < n for d in outputs[1:3]))
            counts["proper"] += split
        total = (p-1)*(q-1)
        self.assertEqual((counts["either"], counts["proper"], total), (408, 404, 1848))
        self.assertEqual(Fraction(counts["either"], total),
                         Fraction(1, 7) + Fraction(1, 11) - Fraction(1, 77))

    def test_large_witnesses_and_menu_bound(self):
        left = 32837*2**995+1
        right = 42447*2**995+1
        p, q = 12518*left+1, 11286*right+1
        n = p*q
        self.assertEqual((p.bit_length(), q.bit_length(), n.bit_length()), (1024, 1024, 2048))
        for prime, proth_base, parent, coefficient in ((left, 3, p, 12518), (right, 5, q, 11286)):
            self.assertEqual(pow(proth_base, (prime-1)//2, prime), prime-1)
            self.assertLess(prime, (2**995)**2)
            element = pow(2, coefficient, parent)
            self.assertEqual(pow(element, prime, parent), 1)
            self.assertEqual(gcd(element-1, parent), 1)
            self.assertLess(parent, prime**2)
            self.assertGreater(prime, 2**1010)
            self.assertNotEqual((n-1) % prime, 0)
        self.assertEqual(gcd(p-1, q-1), 22)
        self.assertEqual(((p-1)//22, (q-1)//22), (569*left, 513*right))
        bound = Fraction(left+right-1, left*right)
        self.assertLess(bound, Fraction(1, 2**1009))
        total = (p-1)*(q-1)
        successes = 22**2 * (569*513*(left+right-1)-1)
        exact = bound - Fraction(1, 569*left*513*right)
        self.assertEqual(Fraction(successes, total), exact)
