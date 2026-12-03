"""Count actual public zero signs and check the integer rounding rule."""
from collections import Counter
from fractions import Fraction
from math import gcd, isqrt
import unittest

from tests.test_cubic_discriminant import discriminant


def decode(n, estimate):
    return 2*((estimate + 4*n)//(2*n))


def count_gcds(n):
    return Counter(gcd(discriminant(r, s), n) for r in range(n) for s in range(n))


class CubicDiscriminantSumTests(unittest.TestCase):
    def test_exact_gcds_rounding_and_sampling(self):
        n = 187
        counts = count_gcds(n)
        self.assertEqual(counts[1], 30303)
        self.assertEqual(counts[n], 160)
        total = n*n - counts[1]
        self.assertEqual(total, 4666)
        for estimate in range(total-n//2, total+n//2+1):
            s = decode(n, estimate)
            d = isqrt(s*s-4*n)
            self.assertEqual(((s-d)//2, (s+d)//2), (11, 17))
        threshold = Fraction(4*total*(n*n-total), n*n)
        self.assertLess(16173, threshold)
        self.assertLess(threshold, 16174)

    def test_balanced_pairs_and_unbalanced_exception(self):
        primes = [p for p in range(5, 400, 2) if all(p % d for d in range(2, isqrt(p)+1))]
        for p in primes:
            for q in primes:
                if not p < q < 2*p:
                    continue
                n = p*q
                total = n*n - (p*p-p+1)*(q*q-q+1)
                for error in (-n//2+1, 0, n//2):
                    self.assertEqual(decode(n, total+error), p+q)
        total = 205**2 - count_gcds(205)[1]
        self.assertEqual((total, decode(205, total)), (7564, 40))
        self.assertEqual(5*41, 205)
