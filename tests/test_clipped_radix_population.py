"""Enumerate the negative-discriminant branch for all eligible ten-bit pairs."""

from itertools import combinations
from math import gcd, isqrt
import unittest


class ClippedRadixPopulation(unittest.TestCase):
    def test_ten_bit_census(self):
        primes = [
            n for n in range(512, 1024)
            if all(n % d for d in range(2, isqrt(n) + 1))
        ]
        eligible = [(p, q) for p, q in combinations(primes, 2) if p*q >= 2**19]
        hits = {}
        companions = {}
        for p, q in eligible:
            for k in range(1, 10):
                radix = 2**k
                high, rest = divmod(p * q, radix**2)
                middle, low = divmod(rest, radix)
                if middle**2 >= 4 * high * low:
                    continue
                candidate = high * radix + middle // 2
                factor = gcd(candidate, p * q)
                if factor in (p, q):
                    companion = p * q // factor
                    quotient, remainder = divmod(companion, radix)
                    self.assertEqual(candidate, factor * quotient)
                    self.assertLess(factor * remainder, radix**2)
                    key = (k, factor, quotient)
                    self.assertEqual(companions.setdefault(key, companion), companion)
                    hits.setdefault(k, set()).add((p, q))
        self.assertEqual(len(eligible), 1718)
        self.assertEqual({k: len(v) for k, v in hits.items()}, {6: 3, 7: 3, 8: 1})
        self.assertEqual(len(set.union(*hits.values())), 7)
        self.assertIn((577, 983), hits[6])
