"""Simultaneous coverage for all bounded middle-digit errors on eight-bit prime pairs."""

from itertools import combinations
from math import gcd, isqrt
import unittest


class RadixMidpointErrorPopulation(unittest.TestCase):
    def test_radius_sweep(self):
        primes = [
            p for p in range(128, 256)
            if all(p % d for d in range(2, isqrt(p) + 1))
        ]
        eligible = [(p, q) for p, q in combinations(primes, 2) if p * q >= 2**15]
        self.assertEqual(len(eligible), 148)
        for radius, expected, negative_expected in ((0, 2, 2), (1, 5, 5), (2, 8, 8), (4, 18, 14)):
            successes = set()
            clipped = set()
            companions = {}
            for p, q in eligible:
                n = p * q
                for k in range(1, 8):
                    radix = 2**k
                    high, tail = divmod(n, radix**2)
                    middle, low = divmod(tail, radix)
                    first = max(0, middle // 2 - radius)
                    last = min(middle, middle // 2 + radius)
                    for digit in range(first, last + 1):
                        candidate = high * radix + digit
                        factor = gcd(candidate, n)
                        if factor in (p, q):
                            other = n // factor
                            quotient = other // radix
                            self.assertEqual(candidate, factor * quotient)
                            companions.setdefault((factor, k, quotient), set()).add(other)
                            successes.add((p, q))
                            if middle**2 < 4 * high * low:
                                clipped.add((p, q))
            self.assertEqual((len(successes), len(clipped)), (expected, negative_expected))
            self.assertTrue(all(len(values) <= 2 * radius + 1 for values in companions.values()))
