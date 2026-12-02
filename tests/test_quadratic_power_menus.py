"""Direct checks of public quadratic exponents and the associated modular roots."""

import unittest
from itertools import combinations
from math import gcd, isqrt


class QuadraticPowerMenuTest(unittest.TestCase):
    def test_selected_examples(self):
        n = 533_983
        self.assertEqual(gcd(pow(3, n*n+1, n)-1, n), 1021)
        for k in range(1, 4):
            for c in range(1, 4):
                for exponent in (k*n-c, k*n+c):
                    outputs = [pow(a, exponent, n) for a in range(1, 5)]
                    self.assertTrue(all(gcd(x-y, n) == 1 for x, y in combinations(outputs, 2)))
        n = 551
        for exponent, expected in [(n*n-1, 1), (n*n+1, 1), (3*n-2, 1), (3*n+2, 1), (3*n*n+2, 29)]:
            self.assertEqual(gcd(pow(5, exponent, n)-pow(4, exponent, n), n), expected)

    def test_census_by_sign(self):
        primes = [p for p in range(512, 1024) if all(p % d for d in range(2, isqrt(p)+1))]
        counts = [0]*4
        for p, q in combinations(primes, 2):
            n = p*q
            if n.bit_length() != 20:
                continue
            mask = 0
            for bit, exponent in enumerate((n*n-1, n*n+1)):
                outputs = [pow(a, exponent, n) for a in range(1, 5)]
                if any(gcd(x-y, n) > 1 for x, y in combinations(outputs, 2)):
                    mask |= 1 << bit
            counts[mask] += 1
        self.assertEqual(counts, [1393, 284, 38, 3])

    def test_cumulative_roots_of_negative_one(self):
        cumulative = 0
        controls = {16: 8, 64: 30, 256: 120}
        for d in range(1, 257):
            roots = [r for r in range(d) if (r*r+1) % d == 0]
            cumulative += len(roots)
            self.assertLessEqual(cumulative, d)
            if d in controls:
                self.assertEqual(cumulative, controls[d])
