"""Count small affine-power menus over all eligible pairs of ten-bit primes."""

import unittest
from itertools import combinations, product
from math import gcd, isqrt


class AffinePowerCollisionTest(unittest.TestCase):
    def test_examples_on_667(self):
        n = 667
        for exponent, expected in [(n-1, 1), (n+1, 1), (2*n+3, 29), (7*n-7, 29)]:
            difference = pow(3, exponent, n) - pow(2, exponent, n)
            self.assertEqual(gcd(difference, n), expected)

    def test_bounded_coefficient_menus(self):
        primes = [p for p in range(512, 1024) if all(p % d for d in range(2, isqrt(p)+1))]
        total = neighboring = primitive = unrestricted = 0
        for p, q in combinations(primes, 2):
            n = p*q
            if n.bit_length() != 20:
                continue
            total += 1
            hits = set()
            for k, c in product(range(1, 4), repeat=2):
                for exponent in (k*n-c, k*n+c):
                    outputs = [pow(a, exponent, n) for a in range(1, 5)]
                    if any(len({v % r for v in outputs}) < len(outputs) for r in (p, q)):
                        hits.add((k, c))
                        break
            neighboring += (1, 1) in hits
            primitive += any(gcd(k, c) == 1 for k, c in hits)
            unrestricted += bool(hits)
        self.assertEqual((total, neighboring, primitive, unrestricted), (1718, 179, 601, 668))
