"""Finite cubic checks using only arithmetic in the prime field."""

import math
import unittest
from itertools import product


def trace(first, second, q, p):
    sequence = [3, first, (first * first - 2 * second) % p]
    for _ in range(3, q + 1):
        sequence.append((first * sequence[-1] - second * sequence[-2] + sequence[-3]) % p)
    return sequence[q] % p


def census(p, q):
    counts = {0: 0, 1: 0, 3: 0}
    for r, s in product(range(p), repeat=2):
        base = [x for x in range(p) if (x**3 - r * x**2 + s * x - 1) % p == 0]
        # A repeated irreducible quadratic would already need degree four.
        if any((3 * x**2 - 2 * r * x + s) % p == 0 for x in base):
            continue
        if trace(r, s, q, p) == r and trace(s, r, q, p) == s:
            counts[len(base)] += 1
    return counts


class CubicSplitAndMixedTests(unittest.TestCase):
    def test_exact_mixed_and_split_orbit_counts(self):
        for p in (3, 5, 7, 11, 13, 17, 19, 23):
            # Include composite exponents, which are allowed by the local theorems.
            for q in range(p + 1, 2 * p + 1):
                counts = census(p, q)
                g = math.gcd(q - 1, p - 1)
                h = math.gcd(g, 3)
                mixed = math.gcd(q - 1, p**2 - 1) + math.gcd(q - p, p**2 - 1) - 2 * g
                identity = g**2 - 3 * g + 2 * h
                transposition = math.gcd(q**2 - 1, p - 1) - g
                rotation = math.gcd(q**2 + q + 1, p - 1) - h
                self.assertEqual(2 * counts[1], mixed)
                self.assertEqual(6 * counts[3], identity + 3 * transposition + 2 * rotation)
                self.assertLessEqual(6 * counts[3], g * (g - 1) + 3 * (p - 1 - g))
