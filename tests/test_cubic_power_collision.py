"""Exact ordered collision counts for the two-coordinate cubic map on toy rings."""

import unittest
from collections import Counter
from itertools import product
from math import gcd

from tests.test_cubic_split_and_mixed import trace


def collision_count(modulus, exponent):
    counts = Counter(
        (trace(r, s, exponent, modulus), trace(s, r, exponent, modulus))
        for r, s in product(range(modulus), repeat=2)
    )
    return sum(size * (size - 1) for size in counts.values())


class CubicPowerCollisionTests(unittest.TestCase):
    def test_full_product_recurrence_against_local_moments(self):
        # 7/11 has one exceptional component, 5/7 has none. 3/13 tests
        # the general CRT identity with two noninjective components.
        for p, q in ((7, 11), (5, 7), (3, 13)):
            with self.subTest(p=p, q=q):
                n = p * q
                h = collision_count(p, q)
                k = collision_count(q, p)
                actual = collision_count(n, n)
                self.assertEqual(actual, (p * p + h) * (q * q + k) - n * n)
                if (p, q) == (7, 11):
                    self.assertEqual((h, k, actual), (0, 258, 12642))
                elif (p, q) == (5, 7):
                    self.assertEqual((h, k, actual), (0, 0, 0))
                else:
                    self.assertTrue(h > 0 and k > 0)

    def test_scalar_and_irreducible_terms(self):
        for p, q in ((7, 19), (11, 7), (47, 61), (67, 7)):
            with self.subTest(p=p, q=q):
                d = (p * p + p + 1) // q
                g = gcd(3, p - 1)
                u = (q - 1) // 3
                expected = ((d - g) // 3) * q * (q - 1) + g * u * (u + 1)
                self.assertEqual(collision_count(p, q), expected)
