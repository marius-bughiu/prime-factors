"""Whole-product square menus and independently recomputed half-neighbor rates."""

import math
import unittest


def menu_values(product, limit):
    for u in range(1, limit + 1):
        for v in range(u, 2 * u + 1):
            for difference in (v - u, v + u):
                yield 4 * u * v * product + difference**2


def counts(p, q):
    left = (p - 1) // 2
    right = (q - 1) // 2
    passing = sum((math.gcd(left + i, right + j) - 1)**2
                  for i in range(2) for j in range(2))
    return passing, (p - 2) * (q - 2)


class LucasSharpRateTests(unittest.TestCase):
    def test_selected_near_ceiling_prime_rows(self):
        # The rows were selected on the consecutive-cofactor family.
        for k, h, p, q, m, d in (
            (1, 1025, 4099, 6151, 1048581, 25192453),
            (2, 2742, 16451, 21937, 7513117, 360808815),
            (4, 6554, 65539, 78649, 42941929, 5154288439),
            (8, 20753, 373553, 415061, 430645569, 155045704509),
            (16, 73986, 2515523, 2663497, 5473780225, 6700077605895),
        ):
            with self.subTest(k=k):
                L = k + 1
                self.assertEqual((p, q), (2 * h * L - 1, 2 * h * (L + 1) + 1))
                for prime in (p, q):
                    self.assertTrue(all(prime % i for i in range(2, math.isqrt(prime) + 1)))
                self.assertEqual(p.bit_length(), q.bit_length())
                values = list(menu_values(p * q, k))
                self.assertEqual(len(values), k * (k + 3))
                self.assertTrue(all(math.isqrt(n)**2 != n for n in values))
                self.assertEqual(counts(p, q), (m, d))
                self.assertGreaterEqual(p // 2, 256 * L**3)
                self.assertLess(4 * L * (L + 1) * m, d)
                self.assertLessEqual((h - 2) * d, 4 * L * (L + 1) * h * m)

    def test_width_condition_matters(self):
        k, p, q = 1, 19, 29
        self.assertTrue(all(math.isqrt(n)**2 != n for n in menu_values(p * q, k)))
        m, d = counts(p, q)
        self.assertEqual((m, d), (21, 459))
        self.assertGreater(24 * m, d)
