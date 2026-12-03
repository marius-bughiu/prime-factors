"""Whole-plane census of cubic power images and all four fiber sizes."""

import unittest
from collections import Counter
from itertools import product

from tests.test_cubic_split_and_mixed import trace


def order_divides(r, s, p, exponent):
    # Multiply by X modulo X^3-rX^2+sX-1, starting from 1.
    a, b, c = 1, 0, 0
    for _ in range(exponent):
        a, b, c = c, (a - s * c) % p, (b + r * c) % p
    return (a, b, c) == (1, 0, 0)


class CubicPowerImageTests(unittest.TestCase):
    def test_each_target_and_its_fiber(self):
        # 47 and 61 have equal bit widths. The last case has q² dividing M.
        for p, q in ((3, 13), (7, 19), (47, 61), (67, 7)):
            with self.subTest(p=p, q=q):
                M = p * p + p + 1
                self.assertEqual(M % q, 0)
                self.assertNotEqual((p * p - 1) % q, 0)
                rows = list(product(range(p), repeat=2))
                image = Counter((trace(r, s, q, p), trace(s, r, q, p)) for r, s in rows)
                self.assertEqual(p * p - len(image), (M - M // q) // 3)
                scalar = {(3 * x % p, 3 * x * x % p) for x in range(p) if pow(x, 3, p) == 1}
                sizes = Counter()
                for r, s in rows:
                    if (r, s) in scalar:
                        expected = (q + 2) // 3
                    elif any((x**3 - r * x * x + s * x - 1) % p == 0 for x in range(p)):
                        expected = 1
                    elif order_divides(r, s, p, M // q):
                        expected = q
                    else:
                        expected = 0
                    self.assertEqual(image[r, s], expected)
                    sizes[expected] += 1
                if p == 47:
                    self.assertEqual(sizes, {0: 740, 1: 1456, 21: 1, 61: 12})
