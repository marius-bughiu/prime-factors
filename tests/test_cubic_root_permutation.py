"""Replay norm-one cubic triples directly in small prime fields."""

from itertools import combinations_with_replacement
from math import gcd, lcm, prod
import unittest


def coefficients(roots, p):
    return sum(roots) % p, sum(pow(x, -1, p) for x in roots) % p


def order(x, p):
    return next(i for i in range(1, p) if pow(x, i, p) == 1)


class CubicRootPermutationTests(unittest.TestCase):
    def test_all_multisets_and_power_cycles(self):
        branches = set()
        for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29):
            orders = {x: order(x, p) for x in range(1, p)}
            by_coefficients = {}
            for roots in combinations_with_replacement(range(1, p), 3):
                if prod(roots) % p != 1:
                    continue
                signature = coefficients(roots, p)
                self.assertNotIn(signature, by_coefficients)
                by_coefficients[signature] = roots
                for q in range(1, 2 * p):
                    image = tuple(pow(x, q, p) for x in roots)
                    same = coefficients(image, p) == signature
                    self.assertEqual(same, tuple(sorted(image)) == roots)
                    if not same:
                        continue
                    common_order = lcm(*(orders[x] for x in roots))
                    fixed = sum(x == y for x, y in zip(roots, image))
                    if len(set(roots)) == 3:
                        branches.add(fixed)
                    if fixed:
                        self.assertEqual((q * q - 1) % common_order, 0)
                    else:
                        self.assertEqual((q * q + q + 1) % common_order, 0)
                    self.assertEqual((q**6 - 1) % common_order, 0)
        self.assertEqual(branches, {0, 1, 3})

    def test_both_extremal_orders_in_one_field(self):
        p, q = 313, 3
        achieved = []
        for roots, expected in (((5, 125, 312), (125, 5, 312)),
                                ((27, 277, 294), (277, 294, 27))):
            self.assertEqual(prod(roots) % p, 1)
            image = tuple(pow(x, q, p) for x in roots)
            self.assertEqual(image, expected)
            self.assertEqual(coefficients(image, p), coefficients(roots, p))
            achieved.append(order(roots[0], p))
        self.assertEqual(achieved, [8, 13])
        self.assertEqual(lcm(*achieved), 104)
        for exponent in range(2, 300):
            self.assertEqual(gcd(exponent**2 - 1, exponent**2 + exponent + 1),
                             3 if exponent % 3 == 1 else 1)

    def test_matching_forward_trace_can_change_inverse_trace(self):
        p, q, roots = 17, 3, (5, 9, 14)
        image = tuple(pow(x, q, p) for x in roots)
        self.assertEqual(prod(roots) % p, 1)
        self.assertEqual(image, (6, 15, 7))
        self.assertEqual(coefficients(roots, p), (11, 3))
        self.assertEqual(coefficients(image, p), (11, 16))


if __name__ == "__main__":
    unittest.main()
