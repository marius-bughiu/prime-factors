"""Check one supplied cubic trace independently by direct finite sums."""

import unittest
from itertools import product

from tests.test_cubic_coefficient_population import moment


class CubicSingleTraceTests(unittest.TestCase):
    def test_irreducible_census_with_both_orientations(self):
        for p in (3, 5, 7, 11, 13, 17, 19, 23, 29, 41, 107):
            rows = 0
            passes = simultaneous = 0
            for a, b in product(range(p), repeat=2):
                if any(((x - a) * x * x + b * x - 1) % p == 0 for x in range(p)):
                    continue
                rows += 1
                first = moment(a, b, p + 2, p)
                second = moment(b, a, p + 2, p)
                self.assertEqual((first + second - a * b + 3) % p, 0)
                self.assertEqual((first * second - a**3 - b**3 + 6 * a * b - 9) % p, 0)
                if first == a:
                    passes += 1
                    self.assertEqual(second == b, (a - 1) * (b - 1) % p == 4 % p)
                    simultaneous += second == b
                if p <= 13:
                    self.assertEqual((first, second),
                                     (moment(a, b, p * (p + 2), p), moment(b, a, p * (p + 2), p)))
            self.assertEqual(passes, (p + 1) // 3)
            self.assertEqual(simultaneous, 2 if p % 7 == 2 else 0)
            if p > 3:
                self.assertEqual(rows, passes * (p if p % 3 == 2 else p + 2))
            if p == 107:
                self.assertEqual((rows, passes, simultaneous), (3852, 36, 2))

    def test_repeated_roots_and_ratio_bijection(self):
        for p in (3, 5, 7, 11, 17, 23, 29):
            forward = {a: (2 * a + pow(a, -2, p)) % p for a in range(1, p)}
            backward = {a: (2 * pow(a, -1, p) + a * a) % p for a in range(1, p)}
            ratios = []
            for a, b in product(forward, repeat=2):
                if a == b or forward[b] != forward[a]:
                    continue
                gap = (backward[b] - backward[a]) % p
                self.assertNotEqual(gap, 0)
                self.assertEqual((2 * a*a * b*b * gap - (b - a)**3) % p, 0)
                r = b * pow(a, -1, p) % p
                self.assertEqual((2 * r*r * a**3 - r - 1) % p, 0)
                ratios.append(r)
            if p % 3 == 2:
                self.assertEqual(sorted(ratios), list(range(2, p - 1)))
            if p == 17:
                self.assertEqual(pow(7, 23, p), 12)
                self.assertEqual((forward[7], forward[12], backward[7], backward[12]), (5, 5, 8, 11))

    def test_irreducible_forward_only_at_product_index(self):
        self.assertEqual((moment(1, 3, 35, 5), moment(3, 1, 35, 5)), (1, 4))
        for b in (3, 4):
            self.assertTrue(all(((x - 1) * x*x + b*x - 1) % 5 for x in range(5)))


if __name__ == "__main__":
    unittest.main()
