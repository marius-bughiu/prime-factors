"""Direct signed sums for the two early-prefix comparison controls."""

import unittest
from math import gcd

from experiments.regulator_trace_controls import jacobi


class FirstPrimeJacobiComparisonTests(unittest.TestCase):
    def test_decisions_from_individual_signed_symbols(self):
        for n, endpoints, expected, first_zero in [
            (600550121, [20409, 18361, 19385, 19897, 20153, 20025,
                         19961, 19993, 20009, 20017, 20013, 20011],
             [1, 0, 0, 0, 1, 1, 0, 0, 0, 1, 1, 1], 20011),
            (101909, [2, 4, 8, 16, 32, 64, 128, 63, 95, 111, 103, 99, 101],
             [0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 1], 101),
        ]:
            with self.subTest(n=n):
                observations = {}
                holes = []
                total = 0
                wanted = set(endpoints)
                for t in range(1, max(wanted) + 1):
                    symbol = jacobi(t, n)
                    total += symbol
                    if symbol == 0:
                        holes.append(t)
                    if t in wanted:
                        observations[t] = (total - t) % 2
                self.assertEqual([observations[t] for t in endpoints], expected)
                self.assertEqual(holes, [first_zero])
                self.assertEqual(gcd(n, first_zero), first_zero)
