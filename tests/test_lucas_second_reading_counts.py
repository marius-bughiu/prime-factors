"""Replay both composite readings and count actual gcd values."""

from collections import Counter
from itertools import product
from math import gcd
import unittest

from tests.test_variable_lucas_readout import jacobi, lucas


def expected_cells(p, q, j):
    sizes = Counter()
    for s, t in product((1, -1), repeat=2):
        g = gcd(p - s, q - t)
        first = (g - 1) // 2
        second = (gcd(g, j) - 1) // 2
        for prime_hit, p_count in ((1, first - second), (p, second)):
            for other_hit, q_count in ((1, first - second), (q, second)):
                sizes[s, t, prime_hit * other_hit] = p_count * q_count
    return sizes


def readings(p, q, trace, indices):
    n = p * q
    counts = {j: Counter() for j in indices}
    valid = 0
    for norm in range(n):
        disc = trace * trace - 4 * norm
        if gcd(norm * disc, n) != 1:
            continue
        valid += 1
        if lucas(trace, norm, n - jacobi(disc, n), n) != 0:
            continue
        s, t = jacobi(disc, p), jacobi(disc, q)
        for j in counts:
            observed = gcd(n, lucas(trace, norm, j, n))
            counts[j][s, t, observed] += 1
    return valid, counts


class LucasSecondReadingCountsTests(unittest.TestCase):
    def test_arbitrary_positive_second_indices(self):
        for p, q in ((3, 5), (7, 13), (11, 17), (13, 19)):
            n = p * q
            indices = (1, 2, 3, 6, 12, 17, n - 1, n + 1)
            for trace in (-4, 1, 2):
                valid, observed = readings(p, q, trace, indices)
                self.assertEqual(valid, (p - 2) * (q - 2))
                for j, cells in observed.items():
                    self.assertEqual(cells, +expected_cells(p, q, j))

    def test_all_norms_of_gap_example(self):
        p, q, j = 149, 251, 7480
        valid, observed = readings(p, q, 1, (j,))
        actual = observed[j]
        self.assertEqual(valid, 36603)
        self.assertEqual(sum(actual.values()), 581)
        self.assertEqual(actual, +expected_cells(p, q, j))
        public_negative = {
            outcome: actual[-1, 1, outcome] + actual[1, -1, outcome]
            for outcome in (1, p, q, p * q)
        }
        self.assertEqual(public_negative, {1: 400, p: 80, q: 80, p * q: 17})
        self.assertEqual((jacobi(13, p), jacobi(13, q)), (-1, 1))
        self.assertEqual(gcd(p * q, lucas(1, -3, j, p * q)), 1)


if __name__ == "__main__":
    unittest.main()
