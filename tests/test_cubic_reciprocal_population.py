"""Compare coefficient fixed points in both fields with a third, cyclic model."""

from itertools import combinations
from math import gcd, lcm
import unittest

from tests.test_cubic_coefficient_population import count_at, moment


def envelope(k):
    return lcm(k * k - 1, k * k + k + 1)


def common_cyclic_counts(p, q):
    size = gcd(envelope(p), envelope(q))
    total = distinct = 0
    for a in range(size):
        for b in range(a, size):
            c = (-a - b) % size
            if c < b:
                continue
            roots = (a, b, c)
            if all(tuple(sorted(k * x % size for x in roots)) == roots for k in (p, q)):
                total += 1
                distinct += a < b < c
    return total, distinct


class CubicReciprocalPopulationTests(unittest.TestCase):
    def test_symmetric_fields_and_common_root_group(self):
        for p, q in combinations((2, 3, 5, 7, 11, 13, 17, 19), 2):
            left = count_at(p, q)[1:]
            right = count_at(q, p)[1:]
            self.assertEqual(left, right, (p, q))
            self.assertEqual(left, common_cyclic_counts(p, q), (p, q))
            self.assertEqual(left[0] - left[1], gcd(p - 1, q - 1))

    def test_a_triple_root_changes_coordinates_in_characteristic_three(self):
        self.assertEqual(count_at(2, 3)[1:], (1, 0))
        self.assertEqual(count_at(3, 2)[1:], (1, 0))
        for p, q, row in ((2, 3, 1), (3, 2, 0)):
            self.assertEqual(row, 3 % p)
            self.assertEqual(moment(row, row, q, p), row)
        self.assertEqual(count_at(6, 6), (21, 1, 0))

    def test_actual_square_numerators(self):
        for p, q in ((2, 11), (3, 11), (5, 13), (7, 11)):
            unrestricted, squarefree = count_at(p, q)[1:]
            self.assertEqual(count_at(p * q, p * q)[1:], (unrestricted**2, squarefree**2))


if __name__ == "__main__":
    unittest.main()
