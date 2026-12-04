"""Direct enumeration of positive ordered representations by x²+xy+y²."""

from itertools import combinations
from math import gcd, isqrt
import unittest


def representations(n):
    rows = []
    for y in range(1, isqrt(n // 3) + 1):
        discriminant = 4 * n - 3 * y * y
        trace = isqrt(discriminant)
        if trace * trace == discriminant and (trace - y) % 2 == 0:
            x = (trace - y) // 2
            if x >= y:
                rows.append((x, y))
    return rows


def readouts(n, first, second):
    x, y = first
    u, v = second
    return gcd(n, u * y - x * v), gcd(n, u * y + x * v + y * v)


class EisensteinNormSplit(unittest.TestCase):
    def test_examples(self):
        rows = representations(530683)
        self.assertEqual(rows, [(538, 291), (491, 346)])
        self.assertEqual(readouts(530683, *rows), (883, 601))
        self.assertEqual(601 * 883, 530683)
        self.assertEqual(representations(2257), [(47, 1), (43, 8)])
        self.assertEqual(readouts(2257, (47, 1), (43, 8)), (37, 61))
        self.assertEqual(readouts(2257, (47, 1), (1, 47)), (1, 2257))
        self.assertEqual(8 * pow(43, -1, 2257) % 2257, 30181 % 2257)
        self.assertEqual(readouts(147, (7, 7), (11, 2)), (21, 21))

    def test_all_pairs_in_small_norms(self):
        pairs_checked = 0
        for n in range(1, 12001):
            for first, second in combinations(representations(n), 2):
                pairs_checked += 1
                y, v = first[1], second[1]
                self.assertLess(y, v)
                self.assertLess(4 * n, 3 * (v * v - y * y)**2)
                for divisor in readouts(n, first, second):
                    self.assertTrue(1 < divisor < n)
                    self.assertEqual(n % divisor, 0)
        self.assertGreater(pairs_checked, 1000)
