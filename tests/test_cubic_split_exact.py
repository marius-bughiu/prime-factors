"""Enumerate triples directly, including exponents that shrink the group."""
import math
import unittest
from collections import Counter


def split_counts(p, exponent):
    counts = Counter()
    for x in range(1, p):
        for y in range(x + 1, p):
            z = pow(x*y, -1, p)
            if z <= y:
                continue
            triple = (x, y, z)
            image = tuple(pow(a, exponent, p) for a in triple)
            if sorted(image) == list(triple):
                counts[sum(a != b for a, b in zip(triple, image))] += 1
    return tuple(counts[i] for i in (0, 2, 3))


def expectation(p, q):
    m = p-1
    g = math.gcd(m, q-1)
    h = math.gcd(m, q*q-1)
    j = math.gcd(m, q*q+q+1)
    t = math.gcd(g, 3)
    return ((g*g-3*g+2*t)//6, (h-g)//2, (j-t)//3)


class CubicSplitExactTests(unittest.TestCase):
    def test_all_exponents_in_small_fields(self):
        for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31):
            for q in range(1, 2*p + 1):
                self.assertEqual(split_counts(p, q), expectation(p, q), (p, q))

    def test_all_three_types_at_one_prime_pair(self):
        self.assertEqual(split_counts(113, 137), (7, 4, 2))
        self.assertEqual(split_counts(157, 211), (4, 3, 12))
