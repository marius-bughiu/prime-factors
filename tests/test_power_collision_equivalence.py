"""Compare complete collision partitions and gcd readings without using a factor oracle."""

import unittest
from itertools import combinations
from math import gcd


def partition(values):
    groups = {}
    for i, value in enumerate(values):
        groups.setdefault(value, []).append(i)
    return {tuple(indices) for indices in groups.values()}


class PowerCollisionEquivalenceTest(unittest.TestCase):
    def test_exact_local_classes(self):
        for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31):
            previous = {}
            for e in range(1, 2*p):
                signature = partition(pow(i, e, p) for i in range(p))
                g = gcd(e, p-1)
                if g in previous:
                    self.assertEqual(signature, previous[g])
                else:
                    self.assertNotIn(signature, previous.values())
                    previous[g] = signature

    def test_all_residue_pairs_at_35(self):
        n = 35
        for exponent in (1, 2, 3, 6, 8, 24):
            ordinary = [pow(a, exponent, n) for a in range(n)]
            scaled = [pow(a, exponent*n**3, n) for a in range(n)]
            for a, b in combinations(range(n), 2):
                self.assertEqual(gcd(ordinary[a]-ordinary[b], n), gcd(scaled[a]-scaled[b], n))

    def test_partial_match_and_unbalanced_exception(self):
        n, e = 667, 1337
        residues = [tuple(pow(a, e*n**s, n) for a in (3, 2)) for s in range(3)]
        self.assertEqual(residues, [(568, 133), (41, 650), (75, 394)])
        self.assertEqual([gcd(x-y, n) for x, y in residues], [29]*3)
        self.assertEqual(gcd(4-1, 21), 3)
        self.assertEqual(gcd(pow(4, 21, 21)-1, 21), 21)
