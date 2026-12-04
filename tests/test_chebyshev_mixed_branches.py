"""Direct branch comparisons, without powers or orders in an extension field."""

from itertools import combinations
from math import gcd
import unittest


def branches(x, n):
    def two(y):
        return (y*y-2) % n

    def three(y):
        return (y*y*y-3*y) % n

    return [x, two(x), three(x), two(two(x)), three(two(x)), three(three(x))]


class ChebyshevMixedBranchesTests(unittest.TestCase):
    def test_mixing_and_comparing_separate_paths_really_add_possibilities(self):
        # The two one-step branches can meet without returning to their start.
        self.assertEqual(branches(3, 11)[:3], [3, 7, 7])
        # Each pure two-step path has no repeat, but the mixed path returns to 3.
        vals = branches(3, 29)
        self.assertEqual(([vals[i] for i in (0, 1, 3)], [vals[i] for i in (0, 2, 5)]),
                         ([3, 7, 18], [3, 18, 7]))
        self.assertEqual(vals[4], 3)

    def test_sharp_local_and_full_semiprime_enumeration(self):
        p, q = 137, 173
        exceptional = {}
        for ell in (p, q):
            exceptional[ell] = [x for x in range(ell) if len(set(branches(x, ell))) < 6]
        self.assertEqual(exceptional[p], [0, 1, 2, 31, 106, 135, 136])
        self.assertEqual(exceptional[q], [0, 1, 2, 171, 172])
        self.assertEqual(2*len(exceptional[p]), (p-1)//17 + (p+1)//23)
        n = p*q
        either = proper = 0
        for x in range(n):
            gcds = [gcd(a-b, n) for a, b in combinations(branches(x, n), 2)]
            either += any(g > 1 for g in gcds)
            proper += any(1 < g < n for g in gcds)
        self.assertEqual(either, n-(p-len(exceptional[p]))*(q-len(exceptional[q])))
        self.assertEqual((either, proper), (1861, 1856))


if __name__ == "__main__":
    unittest.main()
