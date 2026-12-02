"""Enumerate the two-power witness counts on bounded prime pairs."""
import unittest
from math import gcd


class FermatPassTest(unittest.TestCase):
    def test_exact_unit_kernels(self):
        for p, q in [(5, 7), (7, 13), (11, 19), (17, 29), (19, 31)]:
            n, g = p*q, gcd(p-1, q-1)
            passing = [a for a in range(1, n) if pow(a, n-1, n) == 1]
            self.assertEqual(len(passing), g*g)
            for e in range(1, n):
                if (n-1) % e == 0:
                    hits = sum(pow(a, e, n) != 1 for a in passing)
                    self.assertEqual(hits, g*g-gcd(e, g)**2)

    def test_selected_sum_lane(self):
        n = 35_851_037
        exponent = n-1
        self.assertEqual(pow(2, exponent, n), 1)
        self.assertEqual(pow(2, exponent//2, n), n-1)
        residues = [pow(2, exponent//r, n) for r in (13, 47)]
        self.assertEqual(residues, [10_577_767, 29_133_459])
        self.assertEqual([gcd(v-1, n) for v in residues], [1, 1])
        self.assertEqual([s for s in range(8192, 16384) if (s-n-1) % (13*47)**2 == 0],
                         [12_222])
