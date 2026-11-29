import unittest
from collections import Counter
from itertools import product
from math import isqrt

from experiments.ninth_prefix_stopping import direct, study_width


class NinthPrefixStoppingTests(unittest.TestCase):
    def test_width_128_histogram_by_direct_pair_comparisons(self):
        # Compare each ordered pair to all pairs on its public remainder.
        # The latest first difference from a different answer is the earliest
        # numerator at which the target is unique.
        panels = {}
        for p, q in product(range(1, 128, 2), repeat=2):
            n = p*q
            if n%8 != 1:
                continue
            readings = [((j*n//128 - j*p//128 - j*q//128) % 2) for j in range(1, 16)]
            total = p+q if (p+q)%8 == 2 else -p-q
            panels.setdefault(n%128, []).append((readings, total%32))
        counts = Counter()
        for rows in panels.values():
            for bits, target in rows:
                last = max(next(i for i, (a,b) in enumerate(zip(bits, other), 1) if a != b)
                           for other, rival in rows if target != rival)
                counts[last] += 1
        self.assertEqual([counts[j] for j in range(16)], study_width(128)['by_last_numerator'])

    def test_direct_scans_stop_at_different_numerators(self):
        for p, q, last in ((29, 37, 5), (17, 41, 8), (3, 1283, 15)):
            result = direct(p, q)
            self.assertEqual(result['last_numerator'], last)
            self.assertEqual(result['positions'], last*p*q//128)
            total = p+q
            self.assertEqual(result['signed_sum'], (total if total%8 == 2 else -total)%32)

    def test_comparison_counts_include_the_successful_midpoint(self):
        p, q = 523, 1019
        n = p*q
        self.assertEqual(direct(p, q)['positions'], 12490)
        first = isqrt(n-1)+1
        success = (p+q)//2
        self.assertEqual(success-first+1, 41)
        self.assertEqual(success**2-n, ((q-p)//2)**2)
