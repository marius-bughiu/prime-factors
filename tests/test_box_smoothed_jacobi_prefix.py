import itertools
import unittest
from collections import Counter

from experiments.box_smoothed_jacobi_prefix import box_weights, measure


class BoxSmoothedJacobiPrefixTests(unittest.TestCase):
    def test_translation_distribution(self):
        counts, cells = box_weights(4, 3)
        oracle = Counter(map(sum, itertools.product(range(4), repeat=3)))
        self.assertEqual(counts, [oracle[j] for j in range(10)])
        self.assertEqual(cells, 4+7+10)

    def test_both_gauss_phases_and_empty_full_intervals(self):
        for n, length, value in ((697, 0, 0), (899, 899, 0), (899, 621, 13), (697, 302, -1)):
            with self.subTest(n=n, length=length):
                self.assertEqual(measure(n, length)['value'], value)
