from collections import Counter, defaultdict
from fractions import Fraction
import unittest

from experiments.ninth_prefix_stopping import panel


class NinthPrefixPredictionErrorTests(unittest.TestCase):
    def test_optimal_scores_and_misclassifications_at_four_widths(self):
        for width in (64, 128, 256, 512):
            loss = errors = 0
            mask = (1 << (width//9))-1
            for n in range(1, width, 8):
                classes = defaultdict(Counter)
                for bits, s in panel(n, width):
                    classes[bits & mask][s//16] += 1
                for counts in classes.values():
                    low, high = counts[0], counts[1]
                    mean = Fraction(high, low+high)
                    loss += low*mean**2 + high*(1-mean)**2
                    errors += min(low, high)
            self.assertEqual(loss, Fraction(4, 3))
            self.assertEqual(errors, 2)
