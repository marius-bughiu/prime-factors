import unittest
from fractions import Fraction
from itertools import combinations, product

from experiments.affine_product_census import Line, best_line, eligible_pairs, score


def feasible(subset, radius):
    """Eliminate the intercept via every pair of closed error intervals."""
    if len(subset) <= 1:
        return True
    bounds = [(Fraction(v-y-2*radius, x-n), Fraction(v-y+2*radius, x-n))
              for (n, y), (x, v) in combinations(sorted(subset), 2)]
    return max(lo for lo, _ in bounds) <= min(hi for _, hi in bounds)


def brute_max(points, radius):
    for n in range(len(points), 0, -1):
        if any(feasible(subset, radius) for subset in combinations(points, n)):
            return n


class AffineProductCensusTests(unittest.TestCase):
    def test_exact_subset_oracle(self):
        for heights in product((-3, 0, 4), repeat=4):
            points = list(zip((5, 8, 17, 31), heights))
            for radius in (0, 1, 2):
                line, actual = best_line(points, radius)
                self.assertEqual(actual, brute_max(points, radius))
                self.assertEqual(score(line, points, radius), actual)

    def test_touching_edges_and_large_denominators(self):
        # All three fit only when the positive and negative extremes tie.
        self.assertEqual(best_line([(0, 0), (1, 2), (2, 0)], 1), (Line(0, 1), 3))
        points = [(0, 0), (2**60, 2), (2**60+1, 1), (2**61+3, -4)]
        for radius in (0, 1):
            self.assertEqual(best_line(points, radius)[1], brute_max(points, radius))
        self.assertEqual(best_line([(7, -4)], 1), (Line(0, -3), 1))
        with self.assertRaises(ValueError):
            best_line([(7, 0), (7, 1)], 1)

    def test_smallest_complete_population(self):
        pairs = eligible_pairs(7)
        self.assertEqual(len(pairs), 42)
        for a, b, expected in ((1, 1, 29), (3, 2, 18)):
            points = [(p*q, a*p+b*q) for p, q in pairs]
            self.assertEqual(best_line(points, 1)[1], expected)
            line = Line(Fraction(a, 127), Fraction(b*127))
            self.assertEqual(score(line, points, 0), 12)
