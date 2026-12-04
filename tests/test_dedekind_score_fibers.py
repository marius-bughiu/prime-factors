"""Compare Dedekind score fibers with direct integer sawtooth sums."""
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations
from math import gcd
import unittest


def sawtooth_score(a, n):
    # Each nonzero sawtooth value is its centered numerator divided by 2n.
    total = sum((2*k - n) * (2*(a*k % n) - n) for k in range(1, n))
    return Fraction(3*total, n*n)


def fractional_groups(n):
    groups = defaultdict(list)
    for a in range(1, n):
        if gcd(a, n) == 1:
            score = sawtooth_score(a, n)
            groups[score % 1].append((a, score))
    return groups


class DedekindScoreFiberTests(unittest.TestCase):
    def test_fractional_histograms_and_local_signs(self):
        for p, q in combinations((3, 5, 7, 11, 13, 17, 19, 23), 2):
            n = p*q
            groups = fractional_groups(n)
            expected_counts = {1: 4, 2: p + q - 6, 4: (p - 3)*(q - 3)//4}
            actual_counts = Counter(map(len, groups.values()))
            self.assertEqual(actual_counts, {size: count for size, count in expected_counts.items() if count})
            self.assertEqual(4*len(groups), (p + 1)*(q + 1))
            for fractional, entries in groups.items():
                for a, _ in entries:
                    self.assertEqual(fractional, Fraction((a + pow(a, -1, n)) % n, n))
                    shared = gcd(a*a - 1, n)
                    self.assertEqual(len(entries), 1 if shared == n else 4 if shared == 1 else 2)

    def test_short_gaps_and_exact_pairs(self):
        for p, q in ((3, 11), (5, 7), (7, 11), (11, 13), (13, 31)):
            n = p*q
            groups = fractional_groups(n)
            for entries in groups.values():
                scores = dict(entries)
                self.assertLessEqual(sum(a <= p for a, _ in entries), 1)
                for a, s in entries:
                    self.assertEqual(scores[pow(a, -1, n)], s)
                for (a, _), (b, _) in combinations(entries, 2):
                    if b - a < p:
                        self.assertEqual(a*b % n, 1)

    def test_two_different_outcomes_at_the_sharp_gap(self):
        n = 403
        self.assertEqual(n, 13*31)
        groups = fractional_groups(n)
        merged = dict(groups[sawtooth_score(28, n) % 1])
        split = dict(groups[sawtooth_score(121, n) % 1])
        self.assertEqual(merged, dict.fromkeys((28, 41, 59, 72), Fraction(5742, 403)))
        self.assertEqual(split, {10: Fraction(15042, 403), 121: Fraction(15042, 403),
                                 134: Fraction(-52662, 403), 400: Fraction(-52662, 403)})
        self.assertEqual(split[121] - split[134], 168)
        for a, b in ((28, 41), (121, 134)):
            self.assertEqual(b - a, 13)
            self.assertNotEqual(a*b % n, 1)
        partitions = Counter(len({s for _, s in group}) for group in groups.values() if len(group) == 4)
        self.assertEqual(partitions, {1: 20, 2: 50})


if __name__ == "__main__":
    unittest.main()
