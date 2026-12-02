"""Exact controls for finding rational scales from four supplied ending residues."""

import unittest
from fractions import Fraction
from itertools import combinations, combinations_with_replacement, product
from math import lcm, prod


def denominators(x, d):
    """Ordinary Euclidean convergents of x/d, stopping at its exact rational value."""
    older, current = 1, 0
    values = []
    while d:
        quotient, remainder = divmod(x, d)
        older, current = current, older + quotient * current
        values.append(current)
        x, d = d, remainder
    return values


def label(d, s, x):
    residue = s * x % d
    return Fraction(min(residue, d - residue), s)


class RationalScaleSearchTests(unittest.TestCase):
    def test_large_scale_reduces_at_million_width(self):
        d = 1000003
        xs = (500008, 666669, 666673, 500002)
        menus = [denominators(x, d) for x in xs]
        self.assertEqual([menu[2] for menu in menus], [2, 3, 3, 2])
        self.assertEqual([len(menu) for menu in menus], [6, 4, 7, 4])
        # Every scale for the tested full rational criteria obeys 6s<d.
        trimmed = [{v for v in menu if 6 * v < d} for menu in menus]
        self.assertEqual(prod(map(len, trimmed)), 48)
        scales = {lcm(*vs) for vs in product(*trimmed) if 6 * lcm(*vs) < d}
        self.assertEqual(scales, {1, 2, 3, 6, 76921, 76923, 76924, 153842, 153846})
        for s in (6, 6000):
            self.assertEqual([label(d, s, x) for x in xs],
                             [Fraction(13, 2), Fraction(1, 3), Fraction(13, 3), Fraction(1, 2)])

    def test_short_scales_keep_all_labels(self):
        comparisons = 0
        proper_divisors = 0
        for d in (7, 11, 13, 19, 31, 47, 59):
            menus = {x: set(denominators(x, d)) for x in range(1, d)}
            labels = {(s, x): label(d, s, x) for s in range(1, d // 2 + 1) for x in range(1, d)}
            for s in range(1, d // 2 + 1):
                valid = [x for x in range(1, d) if 2 * s * labels[s, x].numerator < d]
                # Check both signs individually, even when only one sign represents the reduced fraction.
                for x in valid:
                    self.assertIn(labels[s, x].denominator, menus[x])
                by_product = {}
                for a, b in combinations_with_replacement(valid, 2):
                    if (a, b) <= (d-b, d-a):
                        by_product.setdefault(a*b % d, []).append((a, b))
                for rows in by_product.values():
                    for first, second in combinations(rows, 2):
                        xs = (*first, *second)
                        old_labels = [labels[s, x] for x in xs]
                        t = lcm(*(f.denominator for f in old_labels))
                        self.assertEqual(s % t, 0)
                        self.assertEqual([labels[t, x] for x in xs], old_labels)
                        comparisons += 1
                        proper_divisors += t < s
        self.assertEqual((comparisons, proper_divisors), (15098, 864))


if __name__ == "__main__":
    unittest.main()
