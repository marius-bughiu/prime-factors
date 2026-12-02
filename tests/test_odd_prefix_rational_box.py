"""Exact candidate comparisons on reduced rational slopes at prime widths."""

import unittest
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, combinations_with_replacement
from math import isqrt, prod


def labels_at_width(width, scale):
    labels = {}
    for x in range(1, width):
        z = x * scale % width
        labels[x] = Fraction(min(z, width - z), scale)
    return labels


def normalized(width, pair, j):
    return sum(j * x % width for x in pair) % 2


def two_sites(width, scale, labels):
    """Select the phase isolating the smallest denominator at the largest numerator."""
    maximum = max(f.numerator for f in labels)
    denominators = sorted({f.denominator for f in labels if f.numerator == maximum})
    modulus = prod(denominators)
    phase = (1 + denominators[0]) * pow(maximum, -1, modulus) % modulus
    last_below = (width - 1) // maximum
    j = last_below - (last_below - width * phase) % (2 * scale)
    return j, j + 2 * scale


class OddPrefixRationalBoxTests(unittest.TestCase):
    def test_repeated_maximum_selects_second_site(self):
        width, scale = 2029, 6
        left, right = (1021, 1353), (1357, 1015)
        all_labels = labels_at_width(width, scale)
        labels = [all_labels[x] for x in (*left, *right)]
        self.assertEqual(labels, [Fraction(13, 2), Fraction(1, 3), Fraction(13, 3), Fraction(1, 2)])
        self.assertEqual(prod(left) % width, prod(right) % width)
        self.assertEqual(two_sites(width, scale, labels), (147, 159))
        self.assertEqual(width - 2 * scale * 13**2, 1)
        self.assertEqual([(normalized(width, left, j), normalized(width, right, j)) for j in (147, 159)],
                         [(1, 1), (0, 1)])
        self.assertTrue(all(normalized(width, left, j) == normalized(width, right, j) for j in range(159)))

    def test_all_qualifying_rows_through_width_193(self):
        counts = Counter()
        for d in range(7, 194, 2):
            if any(d % n == 0 for n in range(3, isqrt(d) + 1, 2)):
                continue
            cutoff = (d + 2) // 3
            # One bit per physical site. The xor of two columns is the actual normalized word.
            columns = {x: sum(((j * x % d) % 2) << (j - 1) for j in range(1, cutoff + 1))
                       for x in range(1, d)}
            for s in range(1, (d - 1) // 6 + 1):
                labels = labels_at_width(d, s)
                valid = [x for x, f in labels.items() if f.numerator <= 3 or 2 * s * f.numerator**2 <= d]
                by_product = defaultdict(list)
                for a, b in combinations_with_replacement(valid, 2):
                    # For a<=b the sorted simultaneous negative is (d-b,d-a).
                    if (a, b) <= (d - b, d - a):
                        by_product[a * b % d].append((a, b))
                for rows in by_product.values():
                    for left, right in combinations(rows, 2):
                        a, b = left
                        c, e = right
                        gap = columns[a] ^ columns[b] ^ columns[c] ^ columns[e]
                        self.assertNotEqual(gap, 0, (d, s, left, right))
                        four = [labels[x] for x in (*left, *right)]
                        maximum = max(f.numerator for f in four)
                        counts['comparisons'] += 1
                        if len(set(four)) < 4:
                            counts['repeated_label'] += 1
                        elif maximum <= 3:
                            self.assertNotEqual(gap % (1 << (2 * s)), 0)
                            counts['small_distinct'] += 1
                        else:
                            j, next_j = two_sites(d, s, four)
                            self.assertTrue(0 < j < next_j <= d // 3)
                            self.assertNotEqual((gap >> (j - 1)) & 1, (gap >> (next_j - 1)) & 1)
                            counts['large_distinct'] += 1
        self.assertEqual(dict(counts), {
            'comparisons': 30466,
            'repeated_label': 6090,
            'small_distinct': 23330,
            'large_distinct': 1046,
        })


if __name__ == "__main__":
    unittest.main()
