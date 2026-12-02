"""Finite checks for correlations of parity rows at one fixed product."""

import unittest
from collections import Counter
from fractions import Fraction
from itertools import product
from math import gcd


def modular_rows(prime, remainder, sites):
    """Enumerate ordered endings, retaining the ordering in every coordinate."""
    for x in range(1, prime):
        y = remainder * pow(x, -1, prime) % prime
        yield tuple((j * x % prime + j * y % prime) % 2 for j in sites)


def two_site_counts(prime, remainder):
    frequencies = Counter(modular_rows(prime, remainder, (1, 3)))
    return tuple(frequencies[pair] for pair in product(range(2), repeat=2))


class LehmerPairCollisions(unittest.TestCase):
    def test_middle_third_fixed_and_averaged(self):
        for prime in (7, 13, 29, 53):
            n = prime - 1
            middle = {x for x in range(1, prime) if prime <= 3 * x < 2 * prime}
            self.assertEqual(len(middle), (2 * prime - 1) // 3 - (prime + 2) // 3 + 1)
            total_joint = 0
            total_collisions = 0
            for r in range(1, prime):
                n00, n01, n10, n11 = two_site_counts(prime, r)
                joint = n00 + n11 - n01 - n10
                area = sum(r * pow(x, -1, prime) % prime in middle for x in middle)
                self.assertEqual(joint, n - 4 * len(middle) + 4 * area)
                a = n - 2 * (n10 + n11)
                b = n - 2 * (n01 + n11)
                matches = n00**2 + n01**2 + n10**2 + n11**2
                self.assertEqual(4 * matches, n**2 + a**2 + b**2 + joint**2)
                total_joint += joint
                total_collisions += matches
            self.assertEqual(total_joint, (n - 2 * len(middle)) ** 2)
            self.assertGreaterEqual(
                4 * total_collisions * n, n**4 + (n - 2 * len(middle)) ** 4
            )

    def test_fair_marginals_can_collide_more_than_one_quarter(self):
        self.assertEqual(two_site_counts(53, 24), (18, 8, 8, 18))
        self.assertEqual(Fraction(2 * (18**2 + 8**2), 52**2), Fraction(97, 338))

    def test_ordered_hamming_moments_at_five_sites(self):
        sites = (1, 2, 3, 4, 5)
        rows = list(modular_rows(101, 1, sites))
        n = len(rows)
        distances = Counter(sum(a != b for a, b in zip(x, y)) for x in rows for y in rows)
        self.assertEqual([distances[d] for d in range(6)], [664, 1312, 3088, 3184, 1280, 472])
        mean = Fraction(sum(d * size for d, size in distances.items()), n**2)
        variance = Fraction(sum(d**2 * size for d, size in distances.items()), n**2) - mean**2
        signs = [tuple(1 - 2 * bit for bit in row) for row in rows]
        m = [Fraction(sum(row[i] for row in signs), n) for i in range(len(sites))]
        self.assertEqual(mean, sum(1 - x**2 for x in m) / 2)
        moment = Fraction(0)
        for i, j in product(range(len(sites)), repeat=2):
            b = Fraction(sum(row[i] * row[j] for row in signs), n)
            moment += (b**2 - m[i]**2 * m[j]**2) / 4
        self.assertEqual(variance, moment)
        self.assertLessEqual(Fraction(distances[0], n**2) * mean**2, variance)

    def test_continuous_square_wave_integrals(self):
        # Breakpoints of both square waves lie on this half-open partition.
        for a, b in product(range(1, 16), repeat=2):
            g = gcd(a, b)
            A, B = a // g, b // g
            cells = 2 * a * b // g
            integral = Fraction(sum(
                (-1) ** (2 * a * k // cells + 2 * b * k // cells) for k in range(cells)
            ), cells)
            predicted = Fraction(1, A * B) if A % 2 and B % 2 else 0
            self.assertEqual(integral, predicted)


if __name__ == "__main__":
    unittest.main()
