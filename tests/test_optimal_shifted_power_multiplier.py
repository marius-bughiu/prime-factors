"""Count actual gcds at every unit base and compare them with the multiplier theorem."""

import unittest
from collections import Counter
from fractions import Fraction
from itertools import combinations
from math import gcd


def gcd_histogram(n, units, k):
    exponent = (n - 1) * k
    return Counter(gcd(pow(base, exponent, n) - 1, n) for base in units)


class OptimalShiftedPowerMultiplierTests(unittest.TestCase):
    def test_all_prime_pairs_through_nineteen(self):
        primes = (2, 3, 5, 7, 11, 13, 17, 19)
        multipliers_checked = base_evaluations = 0
        for p, q in combinations(primes, 2):
            n = p*q
            units = [u for u in range(1, n) if gcd(u, n) == 1]
            g = gcd(p - 1, q - 1)
            r, s = (p - 1)//g, (q - 1)//g
            self.assertEqual(gcd(r, s), 1)
            observed = {}
            for k in range(1, r*s + 1):
                with self.subTest(p=p, q=q, k=k):
                    counts = gcd_histogram(n, units, k)
                    a, b = g*gcd(k, r), g*gcd(k, s)
                    self.assertEqual(counts[p], a*(q - 1 - b))
                    self.assertEqual(counts[q], (p - 1 - a)*b)
                    self.assertEqual(counts[n], a*b)
                    self.assertEqual(counts[1], (p - 1 - a)*(q - 1 - b))
                    observed[k] = Fraction(counts[p] + counts[q], len(units))
                    if k % r and k % s:
                        self.assertLessEqual(observed[k], Fraction(1, 2))
            best = max(observed.values())
            self.assertEqual(best, Fraction(s - 1, s))
            self.assertEqual({k for k, rate in observed.items() if rate == best},
                             {k for k in observed if k % r == 0 and gcd(k, s) == 1})
            multipliers_checked += len(observed)
            base_evaluations += len(observed)*len(units)
        self.assertEqual((multipliers_checked, base_evaluations), (391, 50104))

    def test_smallest_product(self):
        self.assertEqual(gcd_histogram(6, (1, 5), 1), {2: 1, 6: 1})
        self.assertEqual(gcd_histogram(6, (1, 5), 2), {6: 2})

    def test_fixture_attaining_both_sides_and_full_overlap(self):
        p, q = 127, 307
        n = p*q
        units = [u for u in range(1, n) if gcd(u, n) == 1]
        self.assertEqual(len(units), 38556)
        expectations = {
            1: {1: 31104, p: 5184, q: 1944, n: 324},
            7: {p: 36288, n: 2268},
            17: {q: 33048, n: 5508},
            119: {n: 38556},
        }
        for k, expected in expectations.items():
            with self.subTest(k=k):
                self.assertEqual(gcd_histogram(n, units, k), expected)
        self.assertEqual([gcd(pow(2, (n - 1)*k, n) - 1, n) for k in expectations],
                         [1, p, q, n])


if __name__ == "__main__":
    unittest.main()
