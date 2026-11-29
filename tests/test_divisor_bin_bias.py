import unittest
from fractions import Fraction
from math import gcd

from experiments import divisor_bin_bias as bias


def sigma(n):
    return sum(d for d in range(1, n+1) if n % d == 0)


class DivisorBinBiasTests(unittest.TestCase):
    def test_weights_use_only_product_residues(self):
        self.assertEqual(bias.rules(437), bias.rules(3713))
        for n in range(1, 157):
            if gcd(n, 78) == 1:
                rules = bias.rules(n)
                self.assertEqual(bias.gain(n, rules['opposite_13']), 7)
                self.assertEqual(bias.gain(n, rules['periods_13_26']), 21)
        with self.assertRaises(ValueError):
            bias.rules(13*17)

    def test_reference_matches_every_degree_without_using_prime_status(self):
        for cutoff in (0, 1, 12, 97):
            for m in (1, 5, 12, 13, 26):
                for r in range(m):
                    if gcd(m, r) != 1:
                        continue
                    expected = 0
                    for d in range(1, cutoff+1):
                        if d % m == r:
                            h, u = bias.wheel_part(d)
                            expected += sigma(h)*(u+1 if u != 1 else 1)
                    self.assertEqual(bias.reference_mass(cutoff, m, r)[0], expected)

    def test_nonzero_error_can_round_to_the_true_sum(self):
        observations, _ = bias.evaluate((77, 437))
        row = bias.score(77, observations[77]['opposite_13'], (7, 11))
        self.assertEqual((row['gain'], row['centered_other'], row['estimate']), (7, -5, Fraction(121, 7)))
        self.assertEqual(bias.summary([row])['unique_nearest_even_correct'], 1)
        historic = bias.score(437, observations[437]['historical_13_12'], (19, 23))
        self.assertEqual((historic['gain'], historic['raw_other'], historic['centered_other']), (7, 0, 1244))
        self.assertEqual(bias.summary([historic])['unique_nearest_even_correct'], 0)

    def test_zero_gain_and_tied_rounding_are_separate_from_unique_success(self):
        readings = dict(composite=200, centered=19, gain=0)
        self.assertIsNone(bias.score(77, readings, (7, 11))['estimate'])
        readings['gain'] = 1
        r = bias.summary([bias.score(77, readings, (7, 11))])
        self.assertEqual((r['nearest_even_tie_at_true_sum'], r['unique_nearest_even_correct']), (1, 0))
