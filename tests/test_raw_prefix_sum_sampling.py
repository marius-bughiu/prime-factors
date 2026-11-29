import unittest
from math import isqrt

from experiments.raw_prefix_sum_sampling import (
    COLLISIONS, control, differences, earliest_cutoff, panel, three_query_cutoff, winning_menu,
)


class RawPrefixSumSamplingTests(unittest.TestCase):
    def test_ordinary_primes_collide_until_the_reported_cutoff(self):
        for pairs, cutoff in zip(COLLISIONS, (17, 9, 7, 11, 11, 13, 15, 13)):
            with self.subTest(pairs=pairs):
                for p, q in pairs:
                    self.assertLess(p, q)
                    for value in (p, q):
                        self.assertTrue(all(value % i for i in range(2, isqrt(value)+1)))
                first, second = control(pairs, cutoff)
                self.assertNotEqual(first['sum_class'], second['sum_class'])
                self.assertEqual(first['bits'][:-1], second['bits'][:-1])
                self.assertEqual(first['symbol_or_gcd_scan_positions'], first['n']*cutoff//64)

    def test_minimum_number_and_earliest_query_can_differ(self):
        words = panel(1)
        gaps = differences(words)
        self.assertEqual(earliest_cutoff(gaps), 17)
        self.assertEqual(winning_menu(gaps), ([1, 5, 11, 17], 203))
        self.assertEqual(three_query_cutoff(words), 25)
        self.assertIsNone(three_query_cutoff(words, increasing=True))
        self.assertEqual(three_query_cutoff(panel(49)), 15)
        self.assertEqual(three_query_cutoff(panel(25), increasing=True), 25)

    def test_higher_public_bits_change_values_but_preserve_discriminators(self):
        low, high = panel(1), panel(449)
        self.assertEqual(set(low), set(high))
        self.assertNotEqual(low, high)
        self.assertEqual(differences(low), differences(high))
