"""Both branches of the partial-grid frequency guarantee on a selected product."""

import json
import unittest
from fractions import Fraction

from experiments.odd_grid_coarse_locator import RECEIPT, rounded_interval, study


class OddGridCoarseLocatorTest(unittest.TestCase):
    def test_signed_scan_and_frequency_cells(self):
        replay = study()
        self.assertEqual(replay, json.loads(RECEIPT.read_text()))
        self.assertEqual(replay['signed_prefix_totals'][-1], 177)
        self.assertEqual(replay['shared_scan']['signed_jacobi_evaluations'], 146_616)
        short, long = replay['observations']
        self.assertEqual(short['raw'], long['raw'][:12])
        self.assertEqual(short['label_check']['near_zero_ending_residues'], [20_011])
        self.assertEqual(long['label_check']['near_zero_ending_residues'], [])
        self.assertEqual((long['kept_bins'], long['exact_phase_indices']), (2_951, 47_217))
        self.assertEqual(long['conservative_slots_before_clipping'], 53_118)
        self.assertTrue(long['label_check']['alternatives']['difference']['retained'])
        self.assertFalse(long['label_check']['alternatives']['sum']['retained'])

    def test_unresolved_interval(self):
        with self.assertRaises(ArithmeticError):
            rounded_interval(Fraction(-1, 200), Fraction(1, 200), 256)
