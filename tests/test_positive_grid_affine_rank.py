import unittest

from experiments.positive_grid_affine_rank import (
    affine_rank, census, evaluate, interpolate, make_panel, measured_control,
)


class PositiveGridAffineRankTests(unittest.TestCase):
    def test_arbitrary_labels_have_exactly_one_check(self):
        words = [3, 2, 1, 4]  # A translated basis, with the origin outside the four states.
        self.assertEqual(affine_rank(words), 3)
        for label in range(16):
            bits = [(label >> i) & 1 for i in range(4)]
            [solved], _ = interpolate(words, bits, 3, 1)
            exhaustive = [mask for mask in range(16)
                          if [evaluate([mask], 3, w) for w in words] == bits]
            self.assertEqual(exhaustive, [solved])
        labels = [7, 2, 5, 2]
        checks, _ = interpolate(words, labels, 3, 3)
        self.assertEqual([evaluate(checks, 3, w) for w in words], labels)

    def test_affine_dependence_and_precision(self):
        words = [0, 1, 2, 3]
        self.assertEqual(affine_rank(words), 2)
        with self.assertRaisesRegex(ValueError, 'singular'):
            interpolate(words, [0, 1, 2, 3], 3, 2)
        with self.assertRaisesRegex(ValueError, 'outside'):
            interpolate([0, 1], [0, 2], 1, 1)

    def test_zero_word_and_same_public_panel(self):
        pairs, words, checks, _ = make_panel(128, 121)
        self.assertEqual((pairs[0], words[0]), ((1, 121), 0))
        self.assertTrue(all(mask < 1 << 16 for mask in checks))
        controls = [measured_control(p, q, 128) for p, q in ((11, 139), (53, 181))]
        self.assertEqual([row['checks_including_constant_bit'] for row in controls], [checks, checks])
        self.assertEqual([row['measured_label'] for row in controls], [16, 12])
        self.assertEqual([row['shared_direct_positions'] for row in controls], [752, 4721])

    def test_compatible_word_count_and_acquisition_count(self):
        stats = census(64)
        self.assertEqual(stats['verified_affine_rank'], 8)
        self.assertEqual(stats['states_per_panel'], 9)
        self.assertEqual(stats['output_parity_checks'], 4)
        self.assertEqual(stats['lexicographic_labels_union_of_sites_min_max'], [6, 8])
        self.assertEqual(stats['setup_raw_model_cells'], 8*8*9)
