import unittest
from math import isqrt

from experiments.all_width_native_endings import (
    CONTROLS, WIDTHS, census, floor_bits, leading_word, native_control, orbit, pascal_word,
    sample_indices, subset_word,
)


class AllWidthNativeEndingsTests(unittest.TestCase):
    def test_positive_square_indices_and_pascal_inverse(self):
        for width in WIDTHS:
            for n in range(1, width, 8):
                for index, b in enumerate(sample_indices(n, width)):
                    self.assertEqual((n*b)**2//16 % (width//8), index)
                    self.assertIn(b % 8, (1, 7))
                    self.assertLess(b, width//2)
        for word in range(256):
            bits = [(word >> i) & 1 for i in range(8)]
            actual = pascal_word(bits)
            self.assertEqual(actual, subset_word(bits))
            self.assertEqual(word, subset_word([(actual >> i) & 1 for i in range(8)]))

    def test_every_shortened_collision_is_diagonal(self):
        for width in WIDTHS:
            d = width//8
            stats = census(width)
            self.assertEqual(stats['distinct_full_classes'], d*d+d)
            self.assertEqual(stats['distinct_classes_without_last_bit'], d*d)
            self.assertEqual(stats['diagonal_orbit_mergers_without_last_bit'], d)
            self.assertEqual(stats['off_diagonal_four_member_orbits'], d*d-d)
        self.assertEqual(orbit(5, 13, 16), {(5, 13), (13, 5), (11, 3), (3, 11)})

    def test_width_128_last_only_in_projected_bits(self):
        first, second = (native_control(p, q, (128,)) for p, q in ((11, 139), (53, 181)))
        self.assertEqual(first['n'] % 128, second['n'] % 128)
        one, two = first['widths'][0], second['widths'][0]
        self.assertEqual((one['leading_word'], two['leading_word']), (41039, 8271))
        self.assertEqual(one['leading_word'] ^ two['leading_word'], 1 << 15)
        self.assertEqual(one['precision_bits'], 74)
        self.assertNotEqual(first['native_sum_at_zero'], second['native_sum_at_zero'])

    def test_controls_are_prime_and_divisibility_is_enforced(self):
        for p, q, widths in CONTROLS:
            self.assertLess(p, q)
            self.assertTrue(all(value % j for value in (p, q) for j in range(2, isqrt(value)+1)))
            self.assertTrue(widths)
        with self.assertRaises(ArithmeticError):
            leading_word([1], 1)
        with self.assertRaises(ValueError):
            leading_word([0], 2)
        self.assertEqual(floor_bits(1, 1, 8, [1]), [0])
        self.assertEqual(floor_bits(5, 5, 8, [1]), [1])
