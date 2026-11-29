import unittest
from math import isqrt

from experiments.delayed_grid_separation import (
    MEASURED, census, cumulative_masks, direct_control, earliest_index, predicted, site_menus,
)


class DelayedGridSeparationTests(unittest.TestCase):
    def test_every_slope_and_both_parities(self):
        for size in (16, 32, 48):
            for a in range(9):
                p, q = 1+a*size, 1+(8-a)*size
                width = 8*size
                self.assertEqual(p*q % width, 1)
                for b in range(width//2):
                    three_floors = b*p*q//width + b*p//width + b*q//width
                    self.assertEqual(predicted(size, a, b), three_floors % 2)

    def test_genuine_products_and_even_numerator_exception(self):
        for slope, p, q in MEASURED:
            self.assertLess(p, q)
            self.assertTrue(all(x % j for x in (p, q) for j in range(2, isqrt(x)+1)))
            self.assertEqual(p*q % 128, 1)
        self.assertNotEqual(predicted(16, 3, 2), predicted(16, 4, 2))
        self.assertTrue(all(predicted(16, 1, b) == predicted(16, 3, b) for b in range(0,64,2)))
        word, row = direct_control(3, 47, 79)
        self.assertEqual(row['max_shared_direct_positions'], 1827)
        self.assertEqual((word >> (49-1)) & 1, 0)

    def test_matching_product_and_sum_sign_at_modulus_4096(self):
        first = (17, 2801)
        second = (337, 433)
        self.assertEqual(first[0]*first[1] % 4096, second[0]*second[1] % 4096)
        self.assertEqual((sum(first), sum(second)), (2818, 770))
        self.assertEqual(sum(first) % 8, sum(second) % 8)
        left, _ = direct_control(1, *first)
        right, _ = direct_control(3, *second)
        self.assertEqual(left % (1 << 16), right % (1 << 16))
        self.assertNotEqual((left >> 16) & 1, (right >> 16) & 1)

    def test_conjectured_threshold_is_not_uniform_at_smaller_widths(self):
        small = census(64)['menus']
        self.assertEqual(small['positive']['earliest_panel_max'], 31)
        self.assertGreater(small['positive']['earliest_panel_max'], 3*(64//8)+1)
        large = census(128)['menus']
        self.assertEqual([large[m]['earliest_panel_max'] for m in site_menus(128)], [49, 51, 33, 17])

    def test_full_menu_can_still_have_collisions(self):
        with self.assertRaisesRegex(ArithmeticError, 'entire menu'):
            earliest_index([0, 1 << 5], cumulative_masks([1, 3, 5]))
