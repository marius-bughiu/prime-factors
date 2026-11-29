from itertools import combinations
from math import isqrt
import unittest

from experiments.three_dyadic_prefix_menus import MENUS, census, direct_control


class ThreeDyadicPrefixMenusTest(unittest.TestCase):
    def test_cutoffs_and_counts(self):
        rows = [census(width) for width in MENUS]
        self.assertEqual([row['first_sufficient_numerator'] for row in rows], [9, 18, 35])
        self.assertEqual([row['unordered_factor_residue_pairs'] for row in rows], [144, 544, 2112])
        self.assertEqual([row['minimum_readings_at_this_cutoff'] for row in rows[:2]], [4, 4])

    def test_actual_small_products_resolve_with_the_selected_sites(self):
        primes = [p for p in range(5, 80) if all(p % d for d in range(2, isqrt(p)+1))]
        for width, sites in MENUS.items():
            seen = {}
            selected = sum(1 << (j-1) for j in sites)
            for p, q in combinations(primes, 2):
                if p*q % 8 != 1:
                    continue
                result = direct_control(p, q, width, max(sites))
                state = (result['product_remainder'], result['raw_word'] & selected)
                self.assertEqual(seen.setdefault(state, result['signed_sum']), result['signed_sum'])

    def test_public_remainder_alone_for_products_divisible_by_three(self):
        for q in (11, 19, 43, 59, 67, 83, 107, 131):
            for width in MENUS:
                result = direct_control(3, q, width, max(MENUS[width]))
                total = 3 + result['product_remainder'] // 3
                oriented = (total if total % 8 == 2 else -total) % 32
                self.assertEqual(oriented, result['signed_sum'])


if __name__ == '__main__':
    unittest.main()
