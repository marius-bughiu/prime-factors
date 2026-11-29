import unittest
from collections import defaultdict

from experiments.joint_dyadic_sum_menus import PANELS, SITES, direct, differences, oriented, study


class JointDyadicSumMenusTests(unittest.TestCase):
    def test_collisions_against_four_floor_counts(self):
        # Enumerate unordered representatives by multiplication and evaluate
        # each actual floor expression without using XOR or modular inverses.
        states = defaultdict(set)
        for p in range(1, 256, 2):
            for q in range(p, 256, 2):
                n = p*q
                if n%8 != 1:
                    continue
                raw = sum(((m*n//2**j - m*p//2**j - m*q//2**j) % 2) << i
                          for i, (m, j) in enumerate(SITES))
                states[n%256].add((raw, oriented(p, q)))
        for n in PANELS:
            expected = {a ^ b for a, x in states[n] for b, y in states[n] if x != y}
            self.assertEqual(differences(n), expected, n)

    def test_optimal_sizes_and_two_exceptional_classes(self):
        report = study()
        self.assertEqual(report['best_classes_by_menu_size'][:7], [0, 0, 0, 16, 24, 28, 30])
        self.assertEqual(report['minimum_by_public_class'], {'3': 26, '4': 4, 'unresolved': 2})
        self.assertEqual(report['unresolved_classes'], [49, 177])
        self.assertEqual([r['ordered_pairs_with_one_sum'] for r in report['cutoffs']],
                         [0, 544, 1096, 1984, 2640, 3280, 3856, 4000, 4000, 4000])
        result = report['six_readings']
        self.assertEqual((result['observed_states'], result['ordered_residue_pairs'],
                          result['pairs_with_one_sum']), (398, 4096, 3968))
        self.assertEqual([(r['panel'],r['word']) for r in result['ambiguous']],
                         [(49,17),(49,25),(177,17),(177,25)])
        self.assertTrue(all(r['answers'] == {'66': 16, '194': 16} for r in result['ambiguous']))

    def test_matching_signed_character_readings_for_both_exceptions(self):
        for first, second in (((5, 61), (19, 43)), ((3, 59), (13, 53))):
            a, b = direct(*first), direct(*second)
            self.assertEqual((a['panel'], a['raw_word']), (b['panel'], b['raw_word']))
            self.assertEqual({a['signed_sum'], b['signed_sum']}, {66, 194})
