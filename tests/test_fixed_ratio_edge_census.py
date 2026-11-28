import unittest

from experiments import fixed_ratio_edge_census as edge


class FixedRatioEdgeCensusTests(unittest.TestCase):
    def test_closed_and_strict_product_endpoints(self):
        self.assertEqual((edge.FIRST_N, edge.LAST_N), (11571903335, 11573806608))
        for n, inside in ((edge.FIRST_N-1, False), (edge.FIRST_N, True),
                          (edge.LAST_N, True), (edge.LAST_N+1, False)):
            self.assertEqual(edge.in_window(n), inside)
            self.assertEqual(len(edge.readings(n)), len(edge.OFFSETS) if inside else 0)

    def test_square_and_decode_are_separate_tests(self):
        self.assertEqual(edge.read_label(35, 3*5+2*7).factors, (5, 7))
        # At z=23 the discriminant is 25. The factors 3 and 7 require
        # the opposite root signs to the specified decoder.
        reflected = edge.read_label(21, 3*3+2*7)
        self.assertEqual(reflected.square_root, 5)
        self.assertIsNone(reflected.factors)
        self.assertIsNone(edge.read_label(35, 1).square_root)

    def test_complete_prime_population_and_rank(self):
        result = edge.census()
        edge.check(result)
        self.assertEqual(
            [(h['window_index'], h['n'], h['factors'], h['direct_band'], h['raw_rank'])
             for h in result['baseline_splits']],
            [(1, '11572127519', ['88289', '131071'], True, 8),
             (2, '11572640759', ['88301', '131059'], False, 8),
             (3, '11572993963', ['88301', '131063'], False, 8),
             (4, '11573700371', ['88301', '131071'], False, 8),
             (6, '11573672161', ['88321', '131041'], False, 8)])
        self.assertEqual(result['squares_by_offset'], result['splits_by_offset'])
        self.assertEqual(
            [(r['splits'], r['all_square_roots'], r['first_split_square_roots'])
             for r in result['menus']],
            [(5, 2802, 2802), (11, 5604, 5599), (12, 11208, 11181), (27, 22416, 22326)])
