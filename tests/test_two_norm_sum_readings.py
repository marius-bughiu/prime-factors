from itertools import combinations
from math import isqrt
from unittest.mock import patch
import unittest

from experiments import two_norm_sum_readings as norms
from experiments.gap_coverage import primes_through


class TwoNormSumReadingsTests(unittest.TestCase):
    def test_small_prime_products_with_direct_modular_squares(self):
        for p, q in combinations(primes_through(53)[1:], 2):
            n = p*q
            if n%8 not in (3, 7):
                continue
            d = -2 if n%8 == 3 else 2
            truth = any((r*r-d)%n == 0 for r in range((n+1)//2))
            for method in norms.METHODS[n%8]:
                row = norms.scan(n, method)
                self.assertEqual(bool(row['first']), truth, (n, method))
                self.assertEqual((p+q)%16, (n + (1 if truth else 9))%16)
                if not truth:
                    self.assertEqual(row['early_candidate_roots'], row['scheduled_candidate_roots'])

    def test_lanes_and_strict_endpoints(self):
        for n in range(7, 2500, 8):
            groups, _, _ = norms.schedule(n, 'positive_two_charts')
            even = [i for key, seq in groups if key == 'y' for i in seq]
            odd = [i for key, seq in groups if key == 'u' for i in seq]
            self.assertEqual(even, [y for y in range(isqrt(n)+1)
                                    if 2*y*y > n and 7*y*y <= 4*n and y%2 == 0])
            self.assertEqual(sorted(odd), [u for u in range(isqrt(2*n)+1)
                                          if n < u*u and 7*u*u <= 9*n and (u*u-n)%16 == 2])
        with patch.object(norms, 'isqrt', wraps=isqrt) as roots:
            _, setup, _ = norms.schedule(568759, 'positive_two_charts')
            self.assertEqual((setup, roots.call_count), (3, 3))
        self.assertEqual(norms.scan(27, 'negative_two_charts')['first'],
                         dict(chart='equal', coordinate=3, other=3, ordinal=0))
        with self.assertRaises(ValueError):
            norms.scan(17, 'positive_two_charts')

    def test_matched_controls_and_false_negatives_of_each_single_short_chart(self):
        data = norms.study()
        small_yes, small_no, large_yes, large_no = data['controls']
        self.assertEqual([c['sum_mod16'] for c in data['controls']], [4, 12, 8, 0])
        for case, expected in ((small_yes,(13,1)), (small_no,(13,13))):
            row = case['scans']['negative_a']
            self.assertEqual((row['scheduled_candidate_roots'], row['early_candidate_roots']), expected)
        for case, expected in ((large_yes,(45,5,111)), (large_no,(52,52,133))):
            row = case['scans']['positive_two_charts']
            self.assertEqual((row['scheduled_candidate_roots'], row['early_candidate_roots'],
                              case['scans']['positive_even_y']['scheduled_candidate_roots']), expected)
        for census in data['census']:
            total = sum(census['outside_families'].values()) + sum(row['cases'] for row in census['families'])
            self.assertEqual(total, census['full_width_products'])
            pos = next(row for row in census['families'] if row['product_mod8'] == 7)
            true = next(s for s in pos['by_answer'] if s['answer'])
            self.assertTrue(all(true['positive_chart_coverage'].values()))
            self.assertEqual(sum(true['positive_chart_coverage'].values()), true['cases'])


if __name__ == '__main__':
    unittest.main()
