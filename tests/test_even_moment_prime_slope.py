import unittest

from experiments.even_moment_pair_bounds import bernoulli_numbers, valuation
from experiments.even_moment_prime_slope import evaluate, exact_branches, normalize


class PrimeSlopeTests(unittest.TestCase):
    def test_permutation_modulo_16_can_be_nonlinear(self):
        four, eight = exact_branches(33, 32, bernoulli_numbers(65))[0]
        # Also independently isolated by the Gaussian interval replay at d=132 and 264.
        self.assertEqual(four[:3], [4, -3212, 17092708])
        self.assertEqual(eight[:3], [8, -18472, 387013160])
        normalized = [v % 16 for v in normalize(four)[:16]]
        self.assertCountEqual(normalized, range(16))
        self.assertEqual(normalized[:3], [0, 7, 6])
        self.assertNotEqual(normalized[2], 2*normalized[1] % 16)
        self.assertEqual(evaluate(eight, True)['image_sizes'], [2, 4, 8, 16, 32])

    def test_same_odd_spacing_has_different_surplus_for_one_product(self):
        eight = exact_branches(3281, 2, bernoulli_numbers(5))[0][1]
        self.assertEqual([valuation(v-u) for u, v in zip(eight, eight[1:])], [12, 11])
        self.assertEqual([v % 2 for v in normalize(eight)], [0, 0, 0])

    def test_zero_difference_has_no_finite_valuation(self):
        result = evaluate([12]*33, False)
        self.assertEqual(result['excess_valuation_counts'], {'zero difference': 528})


if __name__ == '__main__':
    unittest.main()
