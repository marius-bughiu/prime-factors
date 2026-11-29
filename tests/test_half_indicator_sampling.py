from itertools import combinations, combinations_with_replacement
import unittest

from experiments.half_indicator_sampling import integer_weights, linear_value, product_words, replay


class HalfIndicatorSamplingTests(unittest.TestCase):
    def test_public_product_minimum_against_direct_pair_arithmetic(self):
        for modulus in (16, 32, 64):
            with self.subTest(modulus=modulus):
                m = modulus // 8
                units = range(1, modulus, 2)
                orbit = {}
                for a, b in combinations_with_replacement(units, 2):
                    bits = tuple(((j*a // (4*m)) ^ (j*b // (4*m))) & 1
                                 for j in (pow(5, i, modulus) for i in range(m)))
                    orbit.setdefault(a*b % modulus, set()).add(bits)
                result = replay(m)['uniform']
                for size in range(result['minimum']):
                    for sample in combinations(range(m), size):
                        self.assertTrue(any(len({tuple(bits[i] for i in sample) for bits in fiber})
                                            < len(fiber) for fiber in orbit.values()))
                sample = result['exponents']
                for fiber in orbit.values():
                    self.assertEqual(len(fiber), len({tuple(bits[i] for i in sample) for bits in fiber}))

    def test_unweighted_counterexample_and_integer_precision(self):
        half = 32
        def word(a, b):
            return tuple(((j*a//half) ^ (j*b//half)) & 1 for j in (pow(5, i, 64) for i in range(8)))
        first, second = word(5, 13), word(25, 41)
        self.assertEqual(5*13 % 64, 25*41 % 64)
        self.assertEqual(sum(first), 4)
        self.assertEqual(sum(second), 4)
        self.assertNotEqual(first, second)
        for m in (2, 4, 8, 16, 32):
            fibers = product_words(m)
            weights, comparisons = integer_weights(m, fibers)
            self.assertEqual(comparisons, m**3//8)
            self.assertLessEqual(sum(weights), comparisons)
            for fiber in fibers:
                self.assertEqual(len(fiber), len({linear_value(bits, weights) for bits in fiber}))


if __name__ == '__main__':
    unittest.main()
