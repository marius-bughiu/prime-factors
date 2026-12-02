import unittest
from collections import Counter, defaultdict

from experiments.regulator_trace_controls import jacobi


class PrefixSignFrequencyTests(unittest.TestCase):
    def test_selected_prime_products_share_the_measured_word(self):
        def measured_word(product):
            previous = 0
            total = 0
            word = []
            for numerator in range(1, 64):
                endpoint = numerator * product // 64
                total += sum(jacobi(i, product) for i in range(previous + 1, endpoint + 1))
                word.append(total % 2)
                previous = endpoint
            return word

        first = measured_word(29 * 109)
        second = measured_word(19 * 227)
        self.assertEqual(first, second)
        self.assertEqual(sum(first), 32)
        self.assertEqual(first[1], 1)
        self.assertEqual(((29 + 109) % 8, (19 + 227) % 8), (2, 6))

    def test_every_observed_word_has_equal_sign_counts(self):
        groups = defaultdict(Counter)
        for p in range(1, 128, 2):
            for q in range(p % 8, 128, 8):
                parities = tuple(
                    (j * p * q // 64 - j * p // 64 - j * q // 64) % 2
                    for j in range(1, 64)
                )
                groups[(p * q % 128, parities)][(p + q) % 8] += 1
        self.assertEqual(len(groups), 144)
        for counts in groups.values():
            self.assertEqual(counts[2], counts[6])
