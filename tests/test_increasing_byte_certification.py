import unittest
from collections import Counter, defaultdict

from experiments.three_dyadic_prefix_menus import direct_control, floor_word
from experiments.three_dyadic_signed_byte import signed_byte


def possible_bytes(product_byte):
    rows = []
    prefixes = defaultdict(set)
    for first in range(1, 256, 2):
        second = product_byte * pow(first, -1, 256) % 256
        word = floor_word(first, second, 32, 5)
        byte = signed_byte(first, second)
        rows.append((word, byte))
        for length in range(6):
            prefixes[length, word % (1 << length)].add(byte)
    return rows, prefixes


def first_certain(word, prefixes):
    return next(length for length in range(6)
                if len(prefixes[length, word % (1 << length)]) == 1)


class IncreasingByteCertificationTests(unittest.TestCase):
    def test_histogram_across_every_public_byte(self):
        histogram = Counter()
        for public in range(1, 256, 8):
            rows, prefixes = possible_bytes(public)
            for word, byte in rows:
                first = first_certain(word, prefixes)
                self.assertEqual(prefixes[first, word % (1 << first)], {byte})
                histogram[first] += 1
        self.assertEqual([histogram[j] for j in range(1, 6)],
                         [64 * n for n in (2, 18, 30, 6, 8)])

    def test_same_low_factor_digits_can_stop_at_different_points(self):
        _, prefixes = possible_bytes(17)
        for p, q, first in [(7, 1063, 1), (23, 1303, 2)]:
            with self.subTest(p=p, q=q):
                self.assertEqual((p * q % 256, p % 16, q % 16), (17, 7, 7))
                measured = direct_control(p, q, 32, 5)['raw_word']
                self.assertEqual(first_certain(measured, prefixes), first)
