"""Finite residue classification and direct Jacobi controls for the eighth sum bit."""

import unittest

from experiments.regulator_trace_controls import jacobi


def residue_pairs(precision):
    # Product one modulo eight forces the two odd residues to agree modulo eight.
    for p in range(1, precision, 2):
        for q in range(p, precision, 8):
            yield p, q


def signed_sum(p, q):
    total = p + q
    return (total if total % 8 == 2 else -total) % 256


def floor_words(width, sites):
    # Each quotient parity depends on its argument modulo twice the grid width.
    return [
        sum(((j * x // width) % 2) << i for i, j in enumerate(sites))
        for x in range(2 * width)
    ]


def parity_word(words, p, q):
    period = len(words)
    return words[p * q % period] ^ words[p % period] ^ words[q % period]


def near_ninth_sites(width):
    low = {1, 2, 4, 5, 6}
    current = 64
    while current < width:
        low = {2 * j for j in low} | {1, current // 8 + 1}
        current *= 2
    return sorted(low | {width // 9 + 1, 5 * (width // 128)})


def character_prefixes(n, limit):
    values = [0]
    for t in range(1, limit + 1):
        values.append(values[-1] + jacobi(t, n))
    return values


class NinthPrefixEightBitsTests(unittest.TestCase):
    def test_sparse_menus_and_first_sufficient_numerator(self):
        first = {32: 5, 64: 10, 128: 15, 256: 29, 512: 57, 1024: 114}
        for width, last in first.items():
            with self.subTest(width=width):
                precision = max(width, 256)
                if width < 128:
                    sites = [width // 32 * j for j in (1, 2, 3, 5)]
                else:
                    sites = near_ninth_sites(width)
                self.assertEqual(max(sites), last)
                sparse = floor_words(width, sites)
                earlier = floor_words(width, range(1, last))
                sums = {}
                earlier_sums = {}
                collision = False
                for p, q in residue_pairs(precision):
                    public = p * q % precision
                    oriented = signed_sum(p, q)
                    key = (public, parity_word(sparse, p, q))
                    self.assertEqual(sums.setdefault(key, oriented), oriented)
                    old = (public, parity_word(earlier, p, q))
                    if earlier_sums.setdefault(old, oriented) != oriented:
                        collision = True
                self.assertTrue(collision)

    def test_coarse_words_identify_twenty_oriented_residue_pairs(self):
        words = floor_words(32, (1, 2, 3, 5))
        representatives = {}
        for p, q in residue_pairs(64):
            sign = 1 if p % 4 == 1 else -1
            pair = tuple(sorted((sign * p % 32, sign * q % 32)))
            key = (p * q % 32, parity_word(words, p, q))
            self.assertEqual(representatives.setdefault(key, pair), pair)
        self.assertEqual(len(representatives), 20)
        for public in (1, 9, 17, 25):
            self.assertEqual(sum(n == public for n, _ in representatives), 5)

    def test_actual_prefixes_at_the_coarse_and_extra_sites(self):
        left = 5 * 61
        right = 19 * 43
        self.assertEqual(left % 256, right % 256)
        left_sums = character_prefixes(left, 5 * left // 32)
        right_sums = character_prefixes(right, 5 * right // 32)
        for j in (1, 2, 4, 8, 9, 10, 12, 15):
            self.assertEqual(left_sums[j * left // 128] % 2, right_sums[j * right // 128] % 2)
        self.assertEqual((left_sums[5 * left // 128], right_sums[5 * right // 128]), (3, 6))
        self.assertEqual([left_sums[j * left // 32] for j in (1, 2, 3, 5)], [4, 6, 3, 8])
        self.assertEqual([right_sums[j * right // 32] for j in (1, 2, 3, 5)], [8, 14, 15, 7])
        self.assertEqual((signed_sum(5, 61), signed_sum(19, 43)), (66, 194))

    def test_width_sixteen_observations_on_genuine_prime_products(self):
        left = 13 * 197
        right = 277 * 61
        self.assertEqual(left % 256, right % 256)
        self.assertEqual((signed_sum(13, 197), signed_sum(277, 61)), (210, 82))
        left_sums = character_prefixes(left, 15 * left // 16)
        right_sums = character_prefixes(right, 15 * right // 16)
        for j in range(16):
            self.assertEqual(left_sums[j * left // 16] % 2, right_sums[j * right // 16] % 2)
