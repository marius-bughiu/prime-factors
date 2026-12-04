"""Strict cutoff, reconstruction and midpoint checks on the synthetic products."""

import json
from itertools import product
from math import comb, isqrt
import unittest

from experiments.sparse_complement_positions import FIXTURE, measure, positions


class SparseComplementPositions(unittest.TestCase):
    def test_sharp_menu_size(self):
        low = sum(1 << i for i in (0, 10, 24, 38, 52, 66, 80, 94))
        sizes = [len(positions(low, 128, 4*w) or []) for w in range(1, 5)]
        self.assertEqual(sizes, [0, 7, 37, 69])
        self.assertEqual(sum(comb(sizes[w-1], w-1) for w in (2, 3, 4)), 53067)

    def test_strict_cutoff_and_small_word_coverage(self):
        # 3*3 = 9 ≡ 1 mod 8. The original bit at 1 requires the escape branch.
        self.assertEqual(positions(1, 3, 4), [1])
        self.assertEqual(positions(1, 3, 3), [])
        self.assertIsNone(positions(7, 3, 2))
        for width in range(3, 8):
            odd = [x for x in range(1, 1 << (width-1), 2) if bin(x).count("1") <= 4]
            for x, y in product(odd, repeat=2):
                low = (x*y) % (1 << width)
                terms = bin(x).count("1") * bin(y).count("1")
                pool = positions(low, width, terms)
                for bit in range(1, width-1):
                    if ((x | y) >> bit) & 1:
                        self.assertIn(bit, pool)

    def test_public_products(self):
        cases = [
            ("sparse-complement-low-198", 99, 7, (2, 21), (21, 90), [0, 11, 26, 40], [0, 11, 325, 9880],
             [0, 11, 30, 0], 4, 37_815_870_448_763_838_618_470, False, 79),
            ("sparse-complement-low-2048", 1024, 7, (559, 624, 754), (657, 719, 924), [0, 12, 39, 67], [0, 12, 741, 47905],
             [0, 12, 741, 17547], 2**559, 0, True, 822),
            ("sparse-complement-mixed-2048", 1024, 9, (495, 496, 774), (513, 578, 1017), [0, 0, 27, 55], [0, 0, 351, 26235],
             [0, 0, 351, 8963], 2**495, 263173, False, 1008),
            ("sparse-complement-hidden-2048", 1024, 7, (496, 557, 650), (524, 557, 1015), [0, 12, 37, 57], [0, 12, 666, 29260],
             [0, 12, 666, 12650], 2**496, 4100, False, 1004),
        ]
        public = {row["id"]: int(row["n"]) for row in json.loads(FIXTURE.read_text())}
        for name, width, count, xbits, ybits, pools, caps, trials, modulus, lifts, easy, fermat_bits in cases:
            with self.subTest(case=name):
                n = public[name]
                result = measure(n)
                radix = 1 << width
                p = radix - 1 - sum(1 << i for i in xbits)
                q = radix - 1 - sum(1 << i for i in ybits)
                self.assertEqual((p*q, n.bit_length()), (n, 2*width))
                self.assertEqual((result["width"], result["low_weight"], result["factor"],
                                  result["cofactor"]), (width, count, p, q))
                self.assertEqual((result["interior_by_weight"], result["capacities_by_weight"],
                                  result["trials_by_weight"], result["trials"]), (pools, caps, trials, sum(trials)))
                self.assertEqual((result["common_modulus"], result["common_earlier_lifts"],
                                  result["common_first_split"], result["low_sum_split"]),
                                 (modulus, lifts, easy, easy))
                self.assertEqual(result["fermat_steps"], (p+q)//2 - isqrt(n))
                self.assertEqual(result["fermat_steps"].bit_length(), fermat_bits)
                self.assertEqual(2*radix - 1 - n % radix == p+q, easy)
                if width == 99:
                    self.assertEqual(result["fermat_steps"], 302_526_963_590_110_708_947_762)
                    self.assertEqual((n % radix) >> 21 & 1, 0)
                    self.assertLess((2*radix - 1 - n % radix)**2, 4*n)

    def test_small_products_and_midpoint_counts(self):
        for n in (25, 35, 91, 225, 675):
            result = measure(n)
            if result["factor"] is None:
                self.assertEqual(result["trials"], sum(result["capacities_by_weight"]))
                continue
            self.assertEqual(result["factor"] * result["cofactor"], n)
            start = isqrt(n-1) + 1
            for i in range(result["fermat_steps"]):
                discriminant = (start+i)**2 - n
                self.assertEqual(isqrt(discriminant)**2 == discriminant, i+1 == result["fermat_steps"])

    def test_equal_prime_factors_and_width(self):
        for prime in (5, 7, 13, 31):
            result = measure(prime**2)
            self.assertEqual((result["width"], result["factor"], result["cofactor"], result["fermat_steps"]),
                             (prime.bit_length(), prime, prime, 1))
