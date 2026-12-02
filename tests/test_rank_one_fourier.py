"""Finite equal-product rows with eight surviving odd Fourier coefficients."""

from collections import defaultdict
from fractions import Fraction
from itertools import product
from math import comb, isqrt
import unittest


class RankOneFourierTests(unittest.TestCase):
    def test_selected_line_and_actual_columns(self):
        width = 50021
        slopes = (1, 44414, 51, 35199)
        self.assertTrue(all(width % d for d in range(2, isqrt(width) + 1)))
        a, b, c, e = slopes
        self.assertEqual(a * b % width, c * e % width)
        modes = range(-25, 26, 2)
        left = defaultdict(list)
        for u, v in product(modes, repeat=2):
            left[(u * a + v * b) % width].append((u, v))
        surviving = {
            (u, v, w, z)
            for w, z in product(modes, repeat=2)
            for u, v in left.get((-w * c - z * e) % width, ())
        }
        self.assertEqual(surviving, {(s, s, s, 3 * s) for s in range(-7, 8, 2)})

        # Derive the sine harmonics directly from the monomials of P(sin x).
        polynomial = (
            346393510588125, -4433836935528000, 42640843214249280,
            -270735512471424000, 1169085167490240000, -3531781764725760000,
            7592827691344896000, -11678917484233359360, 12757894310633472000,
            -9663456565002240000, 4824802728345600000, -1427989044658176000,
            189763877490130944,
        )
        sine = {
            2 * j + 1: sum(
                Fraction((-1)**j * polynomial[i] * comb(2 * i + 1, i - j),
                         4**i * 46804002688989)
                for i in range(j, len(polynomial))
            )
            for j in range(len(polynomial))
        }
        correlation = sum(
            sine[abs(u)] * sine[abs(v)] * sine[abs(w)] * sine[abs(z)] / 16
            for u, v, w, z in surviving
        )
        self.assertEqual(correlation, Fraction(
            2191401805079357918566397926971189022109375,
            21331744393164517076468457081359772104730242,
        ))
        self.assertLess(correlation, Fraction(10273, 100000))

        differences = [
            j for j in range(1, width // 2 + 1)
            if sum((j * x) % width for x in slopes) % 2
        ]
        first_third = sum(j <= (width + 2) // 3 for j in differences)
        self.assertEqual((differences[0], first_third, len(differences)), (1, 7661, 11216))
        self.assertLess(181 * width, 1200000 * first_third)
