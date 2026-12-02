"""Reconstruct the monotone polynomial and check the exclusion test independently."""

import unittest
from fractions import Fraction
from math import comb


class ShortOddHarmonicsTest(unittest.TestCase):
    def test_exact_squared_mean(self):
        # Coefficients of x^(2i) in the derivative's square root.
        kernel = [455, -8736, 56160, -166400, 249600, -184320, 53248]
        square = [0]*(2*len(kernel)-1)
        for i, a in enumerate(kernel):
            for j, b in enumerate(kernel):
                square[i+j] += a*b
        primitive = [Fraction(a, 2*i+1) for i, a in enumerate(square)]
        norm = sum(primitive)
        polynomial = [a/norm for a in primitive]
        mean = Fraction()
        for i, a in enumerate(polynomial):
            for j, b in enumerate(polynomial):
                k = i+j+1
                mean += a*b*Fraction(comb(2*k, k), 4**k)
        self.assertEqual(mean, Fraction(6028273201849191775271, 6531729387101783027522))
        self.assertGreater(mean, Fraction(11, 12))

    def test_401_boundary(self):
        d = 401
        for limit, can_cancel in ((25, False), (27, True)):
            odd = range(-limit, limit+1, 2)
            left = {(i+8*j) % d for i in odd for j in odd}
            right = {(-2*k-4*m) % d for k in odd for m in odd}
            self.assertEqual(bool(left & right), can_cancel)
        bits = [sum(j*x % d for x in (1, 8, 2, 4)) % 2 for j in range(1, 201)]
        self.assertEqual((sum(bits), sum(bits[:134])), (100, 67))

    def test_width_one_million_comparison(self):
        d = 1_000_003
        n = 1327
        for cutoff, expected in ((25, 432), (27, 406), (51, 88)):
            odd = range(-cutoff, cutoff+1, 2)
            left = {(i+j*n) % d for i in odd for j in odd}
            covered = 0
            for c in range(2, 514):
                e = n*pow(c, -1, d) % d
                covered += not any((-k*c-m*e) % d in left for k in odd for m in odd)
            self.assertEqual(covered, expected)
