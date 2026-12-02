"""Signed-prefix variance and Fourier rounding on three selected products."""

from fractions import Fraction
from itertools import accumulate
from math import gcd
import unittest

from experiments.projective_word_moments import jacobi
from experiments.salie_reference import ceil_div, cosine_bounds


class JacobiPrefixMeanSquareTest(unittest.TestCase):
    def test_coarse_and_fine_variance_readings(self):
        controls = [(493, Fraction(20160, 493), 981, 1962),
                    (589, Fraction(28800, 589), 1173, 2347)]
        for n, expected, coarse, fine in controls:
            with self.subTest(n=n):
                prefix = list(accumulate(jacobi(j, n) for j in range(n)))
                mean = Fraction(sum(prefix), n)
                variance = sum((x - mean)**2 for x in prefix) / n
                self.assertEqual(variance, expected)
                self.assertEqual((24 * variance) // 1, coarse)
                self.assertEqual((48 * variance) // 1, fine)

    def test_exact_weight_and_actual_projection(self):
        n = 697
        prefix = list(accumulate(jacobi(j, n) for j in range(n)))
        self.assertEqual(sum(prefix), 0)
        self.assertEqual(12 * sum(s*s for s in prefix), 483_840)
        omitted = [k for k in range(n) if 8 * min(k, n-k) >= 3*n]
        units = [k for k in omitted if gcd(k, n) == 1]
        self.assertEqual((len(omitted), len(units)), (174, 160))

        bits = 64
        scale = 1 << bits
        cosines = [cosine_bounds(j, n, bits) for j in range(n)]
        energy_low = energy_high = 0
        for k in units:
            low, high = cosines[k]
            # Bound 1/(2-2 cos) from each side, in units of 2^-64.
            energy_low += scale**2 // (2*(scale-low))
            energy_high += ceil_div(scale**2, 2*(scale-high))
        self.assertEqual(4*energy_low//scale, 168)
        self.assertEqual(4*energy_high//scale, 168)

        # The omitted set is symmetric, so the real convolution kernel
        # suffices. Include every omitted frequency, even the nonunits.
        kernel = [(sum(cosines[(t*k) % n][0] for k in omitted),
                   sum(cosines[(t*k) % n][1] for k in omitted))
                  for t in range(n)]
        uncertain = []
        for t in range(n):
            low = high = 0
            for y, value in enumerate(prefix):
                left, right = kernel[(t-y) % n]
                if value < 0:
                    left, right = right, left
                low += value*left
                high += value*right
            if 2*low > n*scale or 2*high < -n*scale:
                uncertain.append(t)
            else:
                self.assertGreater(2*low, -n*scale)
                self.assertLess(2*high, n*scale)
        self.assertEqual(len(uncertain), 26)
        self.assertEqual(uncertain[:4], [13, 14, 15, 55])
        self.assertNotIn(n//16, uncertain)
        self.assertNotIn(n//8, uncertain)
