"""Finite residue controls for monic quadratic root-count bounds."""

from fractions import Fraction
from math import gcd, isqrt
import unittest


class MonicQuadraticRootCountTests(unittest.TestCase):
    def test_all_coefficients_up_to_128(self):
        stop = 128
        # The largest square divisor is computed by divisibility alone.
        square_part = [0] + [
            max(t for t in range(1, isqrt(n) + 1) if n % (t * t) == 0)
            for n in range(1, stop + 1)
        ]
        coefficient_pairs = worst_total = coarse_total = repeated_total = 0
        for d in range(1, stop + 1):
            divisors = [k for k in range(1, d + 1) if d % k == 0]
            coarse = sum(gcd(k, d // k) for k in divisors)
            worst = 0
            for b in range(d):
                # Each x contributes to precisely one c in this row.
                counts = [0] * d
                for x in range(d):
                    counts[(-x * x - b * x) % d] += 1
                for c, count in enumerate(counts):
                    disc = b * b - 4 * c
                    limit = len(divisors) * square_part[gcd(d, disc)]
                    self.assertLessEqual(count, min(limit, coarse))
                if b == 0:
                    self.assertEqual(counts[0], square_part[d])
                worst = max(worst, max(counts))
            coefficient_pairs += d * d
            worst_total += worst
            coarse_total += coarse
            repeated_total += square_part[d]

        self.assertEqual(coefficient_pairs, 707264)
        self.assertEqual((worst_total, coarse_total, repeated_total), (668, 986, 270))

        def harmonic(n):
            return sum(Fraction(1, i) for i in range(1, n + 1))

        self.assertLessEqual(coarse_total, stop * harmonic(stop) * harmonic(isqrt(stop)))
        self.assertLessEqual(repeated_total, stop * harmonic(isqrt(stop)))
