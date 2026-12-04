"""Arithmetic checks for the rounded upper root and its one-step correction."""

from math import gcd, isqrt
import unittest


class RoundedRadixCorrections(unittest.TestCase):
    def test_one_step_at_radix_64(self):
        n = 530263
        raw_factors = set()
        for width in range(1, n.bit_length() + 1):
            radix = 2**width
            high, tail = divmod(n, radix * radix)
            middle, low = divmod(tail, radix)
            discriminant = middle**2 - 4 * high * low
            digit = (middle + isqrt(max(0, discriminant))) // 2
            candidate = high * radix + digit
            factor = gcd(n, candidate)
            if 1 < factor < n:
                raw_factors.add(factor)
            if width == 6:
                self.assertEqual((high, middle, low, digit, candidate), (129, 29, 23, 14, 8270))
                self.assertLessEqual(digit + 1, middle)
                self.assertEqual(gcd(n, candidate + 1), 919)
                self.assertEqual(n // 919, 577)
        self.assertEqual(raw_factors, set())

    def test_rounded_companion_and_repeated_roots(self):
        for high in range(13):
            for middle in range(33):
                for low in range(13):
                    discriminant = middle**2 - 4 * high * low
                    if discriminant < 0:
                        continue
                    upper = (middle + isqrt(discriminant)) // 2
                    companion = middle - upper
                    self.assertLessEqual(companion, isqrt(high * low))
                    if discriminant == 0:
                        self.assertEqual(companion, isqrt(high * low))
