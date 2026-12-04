"""Directly compare the integer readout with its two possible causes."""

from itertools import combinations
from math import gcd, isqrt
import unittest


def prime_interval(bits):
    return [n for n in range(1 << (bits-1), 1 << bits)
            if all(n%d for d in range(2, isqrt(n)+1))]


def measurements(n, radix):
    high, rest = divmod(n, radix*radix)
    middle, low = divmod(rest, radix)
    delta = middle*middle - 4*high*low
    root = isqrt(max(0, delta))
    candidate = high*radix + (middle+root)//2
    return high, middle, low, delta, candidate


class RawRadixAcceptanceTests(unittest.TestCase):
    def test_rounding_remainder_and_small_divisor_exception(self):
        for a in range(1, 13):
            for c in range(1, 13):
                for s in range(isqrt(4*a*c), 51):
                    delta = s*s-4*a*c
                    if delta < 0:
                        continue
                    u = (s+isqrt(delta))//2
                    residual = u*(s-u)-a*c
                    self.assertLessEqual(0, residual)
                    self.assertLess(residual, s)
                    self.assertEqual(residual == 0, isqrt(delta)**2 == delta)
        # Here the actual factor 3 is smaller than the radix 8.
        _, _, _, delta, candidate = measurements(177, 8)
        self.assertEqual((delta, gcd(177, candidate)), (28, 3))

    def test_clipped_and_square_successes_on_each_pair(self):
        for bits, expected in ((10, (1718,25,7,0)), (12, (19546,102,17,1))):
            total = exact = clipped = overlap = 0
            for p, q in combinations(prime_interval(bits), 2):
                n = p*q
                if n.bit_length() != 2*bits:
                    continue
                total += 1
                square_hit = clipped_hit = False
                for width in range(1, bits+1):
                    radix = 1 << width
                    a, _, _, delta, candidate = measurements(n, radix)
                    factor = gcd(n, candidate)
                    if delta < 0:
                        for f, h in ((p,q), (q,p)):
                            c, d = divmod(h, radix)
                            in_window = f*c*radix <= f*d+a*radix**2 < f*c*radix+2*radix
                            self.assertEqual(candidate%f == 0, in_window)
                    if factor not in (p,q):
                        continue
                    self.assertLessEqual(radix, p)
                    if delta < 0:
                        clipped_hit = True
                    else:
                        self.assertEqual(isqrt(delta)**2, delta)
                        square_hit = True
                exact += square_hit
                clipped += clipped_hit
                overlap += square_hit and clipped_hit
            self.assertEqual((total,exact,clipped,overlap), expected)

    def test_one_product_occurs_in_both_sets_at_different_widths(self):
        n = 3329*3851
        for width, expected_delta in ((7,-30808), (8,16384)):
            *_, delta, candidate = measurements(n, 1 << width)
            self.assertEqual((delta,gcd(n,candidate)), (expected_delta,3851))
