"""Cross-check the square guard against factor digits on every eligible ten-bit pair."""

from itertools import combinations
from math import gcd, isqrt
import unittest


def observations(n, radix):
    high, tail = divmod(n, radix*radix)
    middle, low = divmod(tail, radix)
    delta = middle*middle - 4*high*low
    root = isqrt(max(0, delta))
    valid = high > 0 and low > 0 and root*root == delta
    divisor = gcd(n, high*radix+(middle+root)//2)
    return valid, divisor


class GuardedRadixPopulationTests(unittest.TestCase):
    def test_exact_square_and_factor_digit_tests_agree(self):
        primes = [n for n in range(512, 1024) if all(n%d for d in range(2, isqrt(n)+1))]
        totals = guarded = unchecked = 0
        for p, q in combinations(primes, 2):
            n = p*q
            if n.bit_length() != 20:
                continue
            totals += 1
            guards = []
            raw = []
            for k in range(1, 10):
                radix = 1 << k
                a, b = divmod(p, radix)
                c, d = divmod(q, radix)
                passed, divisor = observations(n, radix)
                self.assertEqual(passed, b*d < radix and a*d+b*c < radix)
                if passed:
                    self.assertIn(divisor, (p, q))
                guards.append(passed)
                raw.append(1 < divisor < n)
            guarded += any(guards)
            unchecked += any(raw)
        self.assertEqual((totals, guarded, unchecked), (1718, 25, 32))

    def test_an_unchecked_gcd_can_succeed_without_a_square(self):
        self.assertEqual(observations(567191, 64), (False, 983))
        self.assertEqual(observations(177, 8), (False, 3))
