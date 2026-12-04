"""Small full-population census of signed offsets from the raw radix candidate."""

from itertools import combinations
from math import gcd, isqrt
import unittest


def primes_of_width(bits):
    return [
        p for p in range(2**(bits - 1), 2**bits)
        if all(p % d for d in range(2, isqrt(p) + 1))
    ]


def digits_and_candidate(n, k):
    radix = 2**k
    quotient, low = divmod(n, radix)
    high, middle = divmod(quotient, radix)
    delta = middle**2 - 4 * high * low
    candidate = high * radix + (middle + isqrt(max(0, delta))) // 2
    return high * radix, quotient, candidate


def successful_trials(n, radius):
    # At every larger k the leading term, quotient and candidate are all zero.
    for k in range(n.bit_length() + 1):
        lower, upper, center = digits_and_candidate(n, k)
        for offset in range(-radius, radius + 1):
            t = center + offset
            divisor = gcd(t, n)
            if 1 < divisor < n:
                yield k, offset, t, divisor, lower <= t <= upper


class UnrestrictedRadixNeighborhood(unittest.TestCase):
    def test_population(self):
        # Expected columns are inside, outside, and their union. A single pair
        # can witness both types at different widths or offsets.
        expected = {
            8: (148, [(7, 0, 7), (10, 0, 10), (12, 0, 12), (18, 18, 34)]),
            10: (1718, [(32, 0, 32), (43, 0, 43), (55, 27, 82), (74, 120, 192)]),
        }
        radii = (0, 1, 2, 4)
        for bits, (denominator, rows) in expected.items():
            inside = {radius: set() for radius in radii}
            outside = {radius: set() for radius in radii}
            eligible = [
                (p, q) for p, q in combinations(primes_of_width(bits), 2)
                if (p * q).bit_length() == 2 * bits
            ]
            self.assertEqual(len(eligible), denominator)
            for pair in eligible:
                p, q = pair
                for _, offset, _, _, in_window in successful_trials(p*q, max(radii)):
                    buckets = inside if in_window else outside
                    for radius in radii:
                        if abs(offset) <= radius:
                            buckets[radius].add(pair)
            actual = [
                (len(inside[j]), len(outside[j]), len(inside[j] | outside[j]))
                for j in radii
            ]
            self.assertEqual(actual, rows)

    def test_outside_only_fixture(self):
        n = 607027
        self.assertEqual(n, 641 * 947)
        self.assertEqual(digits_and_candidate(n, 0), (n, n, n))
        self.assertEqual(digits_and_candidate(n, 7), (4736, 4742, 4739))
        self.assertEqual(list(successful_trials(n, 4)), [(7, -4, 4735, 947, False)])
        self.assertEqual(digits_and_candidate(n, 20), (0, 0, 0))
        self.assertEqual(digits_and_candidate(n, 21), (0, 0, 0))
        first = isqrt(n) + 1
        for tests, midpoint in enumerate(range(first, (n + 1) // 2 + 1), start=1):
            remainder = midpoint**2 - n
            half_gap = isqrt(remainder)
            if half_gap**2 == remainder:
                self.assertEqual((tests, midpoint, half_gap), (15, 794, 153))
                self.assertEqual((midpoint - half_gap, midpoint + half_gap), (641, 947))
                break
        else:
            self.fail("Fermat did not find the fixture factors")
