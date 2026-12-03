"""Compare exact signed Pascal entries with independently summed harmonic intervals."""

from fractions import Fraction
from math import comb, gcd, lcm
import unittest


class PascalHarmonicLiftsTests(unittest.TestCase):
    def test_equal_units_can_separate_at_the_second_digit(self):
        # Two odd columns give matching unsigned entries as well as signed ones.
        for n, b, expected in ((35, 3, 5), (47053, 7, 223), (47897, 7, 1)):
            with self.subTest(n=n, b=b):
                left, right = (-comb(n - 1, k) for k in (1, b))
                self.assertEqual((left % n, right % n), (1, 1))
                self.assertEqual((gcd(left, n), gcd(right, n)), (1, 1))
                self.assertEqual((gcd((left - 1) // n, n), gcd((right - 1) // n, n)), (1, 1))
                # Only the two residues modulo n² are supplied to this calculation.
                difference, remainder = divmod(left % n**2 - right % n**2, n)
                self.assertEqual(remainder, 0)
                self.assertEqual(gcd(difference, n), expected)

    def test_unit_interval_after_a_nonunit_keeps_its_starting_residue(self):
        n = 35
        signed = [(-1)**k * comb(n - 1, k) for k in range(7)]
        self.assertEqual((signed[4] - signed[2]) // n, 1309)
        self.assertEqual(signed[5] % n, 29)
        difference, remainder = divmod(signed[6] - signed[5], n)
        self.assertEqual((difference, remainder), (46376, 0))
        self.assertEqual(6 * difference % n, -29 % n)

    def test_all_intervals_before_the_first_prime_on_small_balanced_products(self):
        primes = (3, 5, 7, 11, 13, 17, 19, 23, 29, 31)
        products = intervals = proper_divisors = 0
        for p in primes:
            for q in primes:
                if not p < q < 2 * p:
                    continue
                n = p * q
                products += 1
                signed = [(-1)**k * comb(n - 1, k) for k in range(p)]
                for a in range(p):
                    interval = Fraction(0)
                    for b in range(a + 1, p):
                        interval += Fraction(1, b)
                        quotient, remainder = divmod(signed[a] - signed[b], n)
                        self.assertEqual(remainder, 0)
                        self.assertEqual(quotient * interval.denominator % n, interval.numerator % n)
                        common = gcd(quotient, n)
                        self.assertEqual(common, gcd(interval.numerator, n))
                        intervals += 1
                        proper_divisors += 1 < common < n
        self.assertEqual((products, intervals, proper_divisors), (20, 2423, 343))

    def test_size_cutoffs_for_1024_bit_primes(self):
        for k, expected_bits in (
            (700, (1018, 1012)), (701, (1028, 1021)),
            (708, (1028, 1021)), (709, (1037, 1031)),
        ):
            with self.subTest(k=k):
                common = lcm(*range(1, k + 1))
                total = sum(common // j for j in range(1, k + 1))
                self.assertEqual(((k * common).bit_length(), total.bit_length()), expected_bits)
                self.assertEqual(total < 2**1023, k <= 708)
        # Even cancellation to lowest terms leaves a large numerator for this interval.
        large = sum((Fraction(1, j) for j in range(339, 710)), Fraction(0))
        self.assertEqual(large.numerator.bit_length(), 1027)


if __name__ == "__main__":
    unittest.main()
