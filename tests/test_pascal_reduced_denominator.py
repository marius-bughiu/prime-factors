"""Exact controls for cumulative order-two Pascal coefficient denominators."""

from fractions import Fraction
from itertools import combinations
from math import comb, gcd, isqrt, lcm
import unittest


def prefix_table(limit):
    """Use Newton's identity to compute the second sum from power sums."""
    harmonic = squares = Fraction(0)
    common = 1
    rows = [(harmonic, squares, common)]
    for k in range(1, limit + 1):
        harmonic += Fraction(1, k)
        squares += Fraction(1, k*k)
        second = (harmonic**2 - squares)/2
        common = lcm(common, harmonic.denominator, second.denominator)
        rows.append((harmonic, second, common))
    return rows


def prime_power_losses(limit):
    losses = [1] * (limit + 1)
    for prime in range(3, isqrt(limit) + 1, 2):
        if any(prime % d == 0 for d in range(3, isqrt(prime) + 1, 2)):
            continue
        power = prime**2
        while power <= limit:
            for k in range(power, min(power + power//prime, limit + 1)):
                losses[k] *= prime
            power *= prime
    return losses


def signed(n, column):
    return (-1)**column * comb(n - 1, column)


class PascalReducedDenominatorTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.rows = prefix_table(2048)
        cls.prefix_lcms = [1]
        for k in range(1, len(cls.rows)):
            cls.prefix_lcms.append(lcm(cls.prefix_lcms[-1], k))

    def test_prime_power_formula_at_every_horizon(self):
        losses = prime_power_losses(len(self.rows) - 1)
        for k, (_, _, common) in enumerate(self.rows):
            termwise = self.prefix_lcms[k] * self.prefix_lcms[k//2]
            self.assertEqual(losses[k]*common, termwise, k)
            if k >= 2:
                binary_exponent = (common & -common).bit_length() - 1
                self.assertEqual(binary_exponent, 2*(k.bit_length() - 1) - 1, k)
        self.assertEqual([losses[k] for k in (0, 1, 8, 9, 11, 12, 24, 25, 27, 29, 30, 35, 36, 49, 55, 56)],
                         [1, 1, 1, 3, 3, 1, 1, 5, 15, 15, 3, 3, 1, 7, 7, 1])

    def test_every_difference_and_minimality_at_small_horizons(self):
        for k in range(15):
            harmonics = [sum((Fraction(1, j) for j in range(1, v+1)), Fraction()) for v in range(k+1)]
            seconds = [sum((Fraction(1, a*b) for a, b in combinations(range(1, v+1), 2)), Fraction())
                       for v in range(k+1)]
            denominators = [(values[v] - values[u]).denominator
                            for values in (harmonics, seconds)
                            for u, v in combinations(range(k+1), 2)]
            self.assertEqual(lcm(*denominators), self.rows[k][2])

    def test_1024_bit_boundary(self):
        for k, bits in [(465, (1008, 1013, 1017)), (466, (1016, 1021, 1025)),
                        (467, (1025, 1029, 1034))]:
            h, second, common = self.rows[k]
            termwise = self.prefix_lcms[k]*self.prefix_lcms[k//2]
            self.assertEqual(common, termwise)
            height = common*(1 + max(h, second))
            self.assertEqual(height.denominator, 1)
            self.assertEqual((common.bit_length(), height.numerator.bit_length(),
                              ((k+2)*common).bit_length()), bits)
            self.assertEqual(height < 2**1023, k <= 466)
            self.assertEqual((k+2)*common < 2**1023, k <= 465)

    def test_cancellation_and_later_split_on_one_product(self):
        p, q = 42667, 42821
        n = p*q
        self.assertEqual(n, 1827043607)
        h, second, common = self.rows[9]
        self.assertEqual((h, second, common), (Fraction(7129, 2520), Fraction(6515, 2016), 10080))
        termwise = self.prefix_lcms[9]*self.prefix_lcms[4]
        self.assertEqual((common*(1+second), termwise*(1+second)), (42655, 127965))
        self.assertLess(common*(1+second), p)
        self.assertGreater(termwise*(1+second), p)
        for u, v in combinations(range(10), 2):
            diff = signed(n, v) - signed(n, u)
            for i in range(3):
                digit = diff//n**i % n
                self.assertTrue(digit == 0 or gcd(digit, n) == 1, (u, v, i))
        later = (signed(n, 17) - signed(n, 14))//n**2 % n
        self.assertEqual((later, gcd(later, n)), (837723878, p))


if __name__ == '__main__':
    unittest.main()
