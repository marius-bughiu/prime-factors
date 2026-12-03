"""Exact integer checks of four local types and a necessary fourth shift."""

from functools import reduce
from math import comb, gcd, isqrt
import unittest


def coefficients_after_power(polynomial, exponent):
    coefficients = [1]
    for _ in range(exponent):
        product = [0] * (len(coefficients) + len(polynomial) - 1)
        for i, left in enumerate(coefficients):
            for j, right in enumerate(polynomial):
                product[i+j] += left * right
        coefficients = product
    return coefficients


def translated_coefficients(a, b, n):
    h = (n - 1) // 2
    raw = coefficients_after_power([b, a, 0, 1], h)
    return [comb(i, 2*h)*raw[i] for i in range(2*h, len(raw))]


def value(a, b, n, c):
    translated = [c**3+a*c+b, 3*c*c+a, 3*c, 1]
    return coefficients_after_power(translated, (n-1)//2)[n-1]


def cutoff(n):
    return (isqrt(48*n + 1) - 5) // 12


class CubicHasseContentTests(unittest.TestCase):
    def test_mixed_grid_at_1247(self):
        n = 1247
        h = (n-1)//2
        # Power X^h (X^2+1)^h before applying the translation derivative.
        terms = [(j, comb(2*h+j, j)*comb(h, (h+j)//2) % n)
                 for j in range(h+1) if (h+j) % 2 == 0]
        window = range(cutoff(n)+1)
        values = [sum(a*pow(c, j, n) for j, a in terms) % n for c in window]
        self.assertEqual(len(values), 20)
        self.assertEqual(values[:3], [0, 860, 172])
        self.assertEqual(reduce(gcd, values, n), 43)
        self.assertEqual(reduce(gcd, (a for _, a in terms), n), 43)

    def test_all_four_local_types(self):
        n = 35
        for a, b, expected in ((1, 1, 1), (0, 1, 5), (1, 0, 7), (5, 7, 35)):
            self.assertEqual(gcd(4*a**3 + 27*b*b, n), 1)
            local = 1
            for prime in (5, 7):
                if value(a, b, prime, 0) % prime == 0:
                    local *= prime
            self.assertEqual(local, expected)
            self.assertEqual(reduce(gcd, translated_coefficients(a, b, n), n), expected)
            for start in range(-2, n):
                group = (value(a, b, n, start+i) for i in range(cutoff(n)+1))
                self.assertEqual(reduce(gcd, group, n), expected)

    def test_fourth_shift_is_needed(self):
        self.assertEqual(cutoff(35), 3)
        divisors = [gcd(35, value(1, 0, 35, c)) for c in range(4, 8)]
        self.assertEqual(divisors, [35, 35, 35, 7])


if __name__ == "__main__":
    unittest.main()
