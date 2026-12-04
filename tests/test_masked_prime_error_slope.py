"""Use exact rational coefficients of prime logarithms for the two measured sums."""

import unittest
from collections import defaultdict
from decimal import Decimal, localcontext
from fractions import Fraction
from math import gcd, isqrt


def prime_power_base(n):
    """Return the base of a prime power, or None when its Mangoldt weight is zero."""
    if n < 2:
        return None
    for divisor in range(2, isqrt(n) + 1):
        if n % divisor == 0:
            while n % divisor == 0:
                n //= divisor
            return divisor if n == 1 else None
    return n


def legendre(n, d):
    if n % d == 0:
        return 0
    return 1 if n % d in {a * a % d for a in range(1, d)} else -1


def missing(n_input, d, t):
    raw = defaultdict(Fraction)
    masked = defaultdict(Fraction)
    for n in range(1, t + 1):
        base = prime_power_base(n)
        if base is None:
            continue
        weight = (1 - legendre(n, d)) * (Fraction(1, n) - Fraction(1, t))
        raw[base] += weight
        if gcd(n, n_input) == 1:
            masked[base] += weight
    return difference(raw, masked)


def difference(a, b):
    result = {k: a.get(k, 0) - b.get(k, 0) for k in a.keys() | b.keys()}
    return {k: v for k, v in result.items() if v}


def slope(n_input, d, x):
    return difference(missing(n_input, d, 2 * x), missing(n_input, d, x))


class MaskedPrimeErrorSlopeTests(unittest.TestCase):
    def test_same_input_reveals_either_logarithm(self):
        for d, p, a, b in (
            (7, 101, Fraction(27, 6464), Fraction(155, 12928)),
            (23, 67, Fraction(61, 4288), Fraction(189, 8576)),
        ):
            with self.subTest(d=d):
                self.assertEqual(legendre(6767, d), -1)
                self.assertEqual(missing(6767, d, 128), {p: a})
                self.assertEqual(missing(6767, d, 256), {p: b})
                self.assertEqual(slope(6767, d, 128), {p: Fraction(1, 128)})
                self.assertEqual(6767 % p, 0)

    def test_all_signs_including_ramification(self):
        for d in (3, 5, 7, 11, 23, 31, 47):
            with self.subTest(d=d):
                coeff = {p: Fraction(1 - legendre(p, d), 16) for p in (5, 7)}
                self.assertEqual(slope(35, d, 8), {k: v for k, v in coeff.items() if v})
        self.assertEqual(slope(6767, 31, 128), {})
        self.assertEqual(slope(35, 23, 8), {5: Fraction(1, 8), 7: Fraction(1, 8)})
        self.assertEqual(slope(35, 5, 8), {5: Fraction(1, 16), 7: Fraction(1, 8)})

    def test_cube_endpoint_and_next_integer(self):
        for t in (5, 7, 25, 49, 124, 125):
            coeff = 2 * (Fraction(1, 5) - Fraction(1, t))
            self.assertEqual(missing(35, 47, t), {5: coeff} if coeff else {})
        self.assertEqual(slope(35, 47, 62), {5: Fraction(1, 62)})
        self.assertEqual(slope(35, 47, 63), {5: Fraction(1, 63) + Fraction(1, 7875)})

    def test_precision_on_the_full_integer_candidate_range(self):
        with localcontext() as context:
            context.prec = 70
            for x in (2, 3, 17, 128):
                labels = [Decimal(a).ln() / x for a in range(1, x + 1)]
                gaps = [b - a for a, b in zip(labels, labels[1:])]
                radius = (Decimal(x) / (x - 1)).ln() / (2 * x)
                self.assertEqual(min(gaps), gaps[-1])
                self.assertLess(abs(gaps[-1] / 2 - radius), Decimal("1e-68"))
                self.assertGreater(radius, 1 / Decimal(2 * x**2))
                mid = (labels[-2] + labels[-1]) / 2
                distances = [abs(mid - value) for value in labels[-2:]]
                self.assertLess(max(distances), radius + Decimal("1e-60"))
                self.assertGreater(min(distances), radius - Decimal("1e-60"))
        self.assertEqual(Fraction(1, 2 * (2**1024) ** 2), Fraction(1, 2**2049))


if __name__ == "__main__":
    unittest.main()
