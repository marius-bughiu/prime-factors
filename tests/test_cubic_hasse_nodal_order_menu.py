"""Finite checks of the public order schedule and directly acquired small readings."""

from math import comb, gcd, isqrt
import unittest


def schedule(n):
    a = isqrt(n // 6)
    orders = {a, a + 1}
    offset = 1
    while offset <= a:
        orders.add(a - offset)
        offset *= 7
    return orders


def central_values(n):
    # The X^(n-1+j) coefficient of X^(n-1)(1+X)^h is binom(h,j).
    # Translating and taking the central coefficient gives this polynomial.
    h = (n - 1) // 2
    coefficients = [comb(h, j) * comb(n - 1 + j, j) % n for j in range(h + 1)]
    values = []
    for t in range(n):
        value = 0
        for coefficient in reversed(coefficients):
            value = (value * t + coefficient) % n
        values.append(value)
    return values


class NodalOrderTests(unittest.TestCase):
    def test_schedule_on_odd_integer_pairs(self):
        for p in range(3, 184, 2):
            for q in range(p + 2, 2 * p, 2):
                n = p * q
                degrees = (min((q - 1) // 2, 2 * p - q), min((p - 1) // 2, q - p))
                if 2 * q == 3 * p + 1:
                    self.assertEqual(degrees[0], degrees[1])
                    self.assertEqual((3 * p + 2 * q)**2, 24 * n + 1)
                    continue
                high = max(degrees)
                modulus = p if high == degrees[0] else q
                self.assertTrue(any(min(degrees) < r <= high and 4 * (high - r) < modulus
                                    for r in schedule(n)), (p, q))

    def test_numeric_gcd_over_all_composite_starts(self):
        # The second sample requires the base-seven offset 7 to enter the gap
        # with the scheduled choice made by the proof.
        for n, order, divisor, hits in ((143, 5, 13, 130), (1891, 10, 31, 1860)):
            with self.subTest(n=n):
                self.assertIn(order, schedule(n))
                values = central_values(n)
                half = (n - 1) // 2
                single = (-1)**half * comb(n - 1, half)
                self.assertEqual(values[-1], single % n)
                self.assertEqual(gcd(n, single), 11 if n == 143 else 31)
                for _ in range(order):
                    values = [(b - a) % n for a, b in zip(values, values[1:] + values[:1])]
                gcds = [gcd(n, value) for value in values]
                self.assertEqual(gcds.count(divisor), hits)
                self.assertEqual(gcds.count(n), n - hits)

    def test_scaled_menu_and_weighted_precheck(self):
        n = 17 * 29
        s = 1 + isqrt(24 * n - 1)
        z = isqrt(s * s - 24 * n)
        self.assertEqual((s, z, 24 * n + z * z, gcd(n, (s + z) // 2)),
                         (109, 7, s * s, 29))

        n = 31 * 61
        s = 1 + isqrt(24 * n - 1)
        self.assertEqual(s * s - 24 * n, 412)
        self.assertNotEqual(isqrt(412)**2, 412)
        a = isqrt(n // 6)
        order = a - 3
        self.assertEqual(order, 14)
        values = central_values(n)
        for _ in range(order):
            values = [(b - a) % n for a, b in zip(values, values[1:] + values[:1])]
        self.assertEqual(sum(gcd(n, value) == 31 for value in values), 1860)


if __name__ == '__main__':
    unittest.main()
