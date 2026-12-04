"""Small additive cyclic groups, with the same pair reused for each exponent."""

from itertools import product
from math import gcd
import unittest


def succeeds(p, q, power, menu, x, y):
    return any(
        (power * k * x % p == 0) != (power * k * y % q == 0)
        for k in menu
    )


def direct(p, q, power, menu):
    return sum(
        succeeds(p, q, power, menu, x, y)
        for x, y in product(range(p), range(q))
    )


def phi(n):
    return sum(gcd(i, n) == 1 for i in range(1, n + 1))


def delta(n, a, b):
    return gcd(n, b) - gcd(n, a)


class SharedMultiplierMenu(unittest.TestCase):
    def test_order_pair_count(self):
        for p, q, power in product(range(1, 11), range(1, 11), range(5)):
            g, h = gcd(p, power), gcd(q, power)
            r, s = p // g, q // h
            for menu in ((), (0,), (1, 3), (2, 3, 7)):
                predicted = sum(
                    phi(i) * phi(j)
                    for i in range(1, r + 1) if r % i == 0
                    for j in range(1, s + 1) if s % j == 0
                    if any((k % i == 0) != (k % j == 0) for k in menu)
                )
                self.assertEqual(direct(p, q, power, menu), g * h * predicted)
            if gcd(r, s) == 1:
                self.assertEqual(direct(p, q, power, (1, r)), p * q - g * h)

    def test_middle_entry_gain(self):
        a, k, b = 1, 2, 6
        menu = (1, 6, 18)
        for p, q in product(range(1, 19), repeat=2):
            gain = delta(p, a, k) * delta(q, k, b) + delta(p, k, b) * delta(q, a, k)
            before = direct(p, q, 1, menu)
            self.assertEqual(direct(p, q, 1, menu + (k,)), before + gain)
        self.assertEqual(direct(12, 18, 1, (1, 6)), 118)
        self.assertEqual(direct(12, 18, 1, (1, 2, 6)), 126)
        for x, y in product(range(8), range(5)):
            self.assertEqual(
                succeeds(8, 5, 1, (1, 4), x, y),
                succeeds(8, 5, 1, (1, 2, 4), x, y),
            )

    def test_shifted_three_five(self):
        # The input groups have sizes p−1 and q−1, p=19 and q=31.
        power = 19 * 31 - 1
        self.assertEqual(direct(18, 30, power, (1,)), 216)
        self.assertEqual(direct(18, 30, power, (3,)), 432)
        self.assertEqual(direct(18, 30, power, (1, 3)), 504)

        modulus = 109 * 181
        cube_hits = 0
        shared_hits = 0
        for base in range(1, modulus):
            if gcd(base, modulus) != 1:
                continue
            first = pow(base, modulus - 1, modulus)
            cube_hit = 1 < gcd(pow(first, 3, modulus) - 1, modulus) < modulus
            first_hit = 1 < gcd(first - 1, modulus) < modulus
            cube_hits += cube_hit
            shared_hits += first_hit or cube_hit
        self.assertEqual((cube_hits, shared_hits), (15_552, 18_144))
