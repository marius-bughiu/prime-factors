"""Count actual positive and reciprocal cubic moments over finite products."""

from itertools import product
from math import gcd
import unittest


def discriminant(r, s):
    return r * r * s * s - 4 * (r**3 + s**3) + 18 * r * s - 27


def moment(r, s, index, modulus):
    a, b, c = 3 % modulus, r % modulus, (r * r - 2 * s) % modulus
    for _ in range(index):
        a, b, c = b, c, (r * c - s * b + a) % modulus
    return a


def count_at(modulus, index):
    valid, passing, regular_passing = 0, 0, 0
    for r, s in product(range(modulus), repeat=2):
        regular = gcd(discriminant(r, s), modulus) == 1
        valid += regular
        if moment(r, s, index, modulus) == r and moment(s, r, index, modulus) == s:
            passing += 1
            regular_passing += regular
    return valid, passing, regular_passing


class CubicCoefficientPopulationTests(unittest.TestCase):
    def test_singular_norm_one_cubics(self):
        for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29):
            singular = {(r, s) for r, s in product(range(p), repeat=2)
                        if discriminant(r, s) % p == 0}
            repeated = set()
            for u in range(1, p):
                v = pow(u * u, -1, p)
                repeated.add(((2 * u + v) % p, (u * u + 2 * u * v) % p))
            self.assertEqual(len(repeated), p - 1)
            self.assertEqual(singular, repeated)

    def test_two_actual_public_readings_and_both_denominators(self):
        for p, q in ((3, 5), (5, 7), (5, 11), (7, 11)):
            n = p * q
            observed = count_at(n, n)
            smaller, larger = count_at(p, q), count_at(q, p)
            self.assertEqual(observed, tuple(a * b for a, b in zip(smaller, larger)))
            self.assertEqual(observed[0], (p * p - p + 1) * (q * q - q + 1))
            self.assertLessEqual(6 * smaller[2], gcd(p - 1, q - 1)**2 + 3 * p + 12 * q)
            if (p, q) == (7, 11):
                self.assertEqual(observed, (4773, 121, 81))


if __name__ == "__main__":
    unittest.main()
