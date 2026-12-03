"""The signed change of cubic discriminant and its orientation at a stationary row."""

import unittest
from math import gcd

from tests.test_cubic_discriminant import discriminant, jacobi
from tests.test_cubic_coefficient_population import moment


def multiplier(r, s, j, modulus=None):
    """Use the first column of the companion power by successive basis shifts."""
    a, b, c = 1, 0, 0
    for _ in range(j):
        a, b, c = c, a-s*c, b+r*c
        if modulus:
            a, b, c = a % modulus, b % modulus, c % modulus
    d = b+r*c
    value = d**3-r*c*d*d+s*c*c*d-c**3
    return value if modulus is None else value % modulus


def exact_trace(r, s, j):
    a, b, c = 3, r, r*r-2*s
    for _ in range(j):
        a, b, c = b, c, r*c-s*b+a
    return a


class CubicDiscriminantMultiplierTests(unittest.TestCase):
    def test_integer_identity_including_singular_rows_and_zero(self):
        for r in range(-4, 5):
            for s in range(-4, 5):
                for j in range(10):
                    left = discriminant(exact_trace(r, s, j), exact_trace(s, r, j))
                    right = discriminant(r, s)*multiplier(r, s, j)**2
                    self.assertEqual(left, right)
        self.assertEqual([multiplier(3, 3, j) for j in range(10)], [j**3 for j in range(10)])

    def test_prime_power_orientation(self):
        for p in (3, 5, 7, 11, 13, 17):
            for r in range(p):
                for s in range(p):
                    delta = discriminant(r, s)
                    if delta % p == 0:
                        continue
                    for j in (0, 1, 2, 3, 5, 7):
                        self.assertEqual(multiplier(r, s, p*j, p),
                                         jacobi(delta, p)*multiplier(r, s, j, p) % p)

    def test_selected_stationary_row_and_same_sign_control(self):
        n = 187
        for r, s, expected in ((2, -15, 120), (0, 0, 1)):
            self.assertEqual(gcd(discriminant(r, s), n), 1)
            self.assertEqual((moment(r, s, n, n), moment(s, r, n, n)), (r % n, s % n))
            reading = multiplier(r, s, n, n)
            self.assertEqual(reading, expected)
            self.assertEqual(reading**2 % n, 1)
        self.assertEqual((120 % 11, 120 % 17), (10, 1))
