"""Check the two literal cubic recurrences against the permutation criterion."""

import unittest
from itertools import product
from math import gcd, lcm

from tests.test_cubic_coefficient_population import moment


def read(row, j, modulus):
    a, b = row
    return moment(a, b, j, modulus), moment(b, a, j, modulus)


class CubicPowerPermutationTests(unittest.TestCase):
    def test_entire_prime_planes_and_zero_exponent(self):
        for p in (2, 3, 5, 7, 11, 13, 17, 19):
            rows = list(product(range(p), repeat=2))
            envelope = lcm(p*p - 1, p*p + p + 1)
            for exponent in range(25):
                outputs = [read(row, exponent, p) for row in rows]
                bijective = gcd(exponent, envelope) == 1
                self.assertEqual(len(set(outputs)) == len(rows), bijective)
                if not bijective:
                    self.assertGreaterEqual(outputs.count((3 % p, 3 % p)), 2)
                if p <= 7 and bijective:
                    inv = pow(exponent, -1, envelope)
                    self.assertEqual([read(out, inv, p) for out in outputs], rows)

    def test_both_exceptional_orientations(self):
        for p, q, image_size, fixed in ((7, 11, 49, 11), (11, 7, 83, 11),
                                         (11, 19, 79, 11), (19, 11, 361, 11)):
            rows = list(product(range(p), repeat=2))
            outputs = [read(row, q, p) for row in rows]
            self.assertEqual(len(set(outputs)), image_size)
            self.assertEqual(sum(row == out for row, out in zip(rows, outputs)), fixed)
            self.assertEqual(outputs, [read(row, p*q, p) for row in rows])
        self.assertEqual(read((4, 6), 7, 11), (3, 3))
        self.assertEqual(read((2, 10), 19, 11), (3, 3))

    def test_crt_plane_at_77(self):
        p, q = 7, 11
        n = p*q
        left = {(a, b): read((a, b), q, p) for a, b in product(range(p), repeat=2)}
        right = {(a, b): read((a, b), p, q) for a, b in product(range(q), repeat=2)}
        first_local_input = {}
        collided = False
        for a, b in product(range(n), repeat=2):
            c, d = read((a, b), n, n)
            self.assertEqual((c % p, d % p), left[a % p, b % p])
            self.assertEqual((c % q, d % q), right[a % q, b % q])
            if (c, d) in first_local_input:
                collided = True
                self.assertEqual(first_local_input[c, d], (a % p, b % p))
            else:
                first_local_input[c, d] = (a % p, b % p)
        self.assertTrue(collided)
        self.assertEqual(len(first_local_input), 4067)


if __name__ == '__main__':
    unittest.main()
