"""Exact controls for the diagonal cubic, including the two ramified endpoints."""

import unittest
from itertools import combinations
from math import gcd

from tests.test_cubic_coefficient_population import discriminant, moment


def local_count(p, q):
    size = sum(gcd(p + i, q + j) for i in (-1, 1) for j in (-1, 1))
    return size // 2 - 2


def dickson(argument, index, modulus):
    """Return D_index via the two addition identities for adjacent powers."""
    left, right = 2 % modulus, argument % modulus
    for bit in bin(index)[2:]:
        cross = (left * right - argument) % modulus
        if bit == '0':
            left, right = (left * left - 2) % modulus, cross
        else:
            left, right = cross, (right * right - 2) % modulus
    return left


class ReciprocalSliceTests(unittest.TestCase):
    def test_exact_counts_from_original_cubic(self):
        for p, q in combinations((3, 5, 7, 11, 13, 17, 19, 23), 2):
            modulus = p * q
            counts = {False: [0, 0], True: [0, 0]}
            for r in range(modulus):
                regular = gcd(discriminant(r, r), modulus) == 1
                self.assertEqual(regular, gcd((r + 1) * (r - 3), modulus) == 1)
                reading = moment(r, r, modulus, modulus)
                fast = (1 + dickson(r - 1, modulus, modulus)) % modulus
                self.assertEqual(reading, fast)
                for restricted in (False, True):
                    if regular or not restricted:
                        counts[restricted][0] += 1
                        counts[restricted][1] += reading == r
            size = local_count(p, q)
            self.assertEqual(counts[False], [modulus, size**2])
            self.assertEqual(counts[True], [(p - 2) * (q - 2), (size - 2)**2])
            if p > 3:
                self.assertGreaterEqual(size, 5)

    def test_full_twin_control_and_attained_minimum(self):
        for p, q, regular_want, total_want in ((107, 109, 2809, 3025), (11, 13, 25, 49), (11, 17, 9, 25)):
            n = p * q
            hits = [r for r in range(n) if (1 + dickson(r - 1, n, n)) % n == r]
            regular = [r for r in hits if gcd(discriminant(r, r), n) == 1]
            self.assertEqual((len(regular), len(hits)), (regular_want, total_want))
            self.assertTrue(all(c % n in hits for c in range(-1, 4)))

    def test_forced_constants_before_reduction(self):
        for r in range(-4, 7):
            a, b, c = 3, r, r*r - 2*r
            for j in range(90):
                if j > 1 and gcd(j, 6) == 1:
                    self.assertEqual(a == r, -1 <= r <= 3)
                a, b, c = b, c, r*c - r*b + a


if __name__ == '__main__':
    unittest.main()
