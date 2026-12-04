"""Counts of unit classes and explicit lifted cubic terms, using integer arithmetic."""

from collections import Counter
from fractions import Fraction
from math import gcd, isqrt
import unittest

from tests.test_cubic_prime_power_isolation import legendre, prime_power


PADDING = 18480


def roots(n):
    return [s for s in range(n) if (s*s + s + 1) % n == 0]


def readouts(n, reference, s):
    return gcd(n, s - reference), gcd(n, s - reference**2)


class CubicBaseClassPopulation(unittest.TestCase):
    def test_complete_small_padded_census(self):
        p, q, d = 13, 19, 23
        n = p*q
        reference = roots(n)[0]
        ambient = 0
        orientations = Counter()
        for s in range(1, PADDING*n*d, PADDING):
            if gcd(s, n*d) == 1 and legendre(s, d) == -1:
                ambient += 1
                if (s*s + s + 1) % n == 0:
                    orientations[readouts(n, reference, s)] += 1
        self.assertEqual(ambient, 2376)
        self.assertEqual(orientations, {(n, 1): 11, (p, q): 11, (q, p): 11, (1, n): 11})
        split = orientations[p, q] + orientations[q, p]
        total = sum(orientations.values())
        self.assertEqual((Fraction(split, total), Fraction(split, total - orientations[n, 1])),
                         (Fraction(1, 2), Fraction(2, 3)))

    def test_four_prime_representatives_and_their_cubes(self):
        p, q, d, reference = 37, 61, 729913799, 164675281
        n = p*q
        modulus = PADDING*n
        self.assertEqual(prime_power(d), (d, 1))
        self.assertEqual((d % modulus, d % 8, gcd(d, modulus)), (modulus//2 - 1, 7, 1))
        controls = [(57583681, (26, 47), (q, p)), (104763121, (26, 13), (1, n)),
                    (164675281, (10, 47), (n, 1)), (545529601, (10, 13), (p, q))]
        cutoff = max(s for s, _, _ in controls)**3 + 1
        self.assertEqual(roots(n), sorted(s % n for s, _, _ in controls))
        for s, coordinates, pair in controls:
            with self.subTest(s=s):
                self.assertEqual(prime_power(s), (s, 1))
                self.assertEqual((s % p, s % q), coordinates)
                self.assertEqual((s % PADDING, legendre(s, d), readouts(n, reference, s)),
                                 (1, -1, pair))
                point = s**3
                self.assertEqual((point % modulus, legendre(point, d)), (1, -1))
                coefficient = (1 - legendre(point, d)) * (Fraction(1, point) - Fraction(1, cutoff))
                self.assertGreater(coefficient, 0)
        self.assertEqual((cutoff - 2)//modulus, 3_892_435_605_338_212_080)
        copies = (d - 1)//2
        ambient = sum(gcd(s, n) == 1 for s in range(n)) * copies
        self.assertEqual((4*copies, 3*copies, 2*copies, ambient),
                         (1_459_827_596, 1_094_870_697, 729_913_798, 788_306_901_840))
        self.assertEqual((Fraction(4*copies, ambient), Fraction(2*copies, ambient)),
                         (Fraction(1, 540), Fraction(1, 1080)))

    def test_second_semiprime(self):
        p, q, n = 601, 883, 530683
        self.assertEqual((p*q, p % 3, q % 3, gcd(n, PADDING)), (n, 1, 1, 1))
        for prime in (p, q):
            self.assertEqual(prime_power(prime), (prime, 1))
        actual = roots(n)
        self.assertEqual(actual, [156836, 161043, 369639, 373846])
        self.assertEqual([readouts(n, actual[0], s) for s in actual],
                         [(n, 1), (p, q), (q, p), (1, n)])
        self.assertEqual((p+q)//2 - isqrt(n), 14)
