"""Independent finite checks of prime-grid endpoint classes and inclusive sums."""

from itertools import combinations_with_replacement
from math import gcd, isqrt
import unittest

from experiments.regulator_trace_controls import jacobi


def class_of(a, b, modulus):
    return min(tuple(sorted((a, b))), tuple(sorted((modulus - a, modulus - b))))


class OddPrimePrefixRecoveryTests(unittest.TestCase):
    def test_all_odd_prime_denominators_through_127(self):
        pair_count = 0
        class_count = 0
        for ell in range(3, 128, 2):
            if any(ell % d == 0 for d in range(2, isqrt(ell) + 1)):
                continue
            modulus = 2 * ell
            endings = [a for a in range(1, modulus) if gcd(a, modulus) == 1]
            columns = {
                a: sum((j * a // ell % 2) << j for j in range(1, ell // 2 + 1))
                for a in endings
            }
            observed = {}
            by_class = {}
            for a, b in combinations_with_replacement(endings, 2):
                key = (a * b % modulus, columns[a] ^ columns[b])
                orbit = class_of(a, b, modulus)
                self.assertEqual(observed.setdefault(key, orbit), orbit)
                self.assertEqual(by_class.setdefault(orbit, key), key)
                pair_count += 1
            self.assertEqual(len(observed), (ell * ell - 1) // 4)
            class_count += len(observed)
        self.assertEqual((pair_count, class_count), (68556, 34700))

    def test_inclusive_character_sums_for_377(self):
        p, q, ell = 13, 29, 11
        product = p * q
        endpoints = [j * product // ell for j in range(1, ell // 2 + 1)]
        actual = [
            sum(jacobi(x, product) for x in range(1, end + 1)) % 2
            for end in endpoints
        ]
        self.assertEqual(endpoints, [34, 68, 102, 137, 171])
        self.assertEqual(actual, [1, 1, 0, 1, 1])
        residual = [bit ^ (end % 2) for bit, end in zip(actual, endpoints)]
        self.assertEqual(residual, [1, 1, 0, 0, 0])
