"""Independent finite checks of prime-grid endpoint classes and inclusive sums."""

from collections import Counter
from itertools import combinations, combinations_with_replacement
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

    def test_fixed_width_257_schedule_for_every_product_remainder(self):
        sites = [1, 2, 10, 28, 31, 38, 46, 55, 59, 69, 81, 95, 105, 113]
        modulus = 514
        units = [a for a in range(1, modulus, 2) if a != 257]
        columns = {
            a: sum((j * a // 257 % 2) << index for index, j in enumerate(sites))
            for a in units
        }
        seen = {}
        for a, b in combinations_with_replacement(units, 2):
            observation = (a * b % modulus, columns[a] ^ columns[b])
            orbit = class_of(a, b, modulus)
            self.assertEqual(seen.setdefault(observation, orbit), orbit)
        self.assertEqual(len(seen), 16512)

        n = 113353
        total = 0
        start = 1
        readings = []
        for j in sites:
            endpoint = j * n // 257
            total += sum(jacobi(x, n) for x in range(start, endpoint + 1))
            readings.append(total % 2)
            start = endpoint + 1
        self.assertEqual(readings, [1, 1, 0, 1, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0])
        residual = sum((bit ^ (j * n // 257 % 2)) << i
                       for i, (bit, j) in enumerate(zip(readings, sites)))
        self.assertEqual(seen[n % modulus, residual], (83, 251))

    def test_six_fixed_width_31_sites_are_optimal(self):
        units = [a for a in range(1, 62, 2) if a != 31]
        full = {a: sum((j * a // 31 % 2) << (j - 1) for j in range(1, 16))
                for a in units}
        by_product = {}
        for a, b in combinations_with_replacement(units, 2):
            by_product.setdefault(a * b % 62, set()).add(full[a] ^ full[b])
        differences = {x ^ y for words in by_product.values() for x, y in combinations(words, 2)}

        def separates(sites):
            mask = sum(1 << (j - 1) for j in sites)
            return all(mask & delta for delta in differences)

        self.assertTrue(separates([1, 2, 3, 5, 10, 11]))
        self.assertFalse(any(separates(sites) for sites in combinations(range(1, 16), 5)))

    def test_population_for_first_sixteen_sites_at_public_residue_eight(self):
        width = 65537
        columns = {a: sum((j * a % width % 2) << (j - 1) for j in range(1, 17))
                   for a in range(1, width)}
        populations = Counter(columns[a] ^ columns[8 * pow(a, -1, width) % width] for a in columns)
        # Within each observation the rule may name at most four first endings.
        self.assertEqual(len(populations), 2468)
        self.assertEqual(sum(min(4, size) for size in populations.values()), 9872)
        self.assertEqual(sum(populations.values()), 65536)
