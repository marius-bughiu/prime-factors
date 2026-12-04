"""Enumerate the two-sided Pascal menu, signed fractions, and actual prime partners."""

from math import comb, gcd, isqrt
import unittest


def prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n) + 1))


def near(p, n):
    residue = n % p
    return min(residue, p - residue)


def observed(p, b, d):
    return {r for r in range(1, p) if any(near(p, a*r) <= d for a in range(1, b+1))}


def fractions(p, b, d):
    return {(x, a): x*pow(a, -1, p) % p
            for a in range(1, b+1) for x in range(1, d+1) if gcd(x, a) == 1}


class PascalMenuCoverageTests(unittest.TestCase):
    def test_exact_signed_coverage_and_sequential_work(self):
        for p in (3, 5, 7, 11, 13, 17, 19, 23, 29, 31):
            for b in range(1, p):
                for d in range(p):
                    cells = fractions(p, b, d)
                    positive = set(cells.values())
                    actual = observed(p, b, d)
                    self.assertEqual(actual, positive | {p-r for r in positive}, (p, b, d))
                    even = {r for r in actual if r % 2 == 0}
                    self.assertEqual(2*len(even), len(actual))
                    if 2*b*d < p:
                        self.assertEqual(len(even), len(cells))
                    one_scale = observed(p, 1, b*d)
                    self.assertEqual(len(one_scale), 2*min(p//2, b*d))
                    self.assertLessEqual(len(actual), len(one_scale))
                # The single scale is saturated even when D exceeds the prime.
                self.assertEqual(observed(p, b, p+1), observed(p, 1, (p+1)*b))

    def test_collision_threshold_is_sufficient(self):
        self.assertEqual((len(observed(11, 3, 2)), len(fractions(11, 3, 2))), (10, 5))
        table = fractions(31, 4, 5)
        self.assertEqual((len(observed(31, 4, 5)), len(table)), (28, 15))
        self.assertEqual((table[5, 4] + table[4, 3]) % 31, 0)
        self.assertEqual(5*3 + 4*4, 31)

    def test_odd_and_prime_populations(self):
        for p, b, d, counts in [(101, 4, 5, (15, 20, 7, 8)), (103, 3, 7, (16, 21, 8, 7))]:
            several = {p+r for r in observed(p, b, d) if r % 2 == 0}
            single = {p+r for r in observed(p, 1, b*d) if r % 2 == 0}
            self.assertEqual((len(several), len(single), sum(map(prime, several)), sum(map(prime, single))), counts)
        self.assertIn(137, several - single)

    def test_observed_pascal_entries_on_a_selected_pair(self):
        p, q = 103, 137
        n = p*q
        self.assertEqual(n, 14111)
        # With three scales the first hit occurs at p, at the rising row at scale 3.
        for k in range(p+1):
            values = [(gcd(comb(a*n-1, k), n), gcd(comb(a*n+k, k), n)) for a in range(1, 4)]
            expected = [(1, 1), (1, 1), (1, p)] if k == p else [(1, 1)]*3
            self.assertEqual(values, expected, k)
        self.assertEqual(p*near(p, q), 3502)
        self.assertEqual((2*3*p, 2*3502), (618, 7004))

    def test_full_width_population_constants(self):
        smaller_prime_choices = 2**1023
        scales = distance = 2**16
        denominator_multiplier = 21000000
        self.assertLess(2**966*denominator_multiplier*smaller_prime_choices*scales*distance, 2**2046)


if __name__ == '__main__':
    unittest.main()
