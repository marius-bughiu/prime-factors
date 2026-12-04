"""Enumerate a full prime-pair population and compare Pascal lifts with harmonic gcds."""
from fractions import Fraction
from itertools import combinations
from math import comb, gcd, isqrt
import unittest


class HarmonicEligiblePopulationTests(unittest.TestCase):
    def test_all_eight_bit_prime_pairs(self):
        primes = [
            p for p in range(128, 256)
            if all(p % d for d in range(2, isqrt(p) + 1))
        ]
        intervals = list(combinations(range(8), 2))
        numerators = {
            (u, v): sum((Fraction(1, j) for j in range(u + 1, v + 1)), Fraction()).numerator
            for u, v in intervals
        }
        exceptional = {p for p in primes if any(a % p == 0 for a in numerators.values())}
        self.assertEqual(exceptional, {137, 223})
        pairs = list(combinations(primes, 2))
        hits = []
        eligible = []
        for p, q in pairs:
            n = p * q
            if n.bit_length() == 16:
                eligible.append((p, q))
            values = [(-1)**k * comb(n - 1, k) for k in range(8)]
            divisors = set()
            for u, v in intervals:
                z, remainder = divmod(values[v] - values[u], n)
                self.assertEqual(remainder, 0)
                divisor = gcd(z, n)
                self.assertEqual(divisor, gcd(numerators[u, v], n))
                if divisor > 1:
                    divisors.add(divisor)
            self.assertEqual(divisors, {p, q} & exceptional)
            if divisors:
                hits.append((p, q))
        self.assertEqual((len(pairs), len(hits)), (253, 43))
        self.assertEqual((len(eligible), len(set(hits) & set(eligible))), (148, 21))

    def test_selected_product(self):
        n = 137 * 241
        self.assertEqual(n, 33017)
        z, remainder = divmod(-comb(n - 1, 5) - 1, n)
        self.assertEqual((remainder, z % n, gcd(z, n)), (0, 548, 137))
        self.assertEqual(sum((Fraction(1, j) for j in range(1, 6)), Fraction()), Fraction(137, 60))

    def test_population_constants(self):
        for d, savings in ((30, 922), (336, 1)):
            k = 2**d
            cap = k*k*(d*(k+1)//1023)
            self.assertLessEqual(41056 * 2**savings * cap, 2**1023)
            self.assertGreater(41056 * 2**(savings+1) * cap, 2**1023)


if __name__ == "__main__":
    unittest.main()
