import unittest
from collections import Counter
from itertools import combinations

from experiments.regulator_trace_controls import jacobi
from scripts.factor import primes_through


def signed_prefixes(n):
    sixteenth = sum(jacobi(k, n) for k in range(1, n // 16 + 1))
    eighth = sixteenth + sum(jacobi(k, n) for k in range(n // 16 + 1, n // 8 + 1))
    return eighth, sixteenth


class DyadicPrefixSignedSumTests(unittest.TestCase):
    def test_direct_character_sums_at_shared_product_remainder(self):
        for n, expected in [(57, (3, 2)), (185, (7, 3)), (697, (14, 10))]:
            self.assertEqual(n % 128, 57)
            self.assertEqual(signed_prefixes(n), expected)

    def test_signed_sum_against_all_small_prime_pairs(self):
        corrections = Counter()
        for p, q in combinations(primes_through(97), 2):
            n = p * q
            if n % 8 != 1:
                continue
            eighth, sixteenth = signed_prefixes(n)
            if eighth % 2 != n // 8 % 2:
                correction = 16
            elif sixteenth % 2 != n // 16 % 2:
                correction = 64
            else:
                correction = 0
            midpoint = (p + q) // 2
            self.assertEqual((n + correction) % 128, midpoint**2 % 128, (p, q))
            t = (n % 128 + correction) // 8
            expected = p + q if (p + q) % 8 == 2 else -(p + q)
            self.assertEqual((2 + 8*t - 16*t*t) % 128, expected % 128, (p, q))
            corrections[correction] += 1
        self.assertEqual(corrections, {0: 8, 16: 36, 64: 17})
