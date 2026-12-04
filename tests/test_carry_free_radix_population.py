"""Count actual distinct ten-bit primes, including overlap between radix choices."""

from itertools import combinations
from math import isqrt
import unittest


class CarryFreeRadixPopulation(unittest.TestCase):
    def test_ten_bit_prime_pairs(self):
        primes = [
            n for n in range(512, 1024)
            if all(n % divisor for divisor in range(2, isqrt(n) + 1))
        ]
        eligible = [(p, q) for p, q in combinations(primes, 2) if p * q >= 2**19]
        hits = {}
        for k in range(1, 10):
            radix = 2**k
            hits[k] = set()
            for p, q in eligible:
                a, b = divmod(p, radix)
                c, d = divmod(q, radix)
                if b * d < radix and a * d + b * c < radix:
                    hits[k].add((p, q))
        self.assertEqual(len(eligible), 1718)
        self.assertEqual({k: len(v) for k, v in hits.items() if v}, {7: 13, 8: 14})
        self.assertEqual(len(set.union(*hits.values())), 25)
        example = (769, 773)
        self.assertIn(example, hits[7] & hits[8])
        n = example[0] * example[1]
        a = isqrt(n) + 1
        self.assertEqual((n, a, a*a - n), (594437, 771, 4))
