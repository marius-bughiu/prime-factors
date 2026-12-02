"""Enumerate every coefficient pair and an explicit maximizer at small moduli."""

from math import isqrt, prod
import unittest


def primes_through(n):
    return [p for p in range(2, n + 1) if all(p % k for k in range(2, isqrt(p) + 1))]


class MonicQuadraticMaximumTests(unittest.TestCase):
    def test_exact_maxima(self):
        stop = 256
        primes = primes_through(stop)
        total = 0
        for d in range(1, stop + 1):
            s = max(k for k in range(1, isqrt(d) + 1) if d % (k * k) == 0)
            a = d // (s * s)
            primes_in_a = [p for p in primes if a % p == 0]
            self.assertEqual(prod(primes_in_a), a)
            predicted = s * 2 ** len(primes_in_a)

            actual = 0
            for b in range(d):
                # Counting by c compares every polynomial at this b in one pass.
                counts = [0] * d
                for x in range(d):
                    counts[(-x * (x + b)) % d] += 1
                actual = max(actual, max(counts))
            self.assertEqual(actual, predicted, d)
            roots = [x for x in range(d) if x * (x - s) % d == 0]
            self.assertEqual(len(roots), actual, d)
            self.assertEqual(
                roots,
                [s * y for y in range(d // s) if y * (y - 1) % a == 0],
            )
            total += actual
        self.assertEqual(total, 1566)
