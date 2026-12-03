"""Exact row entries, lifted gcds, and boundary cases for Pascal row pq−1."""
from math import comb, gcd, isqrt
import unittest


def pascal_row(n):
    value = 1
    for k in range(n + 1):
        yield value
        if k != n:
            value = value * (n - k) // (k + 1)


class NodalPascalLiftsTests(unittest.TestCase):
    def test_every_balanced_column_through_1000(self):
        primes = [p for p in range(2, 65) if all(p % d for d in range(2, isqrt(p) + 1))]
        rows = columns = hits = 0
        for p in primes:
            for q in primes:
                n = p * q
                if not p < q < 2 * p or n > 1000:
                    continue
                rows += 1
                moduli = (n**2, n**5)
                for k, entry in enumerate(pascal_row(n - 1)):
                    columns += 1
                    expected = p if n - p * p <= k < p * p else 1
                    hits += expected > 1
                    # Exact division plus coprimality rules out any further copy
                    # of either input prime, at every positive exponent.
                    quotient, remainder = divmod(entry, expected)
                    self.assertEqual((remainder, gcd(quotient, n)), (0, 1))
                    self.assertEqual([gcd(entry, m) for m in moduli], [expected] * 2)
        self.assertEqual((rows, columns, hits), (25, 10606, 3578))

    def test_matched_residue_splits_at_the_next_precision(self):
        n = 851
        entries = [comb(n - 1, k) for k in (322, 324)]
        self.assertEqual([entry % n for entry in entries], [460, 460])
        self.assertEqual([entry % n**2 for entry in entries], [602117, 523825])
        for entry in entries:
            self.assertEqual(gcd(entry, n**9), 23)

    def test_wider_prime_ratios(self):
        # The maximum exponent is the largest j with p^j <= q.
        for p, q, exponent in ((3, 7, 1), (3, 11, 2), (3, 29, 3), (5, 23, 1), (5, 29, 2)):
            with self.subTest(p=p, q=q):
                n = p * q
                column_gcds = [gcd(entry, n**4) for entry in pascal_row(n - 1)]
                self.assertEqual(max(column_gcds), p**exponent)
        entry = comb(32, 6)
        self.assertEqual([gcd(entry, 33**e) for e in (1, 2, 3)], [3, 9, 9])


if __name__ == "__main__":
    unittest.main()
