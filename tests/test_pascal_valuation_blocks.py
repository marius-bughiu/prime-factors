"""Direct integer checks of Pascal valuation blocks and the prefix-count decoder."""
from collections import Counter
from math import comb, gcd, isqrt
import unittest


def row(n):
    value = 1
    for k in range(n):
        yield value
        value = value * (n - 1 - k) // (k + 1)


def valuation(p, value):
    exponent = 0
    while value % p == 0:
        value //= p
        exponent += 1
    return exponent


class PascalValuationBlockTests(unittest.TestCase):
    def test_complete_rows_and_every_mixed_prefix(self):
        primes = [p for p in range(2, 300) if all(p % j for j in range(2, isqrt(p) + 1))]
        rows = columns = mixed = 0
        for p in primes:
            for q in primes:
                n = p * q
                if not p < q or n > 600:
                    continue
                rows += 1
                columns += n
                a, r = divmod(q, p)
                short = [valuation(p, value) for value in row(q)]
                counts = Counter()
                units = 0
                for k, value in enumerate(row(n)):
                    observed = valuation(p, value)
                    counts[observed] += 1
                    self.assertEqual(observed, short[k // p])
                    divisor = gcd(value, n)
                    self.assertEqual(divisor, p if observed else 1)
                    if a < p:
                        self.assertEqual(bool(observed), (k // p) % p >= r)
                    units += divisor == 1
                    length = k + 1
                    self.assertEqual(units < length, p * r < length)
                    if units < length:
                        mixed += 1
                        self.assertIn(p, (gcd(units, n), gcd(length - units, n)))
                    if length == n // 2:
                        self.assertLess(units, length)
                self.assertEqual(counts, {e: p * mass for e, mass in Counter(short).items()})
                self.assertEqual(gcd(units, n), p)
                if a < p:
                    self.assertEqual(n - units, a * (p - r) * p)
        self.assertEqual((rows, columns, mixed), (177, 53440, 49921))

    def test_two_stripes_and_both_choices_of_prefix_gcd(self):
        n = 629
        coprime = [gcd(comb(n - 1, k), n) == 1 for k in range(n)]
        self.assertEqual([k for k, unit in enumerate(coprime) if not unit],
                         list(range(51, 289)) + list(range(340, 578)))
        for length, expected in ((60, (51, 9, 17, 1)), (314, (76, 238, 1, 17)),
                                 (629, (153, 476, 17, 17))):
            units = sum(coprime[:length])
            hits = length - units
            self.assertEqual((units, hits, gcd(units, n), gcd(hits, n)), expected)
        self.assertEqual(comb(628, 51) % 629, 238)

    def test_beyond_the_prime_square_range(self):
        n = 111
        counts = Counter(valuation(3, comb(n - 1, k)) for k in range(n))
        self.assertEqual(counts, {0: 12, 1: 15, 2: 48, 3: 36})
        for mask in range(1, 2 ** len(counts) - 1):
            combined = sum(v for e, v in counts.items() if mask & (1 << e))
            self.assertEqual(gcd(combined, n), 3)


if __name__ == "__main__":
    unittest.main()
