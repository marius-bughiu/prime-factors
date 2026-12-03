"""Direct integer comparisons for Farhi's maximum and its attaining column."""
from math import comb, gcd
import unittest


def valuation(p, x):
    exponent = 0
    while x % p == 0:
        x //= p
        exponent += 1
    return exponent


class PascalPeakWitnessTests(unittest.TestCase):
    def test_complete_rows(self):
        for n in range(1, 151):
            row = [comb(n - 1, k) for k in range(n)]
            for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31):
                power, j = 1, 0
                while power * p <= n:
                    power *= p
                    j += 1
                expected = j - valuation(p, n)
                self.assertEqual(max(valuation(p, x) for x in row), expected)
                self.assertEqual(valuation(p, row[power - 1]), expected)

    def test_unbalanced_prime_product(self):
        n = 155
        self.assertEqual(n, 5 * 31)
        entry = comb(n - 1, 5**3 - 1)
        self.assertEqual(entry % (n*n), 8650)
        self.assertEqual((gcd(entry, n), gcd(entry, n*n)), (5, 25))
        self.assertEqual((valuation(5, entry), valuation(31, entry)), (2, 0))


if __name__ == "__main__":
    unittest.main()
