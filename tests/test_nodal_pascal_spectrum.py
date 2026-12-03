"""Full integer Pascal rows and the exact endpoints of the raw-gcd interval."""
from math import comb, gcd, isqrt
import unittest


class NodalPascalSpectrumTests(unittest.TestCase):
    def test_all_entries_in_small_balanced_rows(self):
        primes = [p for p in range(2, 89) if all(p % j for j in range(2, isqrt(p) + 1))]
        rows = columns = 0
        for p in primes:
            for q in primes:
                n = p * q
                if not (p < q < 2 * p and n <= 2000):
                    continue
                rows += 1
                columns += n
                value = 1
                hits = []
                for k in range(n):
                    if k:
                        value = value * (n - k) // k
                    result = gcd(value, n)
                    self.assertEqual(result, p if n - p*p <= k < p*p else 1)
                    if result > 1:
                        hits.append(k)
                self.assertEqual(len(hits), 2*p*p - n)
                self.assertEqual(isqrt((n + len(hits)) // 2), p)
                for m in range(2, n + 2):
                    self.assertEqual(n - p*p <= (n - 1) // m < p*p, (m - 1)*q < m*p)
                for u in range(isqrt(n) + 1):
                    if n <= 2*u*u and u*u < n:
                        self.assertEqual(n - p*p <= u*u < p*p, u < p)
        self.assertEqual(rows, 43)
        self.assertEqual(columns, 38084)

    def test_selected_row_against_direct_integer_binomials(self):
        n = 17363
        self.assertEqual(n, 97 * 179)
        cases = ((7953, 7276, 1), (7954, 7760, 97), (9408, 7760, 97),
                 (9409, 7276, 1), (8681, 1455, 97), (5787, 13760, 1))
        for k, residue, divisor in cases:
            entry = comb(n - 1, k)
            self.assertEqual((entry % n, gcd(entry, n)), (residue, divisor))
        self.assertEqual(9409 - 7954, 1455)
        self.assertEqual((comb(n-1, 131) % n, gcd(comb(n-1, 131), n)), (178, 1))


if __name__ == "__main__":
    unittest.main()
