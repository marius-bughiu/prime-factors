"""Small independent controls for the translate by -1 of X²(X+1)."""
from math import comb, gcd, isqrt, prod
import unittest


def translated_coefficient(n, h=None):
    """Strip X**h and multiply by the translated quadratic h times modulo n."""
    if h is None:
        h = (n - 1) // 2
    coefficients = [1] + [0] * h
    for step in range(h):
        for j in range(min(2 * step + 2, h), 0, -1):
            lower = coefficients[j - 2] if j >= 2 else 0
            coefficients[j] = (coefficients[j] - 2 * coefficients[j - 1] + lower) % n
    return coefficients[h]


class NodalAnchorTests(unittest.TestCase):
    def test_literal_polynomial_and_signed_coefficient(self):
        for n, residue, factor in ((6, 0, 6), (15, 3, 3), (35, 20, 5),
                                   (91, 84, 7), (1961, 1480, 37)):
            with self.subTest(n=n):
                h = (n - 1) // 2
                self.assertEqual(translated_coefficient(n), residue)
                self.assertEqual((-1)**h * comb(2 * h, h) % n, residue)
                self.assertEqual(gcd(n, residue), factor)

    def test_balanced_pairs_and_unbalanced_boundary(self):
        def prime(n):
            return all(n % d for d in range(2, isqrt(n) + 1))

        count = 0
        for p in range(3, isqrt(2000) + 1, 2):
            for q in range(p + 2, min(2 * p, 2000 // p + 1), 2):
                if prime(p) and prime(q):
                    n = p * q
                    self.assertEqual(gcd(n, comb(n - 1, (n - 1) // 2)), p)
                    count += 1
        self.assertEqual(count, 42)
        self.assertEqual(gcd(21, translated_coefficient(21)), 1)

    def test_first_diagonal_and_square_root_range(self):
        primes = [p for p in range(3, 667, 2)
                  if all(p % d for d in range(2, isqrt(p) + 1))]
        counts = [0, 0, 0]
        for p in primes:
            for q in primes:
                n = p * q
                if q <= p or n > 2000:
                    continue
                counts[0] += 1
                first = (p + 1) // 2
                self.assertEqual([gcd(n, comb(2 * j, j)) for j in range(first + 1)],
                                 [1] * first + [p])
                h = (isqrt(n) + 1) // 2
                self.assertEqual(h < p, q + 4 <= 4 * p)
                self.assertEqual(h - first, (isqrt(n) - p) // 2)
                if q + 4 <= 4 * p:
                    counts[1] += 1
                    self.assertEqual(gcd(n, translated_coefficient(n, h)), p)
                    self.assertEqual(gcd(n, prod(range(h + 1, 2 * h + 1))), p)
                if q + 3 == 4 * p:
                    counts[2] += 1
                    self.assertEqual((h, gcd(n, translated_coefficient(n, h))), (p, 1))
                if q < 2 * p:
                    self.assertLess(h * h, 2 * first * first)
        self.assertEqual(counts, [396, 85, 3])

    def test_cost_comparison_at_1961(self):
        n = 1961
        h = (n - 1) // 2
        k = 2 * ((isqrt(n) - 1) // 2) + 1
        self.assertEqual((h, comb(2 * h, h).bit_length()), (980, 1955))
        self.assertEqual((k, comb(n - 1, k) % n + 1), (43, 53))
        j = (isqrt(n) + 1) // 2
        self.assertEqual((j, translated_coefficient(n, j), comb(2*j, j).bit_length()),
                         (22, 1036, 41))
        self.assertEqual((comb(44, 13) % n, gcd(n, comb(44, 13))), (666, 37))


if __name__ == "__main__":
    unittest.main()
