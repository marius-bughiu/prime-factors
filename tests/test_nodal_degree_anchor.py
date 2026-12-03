"""Integer coefficient and finite binomial controls for a nodal translation."""

from math import comb, gcd, isqrt
import unittest


def product(left, right):
    out = [0] * (len(left) + len(right) - 1)
    for i, a in enumerate(left):
        for j, b in enumerate(right):
            out[i + j] += a * b
    return out


def literal_reading(m, n):
    """Form F(X-1)=(X-1)^(m+1)+(X-1)^m and multiply integer polynomials."""
    power = [1]
    for _ in range(m):
        power = product(power, [-1, 1])
    translated = product(power, [-1, 1])
    for i, a in enumerate(power):
        translated[i] += a
    result = [1]
    for _ in range((n - 1) // m):
        result = product(result, translated)
    return result[n - 1]


def signed_binomial(m, n):
    h = (n - 1) // m
    return (-1)**h * comb(n - 1, h)


class NodalDegreeAnchorTests(unittest.TestCase):
    def test_literal_polynomial_translation(self):
        for m, n in ((2, 35), (17, 35), (3, 91), (3, 187), (7, 323)):
            with self.subTest(m=m, n=n):
                self.assertEqual((n - 1) % m, 0)
                self.assertEqual(literal_reading(m, n), signed_binomial(m, n))

    def test_same_product_two_aligned_orders(self):
        p, q = 43, 61
        n = p * q
        for m, expected_residue, expected_gcd, exact_bits in ((3, 516, 43, 2402), (6, 2033, 1, 1699)):
            with self.subTest(m=m):
                self.assertEqual((p % m, q % m), (1, 1))
                reading = signed_binomial(m, n)
                self.assertEqual((reading % n, gcd(n, reading), reading.bit_length()),
                                 (expected_residue, expected_gcd, exact_bits))
                trial = [x for x in range(isqrt(n // 2) + 1, isqrt(n) + 1)
                         if x % m == 1 and x % 2]
                self.assertEqual(trial, [37, 43, 49])

    def test_fresh_matched_fixture(self):
        n = 61 * 79
        self.assertEqual(n, 4819)
        for m, residue, divisor in ((3, 427, 61), (6, 3659, 1)):
            self.assertEqual((61 % m, 79 % m), (1, 1))
            value = signed_binomial(m, n)
            self.assertEqual((value % n, gcd(value, n)), (residue, divisor))

    def test_product_alignment_without_prime_alignment(self):
        p, q, m = 17, 19, 7
        self.assertEqual(((p * q - 1) % m, p % m, q % m), (0, 3, 5))
        self.assertGreater(m * (m - 1), p)
        self.assertEqual(literal_reading(m, p * q) % (p * q), 272)
        self.assertEqual(gcd(272, p * q), p)

    def test_all_eligible_small_prime_pairs(self):
        primes = [p for p in range(3, 76, 2) if all(p % i for i in range(2, isqrt(p) + 1))]
        for p in primes:
            for q in primes:
                if not p < q < 2 * p:
                    continue
                n = p * q
                for m in range(2, 18):
                    if (n - 1) % m:
                        continue
                    observed = gcd(signed_binomial(m, n), n)
                    hit = (m - 1) * (q - p) < p
                    self.assertEqual(observed, p if hit else 1, (m, n))
                    if hit and p % m == q % m == 1:
                        self.assertLess(m * (m - 1), p)
                        if m % 2:
                            self.assertLess(2 * m * (m - 1), p)


if __name__ == '__main__':
    unittest.main()
