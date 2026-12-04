"""Bounded comparisons of the two Lucas thresholds with exact coefficients."""
from math import comb, gcd, isqrt
import unittest


class PascalTwoSidedThresholdTests(unittest.TestCase):
    def test_every_column_through_the_first_two_digits(self):
        for prime in (2, 3, 5, 7, 11, 13):
            for quotient in range(1, 3 * prime + 1):
                row = prime * quotient
                residue = quotient % prime
                for k in range(prime**2):
                    if residue:
                        self.assertEqual(comb(row - 1, k) % prime == 0,
                                         k >= prime * residue)
                    self.assertEqual(comb(row + k, k) % prime == 0,
                                     k >= prime * (prime - residue))

    def test_larger_prime_boundary_of_the_finite_falling_row(self):
        # 247 = 13*19. The predicted lower threshold at 19 is the row length.
        self.assertTrue(all(comb(246, k) % 19 for k in range(247)))
        self.assertEqual(comb(246, 247), 0)
        self.assertNotEqual(comb(247 + 113, 113) % 19, 0)
        self.assertEqual(comb(247 + 114, 114) % 19, 0)

    def test_favorable_scale_and_comparison_costs(self):
        n = 247
        # Each stream is independently measured from the exact integer entries.
        for scale, first_fall, first_rise in ((1, 78, 91), (2, 156, 13)):
            row = scale * n
            for first, top in ((first_fall, lambda k: row - 1),
                               (first_rise, lambda k: row + k)):
                self.assertTrue(all(comb(top(k), k) % 13 for k in range(first)))
                self.assertEqual(comb(top(first), first) % 13, 0)
        self.assertEqual(gcd(comb(2*n + 13, 13), n), 13)
        self.assertEqual(gcd(13, n), 13)
        self.assertEqual(isqrt(n), 15)
        self.assertEqual(16**2 - n, 3**2)

    def test_every_bounded_menu_reaches_the_smaller_prime_first(self):
        primes = (2, 3, 5, 7, 11, 13)
        for p in primes:
            for q in primes:
                if q <= p:
                    continue
                n = p*q
                for budget in range(1, min(p, 5)):
                    scales = range(1, budget + 1)
                    bound = p * (p // (budget + 1))
                    for column in range(1, bound + 1):
                        divisors = {
                            gcd(comb(top, column), n)
                            for scale in scales
                            for top in (scale*n - 1, scale*n + column)
                        }
                        if divisors != {1}:
                            self.assertEqual(divisors - {1}, {p})
                            self.assertEqual(gcd(column, n), p)
                            break
                    else:
                        self.fail(f"No hit through {bound} with p={p}, q={q}, B={budget}")


if __name__ == "__main__":
    unittest.main()
