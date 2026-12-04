"""Short-lag controls from the defining sawtooth sum and exact finite quadratic residues."""

import unittest
from fractions import Fraction
from itertools import combinations
from math import factorial, gcd, isqrt, prod


def fractional_score(a, n):
    """Fractional part of 12 times the classical Dedekind sum at a unit."""
    weight = sum((2 * j - n) * (2 * ((a * j) % n) - n) for j in range(1, n))
    return Fraction(3 * weight, n * n) % 1


def first_mixed_gap(n, cap):
    scores = {a: fractional_score(a, n) for a in range(1, n) if gcd(a, n) == 1}
    for h in range(1, cap + 1):
        hits = []
        for a, score in scores.items():
            b = (a + h) % n
            if a != b and a * b % n != 1 and scores.get(b) == score:
                hits.append(a)
        if hits:
            return h, hits
    return None


class DedekindLagAvoidanceTests(unittest.TestCase):
    def test_exact_fractional_scores_at_every_start(self):
        for p, q, first, hits in (
            (5, 7, 5, [12, 18, 32, 33]),
            (5, 41, 30, [38, 137, 178, 202]),
            (5, 73, 35, [2, 148, 182, 328]),
        ):
            with self.subTest(p=p, q=q):
                self.assertEqual(first_mixed_gap(p * q, first), (first, hits))

    def test_five_missed_lags_and_first_hit(self):
        squares = {a * a % 41 for a in range(41)}
        disc = [((k * 5) ** 2 + 4) % 41 for k in range(1, 7)]
        self.assertEqual(disc, [29, 22, 24, 35, 14, 2])
        self.assertEqual([x in squares for x in disc], [False] * 5 + [True])

    def test_private_nonsquares_and_shared_cofactor_class(self):
        for budget in range(1, 7):
            base = factorial(2 * budget + 2)
            moduli = [(i * base) ** 2 + 1 for i in range(1, budget + 1)]
            self.assertTrue(all(m % 2 and isqrt(m) ** 2 != m for m in moduli))
            self.assertTrue(all(gcd(m, v) == 1 for m, v in combinations(moduli, 2)))
            combined = prod(moduli)
            self.assertEqual(gcd(2 * base, combined), 1)
            for t in (1, 2):
                a = 2 * base + t * combined**2
                for i, m in enumerate(moduli, 1):
                    r, rem = divmod((i * a) ** 2 + 4, m)
                    self.assertEqual(rem, 0)
                    self.assertEqual((r - 4) % combined, 0)
                    self.assertEqual(gcd(r, combined), 1)

    def test_both_prime_progressions_in_a_small_instance(self):
        # A smaller admissible base B = 2 suffices for a single index.
        p, q, m, r = 29, 677, 5, 169
        self.assertEqual(p * q, 19633)
        self.assertTrue(all(all(x % j for j in range(2, isqrt(x) + 1)) for x in (p, q)))
        self.assertEqual(p % m**2, 4)
        self.assertEqual(p**2 + 4, m * r)
        self.assertEqual(q % (4 * r), 1)
        self.assertEqual(q % m, 2)
        self.assertNotIn(2, {z * z % m for z in range(m)})
        squares = {z * z % q for z in range(q)}
        self.assertNotIn((p**2 + 4) % q, squares)
        self.assertNotIn(((2 * p) ** 2 + 4) % q, squares)
        self.assertIn(((3 * p) ** 2 + 4) % q, squares)


if __name__ == "__main__":
    unittest.main()
