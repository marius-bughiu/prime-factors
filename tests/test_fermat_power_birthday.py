"""Count words in the actual 60-element seed space for the example 77."""

import unittest
from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from math import gcd, perm


class FermatPowerBirthdayTests(unittest.TestCase):
    def test_three_draws_at_77(self):
        p, q = 7, 11
        n = p * q
        outputs = [pow(u, n - 1, n) for u in range(n) if gcd(u, n) == 1]
        self.assertEqual(len(outputs), 60)
        self.assertEqual(set(Counter(outputs).values()), {4})
        self.assertEqual(len({x % p for x in outputs}), 3)
        self.assertEqual(len({x % q for x in outputs}), 5)

        full = either = proper = 0
        # The four occurrences of each output retain their independent seed weights.
        for word in product(outputs, repeat=3):
            matches = [
                (x % p == y % p, x % q == y % q) for x, y in combinations(word, 2)
            ]
            full += any(left and right for left, right in matches)
            either += any(left or right for left, right in matches)
            proper += any(left != right for left, right in matches)

        words = len(outputs) ** 3
        self.assertEqual((full, either, proper), (41280, 192960, 168960))
        self.assertEqual(Fraction(full, words), 1 - Fraction(perm(15, 3), 15**3))
        self.assertEqual(
            Fraction(either, words), 1 - Fraction(perm(3, 3) * perm(5, 3), 15**3)
        )
        self.assertEqual(Fraction(proper, words), Fraction(176, 225))


if __name__ == "__main__":
    unittest.main()
