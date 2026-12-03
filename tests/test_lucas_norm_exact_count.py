"""Count norm residues directly using only the two-term Lucas recurrence."""

from fractions import Fraction
from itertools import combinations, product
from math import gcd
import unittest


SIGNS = tuple(product((1, -1), repeat=2))


def signed_counts(p, q):
    return {
        (s, t): ((gcd(p - s, q - t) - 1) // 2) ** 2 for s, t in SIGNS
    }


def term(trace, norm, index, modulus):
    current, following = 0, 1
    for _ in range(index):
        current, following = following, (trace * following - norm * current) % modulus
    return current


class LucasNormExactCountTests(unittest.TestCase):
    def test_population_is_weighted_by_product(self):
        unit_rates, valid_rates = [], []
        for p, q in combinations((37, 41, 43, 47, 53, 59, 61), 2):
            if (p*q).bit_length() != 12:
                continue
            hits = sum(signed_counts(p, q).values())
            unit_rates.append(Fraction(hits, (p-1)*(q-1)))
            valid_rates.append(Fraction(hits, (p-2)*(q-2)))
        self.assertEqual(len(valid_rates), 14)
        self.assertEqual(sum(unit_rates)/14, Fraction(48479857, 1835477280))
        self.assertEqual(sum(valid_rates)/14, Fraction(28332769, 1033708851))
        x = 2**1023
        self.assertLessEqual(2**997 * (8*x) * 21000000, 3*x*x)
        self.assertGreater(2**998 * (8*x) * 21000000, 3*x*x)

    def test_all_indices_and_their_local_signs(self):
        for p in (3, 5, 7, 11, 13, 17, 19, 23, 29, 31):
            final = 2 * p + 3
            squares = {x * x % p for x in range(1, p)}
            for trace in range(1, p):
                counts = [0] * (final + 1)
                for norm in range(p):
                    disc = (trace * trace - 4 * norm) % p
                    current, following = 0, 1
                    for j in range(1, final + 1):
                        current, following = following, (trace * following - norm * current) % p
                        if current:
                            continue
                        counts[j] += 1
                        self.assertNotEqual(norm, 0)
                        if (p - 1) % j == 0:
                            self.assertIn(disc, squares)
                        if (p + 1) % j == 0:
                            self.assertNotEqual(disc, 0)
                            self.assertNotIn(disc, squares)
                        if disc == 0:
                            self.assertEqual(j % p, 0)
                for j in range(1, final + 1):
                    split = (gcd(j, p - 1) - 1) // 2
                    nonsplit = (gcd(j, p + 1) - 1) // 2
                    self.assertEqual(counts[j], split + nonsplit + (j % p == 0))

    def test_literal_composite_readings(self):
        for p, q in combinations((3, 5, 7, 11, 13, 17), 2):
            n = p * q
            p_squares = {x * x % p for x in range(1, p)}
            q_squares = {x * x % q for x in range(1, q)}
            for trace in (-2, 1, 4):
                actual = dict.fromkeys(SIGNS, 0)
                valid = 0
                for norm in range(n):
                    disc = trace * trace - 4 * norm
                    if gcd(n, norm * disc) != 1:
                        continue
                    valid += 1
                    s = 1 if disc % p in p_squares else -1
                    t = 1 if disc % q in q_squares else -1
                    if term(trace, norm, n - s * t, n) == 0:
                        actual[s, t] += 1
                self.assertEqual(valid, (p - 2) * (q - 2))
                self.assertEqual(actual, signed_counts(p, q))

    def test_worked_fractions(self):
        for p, q, expected in (
            (7, 13, Fraction(1, 11)),
            (149, 251, Fraction(1, 63)),
            (2593, 3889, Fraction(418609, 10071217)),
        ):
            total = sum(signed_counts(p, q).values())
            self.assertEqual(Fraction(total, (p - 2) * (q - 2)), expected)


if __name__ == "__main__":
    unittest.main()
