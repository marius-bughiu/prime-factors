"""Local degree, observed forward-difference order, and terminal gcd on small products."""

from math import comb, gcd
import unittest

from test_cubic_hasse_content import coefficients_after_power, cutoff


def shifted_coefficients(polynomial, exponent, modulus):
    """Coefficients in the translation parameter of the one central reading."""
    power = coefficients_after_power(polynomial, exponent)
    center = 2 * exponent
    return [comb(i, center) * power[i] % modulus for i in range(center, len(power))]


def partner_degree(polynomial, p, q):
    own = shifted_coefficients(polynomial, (p - 1) // 2, p)[0]
    partner = shifted_coefficients(polynomial, (q - 1) // 2, p)
    return max((i for i, value in enumerate(partner) if value * own % p), default=-1)


class GeneralPeakTests(unittest.TestCase):
    def test_numeric_tables_against_local_orders(self):
        rows = [
            (5, 7, [1, 0, 0, 1], (-1, 2)),
            (5, 7, [0, 1, 0, 1], (3, -1)),
            (5, 7, [1, 1, 0, 1], (3, 2)),
            (5, 7, [0, 0, 1], (0, 0)),
            (5, 7, [0, 0, 0, 1], (-1, -1)),
            (7, 11, [2, 1, -1, 1], (3, 3)),
            (19, 37, [2, 1, -1, 1], (1, 9)),
        ]
        for p, q, polynomial, expected in rows:
            with self.subTest(p=p, q=q, polynomial=polynomial):
                n = p * q
                self.assertEqual((partner_degree(polynomial, p, q), partner_degree(polynomial, q, p)), expected)
                coefficients = shifted_coefficients(polynomial, (n - 1) // 2, n)
                for start in range(-2, 3):
                    # Continue two differences beyond the certified sufficient cutoff.
                    values = [sum(a * pow(t, i, n) for i, a in enumerate(coefficients)) % n
                              for t in range(start, start + cutoff(n) + 3)]
                    column = []
                    while values:
                        column.append(values[0])
                        values = [(b - a) % n for a, b in zip(values, values[1:])]
                    peak = max((i for i, value in enumerate(column) if value), default=-1)
                    self.assertEqual(peak, max(expected))
                    for i in range(max(0, peak), len(column)):
                        divisor = (p if expected[0] < i else 1) * (q if expected[1] < i else 1)
                        self.assertEqual(gcd(n, column[i]), divisor)


if __name__ == "__main__":
    unittest.main()
