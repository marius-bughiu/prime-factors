"""Polynomial label sets and the local obstruction at the first mask transition."""
from itertools import product
from math import gcd, isqrt
import unittest


def signed_row(n):
    value = 1
    for k in range(n):
        yield value
        value = -(value * (n - 1 - k) // (k + 1))


def lifted_marker(x, p, e, modulus):
    y = pow(x, p - 1, modulus)
    return pow(1 - pow(1 - y, e, modulus), e, modulus)


class PascalMaskEncodingTests(unittest.TestCase):
    def test_all_polynomial_functions_modulo_six(self):
        # x^3=x modulo 6 at every integer, so quadratics represent all polynomial functions.
        n = 6
        row = list(signed_row(n))
        realized = set()
        for u, v, w in product(range(n), repeat=3):
            units, nonunits = set(), set()
            for x in row:
                outputs = units if gcd(x, n) == 1 else nonunits
                outputs.add((u + v*x + w*x*x) % n)
            if len(units) == len(nonunits) == 1:
                realized.add((units.pop(), nonunits.pop()))
        predicted = {(a, b) for a, b in product(range(n), repeat=2) if (a-b) % 3 == 0}
        self.assertEqual(len(predicted), 12)
        self.assertEqual(realized, predicted)

    def test_square_obstruction_even_for_disjoint_residue_sets(self):
        n = 15
        row = list(signed_row(n))
        units = {x % 25 for x in row if gcd(x, n) == 1}
        nonunits = {x % 25 for x in row if gcd(x, n) != 1}
        self.assertEqual(units, {1, 11, 16, 23})
        self.assertEqual(nonunits, {3, 18})
        # At 3+5t, every integer polynomial has the form c+5t*d modulo 25.
        # Enumerating all jets checks every possible polynomial on this residue class.
        for c, d in product(range(25), range(5)):
            if c == (c + 15*d) % 25:
                self.assertEqual((c + 20*d) % 25, c)
        for x in row:
            self.assertEqual((6 - 5*x*x) % 15, 1 if gcd(x, n) == 1 else 6)

    def test_first_transition_and_the_neighboring_equal_pair(self):
        primes = [p for p in range(2, 300) if all(p % j for j in range(2, isqrt(p) + 1))]
        rows = left = right = 0
        for p in primes:
            for q in primes:
                n = p * q
                if not p < q or n > 600:
                    continue
                rows += 1
                values = list(signed_row(n))
                t = p * (q % p)
                if (t-1) % q:
                    i, j, k = t-2, t-1, t
                    left += 1
                else:
                    i, j, k = t+1, t, t-1
                    right += 1
                self.assertEqual(gcd(values[i], n), gcd(values[j], n))
                self.assertNotEqual(gcd(values[j], n), gcd(values[k], n))
                self.assertEqual((values[i] - values[j]) % q, 0)
                self.assertNotEqual((values[i] - values[j]) % (q*q), 0)
                self.assertEqual((values[k] - values[j]) % q, 0)
        self.assertEqual((rows, left, right), (177, 172, 5))

    def test_base_and_lifted_encodings_on_the_benchmark_row(self):
        p, q = 43, 53
        n = p * q
        values = list(signed_row(n))
        self.assertEqual(n, 2279)
        self.assertEqual([x % n for x in values[429:431]], [1676, 86])
        self.assertEqual([x % q**2 for x in values[428:431]], [139, 828, 934])
        for x in values:
            unit = gcd(x, n) == 1
            base = (54 - 53*pow(x, 42, n)) % n
            self.assertEqual(base, 1 if unit else 54)
            for e in (2, 3):
                modulus = n**e
                b = 1 + q**e
                scalar = (b + (1-b)*lifted_marker(x, p, e, modulus)) % modulus
                self.assertEqual(scalar, 1 if unit else b)
        self.assertEqual(gcd(54 - 1, n), q)

    def test_high_precision_exact_integer_encoding(self):
        values = list(signed_row(6))
        self.assertEqual(values, [1, -5, 10, -10, 5, -1])
        for x in values:
            self.assertEqual((x*x-1)*(x*x-25), 0 if gcd(x, 6) == 1 else 7425)
        self.assertEqual(7425 % 27, 0)
        self.assertNotEqual(7425 % 81, 0)


if __name__ == "__main__":
    unittest.main()
